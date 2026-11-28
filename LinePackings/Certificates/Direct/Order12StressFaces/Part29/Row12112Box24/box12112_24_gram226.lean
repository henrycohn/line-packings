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
private theorem box12112_24_gram226_run : box12112_24_gram225_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram225_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram225_left

private def box12112_24_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram225_left 0 0 2 3 (39387517609917) false).map Grid.toRows)
private def box12112_24_gram226_left : Option (Grid 12) := box12112_24_gram226_leftRows.map Grid.ofRows
private theorem box12112_24_gram226_left_eq : splitChild? row12112Orientation.signs box12112_24_gram225_left 0 0 2 3 (39387517609917) false = box12112_24_gram226_left := by decide +kernel

private def box12112_24_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram225_left 0 0 2 3 (39387517609917) true).map Grid.toRows)
private def box12112_24_gram226_right : Option (Grid 12) := box12112_24_gram226_rightRows.map Grid.ofRows
private theorem box12112_24_gram226_right_eq : splitChild? row12112Orientation.signs box12112_24_gram225_left 0 0 2 3 (39387517609917) true = box12112_24_gram226_right := by decide +kernel

private def box12112_24_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram226_left.bind (run row12112Orientation.signs 2 0x76327283))).map Grid.toRows)
private def box12112_24_gram227_run0 : Option (Grid 12) := box12112_24_gram227_run0Rows.map Grid.ofRows
private theorem box12112_24_gram227_run0_eq : (box12112_24_gram226_left.bind (run row12112Orientation.signs 2 0x76327283)) = box12112_24_gram227_run0 := by decide +kernel

private theorem box12112_24_gram227_run : box12112_24_gram226_left.bind (run row12112Orientation.signs 2 0x76327283) = box12112_24_gram227_run0 :=
  box12112_24_gram227_run0_eq

private def box12112_24_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram227_run0 0 0 3 6 (-16201502563272) false).map Grid.toRows)
private def box12112_24_gram227_left : Option (Grid 12) := box12112_24_gram227_leftRows.map Grid.ofRows
private theorem box12112_24_gram227_left_eq : splitChild? row12112Orientation.signs box12112_24_gram227_run0 0 0 3 6 (-16201502563272) false = box12112_24_gram227_left := by decide +kernel

private def box12112_24_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram227_run0 0 0 3 6 (-16201502563272) true).map Grid.toRows)
private def box12112_24_gram227_right : Option (Grid 12) := box12112_24_gram227_rightRows.map Grid.ofRows
private theorem box12112_24_gram227_right_eq : splitChild? row12112Orientation.signs box12112_24_gram227_run0 0 0 3 6 (-16201502563272) true = box12112_24_gram227_right := by decide +kernel

private def box12112_24_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram227_left.bind (run row12112Orientation.signs 4 0x7285756376326532))).map Grid.toRows)
private def box12112_24_gram228_run0 : Option (Grid 12) := box12112_24_gram228_run0Rows.map Grid.ofRows
private theorem box12112_24_gram228_run0_eq : (box12112_24_gram227_left.bind (run row12112Orientation.signs 4 0x7285756376326532)) = box12112_24_gram228_run0 := by decide +kernel

private theorem box12112_24_gram228_run : box12112_24_gram227_left.bind (run row12112Orientation.signs 4 0x7285756376326532) = box12112_24_gram228_run0 :=
  box12112_24_gram228_run0_eq

private def box12112_24_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram228_run0 0 0 2 8 (-151587809946826) false).map Grid.toRows)
private def box12112_24_gram228_left : Option (Grid 12) := box12112_24_gram228_leftRows.map Grid.ofRows
private theorem box12112_24_gram228_left_eq : splitChild? row12112Orientation.signs box12112_24_gram228_run0 0 0 2 8 (-151587809946826) false = box12112_24_gram228_left := by decide +kernel

private def box12112_24_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram228_run0 0 0 2 8 (-151587809946826) true).map Grid.toRows)
private def box12112_24_gram228_right : Option (Grid 12) := box12112_24_gram228_rightRows.map Grid.ofRows
private theorem box12112_24_gram228_right_eq : splitChild? row12112Orientation.signs box12112_24_gram228_run0 0 0 2 8 (-151587809946826) true = box12112_24_gram228_right := by decide +kernel

private def box12112_24_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram228_left.bind (run row12112Orientation.signs 2 0x72857532))).map Grid.toRows)
private def box12112_24_gram229_run0 : Option (Grid 12) := box12112_24_gram229_run0Rows.map Grid.ofRows
private theorem box12112_24_gram229_run0_eq : (box12112_24_gram228_left.bind (run row12112Orientation.signs 2 0x72857532)) = box12112_24_gram229_run0 := by decide +kernel

private theorem box12112_24_gram229_run : box12112_24_gram228_left.bind (run row12112Orientation.signs 2 0x72857532) = box12112_24_gram229_run0 :=
  box12112_24_gram229_run0_eq

private def box12112_24_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram229_run0 0 0 2 3 (32987839547187) false).map Grid.toRows)
private def box12112_24_gram229_left : Option (Grid 12) := box12112_24_gram229_leftRows.map Grid.ofRows
private theorem box12112_24_gram229_left_eq : splitChild? row12112Orientation.signs box12112_24_gram229_run0 0 0 2 3 (32987839547187) false = box12112_24_gram229_left := by decide +kernel

private def box12112_24_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram229_run0 0 0 2 3 (32987839547187) true).map Grid.toRows)
private def box12112_24_gram229_right : Option (Grid 12) := box12112_24_gram229_rightRows.map Grid.ofRows
private theorem box12112_24_gram229_right_eq : splitChild? row12112Orientation.signs box12112_24_gram229_run0 0 0 2 3 (32987839547187) true = box12112_24_gram229_right := by decide +kernel

private def box12112_24_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram229_left.bind (run row12112Orientation.signs 4 0xb165728386522130))).map Grid.toRows)
private def box12112_24_gram230_run0 : Option (Grid 12) := box12112_24_gram230_run0Rows.map Grid.ofRows
private theorem box12112_24_gram230_run0_eq : (box12112_24_gram229_left.bind (run row12112Orientation.signs 4 0xb165728386522130)) = box12112_24_gram230_run0 := by decide +kernel

private theorem box12112_24_gram230_run : box12112_24_gram229_left.bind (run row12112Orientation.signs 4 0xb165728386522130) = box12112_24_gram230_run0 :=
  box12112_24_gram230_run0_eq

private def box12112_24_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram230_run0 0 0 3 6 (-22112221893231) false).map Grid.toRows)
private def box12112_24_gram230_left : Option (Grid 12) := box12112_24_gram230_leftRows.map Grid.ofRows
private theorem box12112_24_gram230_left_eq : splitChild? row12112Orientation.signs box12112_24_gram230_run0 0 0 3 6 (-22112221893231) false = box12112_24_gram230_left := by decide +kernel

private def box12112_24_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram230_run0 0 0 3 6 (-22112221893231) true).map Grid.toRows)
private def box12112_24_gram230_right : Option (Grid 12) := box12112_24_gram230_rightRows.map Grid.ofRows
private theorem box12112_24_gram230_right_eq : splitChild? row12112Orientation.signs box12112_24_gram230_run0 0 0 3 6 (-22112221893231) true = box12112_24_gram230_right := by decide +kernel

private def box12112_24_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram230_left.bind (run row12112Orientation.signs 3 0xb26376326132))).map Grid.toRows)
private def box12112_24_gram231_run0 : Option (Grid 12) := box12112_24_gram231_run0Rows.map Grid.ofRows
private theorem box12112_24_gram231_run0_eq : (box12112_24_gram230_left.bind (run row12112Orientation.signs 3 0xb26376326132)) = box12112_24_gram231_run0 := by decide +kernel

private theorem box12112_24_gram231_run : box12112_24_gram230_left.bind (run row12112Orientation.signs 3 0xb26376326132) = box12112_24_gram231_run0 :=
  box12112_24_gram231_run0_eq

private def box12112_24_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram231_run0 0 0 2 8 (-157269612149661) false).map Grid.toRows)
private def box12112_24_gram231_left : Option (Grid 12) := box12112_24_gram231_leftRows.map Grid.ofRows
private theorem box12112_24_gram231_left_eq : splitChild? row12112Orientation.signs box12112_24_gram231_run0 0 0 2 8 (-157269612149661) false = box12112_24_gram231_left := by decide +kernel

private def box12112_24_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram231_run0 0 0 2 8 (-157269612149661) true).map Grid.toRows)
private def box12112_24_gram231_right : Option (Grid 12) := box12112_24_gram231_rightRows.map Grid.ofRows
private theorem box12112_24_gram231_right_eq : splitChild? row12112Orientation.signs box12112_24_gram231_run0 0 0 2 8 (-157269612149661) true = box12112_24_gram231_right := by decide +kernel

private def box12112_24_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram231_left.bind (run row12112Orientation.signs 28 0xa285b263b372b263b372b263b372b263b372b863b263b372b263b372b263b3727285a194b2639172753271329286b3767683728353828632))).map Grid.toRows)
private def box12112_24_gram232_run0 : Option (Grid 12) := box12112_24_gram232_run0Rows.map Grid.ofRows
private theorem box12112_24_gram232_run0_eq : (box12112_24_gram231_left.bind (run row12112Orientation.signs 28 0xa285b263b372b263b372b263b372b263b372b863b263b372b263b372b263b3727285a194b2639172753271329286b3767683728353828632)) = box12112_24_gram232_run0 := by decide +kernel

private theorem box12112_24_gram232_run : box12112_24_gram231_left.bind (run row12112Orientation.signs 28 0xa285b263b372b263b372b263b372b263b372b863b263b372b263b372b263b3727285a194b2639172753271329286b3767683728353828632) = box12112_24_gram232_run0 :=
  box12112_24_gram232_run0_eq

private def box12112_24_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram232_run0 0 0 2 3 (29788000515822) false).map Grid.toRows)
private def box12112_24_gram232_left : Option (Grid 12) := box12112_24_gram232_leftRows.map Grid.ofRows
private theorem box12112_24_gram232_left_eq : splitChild? row12112Orientation.signs box12112_24_gram232_run0 0 0 2 3 (29788000515822) false = box12112_24_gram232_left := by decide +kernel

private def box12112_24_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram232_run0 0 0 2 3 (29788000515822) true).map Grid.toRows)
private def box12112_24_gram232_right : Option (Grid 12) := box12112_24_gram232_rightRows.map Grid.ofRows
private theorem box12112_24_gram232_right_eq : splitChild? row12112Orientation.signs box12112_24_gram232_run0 0 0 2 3 (29788000515822) true = box12112_24_gram232_right := by decide +kernel

private def box12112_24_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram232_left.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b563816351635382b872b37286326532b13261322130))).map Grid.toRows)
private def box12112_24_gram233_run0 : Option (Grid 12) := box12112_24_gram233_run0Rows.map Grid.ofRows
private theorem box12112_24_gram233_run0_eq : (box12112_24_gram232_left.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b563816351635382b872b37286326532b13261322130)) = box12112_24_gram233_run0 := by decide +kernel

private theorem box12112_24_gram233_run : box12112_24_gram232_left.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b563816351635382b872b37286326532b13261322130) = box12112_24_gram233_run0 :=
  box12112_24_gram233_run0_eq

def box12112_24_gram233 : Tree 12 := .close 15 0x51baa1b8a8b5b1a5b563816351635382b872b37286326532b13261322130
private theorem box12112_24_gram233_checked : box12112_24_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram232_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram233_run (by decide +kernel)

private def box12112_24_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram232_right.bind (run row12112Orientation.signs 12 0x51baa1b7b1a5b5635382a1726532b13271325132a7212130))).map Grid.toRows)
private def box12112_24_gram234_run0 : Option (Grid 12) := box12112_24_gram234_run0Rows.map Grid.ofRows
private theorem box12112_24_gram234_run0_eq : (box12112_24_gram232_right.bind (run row12112Orientation.signs 12 0x51baa1b7b1a5b5635382a1726532b13271325132a7212130)) = box12112_24_gram234_run0 := by decide +kernel

private theorem box12112_24_gram234_run : box12112_24_gram232_right.bind (run row12112Orientation.signs 12 0x51baa1b7b1a5b5635382a1726532b13271325132a7212130) = box12112_24_gram234_run0 :=
  box12112_24_gram234_run0_eq

def box12112_24_gram234 : Tree 12 := .close 12 0x51baa1b7b1a5b5635382a1726532b13271325132a7212130
private theorem box12112_24_gram234_checked : box12112_24_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram232_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram234_run (by decide +kernel)

def box12112_24_gram232 : Tree 12 := .split 28 0xa285b263b372b263b372b263b372b263b372b863b263b372b263b372b263b3727285a194b2639172753271329286b3767683728353828632 2 3 (29788000515822) box12112_24_gram233 box12112_24_gram234
private theorem box12112_24_gram232_checked : box12112_24_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram231_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram232_run box12112_24_gram232_left_eq box12112_24_gram232_right_eq box12112_24_gram233_checked box12112_24_gram234_checked

private def box12112_24_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram231_right.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5a194b863b563b1635163b372a17291726532b132813271329286b376b276a28576837283816353828632))).map Grid.toRows)
private def box12112_24_gram235_run0 : Option (Grid 12) := box12112_24_gram235_run0Rows.map Grid.ofRows
private theorem box12112_24_gram235_run0_eq : (box12112_24_gram231_right.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5a194b863b563b1635163b372a17291726532b132813271329286b376b276a28576837283816353828632)) = box12112_24_gram235_run0 := by decide +kernel

private theorem box12112_24_gram235_run : box12112_24_gram231_right.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5a194b863b563b1635163b372a17291726532b132813271329286b376b276a28576837283816353828632) = box12112_24_gram235_run0 :=
  box12112_24_gram235_run0_eq

def box12112_24_gram235 : Tree 12 := .close 25 0x51baa1b8a8b5b1a5a194b863b563b1635163b372a17291726532b132813271329286b376b276a28576837283816353828632
private theorem box12112_24_gram235_checked : box12112_24_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram231_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram235_run (by decide +kernel)

def box12112_24_gram231 : Tree 12 := .split 3 0xb26376326132 2 8 (-157269612149661) box12112_24_gram232 box12112_24_gram235
private theorem box12112_24_gram231_checked : box12112_24_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram230_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram231_run box12112_24_gram231_left_eq box12112_24_gram231_right_eq box12112_24_gram232_checked box12112_24_gram235_checked

private def box12112_24_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram230_right.bind (run row12112Orientation.signs 22 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263a052b376506286527632653261326032))).map Grid.toRows)
private def box12112_24_gram236_run0 : Option (Grid 12) := box12112_24_gram236_run0Rows.map Grid.ofRows
private theorem box12112_24_gram236_run0_eq : (box12112_24_gram230_right.bind (run row12112Orientation.signs 22 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263a052b376506286527632653261326032)) = box12112_24_gram236_run0 := by decide +kernel

private theorem box12112_24_gram236_run : box12112_24_gram230_right.bind (run row12112Orientation.signs 22 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263a052b376506286527632653261326032) = box12112_24_gram236_run0 :=
  box12112_24_gram236_run0_eq

private def box12112_24_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram236_run0 0 0 2 8 (-157269612149661) false).map Grid.toRows)
private def box12112_24_gram236_left : Option (Grid 12) := box12112_24_gram236_leftRows.map Grid.ofRows
private theorem box12112_24_gram236_left_eq : splitChild? row12112Orientation.signs box12112_24_gram236_run0 0 0 2 8 (-157269612149661) false = box12112_24_gram236_left := by decide +kernel

private def box12112_24_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram236_run0 0 0 2 8 (-157269612149661) true).map Grid.toRows)
private def box12112_24_gram236_right : Option (Grid 12) := box12112_24_gram236_rightRows.map Grid.ofRows
private theorem box12112_24_gram236_right_eq : splitChild? row12112Orientation.signs box12112_24_gram236_run0 0 0 2 8 (-157269612149661) true = box12112_24_gram236_right := by decide +kernel

private def box12112_24_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram236_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5b563b372a721a15051baa0b8a8b5b1a5a285a194b563b2635163b063b872b372a17291726532b1327132a0519286a8b5a2857283b263516353825082b372b83286328032))).map Grid.toRows)
private def box12112_24_gram237_run0 : Option (Grid 12) := box12112_24_gram237_run0Rows.map Grid.ofRows
private theorem box12112_24_gram237_run0_eq : (box12112_24_gram236_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5b563b372a721a15051baa0b8a8b5b1a5a285a194b563b2635163b063b872b372a17291726532b1327132a0519286a8b5a2857283b263516353825082b372b83286328032)) = box12112_24_gram237_run0 := by decide +kernel

private def box12112_24_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram237_run0.bind (run row12112Orientation.signs 5 0x51baa1b7b1a5b563b372))).map Grid.toRows)
private def box12112_24_gram237_run32 : Option (Grid 12) := box12112_24_gram237_run32Rows.map Grid.ofRows
private theorem box12112_24_gram237_run32_eq : (box12112_24_gram237_run0.bind (run row12112Orientation.signs 5 0x51baa1b7b1a5b563b372)) = box12112_24_gram237_run32 := by decide +kernel

private theorem box12112_24_gram237_run : box12112_24_gram236_left.bind (run row12112Orientation.signs 37 0x51baa1b7b1a5b563b372a721a15051baa0b8a8b5b1a5a285a194b563b2635163b063b872b372a17291726532b1327132a0519286a8b5a2857283b263516353825082b372b83286328032) = box12112_24_gram237_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51baa1b7b1a5b563b372a721a15051baa0b8a8b5b1a5a285a194b563b2635163b063b872b372a17291726532b1327132a0519286a8b5a2857283b263516353825082b372b83286328032 box12112_24_gram237_run0_eq (box12112_24_gram237_run32_eq)

def box12112_24_gram237 : Tree 12 := .close 37 0x51baa1b7b1a5b563b372a721a15051baa0b8a8b5b1a5a285a194b563b2635163b063b872b372a17291726532b1327132a0519286a8b5a2857283b263516353825082b372b83286328032
private theorem box12112_24_gram237_checked : box12112_24_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram236_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram237_run (by decide +kernel)

private def box12112_24_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram236_right.bind (run row12112Orientation.signs 14 0x31b6b1a5a194b563b1635163b372b172917265329286728353828632))).map Grid.toRows)
private def box12112_24_gram238_run0 : Option (Grid 12) := box12112_24_gram238_run0Rows.map Grid.ofRows
private theorem box12112_24_gram238_run0_eq : (box12112_24_gram236_right.bind (run row12112Orientation.signs 14 0x31b6b1a5a194b563b1635163b372b172917265329286728353828632)) = box12112_24_gram238_run0 := by decide +kernel

private theorem box12112_24_gram238_run : box12112_24_gram236_right.bind (run row12112Orientation.signs 14 0x31b6b1a5a194b563b1635163b372b172917265329286728353828632) = box12112_24_gram238_run0 :=
  box12112_24_gram238_run0_eq

def box12112_24_gram238 : Tree 12 := .close 14 0x31b6b1a5a194b563b1635163b372b172917265329286728353828632
private theorem box12112_24_gram238_checked : box12112_24_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram236_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram238_run (by decide +kernel)

def box12112_24_gram236 : Tree 12 := .split 22 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263a052b376506286527632653261326032 2 8 (-157269612149661) box12112_24_gram237 box12112_24_gram238
private theorem box12112_24_gram236_checked : box12112_24_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram230_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram236_run box12112_24_gram236_left_eq box12112_24_gram236_right_eq box12112_24_gram237_checked box12112_24_gram238_checked

def box12112_24_gram230 : Tree 12 := .split 4 0xb165728386522130 3 6 (-22112221893231) box12112_24_gram231 box12112_24_gram236
private theorem box12112_24_gram230_checked : box12112_24_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram229_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram230_run box12112_24_gram230_left_eq box12112_24_gram230_right_eq box12112_24_gram231_checked box12112_24_gram236_checked

private def box12112_24_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram229_right.bind (run row12112Orientation.signs 31 0x6194649164816480849161978196978391839362763271329271928672857283918393628652815286327532653281327132613251328032603292712130))).map Grid.toRows)
private def box12112_24_gram239_run0 : Option (Grid 12) := box12112_24_gram239_run0Rows.map Grid.ofRows
private theorem box12112_24_gram239_run0_eq : (box12112_24_gram229_right.bind (run row12112Orientation.signs 31 0x6194649164816480849161978196978391839362763271329271928672857283918393628652815286327532653281327132613251328032603292712130)) = box12112_24_gram239_run0 := by decide +kernel

private theorem box12112_24_gram239_run : box12112_24_gram229_right.bind (run row12112Orientation.signs 31 0x6194649164816480849161978196978391839362763271329271928672857283918393628652815286327532653281327132613251328032603292712130) = box12112_24_gram239_run0 :=
  box12112_24_gram239_run0_eq

def box12112_24_gram239 : Tree 12 := .close 31 0x6194649164816480849161978196978391839362763271329271928672857283918393628652815286327532653281327132613251328032603292712130
private theorem box12112_24_gram239_checked : box12112_24_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram229_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram239_run (by decide +kernel)

def box12112_24_gram229 : Tree 12 := .split 2 0x72857532 2 3 (32987839547187) box12112_24_gram230 box12112_24_gram239
private theorem box12112_24_gram229_checked : box12112_24_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram228_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram229_run box12112_24_gram229_left_eq box12112_24_gram229_right_eq box12112_24_gram230_checked box12112_24_gram239_checked

private def box12112_24_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram228_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b276b1657632728353828652))).map Grid.toRows)
private def box12112_24_gram240_run0 : Option (Grid 12) := box12112_24_gram240_run0Rows.map Grid.ofRows
private theorem box12112_24_gram240_run0_eq : (box12112_24_gram228_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b276b1657632728353828652)) = box12112_24_gram240_run0 := by decide +kernel

private theorem box12112_24_gram240_run : box12112_24_gram228_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b276b1657632728353828652) = box12112_24_gram240_run0 :=
  box12112_24_gram240_run0_eq

private def box12112_24_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram240_run0 0 0 2 3 (32987839547187) false).map Grid.toRows)
private def box12112_24_gram240_left : Option (Grid 12) := box12112_24_gram240_leftRows.map Grid.ofRows
private theorem box12112_24_gram240_left_eq : splitChild? row12112Orientation.signs box12112_24_gram240_run0 0 0 2 3 (32987839547187) false = box12112_24_gram240_left := by decide +kernel

private def box12112_24_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram240_run0 0 0 2 3 (32987839547187) true).map Grid.toRows)
private def box12112_24_gram240_right : Option (Grid 12) := box12112_24_gram240_rightRows.map Grid.ofRows
private theorem box12112_24_gram240_right_eq : splitChild? row12112Orientation.signs box12112_24_gram240_run0 0 0 2 3 (32987839547187) true = box12112_24_gram240_right := by decide +kernel

private def box12112_24_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram240_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b194b983b873b972b37291729362b832b532b432b1324251431054bab563b2635163b3727532653271324051421054ba92867283b563b263816351635382b37286326532613250322130))).map Grid.toRows)
private def box12112_24_gram241_run0 : Option (Grid 12) := box12112_24_gram241_run0Rows.map Grid.ofRows
private theorem box12112_24_gram241_run0_eq : (box12112_24_gram240_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b194b983b873b972b37291729362b832b532b432b1324251431054bab563b2635163b3727532653271324051421054ba92867283b563b263816351635382b37286326532613250322130)) = box12112_24_gram241_run0 := by decide +kernel

private def box12112_24_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram241_run0.bind (run row12112Orientation.signs 10 0x51baa1b8a187a8b5a7b5b194b983b873b972b372))).map Grid.toRows)
private def box12112_24_gram241_run32 : Option (Grid 12) := box12112_24_gram241_run32Rows.map Grid.ofRows
private theorem box12112_24_gram241_run32_eq : (box12112_24_gram241_run0.bind (run row12112Orientation.signs 10 0x51baa1b8a187a8b5a7b5b194b983b873b972b372)) = box12112_24_gram241_run32 := by decide +kernel

private theorem box12112_24_gram241_run : box12112_24_gram240_left.bind (run row12112Orientation.signs 42 0x51baa1b8a187a8b5a7b5b194b983b873b972b37291729362b832b532b432b1324251431054bab563b2635163b3727532653271324051421054ba92867283b563b263816351635382b37286326532613250322130) = box12112_24_gram241_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x51baa1b8a187a8b5a7b5b194b983b873b972b37291729362b832b532b432b1324251431054bab563b2635163b3727532653271324051421054ba92867283b563b263816351635382b37286326532613250322130 box12112_24_gram241_run0_eq (box12112_24_gram241_run32_eq)

def box12112_24_gram241 : Tree 12 := .close 42 0x51baa1b8a187a8b5a7b5b194b983b873b972b37291729362b832b532b432b1324251431054bab563b2635163b3727532653271324051421054ba92867283b563b263816351635382b37286326532613250322130
private theorem box12112_24_gram241_checked : box12112_24_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram240_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram241_run (by decide +kernel)

private def box12112_24_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram240_right.bind (run row12112Orientation.signs 15 0xb1a5a194b563b37291726532b13292867283b2635382b372863251322130))).map Grid.toRows)
private def box12112_24_gram242_run0 : Option (Grid 12) := box12112_24_gram242_run0Rows.map Grid.ofRows
private theorem box12112_24_gram242_run0_eq : (box12112_24_gram240_right.bind (run row12112Orientation.signs 15 0xb1a5a194b563b37291726532b13292867283b2635382b372863251322130)) = box12112_24_gram242_run0 := by decide +kernel

private theorem box12112_24_gram242_run : box12112_24_gram240_right.bind (run row12112Orientation.signs 15 0xb1a5a194b563b37291726532b13292867283b2635382b372863251322130) = box12112_24_gram242_run0 :=
  box12112_24_gram242_run0_eq

def box12112_24_gram242 : Tree 12 := .close 15 0xb1a5a194b563b37291726532b13292867283b2635382b372863251322130
private theorem box12112_24_gram242_checked : box12112_24_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram240_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram242_run (by decide +kernel)

def box12112_24_gram240 : Tree 12 := .split 10 0xb263b372b263b372b276b1657632728353828652 2 3 (32987839547187) box12112_24_gram241 box12112_24_gram242
private theorem box12112_24_gram240_checked : box12112_24_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram228_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram240_run box12112_24_gram240_left_eq box12112_24_gram240_right_eq box12112_24_gram241_checked box12112_24_gram242_checked

def box12112_24_gram228 : Tree 12 := .split 4 0x7285756376326532 2 8 (-151587809946826) box12112_24_gram229 box12112_24_gram240
private theorem box12112_24_gram228_checked : box12112_24_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram227_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram228_run box12112_24_gram228_left_eq box12112_24_gram228_right_eq box12112_24_gram229_checked box12112_24_gram240_checked

private def box12112_24_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram227_right.bind (run row12112Orientation.signs 4 0x7285756365326132))).map Grid.toRows)
private def box12112_24_gram243_run0 : Option (Grid 12) := box12112_24_gram243_run0Rows.map Grid.ofRows
private theorem box12112_24_gram243_run0_eq : (box12112_24_gram227_right.bind (run row12112Orientation.signs 4 0x7285756365326132)) = box12112_24_gram243_run0 := by decide +kernel

private theorem box12112_24_gram243_run : box12112_24_gram227_right.bind (run row12112Orientation.signs 4 0x7285756365326132) = box12112_24_gram243_run0 :=
  box12112_24_gram243_run0_eq

private def box12112_24_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram243_run0 0 0 2 8 (-151587809946826) false).map Grid.toRows)
private def box12112_24_gram243_left : Option (Grid 12) := box12112_24_gram243_leftRows.map Grid.ofRows
private theorem box12112_24_gram243_left_eq : splitChild? row12112Orientation.signs box12112_24_gram243_run0 0 0 2 8 (-151587809946826) false = box12112_24_gram243_left := by decide +kernel

private def box12112_24_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram243_run0 0 0 2 8 (-151587809946826) true).map Grid.toRows)
private def box12112_24_gram243_right : Option (Grid 12) := box12112_24_gram243_rightRows.map Grid.ofRows
private theorem box12112_24_gram243_right_eq : splitChild? row12112Orientation.signs box12112_24_gram243_run0 0 0 2 8 (-151587809946826) true = box12112_24_gram243_right := by decide +kernel

private def box12112_24_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram243_left.bind (run row12112Orientation.signs 4 0x7285753272835082))).map Grid.toRows)
private def box12112_24_gram244_run0 : Option (Grid 12) := box12112_24_gram244_run0Rows.map Grid.ofRows
private theorem box12112_24_gram244_run0_eq : (box12112_24_gram243_left.bind (run row12112Orientation.signs 4 0x7285753272835082)) = box12112_24_gram244_run0 := by decide +kernel

private theorem box12112_24_gram244_run : box12112_24_gram243_left.bind (run row12112Orientation.signs 4 0x7285753272835082) = box12112_24_gram244_run0 :=
  box12112_24_gram244_run0_eq

private def box12112_24_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram244_run0 0 0 2 3 (32987839547187) false).map Grid.toRows)
private def box12112_24_gram244_left : Option (Grid 12) := box12112_24_gram244_leftRows.map Grid.ofRows
private theorem box12112_24_gram244_left_eq : splitChild? row12112Orientation.signs box12112_24_gram244_run0 0 0 2 3 (32987839547187) false = box12112_24_gram244_left := by decide +kernel

private def box12112_24_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram244_run0 0 0 2 3 (32987839547187) true).map Grid.toRows)
private def box12112_24_gram244_right : Option (Grid 12) := box12112_24_gram244_rightRows.map Grid.ofRows
private theorem box12112_24_gram244_right_eq : splitChild? row12112Orientation.signs box12112_24_gram244_run0 0 0 2 3 (32987839547187) true = box12112_24_gram244_right := by decide +kernel

private def box12112_24_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram244_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b2634210b376b16576837283865286327632653271322130))).map Grid.toRows)
private def box12112_24_gram245_run0 : Option (Grid 12) := box12112_24_gram245_run0Rows.map Grid.ofRows
private theorem box12112_24_gram245_run0_eq : (box12112_24_gram244_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b2634210b376b16576837283865286327632653271322130)) = box12112_24_gram245_run0 := by decide +kernel

private theorem box12112_24_gram245_run : box12112_24_gram244_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b2634210b376b16576837283865286327632653271322130) = box12112_24_gram245_run0 :=
  box12112_24_gram245_run0_eq

private def box12112_24_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram245_run0 0 0 3 6 (-10290783233313) false).map Grid.toRows)
private def box12112_24_gram245_left : Option (Grid 12) := box12112_24_gram245_leftRows.map Grid.ofRows
private theorem box12112_24_gram245_left_eq : splitChild? row12112Orientation.signs box12112_24_gram245_run0 0 0 3 6 (-10290783233313) false = box12112_24_gram245_left := by decide +kernel

private def box12112_24_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram245_run0 0 0 3 6 (-10290783233313) true).map Grid.toRows)
private def box12112_24_gram245_right : Option (Grid 12) := box12112_24_gram245_rightRows.map Grid.ofRows
private theorem box12112_24_gram245_right_eq : splitChild? row12112Orientation.signs box12112_24_gram245_run0 0 0 3 6 (-10290783233313) true = box12112_24_gram245_right := by decide +kernel

private def box12112_24_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram245_left.bind (run row12112Orientation.signs 3 0xb132b3726132))).map Grid.toRows)
private def box12112_24_gram246_run0 : Option (Grid 12) := box12112_24_gram246_run0Rows.map Grid.ofRows
private theorem box12112_24_gram246_run0_eq : (box12112_24_gram245_left.bind (run row12112Orientation.signs 3 0xb132b3726132)) = box12112_24_gram246_run0 := by decide +kernel

private theorem box12112_24_gram246_run : box12112_24_gram245_left.bind (run row12112Orientation.signs 3 0xb132b3726132) = box12112_24_gram246_run0 :=
  box12112_24_gram246_run0_eq

private def box12112_24_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram246_run0 0 0 2 8 (-157269612149661) false).map Grid.toRows)
private def box12112_24_gram246_left : Option (Grid 12) := box12112_24_gram246_leftRows.map Grid.ofRows
private theorem box12112_24_gram246_left_eq : splitChild? row12112Orientation.signs box12112_24_gram246_run0 0 0 2 8 (-157269612149661) false = box12112_24_gram246_left := by decide +kernel

private def box12112_24_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram246_run0 0 0 2 8 (-157269612149661) true).map Grid.toRows)
private def box12112_24_gram246_right : Option (Grid 12) := box12112_24_gram246_rightRows.map Grid.ofRows
private theorem box12112_24_gram246_right_eq : splitChild? row12112Orientation.signs box12112_24_gram246_run0 0 0 2 8 (-157269612149661) true = box12112_24_gram246_right := by decide +kernel

private def box12112_24_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram246_left.bind (run row12112Orientation.signs 17 0xb1a5b563b372b13251bab1a5a194b563b26351639172653271329286728353828632))).map Grid.toRows)
private def box12112_24_gram247_run0 : Option (Grid 12) := box12112_24_gram247_run0Rows.map Grid.ofRows
private theorem box12112_24_gram247_run0_eq : (box12112_24_gram246_left.bind (run row12112Orientation.signs 17 0xb1a5b563b372b13251bab1a5a194b563b26351639172653271329286728353828632)) = box12112_24_gram247_run0 := by decide +kernel

private theorem box12112_24_gram247_run : box12112_24_gram246_left.bind (run row12112Orientation.signs 17 0xb1a5b563b372b13251bab1a5a194b563b26351639172653271329286728353828632) = box12112_24_gram247_run0 :=
  box12112_24_gram247_run0_eq

def box12112_24_gram247 : Tree 12 := .close 17 0xb1a5b563b372b13251bab1a5a194b563b26351639172653271329286728353828632
private theorem box12112_24_gram247_checked : box12112_24_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram246_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram247_run (by decide +kernel)

private def box12112_24_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram246_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563b1635163b372917265329286728353828632))).map Grid.toRows)
private def box12112_24_gram248_run0 : Option (Grid 12) := box12112_24_gram248_run0Rows.map Grid.ofRows
private theorem box12112_24_gram248_run0_eq : (box12112_24_gram246_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563b1635163b372917265329286728353828632)) = box12112_24_gram248_run0 := by decide +kernel

private theorem box12112_24_gram248_run : box12112_24_gram246_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563b1635163b372917265329286728353828632) = box12112_24_gram248_run0 :=
  box12112_24_gram248_run0_eq

def box12112_24_gram248 : Tree 12 := .close 12 0xb1a5a194b563b1635163b372917265329286728353828632
private theorem box12112_24_gram248_checked : box12112_24_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram246_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram248_run (by decide +kernel)

def box12112_24_gram246 : Tree 12 := .split 3 0xb132b3726132 2 8 (-157269612149661) box12112_24_gram247 box12112_24_gram248
private theorem box12112_24_gram246_checked : box12112_24_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram245_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram246_run box12112_24_gram246_left_eq box12112_24_gram246_right_eq box12112_24_gram247_checked box12112_24_gram248_checked

private def box12112_24_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram245_right.bind (run row12112Orientation.signs 32 0x81966194917474b2b43274327431643142314310b26343b2b372b4324251405154bab563b263b372b4324251431054bab563b263b3729172405154ba9286b563b26381635163b372506265326132))).map Grid.toRows)
private def box12112_24_gram249_run0 : Option (Grid 12) := box12112_24_gram249_run0Rows.map Grid.ofRows
private theorem box12112_24_gram249_run0_eq : (box12112_24_gram245_right.bind (run row12112Orientation.signs 32 0x81966194917474b2b43274327431643142314310b26343b2b372b4324251405154bab563b263b372b4324251431054bab563b263b3729172405154ba9286b563b26381635163b372506265326132)) = box12112_24_gram249_run0 := by decide +kernel

private def box12112_24_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram249_run0.bind (run row12112Orientation.signs 7 0x81966194917474b2b43274327431))).map Grid.toRows)
private def box12112_24_gram249_run32 : Option (Grid 12) := box12112_24_gram249_run32Rows.map Grid.ofRows
private theorem box12112_24_gram249_run32_eq : (box12112_24_gram249_run0.bind (run row12112Orientation.signs 7 0x81966194917474b2b43274327431)) = box12112_24_gram249_run32 := by decide +kernel

private theorem box12112_24_gram249_run : box12112_24_gram245_right.bind (run row12112Orientation.signs 39 0x81966194917474b2b43274327431643142314310b26343b2b372b4324251405154bab563b263b372b4324251431054bab563b263b3729172405154ba9286b563b26381635163b372506265326132) = box12112_24_gram249_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x81966194917474b2b43274327431643142314310b26343b2b372b4324251405154bab563b263b372b4324251431054bab563b263b3729172405154ba9286b563b26381635163b372506265326132 box12112_24_gram249_run0_eq (box12112_24_gram249_run32_eq)

def box12112_24_gram249 : Tree 12 := .close 39 0x81966194917474b2b43274327431643142314310b26343b2b372b4324251405154bab563b263b372b4324251431054bab563b263b3729172405154ba9286b563b26381635163b372506265326132
private theorem box12112_24_gram249_checked : box12112_24_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram245_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram249_run (by decide +kernel)

def box12112_24_gram245 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372b2634210b376b16576837283865286327632653271322130 3 6 (-10290783233313) box12112_24_gram246 box12112_24_gram249
private theorem box12112_24_gram245_checked : box12112_24_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram244_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram245_run box12112_24_gram245_left_eq box12112_24_gram245_right_eq box12112_24_gram246_checked box12112_24_gram249_checked

private def box12112_24_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram244_right.bind (run row12112Orientation.signs 32 0x619464324271432174ba4263b43242814361a7218490648043104210b263a172408171328491b3767285918393629062763275329271a251819692867285a1947283918393628652815286327532653281327132613251328032603292712130))).map Grid.toRows)
private def box12112_24_gram250_run0 : Option (Grid 12) := box12112_24_gram250_run0Rows.map Grid.ofRows
private theorem box12112_24_gram250_run0_eq : (box12112_24_gram244_right.bind (run row12112Orientation.signs 32 0x619464324271432174ba4263b43242814361a7218490648043104210b263a172408171328491b3767285918393629062763275329271a251819692867285a1947283918393628652815286327532653281327132613251328032603292712130)) = box12112_24_gram250_run0 := by decide +kernel

private def box12112_24_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram250_run0.bind (run row12112Orientation.signs 16 0x619464324271432174ba4263b43242814361a7218490648043104210b263a172))).map Grid.toRows)
private def box12112_24_gram250_run32 : Option (Grid 12) := box12112_24_gram250_run32Rows.map Grid.ofRows
private theorem box12112_24_gram250_run32_eq : (box12112_24_gram250_run0.bind (run row12112Orientation.signs 16 0x619464324271432174ba4263b43242814361a7218490648043104210b263a172)) = box12112_24_gram250_run32 := by decide +kernel

private theorem box12112_24_gram250_run : box12112_24_gram244_right.bind (run row12112Orientation.signs 48 0x619464324271432174ba4263b43242814361a7218490648043104210b263a172408171328491b3767285918393629062763275329271a251819692867285a1947283918393628652815286327532653281327132613251328032603292712130) = box12112_24_gram250_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x619464324271432174ba4263b43242814361a7218490648043104210b263a172408171328491b3767285918393629062763275329271a251819692867285a1947283918393628652815286327532653281327132613251328032603292712130 box12112_24_gram250_run0_eq (box12112_24_gram250_run32_eq)

def box12112_24_gram250 : Tree 12 := .close 48 0x619464324271432174ba4263b43242814361a7218490648043104210b263a172408171328491b3767285918393629062763275329271a251819692867285a1947283918393628652815286327532653281327132613251328032603292712130
private theorem box12112_24_gram250_checked : box12112_24_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram244_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram250_run (by decide +kernel)

def box12112_24_gram244 : Tree 12 := .split 4 0x7285753272835082 2 3 (32987839547187) box12112_24_gram245 box12112_24_gram250
private theorem box12112_24_gram244_checked : box12112_24_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram243_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram244_run box12112_24_gram244_left_eq box12112_24_gram244_right_eq box12112_24_gram245_checked box12112_24_gram250_checked

private def box12112_24_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram243_right.bind (run row12112Orientation.signs 31 0xa8b5a285b873b563b372b832a8b5b873b563b263b372b263b372b263b372b263b372b165b2638163b3729172863265327132b27676837283538250828652))).map Grid.toRows)
private def box12112_24_gram251_run0 : Option (Grid 12) := box12112_24_gram251_run0Rows.map Grid.ofRows
private theorem box12112_24_gram251_run0_eq : (box12112_24_gram243_right.bind (run row12112Orientation.signs 31 0xa8b5a285b873b563b372b832a8b5b873b563b263b372b263b372b263b372b263b372b165b2638163b3729172863265327132b27676837283538250828652)) = box12112_24_gram251_run0 := by decide +kernel

private theorem box12112_24_gram251_run : box12112_24_gram243_right.bind (run row12112Orientation.signs 31 0xa8b5a285b873b563b372b832a8b5b873b563b263b372b263b372b263b372b263b372b165b2638163b3729172863265327132b27676837283538250828652) = box12112_24_gram251_run0 :=
  box12112_24_gram251_run0_eq

private def box12112_24_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram251_run0 0 0 2 3 (32987839547187) false).map Grid.toRows)
private def box12112_24_gram251_left : Option (Grid 12) := box12112_24_gram251_leftRows.map Grid.ofRows
private theorem box12112_24_gram251_left_eq : splitChild? row12112Orientation.signs box12112_24_gram251_run0 0 0 2 3 (32987839547187) false = box12112_24_gram251_left := by decide +kernel

private def box12112_24_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram251_run0 0 0 2 3 (32987839547187) true).map Grid.toRows)
private def box12112_24_gram251_right : Option (Grid 12) := box12112_24_gram251_rightRows.map Grid.ofRows
private theorem box12112_24_gram251_right_eq : splitChild? row12112Orientation.signs box12112_24_gram251_run0 0 0 2 3 (32987839547187) true = box12112_24_gram251_right := by decide +kernel

private def box12112_24_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram251_left.bind (run row12112Orientation.signs 17 0x51baa1b8a187a8b5a7b5b873b5635163b37275326532513272835382b13281322130))).map Grid.toRows)
private def box12112_24_gram252_run0 : Option (Grid 12) := box12112_24_gram252_run0Rows.map Grid.ofRows
private theorem box12112_24_gram252_run0_eq : (box12112_24_gram251_left.bind (run row12112Orientation.signs 17 0x51baa1b8a187a8b5a7b5b873b5635163b37275326532513272835382b13281322130)) = box12112_24_gram252_run0 := by decide +kernel

private theorem box12112_24_gram252_run : box12112_24_gram251_left.bind (run row12112Orientation.signs 17 0x51baa1b8a187a8b5a7b5b873b5635163b37275326532513272835382b13281322130) = box12112_24_gram252_run0 :=
  box12112_24_gram252_run0_eq

def box12112_24_gram252 : Tree 12 := .close 17 0x51baa1b8a187a8b5a7b5b873b5635163b37275326532513272835382b13281322130
private theorem box12112_24_gram252_checked : box12112_24_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram251_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram252_run (by decide +kernel)

private def box12112_24_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram251_right.bind (run row12112Orientation.signs 27 0xb1a2a152a2b1a251a15051baa0b8a8b5b1a5a085a1949183b563b06350635382a18293628062b8326532b13281325132603292712130))).map Grid.toRows)
private def box12112_24_gram253_run0 : Option (Grid 12) := box12112_24_gram253_run0Rows.map Grid.ofRows
private theorem box12112_24_gram253_run0_eq : (box12112_24_gram251_right.bind (run row12112Orientation.signs 27 0xb1a2a152a2b1a251a15051baa0b8a8b5b1a5a085a1949183b563b06350635382a18293628062b8326532b13281325132603292712130)) = box12112_24_gram253_run0 := by decide +kernel

private theorem box12112_24_gram253_run : box12112_24_gram251_right.bind (run row12112Orientation.signs 27 0xb1a2a152a2b1a251a15051baa0b8a8b5b1a5a085a1949183b563b06350635382a18293628062b8326532b13281325132603292712130) = box12112_24_gram253_run0 :=
  box12112_24_gram253_run0_eq

def box12112_24_gram253 : Tree 12 := .close 27 0xb1a2a152a2b1a251a15051baa0b8a8b5b1a5a085a1949183b563b06350635382a18293628062b8326532b13281325132603292712130
private theorem box12112_24_gram253_checked : box12112_24_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram251_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram253_run (by decide +kernel)

def box12112_24_gram251 : Tree 12 := .split 31 0xa8b5a285b873b563b372b832a8b5b873b563b263b372b263b372b263b372b263b372b165b2638163b3729172863265327132b27676837283538250828652 2 3 (32987839547187) box12112_24_gram252 box12112_24_gram253
private theorem box12112_24_gram251_checked : box12112_24_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram243_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram251_run box12112_24_gram251_left_eq box12112_24_gram251_right_eq box12112_24_gram252_checked box12112_24_gram253_checked

def box12112_24_gram243 : Tree 12 := .split 4 0x7285756365326132 2 8 (-151587809946826) box12112_24_gram244 box12112_24_gram251
private theorem box12112_24_gram243_checked : box12112_24_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram227_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram243_run box12112_24_gram243_left_eq box12112_24_gram243_right_eq box12112_24_gram244_checked box12112_24_gram251_checked

def box12112_24_gram227 : Tree 12 := .split 2 0x76327283 3 6 (-16201502563272) box12112_24_gram228 box12112_24_gram243
private theorem box12112_24_gram227_checked : box12112_24_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram226_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram227_run box12112_24_gram227_left_eq box12112_24_gram227_right_eq box12112_24_gram228_checked box12112_24_gram243_checked

private def box12112_24_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram226_right.bind (run row12112Orientation.signs 11 0x75329271728591839362927175217283813251322130))).map Grid.toRows)
private def box12112_24_gram254_run0 : Option (Grid 12) := box12112_24_gram254_run0Rows.map Grid.ofRows
private theorem box12112_24_gram254_run0_eq : (box12112_24_gram226_right.bind (run row12112Orientation.signs 11 0x75329271728591839362927175217283813251322130)) = box12112_24_gram254_run0 := by decide +kernel

private theorem box12112_24_gram254_run : box12112_24_gram226_right.bind (run row12112Orientation.signs 11 0x75329271728591839362927175217283813251322130) = box12112_24_gram254_run0 :=
  box12112_24_gram254_run0_eq

private def box12112_24_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram254_run0 0 0 3 6 (-16201502563272) false).map Grid.toRows)
private def box12112_24_gram254_left : Option (Grid 12) := box12112_24_gram254_leftRows.map Grid.ofRows
private theorem box12112_24_gram254_left_eq : splitChild? row12112Orientation.signs box12112_24_gram254_run0 0 0 3 6 (-16201502563272) false = box12112_24_gram254_left := by decide +kernel

private def box12112_24_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram254_run0 0 0 3 6 (-16201502563272) true).map Grid.toRows)
private def box12112_24_gram254_right : Option (Grid 12) := box12112_24_gram254_rightRows.map Grid.ofRows
private theorem box12112_24_gram254_right_eq : splitChild? row12112Orientation.signs box12112_24_gram254_run0 0 0 3 6 (-16201502563272) true = box12112_24_gram254_right := by decide +kernel

private def box12112_24_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram254_left.bind (run row12112Orientation.signs 3 0x867386326132))).map Grid.toRows)
private def box12112_24_gram255_run0 : Option (Grid 12) := box12112_24_gram255_run0Rows.map Grid.ofRows
private theorem box12112_24_gram255_run0_eq : (box12112_24_gram254_left.bind (run row12112Orientation.signs 3 0x867386326132)) = box12112_24_gram255_run0 := by decide +kernel

private theorem box12112_24_gram255_run : box12112_24_gram254_left.bind (run row12112Orientation.signs 3 0x867386326132) = box12112_24_gram255_run0 :=
  box12112_24_gram255_run0_eq

private def box12112_24_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram255_run0 0 0 2 8 (-151587809946826) false).map Grid.toRows)
private def box12112_24_gram255_left : Option (Grid 12) := box12112_24_gram255_leftRows.map Grid.ofRows
private theorem box12112_24_gram255_left_eq : splitChild? row12112Orientation.signs box12112_24_gram255_run0 0 0 2 8 (-151587809946826) false = box12112_24_gram255_left := by decide +kernel

private def box12112_24_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram255_run0 0 0 2 8 (-151587809946826) true).map Grid.toRows)
private def box12112_24_gram255_right : Option (Grid 12) := box12112_24_gram255_rightRows.map Grid.ofRows
private theorem box12112_24_gram255_right_eq : splitChild? row12112Orientation.signs box12112_24_gram255_run0 0 0 2 8 (-151587809946826) true = box12112_24_gram255_right := by decide +kernel

private def box12112_24_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram255_left.bind (run row12112Orientation.signs 7 0x6198819691767683815286328132))).map Grid.toRows)
private def box12112_24_gram256_run0 : Option (Grid 12) := box12112_24_gram256_run0Rows.map Grid.ofRows
private theorem box12112_24_gram256_run0_eq : (box12112_24_gram255_left.bind (run row12112Orientation.signs 7 0x6198819691767683815286328132)) = box12112_24_gram256_run0 := by decide +kernel

private theorem box12112_24_gram256_run : box12112_24_gram255_left.bind (run row12112Orientation.signs 7 0x6198819691767683815286328132) = box12112_24_gram256_run0 :=
  box12112_24_gram256_run0_eq

def box12112_24_gram256 : Tree 12 := .close 7 0x6198819691767683815286328132
private theorem box12112_24_gram256_checked : box12112_24_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram255_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram256_run (by decide +kernel)

private def box12112_24_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram255_right.bind (run row12112Orientation.signs 8 0x91839362713292717285753292867285))).map Grid.toRows)
private def box12112_24_gram257_run0 : Option (Grid 12) := box12112_24_gram257_run0Rows.map Grid.ofRows
private theorem box12112_24_gram257_run0_eq : (box12112_24_gram255_right.bind (run row12112Orientation.signs 8 0x91839362713292717285753292867285)) = box12112_24_gram257_run0 := by decide +kernel

private theorem box12112_24_gram257_run : box12112_24_gram255_right.bind (run row12112Orientation.signs 8 0x91839362713292717285753292867285) = box12112_24_gram257_run0 :=
  box12112_24_gram257_run0_eq

private def box12112_24_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram257_run0 0 0 2 3 (45787195672647) false).map Grid.toRows)
private def box12112_24_gram257_left : Option (Grid 12) := box12112_24_gram257_leftRows.map Grid.ofRows
private theorem box12112_24_gram257_left_eq : splitChild? row12112Orientation.signs box12112_24_gram257_run0 0 0 2 3 (45787195672647) false = box12112_24_gram257_left := by decide +kernel

private def box12112_24_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram257_run0 0 0 2 3 (45787195672647) true).map Grid.toRows)
private def box12112_24_gram257_right : Option (Grid 12) := box12112_24_gram257_rightRows.map Grid.ofRows
private theorem box12112_24_gram257_right_eq : splitChild? row12112Orientation.signs box12112_24_gram257_run0 0 0 2 3 (45787195672647) true = box12112_24_gram257_right := by decide +kernel

private def box12112_24_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram257_left.bind (run row12112Orientation.signs 28 0x6194648186906480819686928052503284919271907181969286728391839362906250628652815265328132713261327032603292712130))).map Grid.toRows)
private def box12112_24_gram258_run0 : Option (Grid 12) := box12112_24_gram258_run0Rows.map Grid.ofRows
private theorem box12112_24_gram258_run0_eq : (box12112_24_gram257_left.bind (run row12112Orientation.signs 28 0x6194648186906480819686928052503284919271907181969286728391839362906250628652815265328132713261327032603292712130)) = box12112_24_gram258_run0 := by decide +kernel

private theorem box12112_24_gram258_run : box12112_24_gram257_left.bind (run row12112Orientation.signs 28 0x6194648186906480819686928052503284919271907181969286728391839362906250628652815265328132713261327032603292712130) = box12112_24_gram258_run0 :=
  box12112_24_gram258_run0_eq

def box12112_24_gram258 : Tree 12 := .close 28 0x6194648186906480819686928052503284919271907181969286728391839362906250628652815265328132713261327032603292712130
private theorem box12112_24_gram258_checked : box12112_24_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram257_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram258_run (by decide +kernel)

private def box12112_24_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram257_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_24_gram259_run0 : Option (Grid 12) := box12112_24_gram259_run0Rows.map Grid.ofRows
private theorem box12112_24_gram259_run0_eq : (box12112_24_gram257_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_24_gram259_run0 := by decide +kernel

private theorem box12112_24_gram259_run : box12112_24_gram257_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_24_gram259_run0 :=
  box12112_24_gram259_run0_eq

def box12112_24_gram259 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_24_gram259_checked : box12112_24_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram257_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram259_run (by decide +kernel)

def box12112_24_gram257 : Tree 12 := .split 8 0x91839362713292717285753292867285 2 3 (45787195672647) box12112_24_gram258 box12112_24_gram259
private theorem box12112_24_gram257_checked : box12112_24_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram255_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram257_run box12112_24_gram257_left_eq box12112_24_gram257_right_eq box12112_24_gram258_checked box12112_24_gram259_checked

def box12112_24_gram255 : Tree 12 := .split 3 0x867386326132 2 8 (-151587809946826) box12112_24_gram256 box12112_24_gram257
private theorem box12112_24_gram255_checked : box12112_24_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram254_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram255_run box12112_24_gram255_left_eq box12112_24_gram255_right_eq box12112_24_gram256_checked box12112_24_gram257_checked

private def box12112_24_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram254_right.bind (run row12112Orientation.signs 3 0x867393626132))).map Grid.toRows)
private def box12112_24_gram260_run0 : Option (Grid 12) := box12112_24_gram260_run0Rows.map Grid.ofRows
private theorem box12112_24_gram260_run0_eq : (box12112_24_gram254_right.bind (run row12112Orientation.signs 3 0x867393626132)) = box12112_24_gram260_run0 := by decide +kernel

private theorem box12112_24_gram260_run : box12112_24_gram254_right.bind (run row12112Orientation.signs 3 0x867393626132) = box12112_24_gram260_run0 :=
  box12112_24_gram260_run0_eq

private def box12112_24_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram260_run0 0 0 2 8 (-151587809946826) false).map Grid.toRows)
private def box12112_24_gram260_left : Option (Grid 12) := box12112_24_gram260_leftRows.map Grid.ofRows
private theorem box12112_24_gram260_left_eq : splitChild? row12112Orientation.signs box12112_24_gram260_run0 0 0 2 8 (-151587809946826) false = box12112_24_gram260_left := by decide +kernel

private def box12112_24_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram260_run0 0 0 2 8 (-151587809946826) true).map Grid.toRows)
private def box12112_24_gram260_right : Option (Grid 12) := box12112_24_gram260_rightRows.map Grid.ofRows
private theorem box12112_24_gram260_right_eq : splitChild? row12112Orientation.signs box12112_24_gram260_run0 0 0 2 8 (-151587809946826) true = box12112_24_gram260_right := by decide +kernel

private def box12112_24_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram260_left.bind (run row12112Orientation.signs 17 0x63212130329861988196869293629271619892867285728391837183815286328132))).map Grid.toRows)
private def box12112_24_gram261_run0 : Option (Grid 12) := box12112_24_gram261_run0Rows.map Grid.ofRows
private theorem box12112_24_gram261_run0_eq : (box12112_24_gram260_left.bind (run row12112Orientation.signs 17 0x63212130329861988196869293629271619892867285728391837183815286328132)) = box12112_24_gram261_run0 := by decide +kernel

private theorem box12112_24_gram261_run : box12112_24_gram260_left.bind (run row12112Orientation.signs 17 0x63212130329861988196869293629271619892867285728391837183815286328132) = box12112_24_gram261_run0 :=
  box12112_24_gram261_run0_eq

def box12112_24_gram261 : Tree 12 := .close 17 0x63212130329861988196869293629271619892867285728391837183815286328132
private theorem box12112_24_gram261_checked : box12112_24_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram260_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram261_run (by decide +kernel)

private def box12112_24_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram260_right.bind (run row12112Orientation.signs 3 0x728575327285))).map Grid.toRows)
private def box12112_24_gram262_run0 : Option (Grid 12) := box12112_24_gram262_run0Rows.map Grid.ofRows
private theorem box12112_24_gram262_run0_eq : (box12112_24_gram260_right.bind (run row12112Orientation.signs 3 0x728575327285)) = box12112_24_gram262_run0 := by decide +kernel

private theorem box12112_24_gram262_run : box12112_24_gram260_right.bind (run row12112Orientation.signs 3 0x728575327285) = box12112_24_gram262_run0 :=
  box12112_24_gram262_run0_eq

private def box12112_24_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram262_run0 0 0 2 3 (45787195672647) false).map Grid.toRows)
private def box12112_24_gram262_left : Option (Grid 12) := box12112_24_gram262_leftRows.map Grid.ofRows
private theorem box12112_24_gram262_left_eq : splitChild? row12112Orientation.signs box12112_24_gram262_run0 0 0 2 3 (45787195672647) false = box12112_24_gram262_left := by decide +kernel

private def box12112_24_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram262_run0 0 0 2 3 (45787195672647) true).map Grid.toRows)
private def box12112_24_gram262_right : Option (Grid 12) := box12112_24_gram262_rightRows.map Grid.ofRows
private theorem box12112_24_gram262_right_eq : splitChild? row12112Orientation.signs box12112_24_gram262_run0 0 0 2 3 (45787195672647) true = box12112_24_gram262_right := by decide +kernel

private def box12112_24_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram262_left.bind (run row12112Orientation.signs 32 0x42b3b2634263b372428143618490648043104210b263b3724081b263b3728132849181969183b263b3729362906292719286b2767283865281528632763265328132713261325132803260322130))).map Grid.toRows)
private def box12112_24_gram263_run0 : Option (Grid 12) := box12112_24_gram263_run0Rows.map Grid.ofRows
private theorem box12112_24_gram263_run0_eq : (box12112_24_gram262_left.bind (run row12112Orientation.signs 32 0x42b3b2634263b372428143618490648043104210b263b3724081b263b3728132849181969183b263b3729362906292719286b2767283865281528632763265328132713261325132803260322130)) = box12112_24_gram263_run0 := by decide +kernel

private def box12112_24_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram263_run0.bind (run row12112Orientation.signs 7 0x42b3b2634263b372428143618490))).map Grid.toRows)
private def box12112_24_gram263_run32 : Option (Grid 12) := box12112_24_gram263_run32Rows.map Grid.ofRows
private theorem box12112_24_gram263_run32_eq : (box12112_24_gram263_run0.bind (run row12112Orientation.signs 7 0x42b3b2634263b372428143618490)) = box12112_24_gram263_run32 := by decide +kernel

private theorem box12112_24_gram263_run : box12112_24_gram262_left.bind (run row12112Orientation.signs 39 0x42b3b2634263b372428143618490648043104210b263b3724081b263b3728132849181969183b263b3729362906292719286b2767283865281528632763265328132713261325132803260322130) = box12112_24_gram263_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x42b3b2634263b372428143618490648043104210b263b3724081b263b3728132849181969183b263b3729362906292719286b2767283865281528632763265328132713261325132803260322130 box12112_24_gram263_run0_eq (box12112_24_gram263_run32_eq)

def box12112_24_gram263 : Tree 12 := .close 39 0x42b3b2634263b372428143618490648043104210b263b3724081b263b3728132849181969183b263b3729362906292719286b2767283865281528632763265328132713261325132803260322130
private theorem box12112_24_gram263_checked : box12112_24_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram262_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram263_run (by decide +kernel)

private def box12112_24_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram262_right.bind (run row12112Orientation.signs 13 0x6198819686216198819691838652815286326532813261322130))).map Grid.toRows)
private def box12112_24_gram264_run0 : Option (Grid 12) := box12112_24_gram264_run0Rows.map Grid.ofRows
private theorem box12112_24_gram264_run0_eq : (box12112_24_gram262_right.bind (run row12112Orientation.signs 13 0x6198819686216198819691838652815286326532813261322130)) = box12112_24_gram264_run0 := by decide +kernel

private theorem box12112_24_gram264_run : box12112_24_gram262_right.bind (run row12112Orientation.signs 13 0x6198819686216198819691838652815286326532813261322130) = box12112_24_gram264_run0 :=
  box12112_24_gram264_run0_eq

def box12112_24_gram264 : Tree 12 := .close 13 0x6198819686216198819691838652815286326532813261322130
private theorem box12112_24_gram264_checked : box12112_24_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram262_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram264_run (by decide +kernel)

def box12112_24_gram262 : Tree 12 := .split 3 0x728575327285 2 3 (45787195672647) box12112_24_gram263 box12112_24_gram264
private theorem box12112_24_gram262_checked : box12112_24_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram260_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram262_run box12112_24_gram262_left_eq box12112_24_gram262_right_eq box12112_24_gram263_checked box12112_24_gram264_checked

def box12112_24_gram260 : Tree 12 := .split 3 0x867393626132 2 8 (-151587809946826) box12112_24_gram261 box12112_24_gram262
private theorem box12112_24_gram260_checked : box12112_24_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram254_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram260_run box12112_24_gram260_left_eq box12112_24_gram260_right_eq box12112_24_gram261_checked box12112_24_gram262_checked

def box12112_24_gram254 : Tree 12 := .split 11 0x75329271728591839362927175217283813251322130 3 6 (-16201502563272) box12112_24_gram255 box12112_24_gram260
private theorem box12112_24_gram254_checked : box12112_24_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram226_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram254_run box12112_24_gram254_left_eq box12112_24_gram254_right_eq box12112_24_gram255_checked box12112_24_gram260_checked

def box12112_24_gram226 : Tree 12 := .split 0 0x0 2 3 (39387517609917) box12112_24_gram227 box12112_24_gram254
theorem box12112_24_gram226_checked : box12112_24_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram225_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram226_run box12112_24_gram226_left_eq box12112_24_gram226_right_eq box12112_24_gram227_checked box12112_24_gram254_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
