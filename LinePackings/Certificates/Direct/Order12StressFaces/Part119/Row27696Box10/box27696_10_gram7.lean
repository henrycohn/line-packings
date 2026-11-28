module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box10.Bounds

/-! # Gram checks for row 27696 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram6_left.bind (run row27696Orientation.signs 7 0xa673a395a365a3b8a6877386b376))).map Grid.toRows)
private def box27696_10_gram7_run0 : Option (Grid 12) := box27696_10_gram7_run0Rows.map Grid.ofRows
private theorem box27696_10_gram7_run0_eq : (box27696_10_gram6_left.bind (run row27696Orientation.signs 7 0xa673a395a365a3b8a6877386b376)) = box27696_10_gram7_run0 := by decide +kernel

private theorem box27696_10_gram7_run : box27696_10_gram6_left.bind (run row27696Orientation.signs 7 0xa673a395a365a3b8a6877386b376) = box27696_10_gram7_run0 :=
  box27696_10_gram7_run0_eq

private def box27696_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram7_run0 0 0 7 11 (-89579794597210) false).map Grid.toRows)
private def box27696_10_gram7_left : Option (Grid 12) := box27696_10_gram7_leftRows.map Grid.ofRows
private theorem box27696_10_gram7_left_eq : splitChild? row27696Orientation.signs box27696_10_gram7_run0 0 0 7 11 (-89579794597210) false = box27696_10_gram7_left := by decide +kernel

private def box27696_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram7_run0 0 0 7 11 (-89579794597210) true).map Grid.toRows)
private def box27696_10_gram7_right : Option (Grid 12) := box27696_10_gram7_rightRows.map Grid.ofRows
private theorem box27696_10_gram7_right_eq : splitChild? row27696Orientation.signs box27696_10_gram7_run0 0 0 7 11 (-89579794597210) true = box27696_10_gram7_right := by decide +kernel

private def box27696_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram7_left.bind (run row27696Orientation.signs 5 0x75a37563a653a3b8a8b7))).map Grid.toRows)
private def box27696_10_gram8_run0 : Option (Grid 12) := box27696_10_gram8_run0Rows.map Grid.ofRows
private theorem box27696_10_gram8_run0_eq : (box27696_10_gram7_left.bind (run row27696Orientation.signs 5 0x75a37563a653a3b8a8b7)) = box27696_10_gram8_run0 := by decide +kernel

private theorem box27696_10_gram8_run : box27696_10_gram7_left.bind (run row27696Orientation.signs 5 0x75a37563a653a3b8a8b7) = box27696_10_gram8_run0 :=
  box27696_10_gram8_run0_eq

private def box27696_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram8_run0 0 0 6 7 (43526323011757) false).map Grid.toRows)
private def box27696_10_gram8_left : Option (Grid 12) := box27696_10_gram8_leftRows.map Grid.ofRows
private theorem box27696_10_gram8_left_eq : splitChild? row27696Orientation.signs box27696_10_gram8_run0 0 0 6 7 (43526323011757) false = box27696_10_gram8_left := by decide +kernel

private def box27696_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram8_run0 0 0 6 7 (43526323011757) true).map Grid.toRows)
private def box27696_10_gram8_right : Option (Grid 12) := box27696_10_gram8_rightRows.map Grid.ofRows
private theorem box27696_10_gram8_right_eq : splitChild? row27696Orientation.signs box27696_10_gram8_run0 0 0 6 7 (43526323011757) true = box27696_10_gram8_right := by decide +kernel

private def box27696_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram8_left.bind (run row27696Orientation.signs 19 0xa376a365a673a65363b9a3b873b8b3a77386a865a365856385ba63b9a6b786b7b5a6b576b376))).map Grid.toRows)
private def box27696_10_gram9_run0 : Option (Grid 12) := box27696_10_gram9_run0Rows.map Grid.ofRows
private theorem box27696_10_gram9_run0_eq : (box27696_10_gram8_left.bind (run row27696Orientation.signs 19 0xa376a365a673a65363b9a3b873b8b3a77386a865a365856385ba63b9a6b786b7b5a6b576b376)) = box27696_10_gram9_run0 := by decide +kernel

private theorem box27696_10_gram9_run : box27696_10_gram8_left.bind (run row27696Orientation.signs 19 0xa376a365a673a65363b9a3b873b8b3a77386a865a365856385ba63b9a6b786b7b5a6b576b376) = box27696_10_gram9_run0 :=
  box27696_10_gram9_run0_eq

def box27696_10_gram9 : Tree 12 := .close 19 0xa376a365a673a65363b9a3b873b8b3a77386a865a365856385ba63b9a6b786b7b5a6b576b376
private theorem box27696_10_gram9_checked : box27696_10_gram9.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27696_10_gram9_run (by decide +kernel)

private def box27696_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram8_right.bind (run row27696Orientation.signs 10 0x85ba75bab576a3658563756373b8a6b786b7b376))).map Grid.toRows)
private def box27696_10_gram10_run0 : Option (Grid 12) := box27696_10_gram10_run0Rows.map Grid.ofRows
private theorem box27696_10_gram10_run0_eq : (box27696_10_gram8_right.bind (run row27696Orientation.signs 10 0x85ba75bab576a3658563756373b8a6b786b7b376)) = box27696_10_gram10_run0 := by decide +kernel

private theorem box27696_10_gram10_run : box27696_10_gram8_right.bind (run row27696Orientation.signs 10 0x85ba75bab576a3658563756373b8a6b786b7b376) = box27696_10_gram10_run0 :=
  box27696_10_gram10_run0_eq

private def box27696_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram10_run0 0 0 7 11 (-100260431962562) false).map Grid.toRows)
private def box27696_10_gram10_left : Option (Grid 12) := box27696_10_gram10_leftRows.map Grid.ofRows
private theorem box27696_10_gram10_left_eq : splitChild? row27696Orientation.signs box27696_10_gram10_run0 0 0 7 11 (-100260431962562) false = box27696_10_gram10_left := by decide +kernel

private def box27696_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram10_run0 0 0 7 11 (-100260431962562) true).map Grid.toRows)
private def box27696_10_gram10_right : Option (Grid 12) := box27696_10_gram10_rightRows.map Grid.ofRows
private theorem box27696_10_gram10_right_eq : splitChild? row27696Orientation.signs box27696_10_gram10_run0 0 0 7 11 (-100260431962562) true = box27696_10_gram10_right := by decide +kernel

private def box27696_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram10_left.bind (run row27696Orientation.signs 15 0x87a5a865a6738563756385ba75ba63b9a3b873b8b3a8a8b786b7b5a7b587))).map Grid.toRows)
private def box27696_10_gram11_run0 : Option (Grid 12) := box27696_10_gram11_run0Rows.map Grid.ofRows
private theorem box27696_10_gram11_run0_eq : (box27696_10_gram10_left.bind (run row27696Orientation.signs 15 0x87a5a865a6738563756385ba75ba63b9a3b873b8b3a8a8b786b7b5a7b587)) = box27696_10_gram11_run0 := by decide +kernel

private theorem box27696_10_gram11_run : box27696_10_gram10_left.bind (run row27696Orientation.signs 15 0x87a5a865a6738563756385ba75ba63b9a3b873b8b3a8a8b786b7b5a7b587) = box27696_10_gram11_run0 :=
  box27696_10_gram11_run0_eq

def box27696_10_gram11 : Tree 12 := .close 15 0x87a5a865a6738563756385ba75ba63b9a3b873b8b3a8a8b786b7b5a7b587
private theorem box27696_10_gram11_checked : box27696_10_gram11.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27696_10_gram11_run (by decide +kernel)

private def box27696_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram10_right.bind (run row27696Orientation.signs 32 0x719691a561a59785719491749754a1938563756398539153548185ba75ba53a9a3b873b8b3a8a9b695b6b5a6918671866185a865a3659853a65385baa3b8a8b7a6b786b784b797b695b6b576))).map Grid.toRows)
private def box27696_10_gram12_run0 : Option (Grid 12) := box27696_10_gram12_run0Rows.map Grid.ofRows
private theorem box27696_10_gram12_run0_eq : (box27696_10_gram10_right.bind (run row27696Orientation.signs 32 0x719691a561a59785719491749754a1938563756398539153548185ba75ba53a9a3b873b8b3a8a9b695b6b5a6918671866185a865a3659853a65385baa3b8a8b7a6b786b784b797b695b6b576)) = box27696_10_gram12_run0 := by decide +kernel

private def box27696_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram12_run0.bind (run row27696Orientation.signs 6 0x719691a561a5978571949174))).map Grid.toRows)
private def box27696_10_gram12_run32 : Option (Grid 12) := box27696_10_gram12_run32Rows.map Grid.ofRows
private theorem box27696_10_gram12_run32_eq : (box27696_10_gram12_run0.bind (run row27696Orientation.signs 6 0x719691a561a5978571949174)) = box27696_10_gram12_run32 := by decide +kernel

private theorem box27696_10_gram12_run : box27696_10_gram10_right.bind (run row27696Orientation.signs 38 0x719691a561a59785719491749754a1938563756398539153548185ba75ba53a9a3b873b8b3a8a9b695b6b5a6918671866185a865a3659853a65385baa3b8a8b7a6b786b784b797b695b6b576) = box27696_10_gram12_run32 :=
  run_from_eq row27696Orientation.signs 32 6 0x719691a561a59785719491749754a1938563756398539153548185ba75ba53a9a3b873b8b3a8a9b695b6b5a6918671866185a865a3659853a65385baa3b8a8b7a6b786b784b797b695b6b576 box27696_10_gram12_run0_eq (box27696_10_gram12_run32_eq)

def box27696_10_gram12 : Tree 12 := .close 38 0x719691a561a59785719491749754a1938563756398539153548185ba75ba53a9a3b873b8b3a8a9b695b6b5a6918671866185a865a3659853a65385baa3b8a8b7a6b786b784b797b695b6b576
private theorem box27696_10_gram12_checked : box27696_10_gram12.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box27696_10_gram12_run (by decide +kernel)

def box27696_10_gram10 : Tree 12 := .split 10 0x85ba75bab576a3658563756373b8a6b786b7b376 7 11 (-100260431962562) box27696_10_gram11 box27696_10_gram12
private theorem box27696_10_gram10_checked : box27696_10_gram10.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box27696_10_gram10_run box27696_10_gram10_left_eq box27696_10_gram10_right_eq box27696_10_gram11_checked box27696_10_gram12_checked

def box27696_10_gram8 : Tree 12 := .split 5 0x75a37563a653a3b8a8b7 6 7 (43526323011757) box27696_10_gram9 box27696_10_gram10
private theorem box27696_10_gram8_checked : box27696_10_gram8.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box27696_10_gram8_run box27696_10_gram8_left_eq box27696_10_gram8_right_eq box27696_10_gram9_checked box27696_10_gram10_checked

private def box27696_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram7_right.bind (run row27696Orientation.signs 32 0x85ba73b895b6b59395b6b576b37675a3b59363b973b895b6b576b37675a3b59363b973b895b6b376b59363b973b895b6b576b37675a3b593a36570947563a65363b9a3b8a8b7a6b797b6b376))).map Grid.toRows)
private def box27696_10_gram13_run0 : Option (Grid 12) := box27696_10_gram13_run0Rows.map Grid.ofRows
private theorem box27696_10_gram13_run0_eq : (box27696_10_gram7_right.bind (run row27696Orientation.signs 32 0x85ba73b895b6b59395b6b576b37675a3b59363b973b895b6b576b37675a3b59363b973b895b6b376b59363b973b895b6b576b37675a3b593a36570947563a65363b9a3b8a8b7a6b797b6b376)) = box27696_10_gram13_run0 := by decide +kernel

private def box27696_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram13_run0.bind (run row27696Orientation.signs 6 0x85ba73b895b6b59395b6b576))).map Grid.toRows)
private def box27696_10_gram13_run32 : Option (Grid 12) := box27696_10_gram13_run32Rows.map Grid.ofRows
private theorem box27696_10_gram13_run32_eq : (box27696_10_gram13_run0.bind (run row27696Orientation.signs 6 0x85ba73b895b6b59395b6b576)) = box27696_10_gram13_run32 := by decide +kernel

private theorem box27696_10_gram13_run : box27696_10_gram7_right.bind (run row27696Orientation.signs 38 0x85ba73b895b6b59395b6b576b37675a3b59363b973b895b6b576b37675a3b59363b973b895b6b376b59363b973b895b6b576b37675a3b593a36570947563a65363b9a3b8a8b7a6b797b6b376) = box27696_10_gram13_run32 :=
  run_from_eq row27696Orientation.signs 32 6 0x85ba73b895b6b59395b6b576b37675a3b59363b973b895b6b576b37675a3b59363b973b895b6b376b59363b973b895b6b576b37675a3b593a36570947563a65363b9a3b8a8b7a6b797b6b376 box27696_10_gram13_run0_eq (box27696_10_gram13_run32_eq)

private def box27696_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram13_run32 0 0 6 7 (43526323011757) false).map Grid.toRows)
private def box27696_10_gram13_left : Option (Grid 12) := box27696_10_gram13_leftRows.map Grid.ofRows
private theorem box27696_10_gram13_left_eq : splitChild? row27696Orientation.signs box27696_10_gram13_run32 0 0 6 7 (43526323011757) false = box27696_10_gram13_left := by decide +kernel

private def box27696_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram13_run32 0 0 6 7 (43526323011757) true).map Grid.toRows)
private def box27696_10_gram13_right : Option (Grid 12) := box27696_10_gram13_rightRows.map Grid.ofRows
private theorem box27696_10_gram13_right_eq : splitChild? row27696Orientation.signs box27696_10_gram13_run32 0 0 6 7 (43526323011757) true = box27696_10_gram13_right := by decide +kernel

private def box27696_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram13_left.bind (run row27696Orientation.signs 32 0x9051503153b991b8b18795b67186b576b1768176618575947194917475a3b593b1939183508398639763856398538653548185ba53b9639797b695b673867186b576618575a3b593807397638563))).map Grid.toRows)
private def box27696_10_gram14_run0 : Option (Grid 12) := box27696_10_gram14_run0Rows.map Grid.ofRows
private theorem box27696_10_gram14_run0_eq : (box27696_10_gram13_left.bind (run row27696Orientation.signs 32 0x9051503153b991b8b18795b67186b576b1768176618575947194917475a3b593b1939183508398639763856398538653548185ba53b9639797b695b673867186b576618575a3b593807397638563)) = box27696_10_gram14_run0 := by decide +kernel

private def box27696_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram14_run0.bind (run row27696Orientation.signs 7 0x9051503153b991b8b18795b67186))).map Grid.toRows)
private def box27696_10_gram14_run32 : Option (Grid 12) := box27696_10_gram14_run32Rows.map Grid.ofRows
private theorem box27696_10_gram14_run32_eq : (box27696_10_gram14_run0.bind (run row27696Orientation.signs 7 0x9051503153b991b8b18795b67186)) = box27696_10_gram14_run32 := by decide +kernel

private theorem box27696_10_gram14_run : box27696_10_gram13_left.bind (run row27696Orientation.signs 39 0x9051503153b991b8b18795b67186b576b1768176618575947194917475a3b593b1939183508398639763856398538653548185ba53b9639797b695b673867186b576618575a3b593807397638563) = box27696_10_gram14_run32 :=
  run_from_eq row27696Orientation.signs 32 7 0x9051503153b991b8b18795b67186b576b1768176618575947194917475a3b593b1939183508398639763856398538653548185ba53b9639797b695b673867186b576618575a3b593807397638563 box27696_10_gram14_run0_eq (box27696_10_gram14_run32_eq)

def box27696_10_gram14 : Tree 12 := .close 39 0x9051503153b991b8b18795b67186b576b1768176618575947194917475a3b593b1939183508398639763856398538653548185ba53b9639797b695b673867186b576618575a3b593807397638563
private theorem box27696_10_gram14_checked : box27696_10_gram14.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box27696_10_gram14_run (by decide +kernel)

private def box27696_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram13_right.bind (run row27696Orientation.signs 32 0xa09585ba63b9a098a08773867186b576b376618575a35083807398639853706285ba63b9a9b67386b576a365709475a3b59360838073856373b8a6b786b7649797b6b376))).map Grid.toRows)
private def box27696_10_gram15_run0 : Option (Grid 12) := box27696_10_gram15_run0Rows.map Grid.ofRows
private theorem box27696_10_gram15_run0_eq : (box27696_10_gram13_right.bind (run row27696Orientation.signs 32 0xa09585ba63b9a098a08773867186b576b376618575a35083807398639853706285ba63b9a9b67386b576a365709475a3b59360838073856373b8a6b786b7649797b6b376)) = box27696_10_gram15_run0 := by decide +kernel

private def box27696_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram15_run0.bind (run row27696Orientation.signs 2 0xa09585ba))).map Grid.toRows)
private def box27696_10_gram15_run32 : Option (Grid 12) := box27696_10_gram15_run32Rows.map Grid.ofRows
private theorem box27696_10_gram15_run32_eq : (box27696_10_gram15_run0.bind (run row27696Orientation.signs 2 0xa09585ba)) = box27696_10_gram15_run32 := by decide +kernel

private theorem box27696_10_gram15_run : box27696_10_gram13_right.bind (run row27696Orientation.signs 34 0xa09585ba63b9a098a08773867186b576b376618575a35083807398639853706285ba63b9a9b67386b576a365709475a3b59360838073856373b8a6b786b7649797b6b376) = box27696_10_gram15_run32 :=
  run_from_eq row27696Orientation.signs 32 2 0xa09585ba63b9a098a08773867186b576b376618575a35083807398639853706285ba63b9a9b67386b576a365709475a3b59360838073856373b8a6b786b7649797b6b376 box27696_10_gram15_run0_eq (box27696_10_gram15_run32_eq)

private def box27696_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram15_run32 0 0 7 11 (-78899157231858) false).map Grid.toRows)
private def box27696_10_gram15_left : Option (Grid 12) := box27696_10_gram15_leftRows.map Grid.ofRows
private theorem box27696_10_gram15_left_eq : splitChild? row27696Orientation.signs box27696_10_gram15_run32 0 0 7 11 (-78899157231858) false = box27696_10_gram15_left := by decide +kernel

private def box27696_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram15_run32 0 0 7 11 (-78899157231858) true).map Grid.toRows)
private def box27696_10_gram15_right : Option (Grid 12) := box27696_10_gram15_rightRows.map Grid.ofRows
private theorem box27696_10_gram15_right_eq : splitChild? row27696Orientation.signs box27696_10_gram15_run32 0 0 7 11 (-78899157231858) true = box27696_10_gram15_right := by decide +kernel

private def box27696_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram15_left.bind (run row27696Orientation.signs 32 0x90519031503153a995b6b596b57675949574917475a37563548185ba84a7a9b695b654867386538691867186b5766185a36575a3b573756385baa3b873b8a8b7a6b786b7a4b784b7b376a490))).map Grid.toRows)
private def box27696_10_gram16_run0 : Option (Grid 12) := box27696_10_gram16_run0Rows.map Grid.ofRows
private theorem box27696_10_gram16_run0_eq : (box27696_10_gram15_left.bind (run row27696Orientation.signs 32 0x90519031503153a995b6b596b57675949574917475a37563548185ba84a7a9b695b654867386538691867186b5766185a36575a3b573756385baa3b873b8a8b7a6b786b7a4b784b7b376a490)) = box27696_10_gram16_run0 := by decide +kernel

private def box27696_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram16_run0.bind (run row27696Orientation.signs 6 0x90519031503153a995b6b596))).map Grid.toRows)
private def box27696_10_gram16_run32 : Option (Grid 12) := box27696_10_gram16_run32Rows.map Grid.ofRows
private theorem box27696_10_gram16_run32_eq : (box27696_10_gram16_run0.bind (run row27696Orientation.signs 6 0x90519031503153a995b6b596)) = box27696_10_gram16_run32 := by decide +kernel

private theorem box27696_10_gram16_run : box27696_10_gram15_left.bind (run row27696Orientation.signs 38 0x90519031503153a995b6b596b57675949574917475a37563548185ba84a7a9b695b654867386538691867186b5766185a36575a3b573756385baa3b873b8a8b7a6b786b7a4b784b7b376a490) = box27696_10_gram16_run32 :=
  run_from_eq row27696Orientation.signs 32 6 0x90519031503153a995b6b596b57675949574917475a37563548185ba84a7a9b695b654867386538691867186b5766185a36575a3b573756385baa3b873b8a8b7a6b786b7a4b784b7b376a490 box27696_10_gram16_run0_eq (box27696_10_gram16_run32_eq)

def box27696_10_gram16 : Tree 12 := .close 38 0x90519031503153a995b6b596b57675949574917475a37563548185ba84a7a9b695b654867386538691867186b5766185a36575a3b573756385baa3b873b8a8b7a6b786b7a4b784b7b376a490
private theorem box27696_10_gram16_checked : box27696_10_gram16.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box27696_10_gram16_run (by decide +kernel)

private def box27696_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram15_right.bind (run row27696Orientation.signs 32 0x716575946194917491546481548185ba71b884a795b65486b5768476b176817664856185719475a3b193b57391738563548185ba75ba63b953a9a3b873b8a8b786b7a4b784b764b797b695b67186b576b3766185917475a3b57385637563a490))).map Grid.toRows)
private def box27696_10_gram17_run0 : Option (Grid 12) := box27696_10_gram17_run0Rows.map Grid.ofRows
private theorem box27696_10_gram17_run0_eq : (box27696_10_gram15_right.bind (run row27696Orientation.signs 32 0x716575946194917491546481548185ba71b884a795b65486b5768476b176817664856185719475a3b193b57391738563548185ba75ba63b953a9a3b873b8a8b786b7a4b784b764b797b695b67186b576b3766185917475a3b57385637563a490)) = box27696_10_gram17_run0 := by decide +kernel

private def box27696_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram17_run0.bind (run row27696Orientation.signs 16 0x716575946194917491546481548185ba71b884a795b65486b5768476b1768176))).map Grid.toRows)
private def box27696_10_gram17_run32 : Option (Grid 12) := box27696_10_gram17_run32Rows.map Grid.ofRows
private theorem box27696_10_gram17_run32_eq : (box27696_10_gram17_run0.bind (run row27696Orientation.signs 16 0x716575946194917491546481548185ba71b884a795b65486b5768476b1768176)) = box27696_10_gram17_run32 := by decide +kernel

private theorem box27696_10_gram17_run : box27696_10_gram15_right.bind (run row27696Orientation.signs 48 0x716575946194917491546481548185ba71b884a795b65486b5768476b176817664856185719475a3b193b57391738563548185ba75ba63b953a9a3b873b8a8b786b7a4b784b764b797b695b67186b576b3766185917475a3b57385637563a490) = box27696_10_gram17_run32 :=
  run_from_eq row27696Orientation.signs 32 16 0x716575946194917491546481548185ba71b884a795b65486b5768476b176817664856185719475a3b193b57391738563548185ba75ba63b953a9a3b873b8a8b786b7a4b784b764b797b695b67186b576b3766185917475a3b57385637563a490 box27696_10_gram17_run0_eq (box27696_10_gram17_run32_eq)

def box27696_10_gram17 : Tree 12 := .close 48 0x716575946194917491546481548185ba71b884a795b65486b5768476b176817664856185719475a3b193b57391738563548185ba75ba63b953a9a3b873b8a8b786b7a4b784b764b797b695b67186b576b3766185917475a3b57385637563a490
private theorem box27696_10_gram17_checked : box27696_10_gram17.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box27696_10_gram17_run (by decide +kernel)

def box27696_10_gram15 : Tree 12 := .split 34 0xa09585ba63b9a098a08773867186b576b376618575a35083807398639853706285ba63b9a9b67386b576a365709475a3b59360838073856373b8a6b786b7649797b6b376 7 11 (-78899157231858) box27696_10_gram16 box27696_10_gram17
private theorem box27696_10_gram15_checked : box27696_10_gram15.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box27696_10_gram15_run box27696_10_gram15_left_eq box27696_10_gram15_right_eq box27696_10_gram16_checked box27696_10_gram17_checked

def box27696_10_gram13 : Tree 12 := .split 38 0x85ba73b895b6b59395b6b576b37675a3b59363b973b895b6b576b37675a3b59363b973b895b6b376b59363b973b895b6b576b37675a3b593a36570947563a65363b9a3b8a8b7a6b797b6b376 6 7 (43526323011757) box27696_10_gram14 box27696_10_gram15
private theorem box27696_10_gram13_checked : box27696_10_gram13.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box27696_10_gram13_run box27696_10_gram13_left_eq box27696_10_gram13_right_eq box27696_10_gram14_checked box27696_10_gram15_checked

def box27696_10_gram7 : Tree 12 := .split 7 0xa673a395a365a3b8a6877386b376 7 11 (-89579794597210) box27696_10_gram8 box27696_10_gram13
theorem box27696_10_gram7_checked : box27696_10_gram7.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box27696_10_gram7_run box27696_10_gram7_left_eq box27696_10_gram7_right_eq box27696_10_gram8_checked box27696_10_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
