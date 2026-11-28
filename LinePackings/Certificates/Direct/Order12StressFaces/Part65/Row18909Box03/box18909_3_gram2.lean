module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

/-! # Gram checks for row 18909 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram1_left.bind (run row18909Orientation.signs 3 0x639791539531))).map Grid.toRows)
private def box18909_3_gram2_run0 : Option (Grid 12) := box18909_3_gram2_run0Rows.map Grid.ofRows
private theorem box18909_3_gram2_run0_eq : (box18909_3_gram1_left.bind (run row18909Orientation.signs 3 0x639791539531)) = box18909_3_gram2_run0 := by decide +kernel

private theorem box18909_3_gram2_run : box18909_3_gram1_left.bind (run row18909Orientation.signs 3 0x639791539531) = box18909_3_gram2_run0 :=
  box18909_3_gram2_run0_eq

private def box18909_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram2_run0 0 0 5 9 (5602401840594) false).map Grid.toRows)
private def box18909_3_gram2_left : Option (Grid 12) := box18909_3_gram2_leftRows.map Grid.ofRows
private theorem box18909_3_gram2_left_eq : splitChild? row18909Orientation.signs box18909_3_gram2_run0 0 0 5 9 (5602401840594) false = box18909_3_gram2_left := by decide +kernel

private def box18909_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram2_run0 0 0 5 9 (5602401840594) true).map Grid.toRows)
private def box18909_3_gram2_right : Option (Grid 12) := box18909_3_gram2_rightRows.map Grid.ofRows
private theorem box18909_3_gram2_right_eq : splitChild? row18909Orientation.signs box18909_3_gram2_run0 0 0 5 9 (5602401840594) true = box18909_3_gram2_right := by decide +kernel

private def box18909_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram2_left.bind (run row18909Orientation.signs 8 0x91532153605253915031915353919351))).map Grid.toRows)
private def box18909_3_gram3_run0 : Option (Grid 12) := box18909_3_gram3_run0Rows.map Grid.ofRows
private theorem box18909_3_gram3_run0_eq : (box18909_3_gram2_left.bind (run row18909Orientation.signs 8 0x91532153605253915031915353919351)) = box18909_3_gram3_run0 := by decide +kernel

private theorem box18909_3_gram3_run : box18909_3_gram2_left.bind (run row18909Orientation.signs 8 0x91532153605253915031915353919351) = box18909_3_gram3_run0 :=
  box18909_3_gram3_run0_eq

private def box18909_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram3_run0 0 0 5 9 (-17577340365679) false).map Grid.toRows)
private def box18909_3_gram3_left : Option (Grid 12) := box18909_3_gram3_leftRows.map Grid.ofRows
private theorem box18909_3_gram3_left_eq : splitChild? row18909Orientation.signs box18909_3_gram3_run0 0 0 5 9 (-17577340365679) false = box18909_3_gram3_left := by decide +kernel

private def box18909_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram3_run0 0 0 5 9 (-17577340365679) true).map Grid.toRows)
private def box18909_3_gram3_right : Option (Grid 12) := box18909_3_gram3_rightRows.map Grid.ofRows
private theorem box18909_3_gram3_right_eq : splitChild? row18909Orientation.signs box18909_3_gram3_run0 0 0 5 9 (-17577340365679) true = box18909_3_gram3_right := by decide +kernel

private def box18909_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram3_left.bind (run row18909Orientation.signs 15 0x653263903210329665936093925321539053539193519051213063203210))).map Grid.toRows)
private def box18909_3_gram4_run0 : Option (Grid 12) := box18909_3_gram4_run0Rows.map Grid.ofRows
private theorem box18909_3_gram4_run0_eq : (box18909_3_gram3_left.bind (run row18909Orientation.signs 15 0x653263903210329665936093925321539053539193519051213063203210)) = box18909_3_gram4_run0 := by decide +kernel

private theorem box18909_3_gram4_run : box18909_3_gram3_left.bind (run row18909Orientation.signs 15 0x653263903210329665936093925321539053539193519051213063203210) = box18909_3_gram4_run0 :=
  box18909_3_gram4_run0_eq

def box18909_3_gram4 : Tree 12 := .close 15 0x653263903210329665936093925321539053539193519051213063203210
private theorem box18909_3_gram4_checked : box18909_3_gram4.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram4_run (by decide +kernel)

private theorem box18909_3_gram5_run : box18909_3_gram3_right.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram3_right :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram3_right

private def box18909_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram3_right 0 0 1 9 (38341497722463) false).map Grid.toRows)
private def box18909_3_gram5_left : Option (Grid 12) := box18909_3_gram5_leftRows.map Grid.ofRows
private theorem box18909_3_gram5_left_eq : splitChild? row18909Orientation.signs box18909_3_gram3_right 0 0 1 9 (38341497722463) false = box18909_3_gram5_left := by decide +kernel

private def box18909_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram3_right 0 0 1 9 (38341497722463) true).map Grid.toRows)
private def box18909_3_gram5_right : Option (Grid 12) := box18909_3_gram5_rightRows.map Grid.ofRows
private theorem box18909_3_gram5_right_eq : splitChild? row18909Orientation.signs box18909_3_gram3_right 0 0 1 9 (38341497722463) true = box18909_3_gram5_right := by decide +kernel

private def box18909_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram5_left.bind (run row18909Orientation.signs 14 0x65326591321021966395619592536152653263902130321061949051))).map Grid.toRows)
private def box18909_3_gram6_run0 : Option (Grid 12) := box18909_3_gram6_run0Rows.map Grid.ofRows
private theorem box18909_3_gram6_run0_eq : (box18909_3_gram5_left.bind (run row18909Orientation.signs 14 0x65326591321021966395619592536152653263902130321061949051)) = box18909_3_gram6_run0 := by decide +kernel

private theorem box18909_3_gram6_run : box18909_3_gram5_left.bind (run row18909Orientation.signs 14 0x65326591321021966395619592536152653263902130321061949051) = box18909_3_gram6_run0 :=
  box18909_3_gram6_run0_eq

def box18909_3_gram6 : Tree 12 := .close 14 0x65326591321021966395619592536152653263902130321061949051
private theorem box18909_3_gram6_checked : box18909_3_gram6.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram6_run (by decide +kernel)

private def box18909_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram5_right.bind (run row18909Orientation.signs 6 0x312032969253539193519531))).map Grid.toRows)
private def box18909_3_gram7_run0 : Option (Grid 12) := box18909_3_gram7_run0Rows.map Grid.ofRows
private theorem box18909_3_gram7_run0_eq : (box18909_3_gram5_right.bind (run row18909Orientation.signs 6 0x312032969253539193519531)) = box18909_3_gram7_run0 := by decide +kernel

private theorem box18909_3_gram7_run : box18909_3_gram5_right.bind (run row18909Orientation.signs 6 0x312032969253539193519531) = box18909_3_gram7_run0 :=
  box18909_3_gram7_run0_eq

def box18909_3_gram7 : Tree 12 := .close 6 0x312032969253539193519531
private theorem box18909_3_gram7_checked : box18909_3_gram7.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram7_run (by decide +kernel)

def box18909_3_gram5 : Tree 12 := .split 0 0x0 1 9 (38341497722463) box18909_3_gram6 box18909_3_gram7
private theorem box18909_3_gram5_checked : box18909_3_gram5.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram5_run box18909_3_gram5_left_eq box18909_3_gram5_right_eq box18909_3_gram6_checked box18909_3_gram7_checked

def box18909_3_gram3 : Tree 12 := .split 8 0x91532153605253915031915353919351 5 9 (-17577340365679) box18909_3_gram4 box18909_3_gram5
private theorem box18909_3_gram3_checked : box18909_3_gram3.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram3_run box18909_3_gram3_left_eq box18909_3_gram3_right_eq box18909_3_gram4_checked box18909_3_gram5_checked

private def box18909_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram2_right.bind (run row18909Orientation.signs 1 0x9153))).map Grid.toRows)
private def box18909_3_gram8_run0 : Option (Grid 12) := box18909_3_gram8_run0Rows.map Grid.ofRows
private theorem box18909_3_gram8_run0_eq : (box18909_3_gram2_right.bind (run row18909Orientation.signs 1 0x9153)) = box18909_3_gram8_run0 := by decide +kernel

private theorem box18909_3_gram8_run : box18909_3_gram2_right.bind (run row18909Orientation.signs 1 0x9153) = box18909_3_gram8_run0 :=
  box18909_3_gram8_run0_eq

private def box18909_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram8_run0 0 0 1 9 (61456874801172) false).map Grid.toRows)
private def box18909_3_gram8_left : Option (Grid 12) := box18909_3_gram8_leftRows.map Grid.ofRows
private theorem box18909_3_gram8_left_eq : splitChild? row18909Orientation.signs box18909_3_gram8_run0 0 0 1 9 (61456874801172) false = box18909_3_gram8_left := by decide +kernel

private def box18909_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram8_run0 0 0 1 9 (61456874801172) true).map Grid.toRows)
private def box18909_3_gram8_right : Option (Grid 12) := box18909_3_gram8_rightRows.map Grid.ofRows
private theorem box18909_3_gram8_right_eq : splitChild? row18909Orientation.signs box18909_3_gram8_run0 0 0 1 9 (61456874801172) true = box18909_3_gram8_right := by decide +kernel

private def box18909_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram8_left.bind (run row18909Orientation.signs 3 0x619475914391))).map Grid.toRows)
private def box18909_3_gram9_run0 : Option (Grid 12) := box18909_3_gram9_run0Rows.map Grid.ofRows
private theorem box18909_3_gram9_run0_eq : (box18909_3_gram8_left.bind (run row18909Orientation.signs 3 0x619475914391)) = box18909_3_gram9_run0 := by decide +kernel

private theorem box18909_3_gram9_run : box18909_3_gram8_left.bind (run row18909Orientation.signs 3 0x619475914391) = box18909_3_gram9_run0 :=
  box18909_3_gram9_run0_eq

private def box18909_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram9_run0 0 0 3 9 (-136805066836505) false).map Grid.toRows)
private def box18909_3_gram9_left : Option (Grid 12) := box18909_3_gram9_leftRows.map Grid.ofRows
private theorem box18909_3_gram9_left_eq : splitChild? row18909Orientation.signs box18909_3_gram9_run0 0 0 3 9 (-136805066836505) false = box18909_3_gram9_left := by decide +kernel

private def box18909_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram9_run0 0 0 3 9 (-136805066836505) true).map Grid.toRows)
private def box18909_3_gram9_right : Option (Grid 12) := box18909_3_gram9_rightRows.map Grid.ofRows
private theorem box18909_3_gram9_right_eq : splitChild? row18909Orientation.signs box18909_3_gram9_run0 0 0 3 9 (-136805066836505) true = box18909_3_gram9_right := by decide +kernel

private def box18909_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram9_left.bind (run row18909Orientation.signs 20 0xa1757593985321536052603285915391935185415031213032106397215381435391439198319531))).map Grid.toRows)
private def box18909_3_gram10_run0 : Option (Grid 12) := box18909_3_gram10_run0Rows.map Grid.ofRows
private theorem box18909_3_gram10_run0_eq : (box18909_3_gram9_left.bind (run row18909Orientation.signs 20 0xa1757593985321536052603285915391935185415031213032106397215381435391439198319531)) = box18909_3_gram10_run0 := by decide +kernel

private theorem box18909_3_gram10_run : box18909_3_gram9_left.bind (run row18909Orientation.signs 20 0xa1757593985321536052603285915391935185415031213032106397215381435391439198319531) = box18909_3_gram10_run0 :=
  box18909_3_gram10_run0_eq

private def box18909_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram10_run0 0 0 1 9 (39142569978907) false).map Grid.toRows)
private def box18909_3_gram10_left : Option (Grid 12) := box18909_3_gram10_leftRows.map Grid.ofRows
private theorem box18909_3_gram10_left_eq : splitChild? row18909Orientation.signs box18909_3_gram10_run0 0 0 1 9 (39142569978907) false = box18909_3_gram10_left := by decide +kernel

private def box18909_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram10_run0 0 0 1 9 (39142569978907) true).map Grid.toRows)
private def box18909_3_gram10_right : Option (Grid 12) := box18909_3_gram10_rightRows.map Grid.ofRows
private theorem box18909_3_gram10_right_eq : splitChild? row18909Orientation.signs box18909_3_gram10_run0 0 0 1 9 (39142569978907) true = box18909_3_gram10_right := by decide +kernel

private def box18909_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram10_left.bind (run row18909Orientation.signs 32 0x61a9a6b8a198a8b6a895a6958695a195a975a675986575636372653275a172a176918591a291a9712130321092766395a195619572639853215363726532769185915391a971935163906170213032107296a19561947093609372639853925321538143605276918591659153914391a971905190312130632061203210))).map Grid.toRows)
private def box18909_3_gram11_run0 : Option (Grid 12) := box18909_3_gram11_run0Rows.map Grid.ofRows
private theorem box18909_3_gram11_run0_eq : (box18909_3_gram10_left.bind (run row18909Orientation.signs 32 0x61a9a6b8a198a8b6a895a6958695a195a975a675986575636372653275a172a176918591a291a9712130321092766395a195619572639853215363726532769185915391a971935163906170213032107296a19561947093609372639853925321538143605276918591659153914391a971905190312130632061203210)) = box18909_3_gram11_run0 := by decide +kernel

private def box18909_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram11_run0.bind (run row18909Orientation.signs 31 0x61a9a6b8a198a8b6a895a6958695a195a975a675986575636372653275a172a176918591a291a9712130321092766395a195619572639853215363726532))).map Grid.toRows)
private def box18909_3_gram11_run32 : Option (Grid 12) := box18909_3_gram11_run32Rows.map Grid.ofRows
private theorem box18909_3_gram11_run32_eq : (box18909_3_gram11_run0.bind (run row18909Orientation.signs 31 0x61a9a6b8a198a8b6a895a6958695a195a975a675986575636372653275a172a176918591a291a9712130321092766395a195619572639853215363726532)) = box18909_3_gram11_run32 := by decide +kernel

private theorem box18909_3_gram11_run : box18909_3_gram10_left.bind (run row18909Orientation.signs 63 0x61a9a6b8a198a8b6a895a6958695a195a975a675986575636372653275a172a176918591a291a9712130321092766395a195619572639853215363726532769185915391a971935163906170213032107296a19561947093609372639853925321538143605276918591659153914391a971905190312130632061203210) = box18909_3_gram11_run32 :=
  run_from_eq row18909Orientation.signs 32 31 0x61a9a6b8a198a8b6a895a6958695a195a975a675986575636372653275a172a176918591a291a9712130321092766395a195619572639853215363726532769185915391a971935163906170213032107296a19561947093609372639853925321538143605276918591659153914391a971905190312130632061203210 box18909_3_gram11_run0_eq (box18909_3_gram11_run32_eq)

def box18909_3_gram11 : Tree 12 := .close 63 0x61a9a6b8a198a8b6a895a6958695a195a975a675986575636372653275a172a176918591a291a9712130321092766395a195619572639853215363726532769185915391a971935163906170213032107296a19561947093609372639853925321538143605276918591659153914391a971905190312130632061203210
private theorem box18909_3_gram11_checked : box18909_3_gram11.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram11_run (by decide +kernel)

private def box18909_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram10_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_3_gram12_run0 : Option (Grid 12) := box18909_3_gram12_run0Rows.map Grid.ofRows
private theorem box18909_3_gram12_run0_eq : (box18909_3_gram10_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_3_gram12_run0 := by decide +kernel

private theorem box18909_3_gram12_run : box18909_3_gram10_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_3_gram12_run0 :=
  box18909_3_gram12_run0_eq

def box18909_3_gram12 : Tree 12 := .close 1 0x9531
private theorem box18909_3_gram12_checked : box18909_3_gram12.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram12_run (by decide +kernel)

def box18909_3_gram10 : Tree 12 := .split 20 0xa1757593985321536052603285915391935185415031213032106397215381435391439198319531 1 9 (39142569978907) box18909_3_gram11 box18909_3_gram12
private theorem box18909_3_gram10_checked : box18909_3_gram10.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram10_run box18909_3_gram10_left_eq box18909_3_gram10_right_eq box18909_3_gram11_checked box18909_3_gram12_checked

private def box18909_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram9_right.bind (run row18909Orientation.signs 1 0x8193))).map Grid.toRows)
private def box18909_3_gram13_run0 : Option (Grid 12) := box18909_3_gram13_run0Rows.map Grid.ofRows
private theorem box18909_3_gram13_run0_eq : (box18909_3_gram9_right.bind (run row18909Orientation.signs 1 0x8193)) = box18909_3_gram13_run0 := by decide +kernel

private theorem box18909_3_gram13_run : box18909_3_gram9_right.bind (run row18909Orientation.signs 1 0x8193) = box18909_3_gram13_run0 :=
  box18909_3_gram13_run0_eq

private def box18909_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram13_run0 0 0 5 9 (28782144046867) false).map Grid.toRows)
private def box18909_3_gram13_left : Option (Grid 12) := box18909_3_gram13_leftRows.map Grid.ofRows
private theorem box18909_3_gram13_left_eq : splitChild? row18909Orientation.signs box18909_3_gram13_run0 0 0 5 9 (28782144046867) false = box18909_3_gram13_left := by decide +kernel

private def box18909_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram13_run0 0 0 5 9 (28782144046867) true).map Grid.toRows)
private def box18909_3_gram13_right : Option (Grid 12) := box18909_3_gram13_rightRows.map Grid.ofRows
private theorem box18909_3_gram13_right_eq : splitChild? row18909Orientation.signs box18909_3_gram13_run0 0 0 5 9 (28782144046867) true = box18909_3_gram13_right := by decide +kernel

private def box18909_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram13_left.bind (run row18909Orientation.signs 7 0x8541a195a9757593759154915391))).map Grid.toRows)
private def box18909_3_gram14_run0 : Option (Grid 12) := box18909_3_gram14_run0Rows.map Grid.ofRows
private theorem box18909_3_gram14_run0_eq : (box18909_3_gram13_left.bind (run row18909Orientation.signs 7 0x8541a195a9757593759154915391)) = box18909_3_gram14_run0 := by decide +kernel

private theorem box18909_3_gram14_run : box18909_3_gram13_left.bind (run row18909Orientation.signs 7 0x8541a195a9757593759154915391) = box18909_3_gram14_run0 :=
  box18909_3_gram14_run0_eq

private def box18909_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram14_run0 0 0 1 9 (39142569978907) false).map Grid.toRows)
private def box18909_3_gram14_left : Option (Grid 12) := box18909_3_gram14_leftRows.map Grid.ofRows
private theorem box18909_3_gram14_left_eq : splitChild? row18909Orientation.signs box18909_3_gram14_run0 0 0 1 9 (39142569978907) false = box18909_3_gram14_left := by decide +kernel

private def box18909_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram14_run0 0 0 1 9 (39142569978907) true).map Grid.toRows)
private def box18909_3_gram14_right : Option (Grid 12) := box18909_3_gram14_rightRows.map Grid.ofRows
private theorem box18909_3_gram14_right_eq : splitChild? row18909Orientation.signs box18909_3_gram14_run0 0 0 1 9 (39142569978907) true = box18909_3_gram14_right := by decide +kernel

private def box18909_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram14_left.bind (run row18909Orientation.signs 32 0x91a8a8b6a895a6958695a1959865859454639853645363526532a69185916591a9713210219686956395a195619598539253615265328591a971639021303210a195619498532153814353914391a9719051))).map Grid.toRows)
private def box18909_3_gram15_run0 : Option (Grid 12) := box18909_3_gram15_run0Rows.map Grid.ofRows
private theorem box18909_3_gram15_run0_eq : (box18909_3_gram14_left.bind (run row18909Orientation.signs 32 0x91a8a8b6a895a6958695a1959865859454639853645363526532a69185916591a9713210219686956395a195619598539253615265328591a971639021303210a195619498532153814353914391a9719051)) = box18909_3_gram15_run0 := by decide +kernel

private def box18909_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram15_run0.bind (run row18909Orientation.signs 9 0x91a8a8b6a895a6958695a195986585945463))).map Grid.toRows)
private def box18909_3_gram15_run32 : Option (Grid 12) := box18909_3_gram15_run32Rows.map Grid.ofRows
private theorem box18909_3_gram15_run32_eq : (box18909_3_gram15_run0.bind (run row18909Orientation.signs 9 0x91a8a8b6a895a6958695a195986585945463)) = box18909_3_gram15_run32 := by decide +kernel

private theorem box18909_3_gram15_run : box18909_3_gram14_left.bind (run row18909Orientation.signs 41 0x91a8a8b6a895a6958695a1959865859454639853645363526532a69185916591a9713210219686956395a195619598539253615265328591a971639021303210a195619498532153814353914391a9719051) = box18909_3_gram15_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x91a8a8b6a895a6958695a1959865859454639853645363526532a69185916591a9713210219686956395a195619598539253615265328591a971639021303210a195619498532153814353914391a9719051 box18909_3_gram15_run0_eq (box18909_3_gram15_run32_eq)

def box18909_3_gram15 : Tree 12 := .close 41 0x91a8a8b6a895a6958695a1959865859454639853645363526532a69185916591a9713210219686956395a195619598539253615265328591a971639021303210a195619498532153814353914391a9719051
private theorem box18909_3_gram15_checked : box18909_3_gram15.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram15_run (by decide +kernel)

private def box18909_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram14_right.bind (run row18909Orientation.signs 9 0x659464536532543163904395549193519051))).map Grid.toRows)
private def box18909_3_gram16_run0 : Option (Grid 12) := box18909_3_gram16_run0Rows.map Grid.ofRows
private theorem box18909_3_gram16_run0_eq : (box18909_3_gram14_right.bind (run row18909Orientation.signs 9 0x659464536532543163904395549193519051)) = box18909_3_gram16_run0 := by decide +kernel

private theorem box18909_3_gram16_run : box18909_3_gram14_right.bind (run row18909Orientation.signs 9 0x659464536532543163904395549193519051) = box18909_3_gram16_run0 :=
  box18909_3_gram16_run0_eq

def box18909_3_gram16 : Tree 12 := .close 9 0x659464536532543163904395549193519051
private theorem box18909_3_gram16_checked : box18909_3_gram16.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram16_run (by decide +kernel)

def box18909_3_gram14 : Tree 12 := .split 7 0x8541a195a9757593759154915391 1 9 (39142569978907) box18909_3_gram15 box18909_3_gram16
private theorem box18909_3_gram14_checked : box18909_3_gram14.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram14_run box18909_3_gram14_left_eq box18909_3_gram14_right_eq box18909_3_gram15_checked box18909_3_gram16_checked

private def box18909_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram13_right.bind (run row18909Orientation.signs 31 0xa195a97154966495a1958653a9715496a19585949853a971643154966395a195619564536532a9716395a19561526532a97185416390a175759354919051))).map Grid.toRows)
private def box18909_3_gram17_run0 : Option (Grid 12) := box18909_3_gram17_run0Rows.map Grid.ofRows
private theorem box18909_3_gram17_run0_eq : (box18909_3_gram13_right.bind (run row18909Orientation.signs 31 0xa195a97154966495a1958653a9715496a19585949853a971643154966395a195619564536532a9716395a19561526532a97185416390a175759354919051)) = box18909_3_gram17_run0 := by decide +kernel

private theorem box18909_3_gram17_run : box18909_3_gram13_right.bind (run row18909Orientation.signs 31 0xa195a97154966495a1958653a9715496a19585949853a971643154966395a195619564536532a9716395a19561526532a97185416390a175759354919051) = box18909_3_gram17_run0 :=
  box18909_3_gram17_run0_eq

private def box18909_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram17_run0 0 0 1 9 (39142569978907) false).map Grid.toRows)
private def box18909_3_gram17_left : Option (Grid 12) := box18909_3_gram17_leftRows.map Grid.ofRows
private theorem box18909_3_gram17_left_eq : splitChild? row18909Orientation.signs box18909_3_gram17_run0 0 0 1 9 (39142569978907) false = box18909_3_gram17_left := by decide +kernel

private def box18909_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram17_run0 0 0 1 9 (39142569978907) true).map Grid.toRows)
private def box18909_3_gram17_right : Option (Grid 12) := box18909_3_gram17_rightRows.map Grid.ofRows
private theorem box18909_3_gram17_right_eq : splitChild? row18909Orientation.signs box18909_3_gram17_run0 0 0 1 9 (39142569978907) true = box18909_3_gram17_right := by decide +kernel

private def box18909_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram17_left.bind (run row18909Orientation.signs 26 0x91a8a8b6a8958695a1959865859498536532a691a97185413210219692a58695a19585946194985381434391a291a97192518541))).map Grid.toRows)
private def box18909_3_gram18_run0 : Option (Grid 12) := box18909_3_gram18_run0Rows.map Grid.ofRows
private theorem box18909_3_gram18_run0_eq : (box18909_3_gram17_left.bind (run row18909Orientation.signs 26 0x91a8a8b6a8958695a1959865859498536532a691a97185413210219692a58695a19585946194985381434391a291a97192518541)) = box18909_3_gram18_run0 := by decide +kernel

private theorem box18909_3_gram18_run : box18909_3_gram17_left.bind (run row18909Orientation.signs 26 0x91a8a8b6a8958695a1959865859498536532a691a97185413210219692a58695a19585946194985381434391a291a97192518541) = box18909_3_gram18_run0 :=
  box18909_3_gram18_run0_eq

def box18909_3_gram18 : Tree 12 := .close 26 0x91a8a8b6a8958695a1959865859498536532a691a97185413210219692a58695a19585946194985381434391a291a97192518541
private theorem box18909_3_gram18_checked : box18909_3_gram18.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram18_run (by decide +kernel)

private def box18909_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram17_right.bind (run row18909Orientation.signs 2 0x65945491))).map Grid.toRows)
private def box18909_3_gram19_run0 : Option (Grid 12) := box18909_3_gram19_run0Rows.map Grid.ofRows
private theorem box18909_3_gram19_run0_eq : (box18909_3_gram17_right.bind (run row18909Orientation.signs 2 0x65945491)) = box18909_3_gram19_run0 := by decide +kernel

private theorem box18909_3_gram19_run : box18909_3_gram17_right.bind (run row18909Orientation.signs 2 0x65945491) = box18909_3_gram19_run0 :=
  box18909_3_gram19_run0_eq

def box18909_3_gram19 : Tree 12 := .close 2 0x65945491
private theorem box18909_3_gram19_checked : box18909_3_gram19.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram19_run (by decide +kernel)

def box18909_3_gram17 : Tree 12 := .split 31 0xa195a97154966495a1958653a9715496a19585949853a971643154966395a195619564536532a9716395a19561526532a97185416390a175759354919051 1 9 (39142569978907) box18909_3_gram18 box18909_3_gram19
private theorem box18909_3_gram17_checked : box18909_3_gram17.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram17_run box18909_3_gram17_left_eq box18909_3_gram17_right_eq box18909_3_gram18_checked box18909_3_gram19_checked

def box18909_3_gram13 : Tree 12 := .split 1 0x8193 5 9 (28782144046867) box18909_3_gram14 box18909_3_gram17
private theorem box18909_3_gram13_checked : box18909_3_gram13.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram13_run box18909_3_gram13_left_eq box18909_3_gram13_right_eq box18909_3_gram14_checked box18909_3_gram17_checked

def box18909_3_gram9 : Tree 12 := .split 3 0x619475914391 3 9 (-136805066836505) box18909_3_gram10 box18909_3_gram13
private theorem box18909_3_gram9_checked : box18909_3_gram9.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram9_run box18909_3_gram9_left_eq box18909_3_gram9_right_eq box18909_3_gram10_checked box18909_3_gram13_checked

private def box18909_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram8_right.bind (run row18909Orientation.signs 23 0x63545463645365436392653254915391439193514351639032106093925391532153905354915391935190519531))).map Grid.toRows)
private def box18909_3_gram20_run0 : Option (Grid 12) := box18909_3_gram20_run0Rows.map Grid.ofRows
private theorem box18909_3_gram20_run0_eq : (box18909_3_gram8_right.bind (run row18909Orientation.signs 23 0x63545463645365436392653254915391439193514351639032106093925391532153905354915391935190519531)) = box18909_3_gram20_run0 := by decide +kernel

private theorem box18909_3_gram20_run : box18909_3_gram8_right.bind (run row18909Orientation.signs 23 0x63545463645365436392653254915391439193514351639032106093925391532153905354915391935190519531) = box18909_3_gram20_run0 :=
  box18909_3_gram20_run0_eq

def box18909_3_gram20 : Tree 12 := .close 23 0x63545463645365436392653254915391439193514351639032106093925391532153905354915391935190519531
private theorem box18909_3_gram20_checked : box18909_3_gram20.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram20_run (by decide +kernel)

def box18909_3_gram8 : Tree 12 := .split 1 0x9153 1 9 (61456874801172) box18909_3_gram9 box18909_3_gram20
private theorem box18909_3_gram8_checked : box18909_3_gram8.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram8_run box18909_3_gram8_left_eq box18909_3_gram8_right_eq box18909_3_gram9_checked box18909_3_gram20_checked

def box18909_3_gram2 : Tree 12 := .split 3 0x639791539531 5 9 (5602401840594) box18909_3_gram3 box18909_3_gram8
theorem box18909_3_gram2_checked : box18909_3_gram2.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram2_run box18909_3_gram2_left_eq box18909_3_gram2_right_eq box18909_3_gram3_checked box18909_3_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
