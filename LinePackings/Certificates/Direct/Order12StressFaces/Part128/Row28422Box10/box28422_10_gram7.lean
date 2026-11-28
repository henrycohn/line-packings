module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box10.Bounds

/-! # Gram checks for row 28422 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram6_left.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_10_gram7_run0 : Option (Grid 12) := box28422_10_gram7_run0Rows.map Grid.ofRows
private theorem box28422_10_gram7_run0_eq : (box28422_10_gram6_left.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_10_gram7_run0 := by decide +kernel

private theorem box28422_10_gram7_run : box28422_10_gram6_left.bind (run row28422Orientation.signs 1 0x97a4) = box28422_10_gram7_run0 :=
  box28422_10_gram7_run0_eq

private def box28422_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram7_run0 0 0 0 7 (161990188302143) false).map Grid.toRows)
private def box28422_10_gram7_left : Option (Grid 12) := box28422_10_gram7_leftRows.map Grid.ofRows
private theorem box28422_10_gram7_left_eq : splitChild? row28422Orientation.signs box28422_10_gram7_run0 0 0 0 7 (161990188302143) false = box28422_10_gram7_left := by decide +kernel

private def box28422_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram7_run0 0 0 0 7 (161990188302143) true).map Grid.toRows)
private def box28422_10_gram7_right : Option (Grid 12) := box28422_10_gram7_rightRows.map Grid.ofRows
private theorem box28422_10_gram7_right_eq : splitChild? row28422Orientation.signs box28422_10_gram7_run0 0 0 0 7 (161990188302143) true = box28422_10_gram7_right := by decide +kernel

private def box28422_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram7_left.bind (run row28422Orientation.signs 2 0x97817190))).map Grid.toRows)
private def box28422_10_gram8_run0 : Option (Grid 12) := box28422_10_gram8_run0Rows.map Grid.ofRows
private theorem box28422_10_gram8_run0_eq : (box28422_10_gram7_left.bind (run row28422Orientation.signs 2 0x97817190)) = box28422_10_gram8_run0 := by decide +kernel

private theorem box28422_10_gram8_run : box28422_10_gram7_left.bind (run row28422Orientation.signs 2 0x97817190) = box28422_10_gram8_run0 :=
  box28422_10_gram8_run0_eq

private def box28422_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram8_run0 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box28422_10_gram8_left : Option (Grid 12) := box28422_10_gram8_leftRows.map Grid.ofRows
private theorem box28422_10_gram8_left_eq : splitChild? row28422Orientation.signs box28422_10_gram8_run0 0 0 4 7 (-161990188302143) false = box28422_10_gram8_left := by decide +kernel

private def box28422_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram8_run0 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box28422_10_gram8_right : Option (Grid 12) := box28422_10_gram8_rightRows.map Grid.ofRows
private theorem box28422_10_gram8_right_eq : splitChild? row28422Orientation.signs box28422_10_gram8_run0 0 0 4 7 (-161990188302143) true = box28422_10_gram8_right := by decide +kernel

private def box28422_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram8_left.bind (run row28422Orientation.signs 8 0x948797a4749397837391719097a47184))).map Grid.toRows)
private def box28422_10_gram9_run0 : Option (Grid 12) := box28422_10_gram9_run0Rows.map Grid.ofRows
private theorem box28422_10_gram9_run0_eq : (box28422_10_gram8_left.bind (run row28422Orientation.signs 8 0x948797a4749397837391719097a47184)) = box28422_10_gram9_run0 := by decide +kernel

private theorem box28422_10_gram9_run : box28422_10_gram8_left.bind (run row28422Orientation.signs 8 0x948797a4749397837391719097a47184) = box28422_10_gram9_run0 :=
  box28422_10_gram9_run0_eq

def box28422_10_gram9 : Tree 12 := .close 8 0x948797a4749397837391719097a47184
private theorem box28422_10_gram9_checked : box28422_10_gram9.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box28422_10_gram9_run (by decide +kernel)

private def box28422_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram8_right.bind (run row28422Orientation.signs 32 0x529692a352a36573a273763273919571537192a032a0719063a971a9a697a09775a3a2737692739197a0639092703270a9409740a340734071a970a9a097a2875291a0918271a841a1907190a940a09771a4a9749740))).map Grid.toRows)
private def box28422_10_gram10_run0 : Option (Grid 12) := box28422_10_gram10_run0Rows.map Grid.ofRows
private theorem box28422_10_gram10_run0_eq : (box28422_10_gram8_right.bind (run row28422Orientation.signs 32 0x529692a352a36573a273763273919571537192a032a0719063a971a9a697a09775a3a2737692739197a0639092703270a9409740a340734071a970a9a097a2875291a0918271a841a1907190a940a09771a4a9749740)) = box28422_10_gram10_run0 := by decide +kernel

private def box28422_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram10_run0.bind (run row28422Orientation.signs 11 0x529692a352a36573a273763273919571537192a032a0))).map Grid.toRows)
private def box28422_10_gram10_run32 : Option (Grid 12) := box28422_10_gram10_run32Rows.map Grid.ofRows
private theorem box28422_10_gram10_run32_eq : (box28422_10_gram10_run0.bind (run row28422Orientation.signs 11 0x529692a352a36573a273763273919571537192a032a0)) = box28422_10_gram10_run32 := by decide +kernel

private theorem box28422_10_gram10_run : box28422_10_gram8_right.bind (run row28422Orientation.signs 43 0x529692a352a36573a273763273919571537192a032a0719063a971a9a697a09775a3a2737692739197a0639092703270a9409740a340734071a970a9a097a2875291a0918271a841a1907190a940a09771a4a9749740) = box28422_10_gram10_run32 :=
  run_from_eq row28422Orientation.signs 32 11 0x529692a352a36573a273763273919571537192a032a0719063a971a9a697a09775a3a2737692739197a0639092703270a9409740a340734071a970a9a097a2875291a0918271a841a1907190a940a09771a4a9749740 box28422_10_gram10_run0_eq (box28422_10_gram10_run32_eq)

def box28422_10_gram10 : Tree 12 := .close 43 0x529692a352a36573a273763273919571537192a032a0719063a971a9a697a09775a3a2737692739197a0639092703270a9409740a340734071a970a9a097a2875291a0918271a841a1907190a940a09771a4a9749740
private theorem box28422_10_gram10_checked : box28422_10_gram10.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box28422_10_gram10_run (by decide +kernel)

def box28422_10_gram8 : Tree 12 := .split 2 0x97817190 4 7 (-161990188302143) box28422_10_gram9 box28422_10_gram10
private theorem box28422_10_gram8_checked : box28422_10_gram8.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box28422_10_gram8_run box28422_10_gram8_left_eq box28422_10_gram8_right_eq box28422_10_gram9_checked box28422_10_gram10_checked

private def box28422_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram7_right.bind (run row28422Orientation.signs 1 0x7184))).map Grid.toRows)
private def box28422_10_gram11_run0 : Option (Grid 12) := box28422_10_gram11_run0Rows.map Grid.ofRows
private theorem box28422_10_gram11_run0_eq : (box28422_10_gram7_right.bind (run row28422Orientation.signs 1 0x7184)) = box28422_10_gram11_run0 := by decide +kernel

private theorem box28422_10_gram11_run : box28422_10_gram7_right.bind (run row28422Orientation.signs 1 0x7184) = box28422_10_gram11_run0 :=
  box28422_10_gram11_run0_eq

private def box28422_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram11_run0 0 0 4 7 (-156917534373763) false).map Grid.toRows)
private def box28422_10_gram11_left : Option (Grid 12) := box28422_10_gram11_leftRows.map Grid.ofRows
private theorem box28422_10_gram11_left_eq : splitChild? row28422Orientation.signs box28422_10_gram11_run0 0 0 4 7 (-156917534373763) false = box28422_10_gram11_left := by decide +kernel

private def box28422_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram11_run0 0 0 4 7 (-156917534373763) true).map Grid.toRows)
private def box28422_10_gram11_right : Option (Grid 12) := box28422_10_gram11_rightRows.map Grid.ofRows
private theorem box28422_10_gram11_right_eq : splitChild? row28422Orientation.signs box28422_10_gram11_run0 0 0 4 7 (-156917534373763) true = box28422_10_gram11_right := by decide +kernel

private def box28422_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram11_left.bind (run row28422Orientation.signs 31 0xb251218082702130b198b2967084927452a3a2735273b9825231978074809280428032808270984097407340843082308130708480748493987171909740))).map Grid.toRows)
private def box28422_10_gram12_run0 : Option (Grid 12) := box28422_10_gram12_run0Rows.map Grid.ofRows
private theorem box28422_10_gram12_run0_eq : (box28422_10_gram11_left.bind (run row28422Orientation.signs 31 0xb251218082702130b198b2967084927452a3a2735273b9825231978074809280428032808270984097407340843082308130708480748493987171909740)) = box28422_10_gram12_run0 := by decide +kernel

private theorem box28422_10_gram12_run : box28422_10_gram11_left.bind (run row28422Orientation.signs 31 0xb251218082702130b198b2967084927452a3a2735273b9825231978074809280428032808270984097407340843082308130708480748493987171909740) = box28422_10_gram12_run0 :=
  box28422_10_gram12_run0_eq

def box28422_10_gram12 : Tree 12 := .close 31 0xb251218082702130b198b2967084927452a3a2735273b9825231978074809280428032808270984097407340843082308130708480748493987171909740
private theorem box28422_10_gram12_checked : box28422_10_gram12.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box28422_10_gram12_run (by decide +kernel)

private def box28422_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram11_right.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_10_gram13_run0 : Option (Grid 12) := box28422_10_gram13_run0Rows.map Grid.ofRows
private theorem box28422_10_gram13_run0_eq : (box28422_10_gram11_right.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_10_gram13_run0 := by decide +kernel

private theorem box28422_10_gram13_run : box28422_10_gram11_right.bind (run row28422Orientation.signs 1 0x97a4) = box28422_10_gram13_run0 :=
  box28422_10_gram13_run0_eq

private def box28422_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram13_run0 0 0 0 7 (184920933208458) false).map Grid.toRows)
private def box28422_10_gram13_left : Option (Grid 12) := box28422_10_gram13_leftRows.map Grid.ofRows
private theorem box28422_10_gram13_left_eq : splitChild? row28422Orientation.signs box28422_10_gram13_run0 0 0 0 7 (184920933208458) false = box28422_10_gram13_left := by decide +kernel

private def box28422_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram13_run0 0 0 0 7 (184920933208458) true).map Grid.toRows)
private def box28422_10_gram13_right : Option (Grid 12) := box28422_10_gram13_rightRows.map Grid.ofRows
private theorem box28422_10_gram13_right_eq : splitChild? row28422Orientation.signs box28422_10_gram13_run0 0 0 0 7 (184920933208458) true = box28422_10_gram13_right := by decide +kernel

private def box28422_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram13_left.bind (run row28422Orientation.signs 12 0x75a4549195a3a940a097a940a09797817190a97497817190))).map Grid.toRows)
private def box28422_10_gram14_run0 : Option (Grid 12) := box28422_10_gram14_run0Rows.map Grid.ofRows
private theorem box28422_10_gram14_run0_eq : (box28422_10_gram13_left.bind (run row28422Orientation.signs 12 0x75a4549195a3a940a097a940a09797817190a97497817190)) = box28422_10_gram14_run0 := by decide +kernel

private theorem box28422_10_gram14_run : box28422_10_gram13_left.bind (run row28422Orientation.signs 12 0x75a4549195a3a940a097a940a09797817190a97497817190) = box28422_10_gram14_run0 :=
  box28422_10_gram14_run0_eq

private def box28422_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram14_run0 0 0 4 7 (-136523116431638) false).map Grid.toRows)
private def box28422_10_gram14_left : Option (Grid 12) := box28422_10_gram14_leftRows.map Grid.ofRows
private theorem box28422_10_gram14_left_eq : splitChild? row28422Orientation.signs box28422_10_gram14_run0 0 0 4 7 (-136523116431638) false = box28422_10_gram14_left := by decide +kernel

private def box28422_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram14_run0 0 0 4 7 (-136523116431638) true).map Grid.toRows)
private def box28422_10_gram14_right : Option (Grid 12) := box28422_10_gram14_rightRows.map Grid.ofRows
private theorem box28422_10_gram14_right_eq : splitChild? row28422Orientation.signs box28422_10_gram14_run0 0 0 4 7 (-136523116431638) true = box28422_10_gram14_right := by decide +kernel

private def box28422_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram14_left.bind (run row28422Orientation.signs 32 0xb1a5ba90b0848493b471b45198a7b1a5a893ba90a94098a7a097b084a8938493a091b471b451a1906190a94098a7a097b1a5b051ba90b084a89384935491a091509197819571b471b451b051a1907190a94098a7a097b1a5a893a94098a7a097a89392835491a0915091978198719571a19071908270a940a09797a471a4807475a397815290a190719092703270974073407140))).map Grid.toRows)
private def box28422_10_gram15_run0 : Option (Grid 12) := box28422_10_gram15_run0Rows.map Grid.ofRows
private theorem box28422_10_gram15_run0_eq : (box28422_10_gram14_left.bind (run row28422Orientation.signs 32 0xb1a5ba90b0848493b471b45198a7b1a5a893ba90a94098a7a097b084a8938493a091b471b451a1906190a94098a7a097b1a5b051ba90b084a89384935491a091509197819571b471b451b051a1907190a94098a7a097b1a5a893a94098a7a097a89392835491a0915091978198719571a19071908270a940a09797a471a4807475a397815290a190719092703270974073407140)) = box28422_10_gram15_run0 := by decide +kernel

private def box28422_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram15_run0.bind (run row28422Orientation.signs 32 0xb1a5ba90b0848493b471b45198a7b1a5a893ba90a94098a7a097b084a8938493a091b471b451a1906190a94098a7a097b1a5b051ba90b084a89384935491a091509197819571b471b451b051a1907190a94098a7))).map Grid.toRows)
private def box28422_10_gram15_run32 : Option (Grid 12) := box28422_10_gram15_run32Rows.map Grid.ofRows
private theorem box28422_10_gram15_run32_eq : (box28422_10_gram15_run0.bind (run row28422Orientation.signs 32 0xb1a5ba90b0848493b471b45198a7b1a5a893ba90a94098a7a097b084a8938493a091b471b451a1906190a94098a7a097b1a5b051ba90b084a89384935491a091509197819571b471b451b051a1907190a94098a7)) = box28422_10_gram15_run32 := by decide +kernel

private def box28422_10_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram15_run32.bind (run row28422Orientation.signs 10 0xb1a5ba90b0848493b471b45198a7b1a5a893ba90))).map Grid.toRows)
private def box28422_10_gram15_run64 : Option (Grid 12) := box28422_10_gram15_run64Rows.map Grid.ofRows
private theorem box28422_10_gram15_run64_eq : (box28422_10_gram15_run32.bind (run row28422Orientation.signs 10 0xb1a5ba90b0848493b471b45198a7b1a5a893ba90)) = box28422_10_gram15_run64 := by decide +kernel

private theorem box28422_10_gram15_run : box28422_10_gram14_left.bind (run row28422Orientation.signs 74 0xb1a5ba90b0848493b471b45198a7b1a5a893ba90a94098a7a097b084a8938493a091b471b451a1906190a94098a7a097b1a5b051ba90b084a89384935491a091509197819571b471b451b051a1907190a94098a7a097b1a5a893a94098a7a097a89392835491a0915091978198719571a19071908270a940a09797a471a4807475a397815290a190719092703270974073407140) = box28422_10_gram15_run64 :=
  run_from_eq row28422Orientation.signs 32 42 0xb1a5ba90b0848493b471b45198a7b1a5a893ba90a94098a7a097b084a8938493a091b471b451a1906190a94098a7a097b1a5b051ba90b084a89384935491a091509197819571b471b451b051a1907190a94098a7a097b1a5a893a94098a7a097a89392835491a0915091978198719571a19071908270a940a09797a471a4807475a397815290a190719092703270974073407140 box28422_10_gram15_run0_eq (run_from_eq row28422Orientation.signs 32 10 0xb1a5ba90b0848493b471b45198a7b1a5a893ba90a94098a7a097b084a8938493a091b471b451a1906190a94098a7a097b1a5b051ba90b084a89384935491a091509197819571b471b451b051a1907190a94098a7 box28422_10_gram15_run32_eq (box28422_10_gram15_run64_eq))

private def box28422_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram15_run64 0 0 0 7 (173455560755300) false).map Grid.toRows)
private def box28422_10_gram15_left : Option (Grid 12) := box28422_10_gram15_leftRows.map Grid.ofRows
private theorem box28422_10_gram15_left_eq : splitChild? row28422Orientation.signs box28422_10_gram15_run64 0 0 0 7 (173455560755300) false = box28422_10_gram15_left := by decide +kernel

private def box28422_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram15_run64 0 0 0 7 (173455560755300) true).map Grid.toRows)
private def box28422_10_gram15_right : Option (Grid 12) := box28422_10_gram15_rightRows.map Grid.ofRows
private theorem box28422_10_gram15_right_eq : splitChild? row28422Orientation.signs box28422_10_gram15_run64 0 0 0 7 (173455560755300) true = box28422_10_gram15_right := by decide +kernel

private def box28422_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram15_left.bind (run row28422Orientation.signs 32 0xb962b981b251b9a092a0a940213098a7a097b2965296b1a5b08452a3a893957165715371ba51b451652192a032a0ba90a190a94021306197a09775a352a3a273217376925491b971957171909270327097407340))).map Grid.toRows)
private def box28422_10_gram16_run0 : Option (Grid 12) := box28422_10_gram16_run0Rows.map Grid.ofRows
private theorem box28422_10_gram16_run0_eq : (box28422_10_gram15_left.bind (run row28422Orientation.signs 32 0xb962b981b251b9a092a0a940213098a7a097b2965296b1a5b08452a3a893957165715371ba51b451652192a032a0ba90a190a94021306197a09775a352a3a273217376925491b971957171909270327097407340)) = box28422_10_gram16_run0 := by decide +kernel

private def box28422_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram16_run0.bind (run row28422Orientation.signs 10 0xb962b981b251b9a092a0a940213098a7a097b296))).map Grid.toRows)
private def box28422_10_gram16_run32 : Option (Grid 12) := box28422_10_gram16_run32Rows.map Grid.ofRows
private theorem box28422_10_gram16_run32_eq : (box28422_10_gram16_run0.bind (run row28422Orientation.signs 10 0xb962b981b251b9a092a0a940213098a7a097b296)) = box28422_10_gram16_run32 := by decide +kernel

private theorem box28422_10_gram16_run : box28422_10_gram15_left.bind (run row28422Orientation.signs 42 0xb962b981b251b9a092a0a940213098a7a097b2965296b1a5b08452a3a893957165715371ba51b451652192a032a0ba90a190a94021306197a09775a352a3a273217376925491b971957171909270327097407340) = box28422_10_gram16_run32 :=
  run_from_eq row28422Orientation.signs 32 10 0xb962b981b251b9a092a0a940213098a7a097b2965296b1a5b08452a3a893957165715371ba51b451652192a032a0ba90a190a94021306197a09775a352a3a273217376925491b971957171909270327097407340 box28422_10_gram16_run0_eq (box28422_10_gram16_run32_eq)

def box28422_10_gram16 : Tree 12 := .close 42 0xb962b981b251b9a092a0a940213098a7a097b2965296b1a5b08452a3a893957165715371ba51b451652192a032a0ba90a190a94021306197a09775a352a3a273217376925491b971957171909270327097407340
private theorem box28422_10_gram16_checked : box28422_10_gram16.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box28422_10_gram16_run (by decide +kernel)

private def box28422_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram15_right.bind (run row28422Orientation.signs 32 0xb162b152615252919571b251b1907190219092709720521021b8619795b692b6b296b175b08475a3b493849352732173763298b150b1b091b981b7819781b48163715371b4517190b39898a765976197b3a5b1a575a3a89384938193928376925491978195715371b9a092a0ba9071908270a9407130213098a7a087b084807475a3a8938493819397839283a27382739871b4715371b451719082703270974073407320))).map Grid.toRows)
private def box28422_10_gram17_run0 : Option (Grid 12) := box28422_10_gram17_run0Rows.map Grid.ofRows
private theorem box28422_10_gram17_run0_eq : (box28422_10_gram15_right.bind (run row28422Orientation.signs 32 0xb162b152615252919571b251b1907190219092709720521021b8619795b692b6b296b175b08475a3b493849352732173763298b150b1b091b981b7819781b48163715371b4517190b39898a765976197b3a5b1a575a3a89384938193928376925491978195715371b9a092a0ba9071908270a9407130213098a7a087b084807475a3a8938493819397839283a27382739871b4715371b451719082703270974073407320)) = box28422_10_gram17_run0 := by decide +kernel

private def box28422_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram17_run0.bind (run row28422Orientation.signs 32 0xb162b152615252919571b251b1907190219092709720521021b8619795b692b6b296b175b08475a3b493849352732173763298b150b1b091b981b7819781b48163715371b4517190b39898a765976197b3a5b1a575a3a893849381939283769254919781))).map Grid.toRows)
private def box28422_10_gram17_run32 : Option (Grid 12) := box28422_10_gram17_run32Rows.map Grid.ofRows
private theorem box28422_10_gram17_run32_eq : (box28422_10_gram17_run0.bind (run row28422Orientation.signs 32 0xb162b152615252919571b251b1907190219092709720521021b8619795b692b6b296b175b08475a3b493849352732173763298b150b1b091b981b7819781b48163715371b4517190b39898a765976197b3a5b1a575a3a893849381939283769254919781)) = box28422_10_gram17_run32 := by decide +kernel

private def box28422_10_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram17_run32.bind (run row28422Orientation.signs 18 0xb162b152615252919571b251b1907190219092709720521021b8619795b692b6b296b175))).map Grid.toRows)
private def box28422_10_gram17_run64 : Option (Grid 12) := box28422_10_gram17_run64Rows.map Grid.ofRows
private theorem box28422_10_gram17_run64_eq : (box28422_10_gram17_run32.bind (run row28422Orientation.signs 18 0xb162b152615252919571b251b1907190219092709720521021b8619795b692b6b296b175)) = box28422_10_gram17_run64 := by decide +kernel

private theorem box28422_10_gram17_run : box28422_10_gram15_right.bind (run row28422Orientation.signs 82 0xb162b152615252919571b251b1907190219092709720521021b8619795b692b6b296b175b08475a3b493849352732173763298b150b1b091b981b7819781b48163715371b4517190b39898a765976197b3a5b1a575a3a89384938193928376925491978195715371b9a092a0ba9071908270a9407130213098a7a087b084807475a3a8938493819397839283a27382739871b4715371b451719082703270974073407320) = box28422_10_gram17_run64 :=
  run_from_eq row28422Orientation.signs 32 50 0xb162b152615252919571b251b1907190219092709720521021b8619795b692b6b296b175b08475a3b493849352732173763298b150b1b091b981b7819781b48163715371b4517190b39898a765976197b3a5b1a575a3a89384938193928376925491978195715371b9a092a0ba9071908270a9407130213098a7a087b084807475a3a8938493819397839283a27382739871b4715371b451719082703270974073407320 box28422_10_gram17_run0_eq (run_from_eq row28422Orientation.signs 32 18 0xb162b152615252919571b251b1907190219092709720521021b8619795b692b6b296b175b08475a3b493849352732173763298b150b1b091b981b7819781b48163715371b4517190b39898a765976197b3a5b1a575a3a893849381939283769254919781 box28422_10_gram17_run32_eq (box28422_10_gram17_run64_eq))

def box28422_10_gram17 : Tree 12 := .close 82 0xb162b152615252919571b251b1907190219092709720521021b8619795b692b6b296b175b08475a3b493849352732173763298b150b1b091b981b7819781b48163715371b4517190b39898a765976197b3a5b1a575a3a89384938193928376925491978195715371b9a092a0ba9071908270a9407130213098a7a087b084807475a3a8938493819397839283a27382739871b4715371b451719082703270974073407320
private theorem box28422_10_gram17_checked : box28422_10_gram17.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box28422_10_gram17_run (by decide +kernel)

def box28422_10_gram15 : Tree 12 := .split 74 0xb1a5ba90b0848493b471b45198a7b1a5a893ba90a94098a7a097b084a8938493a091b471b451a1906190a94098a7a097b1a5b051ba90b084a89384935491a091509197819571b471b451b051a1907190a94098a7a097b1a5a893a94098a7a097a89392835491a0915091978198719571a19071908270a940a09797a471a4807475a397815290a190719092703270974073407140 0 7 (173455560755300) box28422_10_gram16 box28422_10_gram17
private theorem box28422_10_gram15_checked : box28422_10_gram15.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box28422_10_gram15_run box28422_10_gram15_left_eq box28422_10_gram15_right_eq box28422_10_gram16_checked box28422_10_gram17_checked

private def box28422_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram14_right.bind (run row28422Orientation.signs 32 0xb781b7907190b9709720b09792b6b2969276b1a5769297b1ba91b791b091b781b081b971ba51b1a5ba91b781ba51b1a5ba90a190a940b084b471b451b051a097b1a550a354a1ba90a190a940a340a097b084b451b051a940a09750a354a1a091b781b471a190a940b1a571a4a174a074a190719092709740))).map Grid.toRows)
private def box28422_10_gram18_run0 : Option (Grid 12) := box28422_10_gram18_run0Rows.map Grid.ofRows
private theorem box28422_10_gram18_run0_eq : (box28422_10_gram14_right.bind (run row28422Orientation.signs 32 0xb781b7907190b9709720b09792b6b2969276b1a5769297b1ba91b791b091b781b081b971ba51b1a5ba91b781ba51b1a5ba90a190a940b084b471b451b051a097b1a550a354a1ba90a190a940a340a097b084b451b051a940a09750a354a1a091b781b471a190a940b1a571a4a174a074a190719092709740)) = box28422_10_gram18_run0 := by decide +kernel

private def box28422_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram18_run0.bind (run row28422Orientation.signs 28 0xb781b7907190b9709720b09792b6b2969276b1a5769297b1ba91b791b091b781b081b971ba51b1a5ba91b781ba51b1a5ba90a190a940b084))).map Grid.toRows)
private def box28422_10_gram18_run32 : Option (Grid 12) := box28422_10_gram18_run32Rows.map Grid.ofRows
private theorem box28422_10_gram18_run32_eq : (box28422_10_gram18_run0.bind (run row28422Orientation.signs 28 0xb781b7907190b9709720b09792b6b2969276b1a5769297b1ba91b791b091b781b081b971ba51b1a5ba91b781ba51b1a5ba90a190a940b084)) = box28422_10_gram18_run32 := by decide +kernel

private theorem box28422_10_gram18_run : box28422_10_gram14_right.bind (run row28422Orientation.signs 60 0xb781b7907190b9709720b09792b6b2969276b1a5769297b1ba91b791b091b781b081b971ba51b1a5ba91b781ba51b1a5ba90a190a940b084b471b451b051a097b1a550a354a1ba90a190a940a340a097b084b451b051a940a09750a354a1a091b781b471a190a940b1a571a4a174a074a190719092709740) = box28422_10_gram18_run32 :=
  run_from_eq row28422Orientation.signs 32 28 0xb781b7907190b9709720b09792b6b2969276b1a5769297b1ba91b791b091b781b081b971ba51b1a5ba91b781ba51b1a5ba90a190a940b084b471b451b051a097b1a550a354a1ba90a190a940a340a097b084b451b051a940a09750a354a1a091b781b471a190a940b1a571a4a174a074a190719092709740 box28422_10_gram18_run0_eq (box28422_10_gram18_run32_eq)

def box28422_10_gram18 : Tree 12 := .close 60 0xb781b7907190b9709720b09792b6b2969276b1a5769297b1ba91b791b091b781b081b971ba51b1a5ba91b781ba51b1a5ba90a190a940b084b471b451b051a097b1a550a354a1ba90a190a940a340a097b084b451b051a940a09750a354a1a091b781b471a190a940b1a571a4a174a074a190719092709740
private theorem box28422_10_gram18_checked : box28422_10_gram18.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box28422_10_gram18_run (by decide +kernel)

def box28422_10_gram14 : Tree 12 := .split 12 0x75a4549195a3a940a097a940a09797817190a97497817190 4 7 (-136523116431638) box28422_10_gram15 box28422_10_gram18
private theorem box28422_10_gram14_checked : box28422_10_gram14.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box28422_10_gram14_run box28422_10_gram14_left_eq box28422_10_gram14_right_eq box28422_10_gram15_checked box28422_10_gram18_checked

private def box28422_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram13_right.bind (run row28422Orientation.signs 11 0x42312173719042302130978182703270734071307320))).map Grid.toRows)
private def box28422_10_gram19_run0 : Option (Grid 12) := box28422_10_gram19_run0Rows.map Grid.ofRows
private theorem box28422_10_gram19_run0_eq : (box28422_10_gram13_right.bind (run row28422Orientation.signs 11 0x42312173719042302130978182703270734071307320)) = box28422_10_gram19_run0 := by decide +kernel

private theorem box28422_10_gram19_run : box28422_10_gram13_right.bind (run row28422Orientation.signs 11 0x42312173719042302130978182703270734071307320) = box28422_10_gram19_run0 :=
  box28422_10_gram19_run0_eq

private def box28422_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram19_run0 0 0 4 7 (-136523116431638) false).map Grid.toRows)
private def box28422_10_gram19_left : Option (Grid 12) := box28422_10_gram19_leftRows.map Grid.ofRows
private theorem box28422_10_gram19_left_eq : splitChild? row28422Orientation.signs box28422_10_gram19_run0 0 0 4 7 (-136523116431638) false = box28422_10_gram19_left := by decide +kernel

private def box28422_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram19_run0 0 0 4 7 (-136523116431638) true).map Grid.toRows)
private def box28422_10_gram19_right : Option (Grid 12) := box28422_10_gram19_rightRows.map Grid.ofRows
private theorem box28422_10_gram19_right_eq : splitChild? row28422Orientation.signs box28422_10_gram19_run0 0 0 4 7 (-136523116431638) true = box28422_10_gram19_right := by decide +kernel

private def box28422_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram19_left.bind (run row28422Orientation.signs 1 0x3074))).map Grid.toRows)
private def box28422_10_gram20_run0 : Option (Grid 12) := box28422_10_gram20_run0Rows.map Grid.ofRows
private theorem box28422_10_gram20_run0_eq : (box28422_10_gram19_left.bind (run row28422Orientation.signs 1 0x3074)) = box28422_10_gram20_run0 := by decide +kernel

private theorem box28422_10_gram20_run : box28422_10_gram19_left.bind (run row28422Orientation.signs 1 0x3074) = box28422_10_gram20_run0 :=
  box28422_10_gram20_run0_eq

def box28422_10_gram20 : Tree 12 := .close 1 0x3074
private theorem box28422_10_gram20_checked : box28422_10_gram20.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box28422_10_gram20_run (by decide +kernel)

private def box28422_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram19_right.bind (run row28422Orientation.signs 12 0x52a392838271619052a775a4a194549195a3a273a974a274))).map Grid.toRows)
private def box28422_10_gram21_run0 : Option (Grid 12) := box28422_10_gram21_run0Rows.map Grid.ofRows
private theorem box28422_10_gram21_run0_eq : (box28422_10_gram19_right.bind (run row28422Orientation.signs 12 0x52a392838271619052a775a4a194549195a3a273a974a274)) = box28422_10_gram21_run0 := by decide +kernel

private theorem box28422_10_gram21_run : box28422_10_gram19_right.bind (run row28422Orientation.signs 12 0x52a392838271619052a775a4a194549195a3a273a974a274) = box28422_10_gram21_run0 :=
  box28422_10_gram21_run0_eq

private def box28422_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram21_run0 0 0 0 7 (196386305661616) false).map Grid.toRows)
private def box28422_10_gram21_left : Option (Grid 12) := box28422_10_gram21_leftRows.map Grid.ofRows
private theorem box28422_10_gram21_left_eq : splitChild? row28422Orientation.signs box28422_10_gram21_run0 0 0 0 7 (196386305661616) false = box28422_10_gram21_left := by decide +kernel

private def box28422_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram21_run0 0 0 0 7 (196386305661616) true).map Grid.toRows)
private def box28422_10_gram21_right : Option (Grid 12) := box28422_10_gram21_rightRows.map Grid.ofRows
private theorem box28422_10_gram21_right_eq : splitChild? row28422Orientation.signs box28422_10_gram21_run0 0 0 0 7 (196386305661616) true = box28422_10_gram21_right := by decide +kernel

private def box28422_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram21_left.bind (run row28422Orientation.signs 32 0xb1a5ba90b0616197b1a5ba90b084607276326371b4516197b1a5ba90b0847632b4716371b4516197b1a576326371ba906197b0847642b45164906097b1a560727642ba90649064a9b084b451b051a690a940a697a07476926072549150919571b471a9402130a097b1a5a974a17475a38493928380737692753298717190927082704270327097407340))).map Grid.toRows)
private def box28422_10_gram22_run0 : Option (Grid 12) := box28422_10_gram22_run0Rows.map Grid.ofRows
private theorem box28422_10_gram22_run0_eq : (box28422_10_gram21_left.bind (run row28422Orientation.signs 32 0xb1a5ba90b0616197b1a5ba90b084607276326371b4516197b1a5ba90b0847632b4716371b4516197b1a576326371ba906197b0847642b45164906097b1a560727642ba90649064a9b084b451b051a690a940a697a07476926072549150919571b471a9402130a097b1a5a974a17475a38493928380737692753298717190927082704270327097407340)) = box28422_10_gram22_run0 := by decide +kernel

private def box28422_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram22_run0.bind (run row28422Orientation.signs 32 0xb1a5ba90b0616197b1a5ba90b084607276326371b4516197b1a5ba90b0847632b4716371b4516197b1a576326371ba906197b0847642b45164906097b1a560727642ba90649064a9b084))).map Grid.toRows)
private def box28422_10_gram22_run32 : Option (Grid 12) := box28422_10_gram22_run32Rows.map Grid.ofRows
private theorem box28422_10_gram22_run32_eq : (box28422_10_gram22_run0.bind (run row28422Orientation.signs 32 0xb1a5ba90b0616197b1a5ba90b084607276326371b4516197b1a5ba90b0847632b4716371b4516197b1a576326371ba906197b0847642b45164906097b1a560727642ba90649064a9b084)) = box28422_10_gram22_run32 := by decide +kernel

private def box28422_10_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram22_run32.bind (run row28422Orientation.signs 5 0xb1a5ba90b0616197b1a5))).map Grid.toRows)
private def box28422_10_gram22_run64 : Option (Grid 12) := box28422_10_gram22_run64Rows.map Grid.ofRows
private theorem box28422_10_gram22_run64_eq : (box28422_10_gram22_run32.bind (run row28422Orientation.signs 5 0xb1a5ba90b0616197b1a5)) = box28422_10_gram22_run64 := by decide +kernel

private theorem box28422_10_gram22_run : box28422_10_gram21_left.bind (run row28422Orientation.signs 69 0xb1a5ba90b0616197b1a5ba90b084607276326371b4516197b1a5ba90b0847632b4716371b4516197b1a576326371ba906197b0847642b45164906097b1a560727642ba90649064a9b084b451b051a690a940a697a07476926072549150919571b471a9402130a097b1a5a974a17475a38493928380737692753298717190927082704270327097407340) = box28422_10_gram22_run64 :=
  run_from_eq row28422Orientation.signs 32 37 0xb1a5ba90b0616197b1a5ba90b084607276326371b4516197b1a5ba90b0847632b4716371b4516197b1a576326371ba906197b0847642b45164906097b1a560727642ba90649064a9b084b451b051a690a940a697a07476926072549150919571b471a9402130a097b1a5a974a17475a38493928380737692753298717190927082704270327097407340 box28422_10_gram22_run0_eq (run_from_eq row28422Orientation.signs 32 5 0xb1a5ba90b0616197b1a5ba90b084607276326371b4516197b1a5ba90b0847632b4716371b4516197b1a576326371ba906197b0847642b45164906097b1a560727642ba90649064a9b084 box28422_10_gram22_run32_eq (box28422_10_gram22_run64_eq))

private def box28422_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram22_run64 0 0 4 7 (-126325907460575) false).map Grid.toRows)
private def box28422_10_gram22_left : Option (Grid 12) := box28422_10_gram22_leftRows.map Grid.ofRows
private theorem box28422_10_gram22_left_eq : splitChild? row28422Orientation.signs box28422_10_gram22_run64 0 0 4 7 (-126325907460575) false = box28422_10_gram22_left := by decide +kernel

private def box28422_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_10_gram22_run64 0 0 4 7 (-126325907460575) true).map Grid.toRows)
private def box28422_10_gram22_right : Option (Grid 12) := box28422_10_gram22_rightRows.map Grid.ofRows
private theorem box28422_10_gram22_right_eq : splitChild? row28422Orientation.signs box28422_10_gram22_run64 0 0 4 7 (-126325907460575) true = box28422_10_gram22_right := by decide +kernel

private def box28422_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram22_left.bind (run row28422Orientation.signs 32 0x21b5b28452a384935263b462b16298b1b981b481b281537182715261b451649021304210321063a960a998a76197b296a6b5b1a575a38193928382736072763265715471637153718271b9a092a0ba90a190a94021306197b084a074807475a3a8938493a273217376329871b47163715371b45142703270974073407140))).map Grid.toRows)
private def box28422_10_gram23_run0 : Option (Grid 12) := box28422_10_gram23_run0Rows.map Grid.ofRows
private theorem box28422_10_gram23_run0_eq : (box28422_10_gram22_left.bind (run row28422Orientation.signs 32 0x21b5b28452a384935263b462b16298b1b981b481b281537182715261b451649021304210321063a960a998a76197b296a6b5b1a575a38193928382736072763265715471637153718271b9a092a0ba90a190a94021306197b084a074807475a3a8938493a273217376329871b47163715371b45142703270974073407140)) = box28422_10_gram23_run0 := by decide +kernel

private def box28422_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram23_run0.bind (run row28422Orientation.signs 31 0x21b5b28452a384935263b462b16298b1b981b481b281537182715261b451649021304210321063a960a998a76197b296a6b5b1a575a38193928382736072))).map Grid.toRows)
private def box28422_10_gram23_run32 : Option (Grid 12) := box28422_10_gram23_run32Rows.map Grid.ofRows
private theorem box28422_10_gram23_run32_eq : (box28422_10_gram23_run0.bind (run row28422Orientation.signs 31 0x21b5b28452a384935263b462b16298b1b981b481b281537182715261b451649021304210321063a960a998a76197b296a6b5b1a575a38193928382736072)) = box28422_10_gram23_run32 := by decide +kernel

private theorem box28422_10_gram23_run : box28422_10_gram22_left.bind (run row28422Orientation.signs 63 0x21b5b28452a384935263b462b16298b1b981b481b281537182715261b451649021304210321063a960a998a76197b296a6b5b1a575a38193928382736072763265715471637153718271b9a092a0ba90a190a94021306197b084a074807475a3a8938493a273217376329871b47163715371b45142703270974073407140) = box28422_10_gram23_run32 :=
  run_from_eq row28422Orientation.signs 32 31 0x21b5b28452a384935263b462b16298b1b981b481b281537182715261b451649021304210321063a960a998a76197b296a6b5b1a575a38193928382736072763265715471637153718271b9a092a0ba90a190a94021306197b084a074807475a3a8938493a273217376329871b47163715371b45142703270974073407140 box28422_10_gram23_run0_eq (box28422_10_gram23_run32_eq)

def box28422_10_gram23 : Tree 12 := .close 63 0x21b5b28452a384935263b462b16298b1b981b481b281537182715261b451649021304210321063a960a998a76197b296a6b5b1a575a38193928382736072763265715471637153718271b9a092a0ba90a190a94021306197b084a074807475a3a8938493a273217376329871b47163715371b45142703270974073407140
private theorem box28422_10_gram23_checked : box28422_10_gram23.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box28422_10_gram23_run (by decide +kernel)

private def box28422_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram22_right.bind (run row28422Orientation.signs 32 0xa1b5ba65a16565a3a6535321ba90a69063a9619721b6b29652969276b1a565a352a3a2736072b06276325261b061a651ba90a690a190a940a3406597639761976097a0746072764295719270427097407140))).map Grid.toRows)
private def box28422_10_gram24_run0 : Option (Grid 12) := box28422_10_gram24_run0Rows.map Grid.ofRows
private theorem box28422_10_gram24_run0_eq : (box28422_10_gram22_right.bind (run row28422Orientation.signs 32 0xa1b5ba65a16565a3a6535321ba90a69063a9619721b6b29652969276b1a565a352a3a2736072b06276325261b061a651ba90a690a190a940a3406597639761976097a0746072764295719270427097407140)) = box28422_10_gram24_run0 := by decide +kernel

private def box28422_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram24_run0.bind (run row28422Orientation.signs 9 0xa1b5ba65a16565a3a6535321ba90a69063a9))).map Grid.toRows)
private def box28422_10_gram24_run32 : Option (Grid 12) := box28422_10_gram24_run32Rows.map Grid.ofRows
private theorem box28422_10_gram24_run32_eq : (box28422_10_gram24_run0.bind (run row28422Orientation.signs 9 0xa1b5ba65a16565a3a6535321ba90a69063a9)) = box28422_10_gram24_run32 := by decide +kernel

private theorem box28422_10_gram24_run : box28422_10_gram22_right.bind (run row28422Orientation.signs 41 0xa1b5ba65a16565a3a6535321ba90a69063a9619721b6b29652969276b1a565a352a3a2736072b06276325261b061a651ba90a690a190a940a3406597639761976097a0746072764295719270427097407140) = box28422_10_gram24_run32 :=
  run_from_eq row28422Orientation.signs 32 9 0xa1b5ba65a16565a3a6535321ba90a69063a9619721b6b29652969276b1a565a352a3a2736072b06276325261b061a651ba90a690a190a940a3406597639761976097a0746072764295719270427097407140 box28422_10_gram24_run0_eq (box28422_10_gram24_run32_eq)

def box28422_10_gram24 : Tree 12 := .close 41 0xa1b5ba65a16565a3a6535321ba90a69063a9619721b6b29652969276b1a565a352a3a2736072b06276325261b061a651ba90a690a190a940a3406597639761976097a0746072764295719270427097407140
private theorem box28422_10_gram24_checked : box28422_10_gram24.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box28422_10_gram24_run (by decide +kernel)

def box28422_10_gram22 : Tree 12 := .split 69 0xb1a5ba90b0616197b1a5ba90b084607276326371b4516197b1a5ba90b0847632b4716371b4516197b1a576326371ba906197b0847642b45164906097b1a560727642ba90649064a9b084b451b051a690a940a697a07476926072549150919571b471a9402130a097b1a5a974a17475a38493928380737692753298717190927082704270327097407340 4 7 (-126325907460575) box28422_10_gram23 box28422_10_gram24
private theorem box28422_10_gram22_checked : box28422_10_gram22.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box28422_10_gram22_run box28422_10_gram22_left_eq box28422_10_gram22_right_eq box28422_10_gram23_checked box28422_10_gram24_checked

private def box28422_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram21_right.bind (run row28422Orientation.signs 32 0x7240421021b8b296b1a5b9839283987382732173b352b26152615321ba90a190a94097407340213032106197a097b1a5b08452a38073b0627632b4327132703263715261ba90a190a94021309210421032106197a0976097b0842173b0627632b4324281b47163717190a940713021306197a0976097a974a074807484939873a27397437143769292718271973132709740734071307320))).map Grid.toRows)
private def box28422_10_gram25_run0 : Option (Grid 12) := box28422_10_gram25_run0Rows.map Grid.ofRows
private theorem box28422_10_gram25_run0_eq : (box28422_10_gram21_right.bind (run row28422Orientation.signs 32 0x7240421021b8b296b1a5b9839283987382732173b352b26152615321ba90a190a94097407340213032106197a097b1a5b08452a38073b0627632b4327132703263715261ba90a190a94021309210421032106197a0976097b0842173b0627632b4324281b47163717190a940713021306197a0976097a974a074807484939873a27397437143769292718271973132709740734071307320)) = box28422_10_gram25_run0 := by decide +kernel

private def box28422_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram25_run0.bind (run row28422Orientation.signs 32 0x7240421021b8b296b1a5b9839283987382732173b352b26152615321ba90a190a94097407340213032106197a097b1a5b08452a38073b0627632b4327132703263715261ba90a190a94021309210421032106197a0976097))).map Grid.toRows)
private def box28422_10_gram25_run32 : Option (Grid 12) := box28422_10_gram25_run32Rows.map Grid.ofRows
private theorem box28422_10_gram25_run32_eq : (box28422_10_gram25_run0.bind (run row28422Orientation.signs 32 0x7240421021b8b296b1a5b9839283987382732173b352b26152615321ba90a190a94097407340213032106197a097b1a5b08452a38073b0627632b4327132703263715261ba90a190a94021309210421032106197a0976097)) = box28422_10_gram25_run32 := by decide +kernel

private def box28422_10_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_10_gram25_run32.bind (run row28422Orientation.signs 12 0x7240421021b8b296b1a5b9839283987382732173b352b261))).map Grid.toRows)
private def box28422_10_gram25_run64 : Option (Grid 12) := box28422_10_gram25_run64Rows.map Grid.ofRows
private theorem box28422_10_gram25_run64_eq : (box28422_10_gram25_run32.bind (run row28422Orientation.signs 12 0x7240421021b8b296b1a5b9839283987382732173b352b261)) = box28422_10_gram25_run64 := by decide +kernel

private theorem box28422_10_gram25_run : box28422_10_gram21_right.bind (run row28422Orientation.signs 76 0x7240421021b8b296b1a5b9839283987382732173b352b26152615321ba90a190a94097407340213032106197a097b1a5b08452a38073b0627632b4327132703263715261ba90a190a94021309210421032106197a0976097b0842173b0627632b4324281b47163717190a940713021306197a0976097a974a074807484939873a27397437143769292718271973132709740734071307320) = box28422_10_gram25_run64 :=
  run_from_eq row28422Orientation.signs 32 44 0x7240421021b8b296b1a5b9839283987382732173b352b26152615321ba90a190a94097407340213032106197a097b1a5b08452a38073b0627632b4327132703263715261ba90a190a94021309210421032106197a0976097b0842173b0627632b4324281b47163717190a940713021306197a0976097a974a074807484939873a27397437143769292718271973132709740734071307320 box28422_10_gram25_run0_eq (run_from_eq row28422Orientation.signs 32 12 0x7240421021b8b296b1a5b9839283987382732173b352b26152615321ba90a190a94097407340213032106197a097b1a5b08452a38073b0627632b4327132703263715261ba90a190a94021309210421032106197a0976097 box28422_10_gram25_run32_eq (box28422_10_gram25_run64_eq))

def box28422_10_gram25 : Tree 12 := .close 76 0x7240421021b8b296b1a5b9839283987382732173b352b26152615321ba90a190a94097407340213032106197a097b1a5b08452a38073b0627632b4327132703263715261ba90a190a94021309210421032106197a0976097b0842173b0627632b4324281b47163717190a940713021306197a0976097a974a074807484939873a27397437143769292718271973132709740734071307320
private theorem box28422_10_gram25_checked : box28422_10_gram25.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box28422_10_gram25_run (by decide +kernel)

def box28422_10_gram21 : Tree 12 := .split 12 0x52a392838271619052a775a4a194549195a3a273a974a274 0 7 (196386305661616) box28422_10_gram22 box28422_10_gram25
private theorem box28422_10_gram21_checked : box28422_10_gram21.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box28422_10_gram21_run box28422_10_gram21_left_eq box28422_10_gram21_right_eq box28422_10_gram22_checked box28422_10_gram25_checked

def box28422_10_gram19 : Tree 12 := .split 11 0x42312173719042302130978182703270734071307320 4 7 (-136523116431638) box28422_10_gram20 box28422_10_gram21
private theorem box28422_10_gram19_checked : box28422_10_gram19.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box28422_10_gram19_run box28422_10_gram19_left_eq box28422_10_gram19_right_eq box28422_10_gram20_checked box28422_10_gram21_checked

def box28422_10_gram13 : Tree 12 := .split 1 0x97a4 0 7 (184920933208458) box28422_10_gram14 box28422_10_gram19
private theorem box28422_10_gram13_checked : box28422_10_gram13.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box28422_10_gram13_run box28422_10_gram13_left_eq box28422_10_gram13_right_eq box28422_10_gram14_checked box28422_10_gram19_checked

def box28422_10_gram11 : Tree 12 := .split 1 0x7184 4 7 (-156917534373763) box28422_10_gram12 box28422_10_gram13
private theorem box28422_10_gram11_checked : box28422_10_gram11.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box28422_10_gram11_run box28422_10_gram11_left_eq box28422_10_gram11_right_eq box28422_10_gram12_checked box28422_10_gram13_checked

def box28422_10_gram7 : Tree 12 := .split 1 0x97a4 0 7 (161990188302143) box28422_10_gram8 box28422_10_gram11
theorem box28422_10_gram7_checked : box28422_10_gram7.checkToFrom row28422Orientation.signs (fun _ => false) box28422_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box28422_10_gram7_run box28422_10_gram7_left_eq box28422_10_gram7_right_eq box28422_10_gram8_checked box28422_10_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
