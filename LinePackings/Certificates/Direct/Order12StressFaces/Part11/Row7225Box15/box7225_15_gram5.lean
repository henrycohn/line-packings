module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box15.Bounds

/-! # Gram checks for row 7225 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box7225_15_gram5_run : box7225_15_gram4_left.bind (run row7225Orientation.signs 0 0x0) = box7225_15_gram4_left :=
  run_from_zero row7225Orientation.signs 0 box7225_15_gram4_left

private def box7225_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram4_left 0 0 3 5 (-74831993377562) false).map Grid.toRows)
private def box7225_15_gram5_left : Option (Grid 12) := box7225_15_gram5_leftRows.map Grid.ofRows
private theorem box7225_15_gram5_left_eq : splitChild? row7225Orientation.signs box7225_15_gram4_left 0 0 3 5 (-74831993377562) false = box7225_15_gram5_left := by decide +kernel

private def box7225_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram4_left 0 0 3 5 (-74831993377562) true).map Grid.toRows)
private def box7225_15_gram5_right : Option (Grid 12) := box7225_15_gram5_rightRows.map Grid.ofRows
private theorem box7225_15_gram5_right_eq : splitChild? row7225Orientation.signs box7225_15_gram4_left 0 0 3 5 (-74831993377562) true = box7225_15_gram5_right := by decide +kernel

private def box7225_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram5_left.bind (run row7225Orientation.signs 3 0x758351835163))).map Grid.toRows)
private def box7225_15_gram6_run0 : Option (Grid 12) := box7225_15_gram6_run0Rows.map Grid.ofRows
private theorem box7225_15_gram6_run0_eq : (box7225_15_gram5_left.bind (run row7225Orientation.signs 3 0x758351835163)) = box7225_15_gram6_run0 := by decide +kernel

private theorem box7225_15_gram6_run : box7225_15_gram5_left.bind (run row7225Orientation.signs 3 0x758351835163) = box7225_15_gram6_run0 :=
  box7225_15_gram6_run0_eq

private def box7225_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram6_run0 0 0 3 10 (-70192286104452) false).map Grid.toRows)
private def box7225_15_gram6_left : Option (Grid 12) := box7225_15_gram6_leftRows.map Grid.ofRows
private theorem box7225_15_gram6_left_eq : splitChild? row7225Orientation.signs box7225_15_gram6_run0 0 0 3 10 (-70192286104452) false = box7225_15_gram6_left := by decide +kernel

private def box7225_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram6_run0 0 0 3 10 (-70192286104452) true).map Grid.toRows)
private def box7225_15_gram6_right : Option (Grid 12) := box7225_15_gram6_rightRows.map Grid.ofRows
private theorem box7225_15_gram6_right_eq : splitChild? row7225Orientation.signs box7225_15_gram6_run0 0 0 3 10 (-70192286104452) true = box7225_15_gram6_right := by decide +kernel

private def box7225_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram6_left.bind (run row7225Orientation.signs 9 0xa37575a37583875353a787a5a38575a3a873))).map Grid.toRows)
private def box7225_15_gram7_run0 : Option (Grid 12) := box7225_15_gram7_run0Rows.map Grid.ofRows
private theorem box7225_15_gram7_run0_eq : (box7225_15_gram6_left.bind (run row7225Orientation.signs 9 0xa37575a37583875353a787a5a38575a3a873)) = box7225_15_gram7_run0 := by decide +kernel

private theorem box7225_15_gram7_run : box7225_15_gram6_left.bind (run row7225Orientation.signs 9 0xa37575a37583875353a787a5a38575a3a873) = box7225_15_gram7_run0 :=
  box7225_15_gram7_run0_eq

def box7225_15_gram7 : Tree 12 := .close 9 0xa37575a37583875353a787a5a38575a3a873
private theorem box7225_15_gram7_checked : box7225_15_gram7.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram7_run (by decide +kernel)

private theorem box7225_15_gram8_run : box7225_15_gram6_right.bind (run row7225Orientation.signs 0 0x0) = box7225_15_gram6_right :=
  run_from_zero row7225Orientation.signs 0 box7225_15_gram6_right

private def box7225_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram6_right 0 0 0 5 (67646912287504) false).map Grid.toRows)
private def box7225_15_gram8_left : Option (Grid 12) := box7225_15_gram8_leftRows.map Grid.ofRows
private theorem box7225_15_gram8_left_eq : splitChild? row7225Orientation.signs box7225_15_gram6_right 0 0 0 5 (67646912287504) false = box7225_15_gram8_left := by decide +kernel

private def box7225_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram6_right 0 0 0 5 (67646912287504) true).map Grid.toRows)
private def box7225_15_gram8_right : Option (Grid 12) := box7225_15_gram8_rightRows.map Grid.ofRows
private theorem box7225_15_gram8_right_eq : splitChild? row7225Orientation.signs box7225_15_gram6_right 0 0 0 5 (67646912287504) true = box7225_15_gram8_right := by decide +kernel

private def box7225_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram8_left.bind (run row7225Orientation.signs 3 0x315051305170))).map Grid.toRows)
private def box7225_15_gram9_run0 : Option (Grid 12) := box7225_15_gram9_run0Rows.map Grid.ofRows
private theorem box7225_15_gram9_run0_eq : (box7225_15_gram8_left.bind (run row7225Orientation.signs 3 0x315051305170)) = box7225_15_gram9_run0 := by decide +kernel

private theorem box7225_15_gram9_run : box7225_15_gram8_left.bind (run row7225Orientation.signs 3 0x315051305170) = box7225_15_gram9_run0 :=
  box7225_15_gram9_run0_eq

def box7225_15_gram9 : Tree 12 := .close 3 0x315051305170
private theorem box7225_15_gram9_checked : box7225_15_gram9.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram9_run (by decide +kernel)

private def box7225_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram8_right.bind (run row7225Orientation.signs 1 0x4051))).map Grid.toRows)
private def box7225_15_gram10_run0 : Option (Grid 12) := box7225_15_gram10_run0Rows.map Grid.ofRows
private theorem box7225_15_gram10_run0_eq : (box7225_15_gram8_right.bind (run row7225Orientation.signs 1 0x4051)) = box7225_15_gram10_run0 := by decide +kernel

private theorem box7225_15_gram10_run : box7225_15_gram8_right.bind (run row7225Orientation.signs 1 0x4051) = box7225_15_gram10_run0 :=
  box7225_15_gram10_run0_eq

private def box7225_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram10_run0 0 0 3 5 (-97309804089542) false).map Grid.toRows)
private def box7225_15_gram10_left : Option (Grid 12) := box7225_15_gram10_leftRows.map Grid.ofRows
private theorem box7225_15_gram10_left_eq : splitChild? row7225Orientation.signs box7225_15_gram10_run0 0 0 3 5 (-97309804089542) false = box7225_15_gram10_left := by decide +kernel

private def box7225_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram10_run0 0 0 3 5 (-97309804089542) true).map Grid.toRows)
private def box7225_15_gram10_right : Option (Grid 12) := box7225_15_gram10_rightRows.map Grid.ofRows
private theorem box7225_15_gram10_right_eq : splitChild? row7225Orientation.signs box7225_15_gram10_run0 0 0 3 5 (-97309804089542) true = box7225_15_gram10_right := by decide +kernel

private def box7225_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram10_left.bind (run row7225Orientation.signs 32 0x406140314310408664b561b5b194918454a354b1b5618461b4514351b541403164b5b165b19454a3b571435165808650b450b58650869165b0658065b194b08454a3b5714351403165808650b450431096b895b854868465b1659165b0656481b57140316580b8706450431095b8b086b165b06554a1b571b0716531843164318031603140314310b165a154a1538153615354a1b571405165314031431096b8b8a7b187b586a1547583a1837183518386735163a85387536453))).map Grid.toRows)
private def box7225_15_gram11_run0 : Option (Grid 12) := box7225_15_gram11_run0Rows.map Grid.ofRows
private theorem box7225_15_gram11_run0_eq : (box7225_15_gram10_left.bind (run row7225Orientation.signs 32 0x406140314310408664b561b5b194918454a354b1b5618461b4514351b541403164b5b165b19454a3b571435165808650b450b58650869165b0658065b194b08454a3b5714351403165808650b450431096b895b854868465b1659165b0656481b57140316580b8706450431095b8b086b165b06554a1b571b0716531843164318031603140314310b165a154a1538153615354a1b571405165314031431096b8b8a7b187b586a1547583a1837183518386735163a85387536453)) = box7225_15_gram11_run0 := by decide +kernel

private def box7225_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram11_run0.bind (run row7225Orientation.signs 32 0x406140314310408664b561b5b194918454a354b1b5618461b4514351b541403164b5b165b19454a3b571435165808650b450b58650869165b0658065b194b08454a3b5714351403165808650b450431096b895b854868465b1659165b0656481b57140316580b8706450431095b8b086b165b06554a1b571b071))).map Grid.toRows)
private def box7225_15_gram11_run32 : Option (Grid 12) := box7225_15_gram11_run32Rows.map Grid.ofRows
private theorem box7225_15_gram11_run32_eq : (box7225_15_gram11_run0.bind (run row7225Orientation.signs 32 0x406140314310408664b561b5b194918454a354b1b5618461b4514351b541403164b5b165b19454a3b571435165808650b450b58650869165b0658065b194b08454a3b5714351403165808650b450431096b895b854868465b1659165b0656481b57140316580b8706450431095b8b086b165b06554a1b571b071)) = box7225_15_gram11_run32 := by decide +kernel

private def box7225_15_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram11_run32.bind (run row7225Orientation.signs 29 0x406140314310408664b561b5b194918454a354b1b5618461b4514351b541403164b5b165b19454a3b571435165808650b450b58650869165b065))).map Grid.toRows)
private def box7225_15_gram11_run64 : Option (Grid 12) := box7225_15_gram11_run64Rows.map Grid.ofRows
private theorem box7225_15_gram11_run64_eq : (box7225_15_gram11_run32.bind (run row7225Orientation.signs 29 0x406140314310408664b561b5b194918454a354b1b5618461b4514351b541403164b5b165b19454a3b571435165808650b450b58650869165b065)) = box7225_15_gram11_run64 := by decide +kernel

private theorem box7225_15_gram11_run : box7225_15_gram10_left.bind (run row7225Orientation.signs 93 0x406140314310408664b561b5b194918454a354b1b5618461b4514351b541403164b5b165b19454a3b571435165808650b450b58650869165b0658065b194b08454a3b5714351403165808650b450431096b895b854868465b1659165b0656481b57140316580b8706450431095b8b086b165b06554a1b571b0716531843164318031603140314310b165a154a1538153615354a1b571405165314031431096b8b8a7b187b586a1547583a1837183518386735163a85387536453) = box7225_15_gram11_run64 :=
  run_from_eq row7225Orientation.signs 32 61 0x406140314310408664b561b5b194918454a354b1b5618461b4514351b541403164b5b165b19454a3b571435165808650b450b58650869165b0658065b194b08454a3b5714351403165808650b450431096b895b854868465b1659165b0656481b57140316580b8706450431095b8b086b165b06554a1b571b0716531843164318031603140314310b165a154a1538153615354a1b571405165314031431096b8b8a7b187b586a1547583a1837183518386735163a85387536453 box7225_15_gram11_run0_eq (run_from_eq row7225Orientation.signs 32 29 0x406140314310408664b561b5b194918454a354b1b5618461b4514351b541403164b5b165b19454a3b571435165808650b450b58650869165b0658065b194b08454a3b5714351403165808650b450431096b895b854868465b1659165b0656481b57140316580b8706450431095b8b086b165b06554a1b571b071 box7225_15_gram11_run32_eq (box7225_15_gram11_run64_eq))

def box7225_15_gram11 : Tree 12 := .close 93 0x406140314310408664b561b5b194918454a354b1b5618461b4514351b541403164b5b165b19454a3b571435165808650b450b58650869165b0658065b194b08454a3b5714351403165808650b450431096b895b854868465b1659165b0656481b57140316580b8706450431095b8b086b165b06554a1b571b0716531843164318031603140314310b165a154a1538153615354a1b571405165314031431096b8b8a7b187b586a1547583a1837183518386735163a85387536453
private theorem box7225_15_gram11_checked : box7225_15_gram11.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram11_run (by decide +kernel)

private def box7225_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram10_right.bind (run row7225Orientation.signs 21 0x326140312130431032103261403121304310321032614031213043103261615340515183815340314310))).map Grid.toRows)
private def box7225_15_gram12_run0 : Option (Grid 12) := box7225_15_gram12_run0Rows.map Grid.ofRows
private theorem box7225_15_gram12_run0_eq : (box7225_15_gram10_right.bind (run row7225Orientation.signs 21 0x326140312130431032103261403121304310321032614031213043103261615340515183815340314310)) = box7225_15_gram12_run0 := by decide +kernel

private theorem box7225_15_gram12_run : box7225_15_gram10_right.bind (run row7225Orientation.signs 21 0x326140312130431032103261403121304310321032614031213043103261615340515183815340314310) = box7225_15_gram12_run0 :=
  box7225_15_gram12_run0_eq

private def box7225_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram12_run0 0 0 3 10 (-50034329029027) false).map Grid.toRows)
private def box7225_15_gram12_left : Option (Grid 12) := box7225_15_gram12_leftRows.map Grid.ofRows
private theorem box7225_15_gram12_left_eq : splitChild? row7225Orientation.signs box7225_15_gram12_run0 0 0 3 10 (-50034329029027) false = box7225_15_gram12_left := by decide +kernel

private def box7225_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram12_run0 0 0 3 10 (-50034329029027) true).map Grid.toRows)
private def box7225_15_gram12_right : Option (Grid 12) := box7225_15_gram12_rightRows.map Grid.ofRows
private theorem box7225_15_gram12_right_eq : splitChild? row7225Orientation.signs box7225_15_gram12_run0 0 0 3 10 (-50034329029027) true = box7225_15_gram12_right := by decide +kernel

private def box7225_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram12_left.bind (run row7225Orientation.signs 32 0xb06565b4b05454a3607354b1b56164514351b54140314321658051702170b4504230321040b754a6b5865186b086508664b5b465b165b194b05464a354a3618370836083867381738073a6538153326143517251405140317421432154a07580658021708750b4506450423042103210b8a791a6a986b586b0865086a085a865806554a36083a063a653756172613261765172514251405164314031432154a065805170217086504210321070838073a063a653b07150717251425140316521758051702170431096b8b8a7b165718370836083a8738673b5738073a16372514051a6314031652175805170213043103210b18787a375a3a673a853a153a05332614031213043103210))).map Grid.toRows)
private def box7225_15_gram13_run0 : Option (Grid 12) := box7225_15_gram13_run0Rows.map Grid.ofRows
private theorem box7225_15_gram13_run0_eq : (box7225_15_gram12_left.bind (run row7225Orientation.signs 32 0xb06565b4b05454a3607354b1b56164514351b54140314321658051702170b4504230321040b754a6b5865186b086508664b5b465b165b194b05464a354a3618370836083867381738073a6538153326143517251405140317421432154a07580658021708750b4506450423042103210b8a791a6a986b586b0865086a085a865806554a36083a063a653756172613261765172514251405164314031432154a065805170217086504210321070838073a063a653b07150717251425140316521758051702170431096b8b8a7b165718370836083a8738673b5738073a16372514051a6314031652175805170213043103210b18787a375a3a673a853a153a05332614031213043103210)) = box7225_15_gram13_run0 := by decide +kernel

private def box7225_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram13_run0.bind (run row7225Orientation.signs 32 0xb06565b4b05454a3607354b1b56164514351b54140314321658051702170b4504230321040b754a6b5865186b086508664b5b465b165b194b05464a354a3618370836083867381738073a6538153326143517251405140317421432154a07580658021708750b4506450423042103210b8a791a6a986b586b0865086a085a865806554a36083a063a653756172613261765172514251405164314031432154a065805170217086504210321070838073a063a653b07150717251425140316521758051702170431096b8))).map Grid.toRows)
private def box7225_15_gram13_run32 : Option (Grid 12) := box7225_15_gram13_run32Rows.map Grid.ofRows
private theorem box7225_15_gram13_run32_eq : (box7225_15_gram13_run0.bind (run row7225Orientation.signs 32 0xb06565b4b05454a3607354b1b56164514351b54140314321658051702170b4504230321040b754a6b5865186b086508664b5b465b165b194b05464a354a3618370836083867381738073a6538153326143517251405140317421432154a07580658021708750b4506450423042103210b8a791a6a986b586b0865086a085a865806554a36083a063a653756172613261765172514251405164314031432154a065805170217086504210321070838073a063a653b07150717251425140316521758051702170431096b8)) = box7225_15_gram13_run32 := by decide +kernel

private def box7225_15_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram13_run32.bind (run row7225Orientation.signs 32 0xb06565b4b05454a3607354b1b56164514351b54140314321658051702170b4504230321040b754a6b5865186b086508664b5b465b165b194b05464a354a3618370836083867381738073a6538153326143517251405140317421432154a07580658021708750b4506450423042103210b8a791a6a986b586b0865086a085a865806554a36083a063a653))).map Grid.toRows)
private def box7225_15_gram13_run64 : Option (Grid 12) := box7225_15_gram13_run64Rows.map Grid.ofRows
private theorem box7225_15_gram13_run64_eq : (box7225_15_gram13_run32.bind (run row7225Orientation.signs 32 0xb06565b4b05454a3607354b1b56164514351b54140314321658051702170b4504230321040b754a6b5865186b086508664b5b465b165b194b05464a354a3618370836083867381738073a6538153326143517251405140317421432154a07580658021708750b4506450423042103210b8a791a6a986b586b0865086a085a865806554a36083a063a653)) = box7225_15_gram13_run64 := by decide +kernel

private def box7225_15_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram13_run64.bind (run row7225Orientation.signs 32 0xb06565b4b05454a3607354b1b56164514351b54140314321658051702170b4504230321040b754a6b5865186b086508664b5b465b165b194b05464a354a3618370836083867381738073))).map Grid.toRows)
private def box7225_15_gram13_run96 : Option (Grid 12) := box7225_15_gram13_run96Rows.map Grid.ofRows
private theorem box7225_15_gram13_run96_eq : (box7225_15_gram13_run64.bind (run row7225Orientation.signs 32 0xb06565b4b05454a3607354b1b56164514351b54140314321658051702170b4504230321040b754a6b5865186b086508664b5b465b165b194b05464a354a3618370836083867381738073)) = box7225_15_gram13_run96 := by decide +kernel

private def box7225_15_gram13_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram13_run96.bind (run row7225Orientation.signs 5 0xb06565b4b05454a36073))).map Grid.toRows)
private def box7225_15_gram13_run128 : Option (Grid 12) := box7225_15_gram13_run128Rows.map Grid.ofRows
private theorem box7225_15_gram13_run128_eq : (box7225_15_gram13_run96.bind (run row7225Orientation.signs 5 0xb06565b4b05454a36073)) = box7225_15_gram13_run128 := by decide +kernel

private theorem box7225_15_gram13_run : box7225_15_gram12_left.bind (run row7225Orientation.signs 133 0xb06565b4b05454a3607354b1b56164514351b54140314321658051702170b4504230321040b754a6b5865186b086508664b5b465b165b194b05464a354a3618370836083867381738073a6538153326143517251405140317421432154a07580658021708750b4506450423042103210b8a791a6a986b586b0865086a085a865806554a36083a063a653756172613261765172514251405164314031432154a065805170217086504210321070838073a063a653b07150717251425140316521758051702170431096b8b8a7b165718370836083a8738673b5738073a16372514051a6314031652175805170213043103210b18787a375a3a673a853a153a05332614031213043103210) = box7225_15_gram13_run128 :=
  run_from_eq row7225Orientation.signs 32 101 0xb06565b4b05454a3607354b1b56164514351b54140314321658051702170b4504230321040b754a6b5865186b086508664b5b465b165b194b05464a354a3618370836083867381738073a6538153326143517251405140317421432154a07580658021708750b4506450423042103210b8a791a6a986b586b0865086a085a865806554a36083a063a653756172613261765172514251405164314031432154a065805170217086504210321070838073a063a653b07150717251425140316521758051702170431096b8b8a7b165718370836083a8738673b5738073a16372514051a6314031652175805170213043103210b18787a375a3a673a853a153a05332614031213043103210 box7225_15_gram13_run0_eq (run_from_eq row7225Orientation.signs 32 69 0xb06565b4b05454a3607354b1b56164514351b54140314321658051702170b4504230321040b754a6b5865186b086508664b5b465b165b194b05464a354a3618370836083867381738073a6538153326143517251405140317421432154a07580658021708750b4506450423042103210b8a791a6a986b586b0865086a085a865806554a36083a063a653756172613261765172514251405164314031432154a065805170217086504210321070838073a063a653b07150717251425140316521758051702170431096b8 box7225_15_gram13_run32_eq (run_from_eq row7225Orientation.signs 32 37 0xb06565b4b05454a3607354b1b56164514351b54140314321658051702170b4504230321040b754a6b5865186b086508664b5b465b165b194b05464a354a3618370836083867381738073a6538153326143517251405140317421432154a07580658021708750b4506450423042103210b8a791a6a986b586b0865086a085a865806554a36083a063a653 box7225_15_gram13_run64_eq (run_from_eq row7225Orientation.signs 32 5 0xb06565b4b05454a3607354b1b56164514351b54140314321658051702170b4504230321040b754a6b5865186b086508664b5b465b165b194b05464a354a3618370836083867381738073 box7225_15_gram13_run96_eq (box7225_15_gram13_run128_eq))))

def box7225_15_gram13 : Tree 12 := .close 133 0xb06565b4b05454a3607354b1b56164514351b54140314321658051702170b4504230321040b754a6b5865186b086508664b5b465b165b194b05464a354a3618370836083867381738073a6538153326143517251405140317421432154a07580658021708750b4506450423042103210b8a791a6a986b586b0865086a085a865806554a36083a063a653756172613261765172514251405164314031432154a065805170217086504210321070838073a063a653b07150717251425140316521758051702170431096b8b8a7b165718370836083a8738673b5738073a16372514051a6314031652175805170213043103210b18787a375a3a673a853a153a05332614031213043103210
private theorem box7225_15_gram13_checked : box7225_15_gram13.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram13_run (by decide +kernel)

private theorem box7225_15_gram14_run : box7225_15_gram12_right.bind (run row7225Orientation.signs 0 0x0) = box7225_15_gram12_right :=
  run_from_zero row7225Orientation.signs 0 box7225_15_gram12_right

private def box7225_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram12_right 0 0 0 5 (86532182454455) false).map Grid.toRows)
private def box7225_15_gram14_left : Option (Grid 12) := box7225_15_gram14_leftRows.map Grid.ofRows
private theorem box7225_15_gram14_left_eq : splitChild? row7225Orientation.signs box7225_15_gram12_right 0 0 0 5 (86532182454455) false = box7225_15_gram14_left := by decide +kernel

private def box7225_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram12_right 0 0 0 5 (86532182454455) true).map Grid.toRows)
private def box7225_15_gram14_right : Option (Grid 12) := box7225_15_gram14_rightRows.map Grid.ofRows
private theorem box7225_15_gram14_right_eq : splitChild? row7225Orientation.signs box7225_15_gram12_right 0 0 0 5 (86532182454455) true = box7225_15_gram14_right := by decide +kernel

private def box7225_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram14_left.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_15_gram15_run0 : Option (Grid 12) := box7225_15_gram15_run0Rows.map Grid.ofRows
private theorem box7225_15_gram15_run0_eq : (box7225_15_gram14_left.bind (run row7225Orientation.signs 1 0x5130)) = box7225_15_gram15_run0 := by decide +kernel

private theorem box7225_15_gram15_run : box7225_15_gram14_left.bind (run row7225Orientation.signs 1 0x5130) = box7225_15_gram15_run0 :=
  box7225_15_gram15_run0_eq

def box7225_15_gram15 : Tree 12 := .close 1 0x5130
private theorem box7225_15_gram15_checked : box7225_15_gram15.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram15_run (by decide +kernel)

private theorem box7225_15_gram16_run : box7225_15_gram14_right.bind (run row7225Orientation.signs 0 0x0) = box7225_15_gram14_right :=
  run_from_zero row7225Orientation.signs 0 box7225_15_gram14_right

private def box7225_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram14_right 0 0 3 5 (-86070898733552) false).map Grid.toRows)
private def box7225_15_gram16_left : Option (Grid 12) := box7225_15_gram16_leftRows.map Grid.ofRows
private theorem box7225_15_gram16_left_eq : splitChild? row7225Orientation.signs box7225_15_gram14_right 0 0 3 5 (-86070898733552) false = box7225_15_gram16_left := by decide +kernel

private def box7225_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram14_right 0 0 3 5 (-86070898733552) true).map Grid.toRows)
private def box7225_15_gram16_right : Option (Grid 12) := box7225_15_gram16_rightRows.map Grid.ofRows
private theorem box7225_15_gram16_right_eq : splitChild? row7225Orientation.signs box7225_15_gram14_right 0 0 3 5 (-86070898733552) true = box7225_15_gram16_right := by decide +kernel

private def box7225_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram16_left.bind (run row7225Orientation.signs 32 0x65b454a3b571b45164514351b541658064b5b1658065b19454a37183b451435165808650b450b5a7b586b086b165916554a354a1ba71b571b071803160316521431096b8b8a7b165a15486a3a653815361534051a631403165212150431095a8b5a7ba87b18787a375a3a18351835163a853))).map Grid.toRows)
private def box7225_15_gram17_run0 : Option (Grid 12) := box7225_15_gram17_run0Rows.map Grid.ofRows
private theorem box7225_15_gram17_run0_eq : (box7225_15_gram16_left.bind (run row7225Orientation.signs 32 0x65b454a3b571b45164514351b541658064b5b1658065b19454a37183b451435165808650b450b5a7b586b086b165916554a354a1ba71b571b071803160316521431096b8b8a7b165a15486a3a653815361534051a631403165212150431095a8b5a7ba87b18787a375a3a18351835163a853)) = box7225_15_gram17_run0 := by decide +kernel

private def box7225_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram17_run0.bind (run row7225Orientation.signs 25 0x65b454a3b571b45164514351b541658064b5b1658065b19454a37183b451435165808650b450b5a7b586b086b165916554a3))).map Grid.toRows)
private def box7225_15_gram17_run32 : Option (Grid 12) := box7225_15_gram17_run32Rows.map Grid.ofRows
private theorem box7225_15_gram17_run32_eq : (box7225_15_gram17_run0.bind (run row7225Orientation.signs 25 0x65b454a3b571b45164514351b541658064b5b1658065b19454a37183b451435165808650b450b5a7b586b086b165916554a3)) = box7225_15_gram17_run32 := by decide +kernel

private theorem box7225_15_gram17_run : box7225_15_gram16_left.bind (run row7225Orientation.signs 57 0x65b454a3b571b45164514351b541658064b5b1658065b19454a37183b451435165808650b450b5a7b586b086b165916554a354a1ba71b571b071803160316521431096b8b8a7b165a15486a3a653815361534051a631403165212150431095a8b5a7ba87b18787a375a3a18351835163a853) = box7225_15_gram17_run32 :=
  run_from_eq row7225Orientation.signs 32 25 0x65b454a3b571b45164514351b541658064b5b1658065b19454a37183b451435165808650b450b5a7b586b086b165916554a354a1ba71b571b071803160316521431096b8b8a7b165a15486a3a653815361534051a631403165212150431095a8b5a7ba87b18787a375a3a18351835163a853 box7225_15_gram17_run0_eq (box7225_15_gram17_run32_eq)

def box7225_15_gram17 : Tree 12 := .close 57 0x65b454a3b571b45164514351b541658064b5b1658065b19454a37183b451435165808650b450b5a7b586b086b165916554a354a1ba71b571b071803160316521431096b8b8a7b165a15486a3a653815361534051a631403165212150431095a8b5a7ba87b18787a375a3a18351835163a853
private theorem box7225_15_gram17_checked : box7225_15_gram17.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram17_run (by decide +kernel)

private def box7225_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram16_right.bind (run row7225Orientation.signs 6 0x835050838053803181535130))).map Grid.toRows)
private def box7225_15_gram18_run0 : Option (Grid 12) := box7225_15_gram18_run0Rows.map Grid.ofRows
private theorem box7225_15_gram18_run0_eq : (box7225_15_gram16_right.bind (run row7225Orientation.signs 6 0x835050838053803181535130)) = box7225_15_gram18_run0 := by decide +kernel

private theorem box7225_15_gram18_run : box7225_15_gram16_right.bind (run row7225Orientation.signs 6 0x835050838053803181535130) = box7225_15_gram18_run0 :=
  box7225_15_gram18_run0_eq

def box7225_15_gram18 : Tree 12 := .close 6 0x835050838053803181535130
private theorem box7225_15_gram18_checked : box7225_15_gram18.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box7225_15_gram18_run (by decide +kernel)

def box7225_15_gram16 : Tree 12 := .split 0 0x0 3 5 (-86070898733552) box7225_15_gram17 box7225_15_gram18
private theorem box7225_15_gram16_checked : box7225_15_gram16.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram16_run box7225_15_gram16_left_eq box7225_15_gram16_right_eq box7225_15_gram17_checked box7225_15_gram18_checked

def box7225_15_gram14 : Tree 12 := .split 0 0x0 0 5 (86532182454455) box7225_15_gram15 box7225_15_gram16
private theorem box7225_15_gram14_checked : box7225_15_gram14.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram14_run box7225_15_gram14_left_eq box7225_15_gram14_right_eq box7225_15_gram15_checked box7225_15_gram16_checked

def box7225_15_gram12 : Tree 12 := .split 21 0x326140312130431032103261403121304310321032614031213043103261615340515183815340314310 3 10 (-50034329029027) box7225_15_gram13 box7225_15_gram14
private theorem box7225_15_gram12_checked : box7225_15_gram12.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram12_run box7225_15_gram12_left_eq box7225_15_gram12_right_eq box7225_15_gram13_checked box7225_15_gram14_checked

def box7225_15_gram10 : Tree 12 := .split 1 0x4051 3 5 (-97309804089542) box7225_15_gram11 box7225_15_gram12
private theorem box7225_15_gram10_checked : box7225_15_gram10.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram10_run box7225_15_gram10_left_eq box7225_15_gram10_right_eq box7225_15_gram11_checked box7225_15_gram12_checked

def box7225_15_gram8 : Tree 12 := .split 0 0x0 0 5 (67646912287504) box7225_15_gram9 box7225_15_gram10
private theorem box7225_15_gram8_checked : box7225_15_gram8.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram8_run box7225_15_gram8_left_eq box7225_15_gram8_right_eq box7225_15_gram9_checked box7225_15_gram10_checked

def box7225_15_gram6 : Tree 12 := .split 3 0x758351835163 3 10 (-70192286104452) box7225_15_gram7 box7225_15_gram8
private theorem box7225_15_gram6_checked : box7225_15_gram6.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box7225_15_gram6_run box7225_15_gram6_left_eq box7225_15_gram6_right_eq box7225_15_gram7_checked box7225_15_gram8_checked

private def box7225_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram5_right.bind (run row7225Orientation.signs 1 0x5183))).map Grid.toRows)
private def box7225_15_gram19_run0 : Option (Grid 12) := box7225_15_gram19_run0Rows.map Grid.ofRows
private theorem box7225_15_gram19_run0_eq : (box7225_15_gram5_right.bind (run row7225Orientation.signs 1 0x5183)) = box7225_15_gram19_run0 := by decide +kernel

private theorem box7225_15_gram19_run : box7225_15_gram5_right.bind (run row7225Orientation.signs 1 0x5183) = box7225_15_gram19_run0 :=
  box7225_15_gram19_run0_eq

private def box7225_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram19_run0 0 0 3 10 (-70192286104452) false).map Grid.toRows)
private def box7225_15_gram19_left : Option (Grid 12) := box7225_15_gram19_leftRows.map Grid.ofRows
private theorem box7225_15_gram19_left_eq : splitChild? row7225Orientation.signs box7225_15_gram19_run0 0 0 3 10 (-70192286104452) false = box7225_15_gram19_left := by decide +kernel

private def box7225_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram19_run0 0 0 3 10 (-70192286104452) true).map Grid.toRows)
private def box7225_15_gram19_right : Option (Grid 12) := box7225_15_gram19_rightRows.map Grid.ofRows
private theorem box7225_15_gram19_right_eq : splitChild? row7225Orientation.signs box7225_15_gram19_run0 0 0 3 10 (-70192286104452) true = box7225_15_gram19_right := by decide +kernel

private def box7225_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram19_left.bind (run row7225Orientation.signs 6 0xa1534031517043a575a351a3))).map Grid.toRows)
private def box7225_15_gram20_run0 : Option (Grid 12) := box7225_15_gram20_run0Rows.map Grid.ofRows
private theorem box7225_15_gram20_run0_eq : (box7225_15_gram19_left.bind (run row7225Orientation.signs 6 0xa1534031517043a575a351a3)) = box7225_15_gram20_run0 := by decide +kernel

private theorem box7225_15_gram20_run : box7225_15_gram19_left.bind (run row7225Orientation.signs 6 0xa1534031517043a575a351a3) = box7225_15_gram20_run0 :=
  box7225_15_gram20_run0_eq

private def box7225_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram20_run0 0 0 0 5 (68190411696414) false).map Grid.toRows)
private def box7225_15_gram20_left : Option (Grid 12) := box7225_15_gram20_leftRows.map Grid.ofRows
private theorem box7225_15_gram20_left_eq : splitChild? row7225Orientation.signs box7225_15_gram20_run0 0 0 0 5 (68190411696414) false = box7225_15_gram20_left := by decide +kernel

private def box7225_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram20_run0 0 0 0 5 (68190411696414) true).map Grid.toRows)
private def box7225_15_gram20_right : Option (Grid 12) := box7225_15_gram20_rightRows.map Grid.ofRows
private theorem box7225_15_gram20_right_eq : splitChild? row7225Orientation.signs box7225_15_gram20_run0 0 0 0 5 (68190411696414) true = box7225_15_gram20_right := by decide +kernel

private def box7225_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram20_left.bind (run row7225Orientation.signs 9 0x508380738753705375a153a1503175805130))).map Grid.toRows)
private def box7225_15_gram21_run0 : Option (Grid 12) := box7225_15_gram21_run0Rows.map Grid.ofRows
private theorem box7225_15_gram21_run0_eq : (box7225_15_gram20_left.bind (run row7225Orientation.signs 9 0x508380738753705375a153a1503175805130)) = box7225_15_gram21_run0 := by decide +kernel

private theorem box7225_15_gram21_run : box7225_15_gram20_left.bind (run row7225Orientation.signs 9 0x508380738753705375a153a1503175805130) = box7225_15_gram21_run0 :=
  box7225_15_gram21_run0_eq

def box7225_15_gram21 : Tree 12 := .close 9 0x508380738753705375a153a1503175805130
private theorem box7225_15_gram21_checked : box7225_15_gram21.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram21_run (by decide +kernel)

private def box7225_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram20_right.bind (run row7225Orientation.signs 32 0x75808750751051838073706387536052534150315130431075a3518365734051534140315130431075a3518340515341403151304310518353414031431040314310405151305120))).map Grid.toRows)
private def box7225_15_gram22_run0 : Option (Grid 12) := box7225_15_gram22_run0Rows.map Grid.ofRows
private theorem box7225_15_gram22_run0_eq : (box7225_15_gram20_right.bind (run row7225Orientation.signs 32 0x75808750751051838073706387536052534150315130431075a3518365734051534140315130431075a3518340515341403151304310518353414031431040314310405151305120)) = box7225_15_gram22_run0 := by decide +kernel

private def box7225_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram22_run0.bind (run row7225Orientation.signs 4 0x7580875075105183))).map Grid.toRows)
private def box7225_15_gram22_run32 : Option (Grid 12) := box7225_15_gram22_run32Rows.map Grid.ofRows
private theorem box7225_15_gram22_run32_eq : (box7225_15_gram22_run0.bind (run row7225Orientation.signs 4 0x7580875075105183)) = box7225_15_gram22_run32 := by decide +kernel

private theorem box7225_15_gram22_run : box7225_15_gram20_right.bind (run row7225Orientation.signs 36 0x75808750751051838073706387536052534150315130431075a3518365734051534140315130431075a3518340515341403151304310518353414031431040314310405151305120) = box7225_15_gram22_run32 :=
  run_from_eq row7225Orientation.signs 32 4 0x75808750751051838073706387536052534150315130431075a3518365734051534140315130431075a3518340515341403151304310518353414031431040314310405151305120 box7225_15_gram22_run0_eq (box7225_15_gram22_run32_eq)

def box7225_15_gram22 : Tree 12 := .close 36 0x75808750751051838073706387536052534150315130431075a3518365734051534140315130431075a3518340515341403151304310518353414031431040314310405151305120
private theorem box7225_15_gram22_checked : box7225_15_gram22.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box7225_15_gram22_run (by decide +kernel)

def box7225_15_gram20 : Tree 12 := .split 6 0xa1534031517043a575a351a3 0 5 (68190411696414) box7225_15_gram21 box7225_15_gram22
private theorem box7225_15_gram20_checked : box7225_15_gram20.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box7225_15_gram20_run box7225_15_gram20_left_eq box7225_15_gram20_right_eq box7225_15_gram21_checked box7225_15_gram22_checked

private theorem box7225_15_gram23_run : box7225_15_gram19_right.bind (run row7225Orientation.signs 0 0x0) = box7225_15_gram19_right :=
  run_from_zero row7225Orientation.signs 0 box7225_15_gram19_right

private def box7225_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram19_right 0 0 0 5 (67646912287504) false).map Grid.toRows)
private def box7225_15_gram23_left : Option (Grid 12) := box7225_15_gram23_leftRows.map Grid.ofRows
private theorem box7225_15_gram23_left_eq : splitChild? row7225Orientation.signs box7225_15_gram19_right 0 0 0 5 (67646912287504) false = box7225_15_gram23_left := by decide +kernel

private def box7225_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram19_right 0 0 0 5 (67646912287504) true).map Grid.toRows)
private def box7225_15_gram23_right : Option (Grid 12) := box7225_15_gram23_rightRows.map Grid.ofRows
private theorem box7225_15_gram23_right_eq : splitChild? row7225Orientation.signs box7225_15_gram19_right 0 0 0 5 (67646912287504) true = box7225_15_gram23_right := by decide +kernel

private def box7225_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram23_left.bind (run row7225Orientation.signs 11 0x42314350543021305410431032a5a251425140515130))).map Grid.toRows)
private def box7225_15_gram24_run0 : Option (Grid 12) := box7225_15_gram24_run0Rows.map Grid.ofRows
private theorem box7225_15_gram24_run0_eq : (box7225_15_gram23_left.bind (run row7225Orientation.signs 11 0x42314350543021305410431032a5a251425140515130)) = box7225_15_gram24_run0 := by decide +kernel

private theorem box7225_15_gram24_run : box7225_15_gram23_left.bind (run row7225Orientation.signs 11 0x42314350543021305410431032a5a251425140515130) = box7225_15_gram24_run0 :=
  box7225_15_gram24_run0_eq

def box7225_15_gram24 : Tree 12 := .close 11 0x42314350543021305410431032a5a251425140515130
private theorem box7225_15_gram24_checked : box7225_15_gram24.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram24_run (by decide +kernel)

private theorem box7225_15_gram25_run : box7225_15_gram23_right.bind (run row7225Orientation.signs 0 0x0) = box7225_15_gram23_right :=
  run_from_zero row7225Orientation.signs 0 box7225_15_gram23_right

private def box7225_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram23_right 0 0 3 5 (-52354182665582) false).map Grid.toRows)
private def box7225_15_gram25_left : Option (Grid 12) := box7225_15_gram25_leftRows.map Grid.ofRows
private theorem box7225_15_gram25_left_eq : splitChild? row7225Orientation.signs box7225_15_gram23_right 0 0 3 5 (-52354182665582) false = box7225_15_gram25_left := by decide +kernel

private def box7225_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram23_right 0 0 3 5 (-52354182665582) true).map Grid.toRows)
private def box7225_15_gram25_right : Option (Grid 12) := box7225_15_gram25_rightRows.map Grid.ofRows
private theorem box7225_15_gram25_right_eq : splitChild? row7225Orientation.signs box7225_15_gram23_right 0 0 3 5 (-52354182665582) true = box7225_15_gram25_right := by decide +kernel

private def box7225_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram25_left.bind (run row7225Orientation.signs 11 0x10838153805353415130431040515031513051835163))).map Grid.toRows)
private def box7225_15_gram26_run0 : Option (Grid 12) := box7225_15_gram26_run0Rows.map Grid.ofRows
private theorem box7225_15_gram26_run0_eq : (box7225_15_gram25_left.bind (run row7225Orientation.signs 11 0x10838153805353415130431040515031513051835163)) = box7225_15_gram26_run0 := by decide +kernel

private theorem box7225_15_gram26_run : box7225_15_gram25_left.bind (run row7225Orientation.signs 11 0x10838153805353415130431040515031513051835163) = box7225_15_gram26_run0 :=
  box7225_15_gram26_run0_eq

def box7225_15_gram26 : Tree 12 := .close 11 0x10838153805353415130431040515031513051835163
private theorem box7225_15_gram26_checked : box7225_15_gram26.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram26_run (by decide +kernel)

private def box7225_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram25_right.bind (run row7225Orientation.signs 4 0x5341431040515130))).map Grid.toRows)
private def box7225_15_gram27_run0 : Option (Grid 12) := box7225_15_gram27_run0Rows.map Grid.ofRows
private theorem box7225_15_gram27_run0_eq : (box7225_15_gram25_right.bind (run row7225Orientation.signs 4 0x5341431040515130)) = box7225_15_gram27_run0 := by decide +kernel

private theorem box7225_15_gram27_run : box7225_15_gram25_right.bind (run row7225Orientation.signs 4 0x5341431040515130) = box7225_15_gram27_run0 :=
  box7225_15_gram27_run0_eq

def box7225_15_gram27 : Tree 12 := .close 4 0x5341431040515130
private theorem box7225_15_gram27_checked : box7225_15_gram27.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box7225_15_gram27_run (by decide +kernel)

def box7225_15_gram25 : Tree 12 := .split 0 0x0 3 5 (-52354182665582) box7225_15_gram26 box7225_15_gram27
private theorem box7225_15_gram25_checked : box7225_15_gram25.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram25_run box7225_15_gram25_left_eq box7225_15_gram25_right_eq box7225_15_gram26_checked box7225_15_gram27_checked

def box7225_15_gram23 : Tree 12 := .split 0 0x0 0 5 (67646912287504) box7225_15_gram24 box7225_15_gram25
private theorem box7225_15_gram23_checked : box7225_15_gram23.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram23_run box7225_15_gram23_left_eq box7225_15_gram23_right_eq box7225_15_gram24_checked box7225_15_gram25_checked

def box7225_15_gram19 : Tree 12 := .split 1 0x5183 3 10 (-70192286104452) box7225_15_gram20 box7225_15_gram23
private theorem box7225_15_gram19_checked : box7225_15_gram19.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram19_run box7225_15_gram19_left_eq box7225_15_gram19_right_eq box7225_15_gram20_checked box7225_15_gram23_checked

def box7225_15_gram5 : Tree 12 := .split 0 0x0 3 5 (-74831993377562) box7225_15_gram6 box7225_15_gram19
theorem box7225_15_gram5_checked : box7225_15_gram5.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box7225_15_gram5_run box7225_15_gram5_left_eq box7225_15_gram5_right_eq box7225_15_gram6_checked box7225_15_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
