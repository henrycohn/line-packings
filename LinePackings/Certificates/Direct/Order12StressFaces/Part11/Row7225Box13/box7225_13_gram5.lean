module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box13.Bounds

/-! # Gram checks for row 7225 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box7225_13_gram5_run : box7225_13_gram4_left.bind (run row7225Orientation.signs 0 0x0) = box7225_13_gram4_left :=
  run_from_zero row7225Orientation.signs 0 box7225_13_gram4_left

private def box7225_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram4_left 0 0 3 5 (-73001715535640) false).map Grid.toRows)
private def box7225_13_gram5_left : Option (Grid 12) := box7225_13_gram5_leftRows.map Grid.ofRows
private theorem box7225_13_gram5_left_eq : splitChild? row7225Orientation.signs box7225_13_gram4_left 0 0 3 5 (-73001715535640) false = box7225_13_gram5_left := by decide +kernel

private def box7225_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram4_left 0 0 3 5 (-73001715535640) true).map Grid.toRows)
private def box7225_13_gram5_right : Option (Grid 12) := box7225_13_gram5_rightRows.map Grid.ofRows
private theorem box7225_13_gram5_right_eq : splitChild? row7225Orientation.signs box7225_13_gram4_left 0 0 3 5 (-73001715535640) true = box7225_13_gram5_right := by decide +kernel

private def box7225_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram5_left.bind (run row7225Orientation.signs 3 0x758351835163))).map Grid.toRows)
private def box7225_13_gram6_run0 : Option (Grid 12) := box7225_13_gram6_run0Rows.map Grid.ofRows
private theorem box7225_13_gram6_run0_eq : (box7225_13_gram5_left.bind (run row7225Orientation.signs 3 0x758351835163)) = box7225_13_gram6_run0 := by decide +kernel

private theorem box7225_13_gram6_run : box7225_13_gram5_left.bind (run row7225Orientation.signs 3 0x758351835163) = box7225_13_gram6_run0 :=
  box7225_13_gram6_run0_eq

private def box7225_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram6_run0 0 0 3 10 (-69011827155408) false).map Grid.toRows)
private def box7225_13_gram6_left : Option (Grid 12) := box7225_13_gram6_leftRows.map Grid.ofRows
private theorem box7225_13_gram6_left_eq : splitChild? row7225Orientation.signs box7225_13_gram6_run0 0 0 3 10 (-69011827155408) false = box7225_13_gram6_left := by decide +kernel

private def box7225_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram6_run0 0 0 3 10 (-69011827155408) true).map Grid.toRows)
private def box7225_13_gram6_right : Option (Grid 12) := box7225_13_gram6_rightRows.map Grid.ofRows
private theorem box7225_13_gram6_right_eq : splitChild? row7225Orientation.signs box7225_13_gram6_run0 0 0 3 10 (-69011827155408) true = box7225_13_gram6_right := by decide +kernel

private def box7225_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram6_left.bind (run row7225Orientation.signs 10 0x85738753758053a787a5a38587a375a3a873a853))).map Grid.toRows)
private def box7225_13_gram7_run0 : Option (Grid 12) := box7225_13_gram7_run0Rows.map Grid.ofRows
private theorem box7225_13_gram7_run0_eq : (box7225_13_gram6_left.bind (run row7225Orientation.signs 10 0x85738753758053a787a5a38587a375a3a873a853)) = box7225_13_gram7_run0 := by decide +kernel

private theorem box7225_13_gram7_run : box7225_13_gram6_left.bind (run row7225Orientation.signs 10 0x85738753758053a787a5a38587a375a3a873a853) = box7225_13_gram7_run0 :=
  box7225_13_gram7_run0_eq

def box7225_13_gram7 : Tree 12 := .close 10 0x85738753758053a787a5a38587a375a3a873a853
private theorem box7225_13_gram7_checked : box7225_13_gram7.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram7_run (by decide +kernel)

private theorem box7225_13_gram8_run : box7225_13_gram6_right.bind (run row7225Orientation.signs 0 0x0) = box7225_13_gram6_right :=
  run_from_zero row7225Orientation.signs 0 box7225_13_gram6_right

private def box7225_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram6_right 0 0 0 5 (65658030672753) false).map Grid.toRows)
private def box7225_13_gram8_left : Option (Grid 12) := box7225_13_gram8_leftRows.map Grid.ofRows
private theorem box7225_13_gram8_left_eq : splitChild? row7225Orientation.signs box7225_13_gram6_right 0 0 0 5 (65658030672753) false = box7225_13_gram8_left := by decide +kernel

private def box7225_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram6_right 0 0 0 5 (65658030672753) true).map Grid.toRows)
private def box7225_13_gram8_right : Option (Grid 12) := box7225_13_gram8_rightRows.map Grid.ofRows
private theorem box7225_13_gram8_right_eq : splitChild? row7225Orientation.signs box7225_13_gram6_right 0 0 0 5 (65658030672753) true = box7225_13_gram8_right := by decide +kernel

private def box7225_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram8_left.bind (run row7225Orientation.signs 5 0x51305310518351705310))).map Grid.toRows)
private def box7225_13_gram9_run0 : Option (Grid 12) := box7225_13_gram9_run0Rows.map Grid.ofRows
private theorem box7225_13_gram9_run0_eq : (box7225_13_gram8_left.bind (run row7225Orientation.signs 5 0x51305310518351705310)) = box7225_13_gram9_run0 := by decide +kernel

private theorem box7225_13_gram9_run : box7225_13_gram8_left.bind (run row7225Orientation.signs 5 0x51305310518351705310) = box7225_13_gram9_run0 :=
  box7225_13_gram9_run0_eq

def box7225_13_gram9 : Tree 12 := .close 5 0x51305310518351705310
private theorem box7225_13_gram9_checked : box7225_13_gram9.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram9_run (by decide +kernel)

private theorem box7225_13_gram10_run : box7225_13_gram8_right.bind (run row7225Orientation.signs 0 0x0) = box7225_13_gram8_right :=
  run_from_zero row7225Orientation.signs 0 box7225_13_gram8_right

private def box7225_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram8_right 0 0 3 5 (-95661427252296) false).map Grid.toRows)
private def box7225_13_gram10_left : Option (Grid 12) := box7225_13_gram10_leftRows.map Grid.ofRows
private theorem box7225_13_gram10_left_eq : splitChild? row7225Orientation.signs box7225_13_gram8_right 0 0 3 5 (-95661427252296) false = box7225_13_gram10_left := by decide +kernel

private def box7225_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram8_right 0 0 3 5 (-95661427252296) true).map Grid.toRows)
private def box7225_13_gram10_right : Option (Grid 12) := box7225_13_gram10_rightRows.map Grid.ofRows
private theorem box7225_13_gram10_right_eq : splitChild? row7225Orientation.signs box7225_13_gram8_right 0 0 3 5 (-95661427252296) true = box7225_13_gram10_right := by decide +kernel

private def box7225_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram10_left.bind (run row7225Orientation.signs 32 0xb15454a354b1b561b4514351b5416580b1658065b19454a3615343516580b45054a6b58654865186b08650869165816580656083a6536481b571405140316580b8708650431096b895b85086b165b06580658653b571643140316580b8704310b086b165b065b571b071653184318031603140314310b165815361534051a6316531b8a7b5a7b187b5867583a1837183518386735163a85387536453))).map Grid.toRows)
private def box7225_13_gram11_run0 : Option (Grid 12) := box7225_13_gram11_run0Rows.map Grid.ofRows
private theorem box7225_13_gram11_run0_eq : (box7225_13_gram10_left.bind (run row7225Orientation.signs 32 0xb15454a354b1b561b4514351b5416580b1658065b19454a3615343516580b45054a6b58654865186b08650869165816580656083a6536481b571405140316580b8708650431096b895b85086b165b06580658653b571643140316580b8704310b086b165b065b571b071653184318031603140314310b165815361534051a6316531b8a7b5a7b187b5867583a1837183518386735163a85387536453)) = box7225_13_gram11_run0 := by decide +kernel

private def box7225_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram11_run0.bind (run row7225Orientation.signs 32 0xb15454a354b1b561b4514351b5416580b1658065b19454a3615343516580b45054a6b58654865186b08650869165816580656083a6536481b571405140316580b8708650431096b895b85086b165b06580658653b571643140316580))).map Grid.toRows)
private def box7225_13_gram11_run32 : Option (Grid 12) := box7225_13_gram11_run32Rows.map Grid.ofRows
private theorem box7225_13_gram11_run32_eq : (box7225_13_gram11_run0.bind (run row7225Orientation.signs 32 0xb15454a354b1b561b4514351b5416580b1658065b19454a3615343516580b45054a6b58654865186b08650869165816580656083a6536481b571405140316580b8708650431096b895b85086b165b06580658653b571643140316580)) = box7225_13_gram11_run32 := by decide +kernel

private def box7225_13_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram11_run32.bind (run row7225Orientation.signs 14 0xb15454a354b1b561b4514351b5416580b1658065b19454a361534351))).map Grid.toRows)
private def box7225_13_gram11_run64 : Option (Grid 12) := box7225_13_gram11_run64Rows.map Grid.ofRows
private theorem box7225_13_gram11_run64_eq : (box7225_13_gram11_run32.bind (run row7225Orientation.signs 14 0xb15454a354b1b561b4514351b5416580b1658065b19454a361534351)) = box7225_13_gram11_run64 := by decide +kernel

private theorem box7225_13_gram11_run : box7225_13_gram10_left.bind (run row7225Orientation.signs 78 0xb15454a354b1b561b4514351b5416580b1658065b19454a3615343516580b45054a6b58654865186b08650869165816580656083a6536481b571405140316580b8708650431096b895b85086b165b06580658653b571643140316580b8704310b086b165b065b571b071653184318031603140314310b165815361534051a6316531b8a7b5a7b187b5867583a1837183518386735163a85387536453) = box7225_13_gram11_run64 :=
  run_from_eq row7225Orientation.signs 32 46 0xb15454a354b1b561b4514351b5416580b1658065b19454a3615343516580b45054a6b58654865186b08650869165816580656083a6536481b571405140316580b8708650431096b895b85086b165b06580658653b571643140316580b8704310b086b165b065b571b071653184318031603140314310b165815361534051a6316531b8a7b5a7b187b5867583a1837183518386735163a85387536453 box7225_13_gram11_run0_eq (run_from_eq row7225Orientation.signs 32 14 0xb15454a354b1b561b4514351b5416580b1658065b19454a3615343516580b45054a6b58654865186b08650869165816580656083a6536481b571405140316580b8708650431096b895b85086b165b06580658653b571643140316580 box7225_13_gram11_run32_eq (box7225_13_gram11_run64_eq))

def box7225_13_gram11 : Tree 12 := .close 78 0xb15454a354b1b561b4514351b5416580b1658065b19454a3615343516580b45054a6b58654865186b08650869165816580656083a6536481b571405140316580b8708650431096b895b85086b165b06580658653b571643140316580b8704310b086b165b065b571b071653184318031603140314310b165815361534051a6316531b8a7b5a7b187b5867583a1837183518386735163a85387536453
private theorem box7225_13_gram11_checked : box7225_13_gram11.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram11_run (by decide +kernel)

private def box7225_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram10_right.bind (run row7225Orientation.signs 1 0x5183))).map Grid.toRows)
private def box7225_13_gram12_run0 : Option (Grid 12) := box7225_13_gram12_run0Rows.map Grid.ofRows
private theorem box7225_13_gram12_run0_eq : (box7225_13_gram10_right.bind (run row7225Orientation.signs 1 0x5183)) = box7225_13_gram12_run0 := by decide +kernel

private theorem box7225_13_gram12_run : box7225_13_gram10_right.bind (run row7225Orientation.signs 1 0x5183) = box7225_13_gram12_run0 :=
  box7225_13_gram12_run0_eq

private def box7225_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram12_run0 0 0 3 10 (-48347059628868) false).map Grid.toRows)
private def box7225_13_gram12_left : Option (Grid 12) := box7225_13_gram12_leftRows.map Grid.ofRows
private theorem box7225_13_gram12_left_eq : splitChild? row7225Orientation.signs box7225_13_gram12_run0 0 0 3 10 (-48347059628868) false = box7225_13_gram12_left := by decide +kernel

private def box7225_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram12_run0 0 0 3 10 (-48347059628868) true).map Grid.toRows)
private def box7225_13_gram12_right : Option (Grid 12) := box7225_13_gram12_rightRows.map Grid.ofRows
private theorem box7225_13_gram12_right_eq : splitChild? row7225Orientation.signs box7225_13_gram12_run0 0 0 3 10 (-48347059628868) true = box7225_13_gram12_right := by decide +kernel

private def box7225_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram12_left.bind (run row7225Orientation.signs 21 0x50a7a0865086a085a8657083a063a653758065806083a8738673807350316521517087a375a3a673a853))).map Grid.toRows)
private def box7225_13_gram13_run0 : Option (Grid 12) := box7225_13_gram13_run0Rows.map Grid.ofRows
private theorem box7225_13_gram13_run0_eq : (box7225_13_gram12_left.bind (run row7225Orientation.signs 21 0x50a7a0865086a085a8657083a063a653758065806083a8738673807350316521517087a375a3a673a853)) = box7225_13_gram13_run0 := by decide +kernel

private theorem box7225_13_gram13_run : box7225_13_gram12_left.bind (run row7225Orientation.signs 21 0x50a7a0865086a085a8657083a063a653758065806083a8738673807350316521517087a375a3a673a853) = box7225_13_gram13_run0 :=
  box7225_13_gram13_run0_eq

def box7225_13_gram13 : Tree 12 := .close 21 0x50a7a0865086a085a8657083a063a653758065806083a8738673807350316521517087a375a3a673a853
private theorem box7225_13_gram13_checked : box7225_13_gram13.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram13_run (by decide +kernel)

private def box7225_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram12_right.bind (run row7225Orientation.signs 4 0x54a1a154a183a853))).map Grid.toRows)
private def box7225_13_gram14_run0 : Option (Grid 12) := box7225_13_gram14_run0Rows.map Grid.ofRows
private theorem box7225_13_gram14_run0_eq : (box7225_13_gram12_right.bind (run row7225Orientation.signs 4 0x54a1a154a183a853)) = box7225_13_gram14_run0 := by decide +kernel

private theorem box7225_13_gram14_run : box7225_13_gram12_right.bind (run row7225Orientation.signs 4 0x54a1a154a183a853) = box7225_13_gram14_run0 :=
  box7225_13_gram14_run0_eq

private def box7225_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram14_run0 0 0 0 5 (84645899957966) false).map Grid.toRows)
private def box7225_13_gram14_left : Option (Grid 12) := box7225_13_gram14_leftRows.map Grid.ofRows
private theorem box7225_13_gram14_left_eq : splitChild? row7225Orientation.signs box7225_13_gram14_run0 0 0 0 5 (84645899957966) false = box7225_13_gram14_left := by decide +kernel

private def box7225_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram14_run0 0 0 0 5 (84645899957966) true).map Grid.toRows)
private def box7225_13_gram14_right : Option (Grid 12) := box7225_13_gram14_rightRows.map Grid.ofRows
private theorem box7225_13_gram14_right_eq : splitChild? row7225Orientation.signs box7225_13_gram14_run0 0 0 0 5 (84645899957966) true = box7225_13_gram14_right := by decide +kernel

private def box7225_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram14_left.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_13_gram15_run0 : Option (Grid 12) := box7225_13_gram15_run0Rows.map Grid.ofRows
private theorem box7225_13_gram15_run0_eq : (box7225_13_gram14_left.bind (run row7225Orientation.signs 1 0x5130)) = box7225_13_gram15_run0 := by decide +kernel

private theorem box7225_13_gram15_run : box7225_13_gram14_left.bind (run row7225Orientation.signs 1 0x5130) = box7225_13_gram15_run0 :=
  box7225_13_gram15_run0_eq

def box7225_13_gram15 : Tree 12 := .close 1 0x5130
private theorem box7225_13_gram15_checked : box7225_13_gram15.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram15_run (by decide +kernel)

private theorem box7225_13_gram16_run : box7225_13_gram14_right.bind (run row7225Orientation.signs 0 0x0) = box7225_13_gram14_right :=
  run_from_zero row7225Orientation.signs 0 box7225_13_gram14_right

private def box7225_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram14_right 0 0 3 5 (-84331571393968) false).map Grid.toRows)
private def box7225_13_gram16_left : Option (Grid 12) := box7225_13_gram16_leftRows.map Grid.ofRows
private theorem box7225_13_gram16_left_eq : splitChild? row7225Orientation.signs box7225_13_gram14_right 0 0 3 5 (-84331571393968) false = box7225_13_gram16_left := by decide +kernel

private def box7225_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram14_right 0 0 3 5 (-84331571393968) true).map Grid.toRows)
private def box7225_13_gram16_right : Option (Grid 12) := box7225_13_gram16_rightRows.map Grid.ofRows
private theorem box7225_13_gram16_right_eq : splitChild? row7225Orientation.signs box7225_13_gram14_right 0 0 3 5 (-84331571393968) true = box7225_13_gram16_right := by decide +kernel

private def box7225_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram16_left.bind (run row7225Orientation.signs 32 0xb1a4ba53ba71b451b541b450b5a7b365b165b06554a37563ba71b571b071b35143514031658086504310b586b165806586a3a653615354a1b5714051a6316031652121505130b187a15475a3a18351835163a85381536153))).map Grid.toRows)
private def box7225_13_gram17_run0 : Option (Grid 12) := box7225_13_gram17_run0Rows.map Grid.ofRows
private theorem box7225_13_gram17_run0_eq : (box7225_13_gram16_left.bind (run row7225Orientation.signs 32 0xb1a4ba53ba71b451b541b450b5a7b365b165b06554a37563ba71b571b071b35143514031658086504310b586b165806586a3a653615354a1b5714051a6316031652121505130b187a15475a3a18351835163a85381536153)) = box7225_13_gram17_run0 := by decide +kernel

private def box7225_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram17_run0.bind (run row7225Orientation.signs 12 0xb1a4ba53ba71b451b541b450b5a7b365b165b06554a37563))).map Grid.toRows)
private def box7225_13_gram17_run32 : Option (Grid 12) := box7225_13_gram17_run32Rows.map Grid.ofRows
private theorem box7225_13_gram17_run32_eq : (box7225_13_gram17_run0.bind (run row7225Orientation.signs 12 0xb1a4ba53ba71b451b541b450b5a7b365b165b06554a37563)) = box7225_13_gram17_run32 := by decide +kernel

private theorem box7225_13_gram17_run : box7225_13_gram16_left.bind (run row7225Orientation.signs 44 0xb1a4ba53ba71b451b541b450b5a7b365b165b06554a37563ba71b571b071b35143514031658086504310b586b165806586a3a653615354a1b5714051a6316031652121505130b187a15475a3a18351835163a85381536153) = box7225_13_gram17_run32 :=
  run_from_eq row7225Orientation.signs 32 12 0xb1a4ba53ba71b451b541b450b5a7b365b165b06554a37563ba71b571b071b35143514031658086504310b586b165806586a3a653615354a1b5714051a6316031652121505130b187a15475a3a18351835163a85381536153 box7225_13_gram17_run0_eq (box7225_13_gram17_run32_eq)

def box7225_13_gram17 : Tree 12 := .close 44 0xb1a4ba53ba71b451b541b450b5a7b365b165b06554a37563ba71b571b071b35143514031658086504310b586b165806586a3a653615354a1b5714051a6316031652121505130b187a15475a3a18351835163a85381536153
private theorem box7225_13_gram17_checked : box7225_13_gram17.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram17_run (by decide +kernel)

private def box7225_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram16_right.bind (run row7225Orientation.signs 2 0x31505130))).map Grid.toRows)
private def box7225_13_gram18_run0 : Option (Grid 12) := box7225_13_gram18_run0Rows.map Grid.ofRows
private theorem box7225_13_gram18_run0_eq : (box7225_13_gram16_right.bind (run row7225Orientation.signs 2 0x31505130)) = box7225_13_gram18_run0 := by decide +kernel

private theorem box7225_13_gram18_run : box7225_13_gram16_right.bind (run row7225Orientation.signs 2 0x31505130) = box7225_13_gram18_run0 :=
  box7225_13_gram18_run0_eq

def box7225_13_gram18 : Tree 12 := .close 2 0x31505130
private theorem box7225_13_gram18_checked : box7225_13_gram18.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box7225_13_gram18_run (by decide +kernel)

def box7225_13_gram16 : Tree 12 := .split 0 0x0 3 5 (-84331571393968) box7225_13_gram17 box7225_13_gram18
private theorem box7225_13_gram16_checked : box7225_13_gram16.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram16_run box7225_13_gram16_left_eq box7225_13_gram16_right_eq box7225_13_gram17_checked box7225_13_gram18_checked

def box7225_13_gram14 : Tree 12 := .split 4 0x54a1a154a183a853 0 5 (84645899957966) box7225_13_gram15 box7225_13_gram16
private theorem box7225_13_gram14_checked : box7225_13_gram14.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram14_run box7225_13_gram14_left_eq box7225_13_gram14_right_eq box7225_13_gram15_checked box7225_13_gram16_checked

def box7225_13_gram12 : Tree 12 := .split 1 0x5183 3 10 (-48347059628868) box7225_13_gram13 box7225_13_gram14
private theorem box7225_13_gram12_checked : box7225_13_gram12.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram12_run box7225_13_gram12_left_eq box7225_13_gram12_right_eq box7225_13_gram13_checked box7225_13_gram14_checked

def box7225_13_gram10 : Tree 12 := .split 0 0x0 3 5 (-95661427252296) box7225_13_gram11 box7225_13_gram12
private theorem box7225_13_gram10_checked : box7225_13_gram10.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram10_run box7225_13_gram10_left_eq box7225_13_gram10_right_eq box7225_13_gram11_checked box7225_13_gram12_checked

def box7225_13_gram8 : Tree 12 := .split 0 0x0 0 5 (65658030672753) box7225_13_gram9 box7225_13_gram10
private theorem box7225_13_gram8_checked : box7225_13_gram8.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram8_run box7225_13_gram8_left_eq box7225_13_gram8_right_eq box7225_13_gram9_checked box7225_13_gram10_checked

def box7225_13_gram6 : Tree 12 := .split 3 0x758351835163 3 10 (-69011827155408) box7225_13_gram7 box7225_13_gram8
private theorem box7225_13_gram6_checked : box7225_13_gram6.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box7225_13_gram6_run box7225_13_gram6_left_eq box7225_13_gram6_right_eq box7225_13_gram7_checked box7225_13_gram8_checked

private def box7225_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram5_right.bind (run row7225Orientation.signs 1 0x5183))).map Grid.toRows)
private def box7225_13_gram19_run0 : Option (Grid 12) := box7225_13_gram19_run0Rows.map Grid.ofRows
private theorem box7225_13_gram19_run0_eq : (box7225_13_gram5_right.bind (run row7225Orientation.signs 1 0x5183)) = box7225_13_gram19_run0 := by decide +kernel

private theorem box7225_13_gram19_run : box7225_13_gram5_right.bind (run row7225Orientation.signs 1 0x5183) = box7225_13_gram19_run0 :=
  box7225_13_gram19_run0_eq

private def box7225_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram19_run0 0 0 3 10 (-69011827155408) false).map Grid.toRows)
private def box7225_13_gram19_left : Option (Grid 12) := box7225_13_gram19_leftRows.map Grid.ofRows
private theorem box7225_13_gram19_left_eq : splitChild? row7225Orientation.signs box7225_13_gram19_run0 0 0 3 10 (-69011827155408) false = box7225_13_gram19_left := by decide +kernel

private def box7225_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram19_run0 0 0 3 10 (-69011827155408) true).map Grid.toRows)
private def box7225_13_gram19_right : Option (Grid 12) := box7225_13_gram19_rightRows.map Grid.ofRows
private theorem box7225_13_gram19_right_eq : splitChild? row7225Orientation.signs box7225_13_gram19_run0 0 0 3 10 (-69011827155408) true = box7225_13_gram19_right := by decide +kernel

private def box7225_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram19_left.bind (run row7225Orientation.signs 8 0xa1534031517043a575a351a3a873a673))).map Grid.toRows)
private def box7225_13_gram20_run0 : Option (Grid 12) := box7225_13_gram20_run0Rows.map Grid.ofRows
private theorem box7225_13_gram20_run0_eq : (box7225_13_gram19_left.bind (run row7225Orientation.signs 8 0xa1534031517043a575a351a3a873a673)) = box7225_13_gram20_run0 := by decide +kernel

private theorem box7225_13_gram20_run : box7225_13_gram19_left.bind (run row7225Orientation.signs 8 0xa1534031517043a575a351a3a873a673) = box7225_13_gram20_run0 :=
  box7225_13_gram20_run0_eq

private def box7225_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram20_run0 0 0 0 5 (66431678039098) false).map Grid.toRows)
private def box7225_13_gram20_left : Option (Grid 12) := box7225_13_gram20_leftRows.map Grid.ofRows
private theorem box7225_13_gram20_left_eq : splitChild? row7225Orientation.signs box7225_13_gram20_run0 0 0 0 5 (66431678039098) false = box7225_13_gram20_left := by decide +kernel

private def box7225_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram20_run0 0 0 0 5 (66431678039098) true).map Grid.toRows)
private def box7225_13_gram20_right : Option (Grid 12) := box7225_13_gram20_rightRows.map Grid.ofRows
private theorem box7225_13_gram20_right_eq : splitChild? row7225Orientation.signs box7225_13_gram20_run0 0 0 0 5 (66431678039098) true = box7225_13_gram20_right := by decide +kernel

private def box7225_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram20_left.bind (run row7225Orientation.signs 9 0x80738753705375a153a15031758051305310))).map Grid.toRows)
private def box7225_13_gram21_run0 : Option (Grid 12) := box7225_13_gram21_run0Rows.map Grid.ofRows
private theorem box7225_13_gram21_run0_eq : (box7225_13_gram20_left.bind (run row7225Orientation.signs 9 0x80738753705375a153a15031758051305310)) = box7225_13_gram21_run0 := by decide +kernel

private theorem box7225_13_gram21_run : box7225_13_gram20_left.bind (run row7225Orientation.signs 9 0x80738753705375a153a15031758051305310) = box7225_13_gram21_run0 :=
  box7225_13_gram21_run0_eq

def box7225_13_gram21 : Tree 12 := .close 9 0x80738753705375a153a15031758051305310
private theorem box7225_13_gram21_checked : box7225_13_gram21.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram21_run (by decide +kernel)

private def box7225_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram20_right.bind (run row7225Orientation.signs 27 0x708575837083508380737063875360826052534150315130431082a575a351836573a853a2615341a63140314310a153405151305120))).map Grid.toRows)
private def box7225_13_gram22_run0 : Option (Grid 12) := box7225_13_gram22_run0Rows.map Grid.ofRows
private theorem box7225_13_gram22_run0_eq : (box7225_13_gram20_right.bind (run row7225Orientation.signs 27 0x708575837083508380737063875360826052534150315130431082a575a351836573a853a2615341a63140314310a153405151305120)) = box7225_13_gram22_run0 := by decide +kernel

private theorem box7225_13_gram22_run : box7225_13_gram20_right.bind (run row7225Orientation.signs 27 0x708575837083508380737063875360826052534150315130431082a575a351836573a853a2615341a63140314310a153405151305120) = box7225_13_gram22_run0 :=
  box7225_13_gram22_run0_eq

def box7225_13_gram22 : Tree 12 := .close 27 0x708575837083508380737063875360826052534150315130431082a575a351836573a853a2615341a63140314310a153405151305120
private theorem box7225_13_gram22_checked : box7225_13_gram22.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box7225_13_gram22_run (by decide +kernel)

def box7225_13_gram20 : Tree 12 := .split 8 0xa1534031517043a575a351a3a873a673 0 5 (66431678039098) box7225_13_gram21 box7225_13_gram22
private theorem box7225_13_gram20_checked : box7225_13_gram20.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box7225_13_gram20_run box7225_13_gram20_left_eq box7225_13_gram20_right_eq box7225_13_gram21_checked box7225_13_gram22_checked

private theorem box7225_13_gram23_run : box7225_13_gram19_right.bind (run row7225Orientation.signs 0 0x0) = box7225_13_gram19_right :=
  run_from_zero row7225Orientation.signs 0 box7225_13_gram19_right

private def box7225_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram19_right 0 0 0 5 (65658030672753) false).map Grid.toRows)
private def box7225_13_gram23_left : Option (Grid 12) := box7225_13_gram23_leftRows.map Grid.ofRows
private theorem box7225_13_gram23_left_eq : splitChild? row7225Orientation.signs box7225_13_gram19_right 0 0 0 5 (65658030672753) false = box7225_13_gram23_left := by decide +kernel

private def box7225_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram19_right 0 0 0 5 (65658030672753) true).map Grid.toRows)
private def box7225_13_gram23_right : Option (Grid 12) := box7225_13_gram23_rightRows.map Grid.ofRows
private theorem box7225_13_gram23_right_eq : splitChild? row7225Orientation.signs box7225_13_gram19_right 0 0 0 5 (65658030672753) true = box7225_13_gram23_right := by decide +kernel

private def box7225_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram23_left.bind (run row7225Orientation.signs 6 0x543054104310405150315130))).map Grid.toRows)
private def box7225_13_gram24_run0 : Option (Grid 12) := box7225_13_gram24_run0Rows.map Grid.ofRows
private theorem box7225_13_gram24_run0_eq : (box7225_13_gram23_left.bind (run row7225Orientation.signs 6 0x543054104310405150315130)) = box7225_13_gram24_run0 := by decide +kernel

private theorem box7225_13_gram24_run : box7225_13_gram23_left.bind (run row7225Orientation.signs 6 0x543054104310405150315130) = box7225_13_gram24_run0 :=
  box7225_13_gram24_run0_eq

def box7225_13_gram24 : Tree 12 := .close 6 0x543054104310405150315130
private theorem box7225_13_gram24_checked : box7225_13_gram24.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram24_run (by decide +kernel)

private theorem box7225_13_gram25_run : box7225_13_gram23_right.bind (run row7225Orientation.signs 0 0x0) = box7225_13_gram23_right :=
  run_from_zero row7225Orientation.signs 0 box7225_13_gram23_right

private def box7225_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram23_right 0 0 3 5 (-50342003818984) false).map Grid.toRows)
private def box7225_13_gram25_left : Option (Grid 12) := box7225_13_gram25_leftRows.map Grid.ofRows
private theorem box7225_13_gram25_left_eq : splitChild? row7225Orientation.signs box7225_13_gram23_right 0 0 3 5 (-50342003818984) false = box7225_13_gram25_left := by decide +kernel

private def box7225_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram23_right 0 0 3 5 (-50342003818984) true).map Grid.toRows)
private def box7225_13_gram25_right : Option (Grid 12) := box7225_13_gram25_rightRows.map Grid.ofRows
private theorem box7225_13_gram25_right_eq : splitChild? row7225Orientation.signs box7225_13_gram23_right 0 0 3 5 (-50342003818984) true = box7225_13_gram25_right := by decide +kernel

private def box7225_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram25_left.bind (run row7225Orientation.signs 4 0x3150513051835163))).map Grid.toRows)
private def box7225_13_gram26_run0 : Option (Grid 12) := box7225_13_gram26_run0Rows.map Grid.ofRows
private theorem box7225_13_gram26_run0_eq : (box7225_13_gram25_left.bind (run row7225Orientation.signs 4 0x3150513051835163)) = box7225_13_gram26_run0 := by decide +kernel

private theorem box7225_13_gram26_run : box7225_13_gram25_left.bind (run row7225Orientation.signs 4 0x3150513051835163) = box7225_13_gram26_run0 :=
  box7225_13_gram26_run0_eq

def box7225_13_gram26 : Tree 12 := .close 4 0x3150513051835163
private theorem box7225_13_gram26_checked : box7225_13_gram26.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram26_run (by decide +kernel)

private def box7225_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram25_right.bind (run row7225Orientation.signs 4 0x5341431040515130))).map Grid.toRows)
private def box7225_13_gram27_run0 : Option (Grid 12) := box7225_13_gram27_run0Rows.map Grid.ofRows
private theorem box7225_13_gram27_run0_eq : (box7225_13_gram25_right.bind (run row7225Orientation.signs 4 0x5341431040515130)) = box7225_13_gram27_run0 := by decide +kernel

private theorem box7225_13_gram27_run : box7225_13_gram25_right.bind (run row7225Orientation.signs 4 0x5341431040515130) = box7225_13_gram27_run0 :=
  box7225_13_gram27_run0_eq

def box7225_13_gram27 : Tree 12 := .close 4 0x5341431040515130
private theorem box7225_13_gram27_checked : box7225_13_gram27.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box7225_13_gram27_run (by decide +kernel)

def box7225_13_gram25 : Tree 12 := .split 0 0x0 3 5 (-50342003818984) box7225_13_gram26 box7225_13_gram27
private theorem box7225_13_gram25_checked : box7225_13_gram25.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram25_run box7225_13_gram25_left_eq box7225_13_gram25_right_eq box7225_13_gram26_checked box7225_13_gram27_checked

def box7225_13_gram23 : Tree 12 := .split 0 0x0 0 5 (65658030672753) box7225_13_gram24 box7225_13_gram25
private theorem box7225_13_gram23_checked : box7225_13_gram23.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram23_run box7225_13_gram23_left_eq box7225_13_gram23_right_eq box7225_13_gram24_checked box7225_13_gram25_checked

def box7225_13_gram19 : Tree 12 := .split 1 0x5183 3 10 (-69011827155408) box7225_13_gram20 box7225_13_gram23
private theorem box7225_13_gram19_checked : box7225_13_gram19.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram19_run box7225_13_gram19_left_eq box7225_13_gram19_right_eq box7225_13_gram20_checked box7225_13_gram23_checked

def box7225_13_gram5 : Tree 12 := .split 0 0x0 3 5 (-73001715535640) box7225_13_gram6 box7225_13_gram19
theorem box7225_13_gram5_checked : box7225_13_gram5.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box7225_13_gram5_run box7225_13_gram5_left_eq box7225_13_gram5_right_eq box7225_13_gram6_checked box7225_13_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
