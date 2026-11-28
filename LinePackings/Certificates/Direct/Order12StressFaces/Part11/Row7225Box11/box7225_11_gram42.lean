module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box11.Bounds

/-! # Gram checks for row 7225 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box7225_11_gram42_run : box7225_11_gram24_right.bind (run row7225Orientation.signs 0 0x0) = box7225_11_gram24_right :=
  run_from_zero row7225Orientation.signs 0 box7225_11_gram24_right

private def box7225_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram24_right 0 0 3 10 (-67838761100689) false).map Grid.toRows)
private def box7225_11_gram42_left : Option (Grid 12) := box7225_11_gram42_leftRows.map Grid.ofRows
private theorem box7225_11_gram42_left_eq : splitChild? row7225Orientation.signs box7225_11_gram24_right 0 0 3 10 (-67838761100689) false = box7225_11_gram42_left := by decide +kernel

private def box7225_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram24_right 0 0 3 10 (-67838761100689) true).map Grid.toRows)
private def box7225_11_gram42_right : Option (Grid 12) := box7225_11_gram42_rightRows.map Grid.ofRows
private theorem box7225_11_gram42_right_eq : splitChild? row7225Orientation.signs box7225_11_gram24_right 0 0 3 10 (-67838761100689) true = box7225_11_gram42_right := by decide +kernel

private def box7225_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram42_left.bind (run row7225Orientation.signs 22 0x61522130321032a5a36565a3a653a261a651a2516521217051a6a685a163725175216521517075a3a873a673))).map Grid.toRows)
private def box7225_11_gram43_run0 : Option (Grid 12) := box7225_11_gram43_run0Rows.map Grid.ofRows
private theorem box7225_11_gram43_run0_eq : (box7225_11_gram42_left.bind (run row7225Orientation.signs 22 0x61522130321032a5a36565a3a653a261a651a2516521217051a6a685a163725175216521517075a3a873a673)) = box7225_11_gram43_run0 := by decide +kernel

private theorem box7225_11_gram43_run : box7225_11_gram42_left.bind (run row7225Orientation.signs 22 0x61522130321032a5a36565a3a653a261a651a2516521217051a6a685a163725175216521517075a3a873a673) = box7225_11_gram43_run0 :=
  box7225_11_gram43_run0_eq

def box7225_11_gram43 : Tree 12 := .close 22 0x61522130321032a5a36565a3a653a261a651a2516521217051a6a685a163725175216521517075a3a873a673
private theorem box7225_11_gram43_checked : box7225_11_gram43.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram43_run (by decide +kernel)

private theorem box7225_11_gram44_run : box7225_11_gram42_right.bind (run row7225Orientation.signs 0 0x0) = box7225_11_gram42_right :=
  run_from_zero row7225Orientation.signs 0 box7225_11_gram42_right

private def box7225_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram42_right 0 0 0 5 (140027985779481) false).map Grid.toRows)
private def box7225_11_gram44_left : Option (Grid 12) := box7225_11_gram44_leftRows.map Grid.ofRows
private theorem box7225_11_gram44_left_eq : splitChild? row7225Orientation.signs box7225_11_gram42_right 0 0 0 5 (140027985779481) false = box7225_11_gram44_left := by decide +kernel

private def box7225_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram42_right 0 0 0 5 (140027985779481) true).map Grid.toRows)
private def box7225_11_gram44_right : Option (Grid 12) := box7225_11_gram44_rightRows.map Grid.ofRows
private theorem box7225_11_gram44_right_eq : splitChild? row7225Orientation.signs box7225_11_gram42_right 0 0 0 5 (140027985779481) true = box7225_11_gram44_right := by decide +kernel

private theorem box7225_11_gram45_run : box7225_11_gram44_left.bind (run row7225Orientation.signs 0 0x0) = box7225_11_gram44_left :=
  run_from_zero row7225Orientation.signs 0 box7225_11_gram44_left

private def box7225_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram44_left 0 0 3 5 (-48336613357175) false).map Grid.toRows)
private def box7225_11_gram45_left : Option (Grid 12) := box7225_11_gram45_leftRows.map Grid.ofRows
private theorem box7225_11_gram45_left_eq : splitChild? row7225Orientation.signs box7225_11_gram44_left 0 0 3 5 (-48336613357175) false = box7225_11_gram45_left := by decide +kernel

private def box7225_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram44_left 0 0 3 5 (-48336613357175) true).map Grid.toRows)
private def box7225_11_gram45_right : Option (Grid 12) := box7225_11_gram45_rightRows.map Grid.ofRows
private theorem box7225_11_gram45_right_eq : splitChild? row7225Orientation.signs box7225_11_gram44_left 0 0 3 5 (-48336613357175) true = box7225_11_gram45_right := by decide +kernel

private def box7225_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram45_left.bind (run row7225Orientation.signs 1 0x6453))).map Grid.toRows)
private def box7225_11_gram46_run0 : Option (Grid 12) := box7225_11_gram46_run0Rows.map Grid.ofRows
private theorem box7225_11_gram46_run0_eq : (box7225_11_gram45_left.bind (run row7225Orientation.signs 1 0x6453)) = box7225_11_gram46_run0 := by decide +kernel

private theorem box7225_11_gram46_run : box7225_11_gram45_left.bind (run row7225Orientation.signs 1 0x6453) = box7225_11_gram46_run0 :=
  box7225_11_gram46_run0_eq

private def box7225_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram46_run0 0 0 3 10 (-46667365752894) false).map Grid.toRows)
private def box7225_11_gram46_left : Option (Grid 12) := box7225_11_gram46_leftRows.map Grid.ofRows
private theorem box7225_11_gram46_left_eq : splitChild? row7225Orientation.signs box7225_11_gram46_run0 0 0 3 10 (-46667365752894) false = box7225_11_gram46_left := by decide +kernel

private def box7225_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram46_run0 0 0 3 10 (-46667365752894) true).map Grid.toRows)
private def box7225_11_gram46_right : Option (Grid 12) := box7225_11_gram46_rightRows.map Grid.ofRows
private theorem box7225_11_gram46_right_eq : splitChild? row7225Orientation.signs box7225_11_gram46_run0 0 0 3 10 (-46667365752894) true = box7225_11_gram46_right := by decide +kernel

private def box7225_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram46_left.bind (run row7225Orientation.signs 11 0x6085806350626052652160838673657387a375a3a853))).map Grid.toRows)
private def box7225_11_gram47_run0 : Option (Grid 12) := box7225_11_gram47_run0Rows.map Grid.ofRows
private theorem box7225_11_gram47_run0_eq : (box7225_11_gram46_left.bind (run row7225Orientation.signs 11 0x6085806350626052652160838673657387a375a3a853)) = box7225_11_gram47_run0 := by decide +kernel

private theorem box7225_11_gram47_run : box7225_11_gram46_left.bind (run row7225Orientation.signs 11 0x6085806350626052652160838673657387a375a3a853) = box7225_11_gram47_run0 :=
  box7225_11_gram47_run0_eq

def box7225_11_gram47 : Tree 12 := .close 11 0x6085806350626052652160838673657387a375a3a853
private theorem box7225_11_gram47_checked : box7225_11_gram47.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram47_run (by decide +kernel)

private def box7225_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram46_right.bind (run row7225Orientation.signs 4 0xb8a775a3a673a853))).map Grid.toRows)
private def box7225_11_gram48_run0 : Option (Grid 12) := box7225_11_gram48_run0Rows.map Grid.ofRows
private theorem box7225_11_gram48_run0_eq : (box7225_11_gram46_right.bind (run row7225Orientation.signs 4 0xb8a775a3a673a853)) = box7225_11_gram48_run0 := by decide +kernel

private theorem box7225_11_gram48_run : box7225_11_gram46_right.bind (run row7225Orientation.signs 4 0xb8a775a3a673a853) = box7225_11_gram48_run0 :=
  box7225_11_gram48_run0_eq

private def box7225_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram48_run0 0 0 0 5 (120939316550417) false).map Grid.toRows)
private def box7225_11_gram48_left : Option (Grid 12) := box7225_11_gram48_leftRows.map Grid.ofRows
private theorem box7225_11_gram48_left_eq : splitChild? row7225Orientation.signs box7225_11_gram48_run0 0 0 0 5 (120939316550417) false = box7225_11_gram48_left := by decide +kernel

private def box7225_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram48_run0 0 0 0 5 (120939316550417) true).map Grid.toRows)
private def box7225_11_gram48_right : Option (Grid 12) := box7225_11_gram48_rightRows.map Grid.ofRows
private theorem box7225_11_gram48_right_eq : splitChild? row7225Orientation.signs box7225_11_gram48_run0 0 0 0 5 (120939316550417) true = box7225_11_gram48_right := by decide +kernel

private def box7225_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram48_left.bind (run row7225Orientation.signs 32 0xb561b5416521b570b165b065b1949184b573756370638453815361536053b362b062652151302130532043103210b465b28454a342a3b57375638453a2534053b482513260324351823140316521432164504250325021303210b286826554a384536053435132518231403165214321425021304210321054a33251843164314031a2502130541043103210a063a6538153425132514051652121505130a0535170))).map Grid.toRows)
private def box7225_11_gram49_run0 : Option (Grid 12) := box7225_11_gram49_run0Rows.map Grid.ofRows
private theorem box7225_11_gram49_run0_eq : (box7225_11_gram48_left.bind (run row7225Orientation.signs 32 0xb561b5416521b570b165b065b1949184b573756370638453815361536053b362b062652151302130532043103210b465b28454a342a3b57375638453a2534053b482513260324351823140316521432164504250325021303210b286826554a384536053435132518231403165214321425021304210321054a33251843164314031a2502130541043103210a063a6538153425132514051652121505130a0535170)) = box7225_11_gram49_run0 := by decide +kernel

private def box7225_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram49_run0.bind (run row7225Orientation.signs 32 0xb561b5416521b570b165b065b1949184b573756370638453815361536053b362b062652151302130532043103210b465b28454a342a3b57375638453a2534053b482513260324351823140316521432164504250325021303210b286826554a38453))).map Grid.toRows)
private def box7225_11_gram49_run32 : Option (Grid 12) := box7225_11_gram49_run32Rows.map Grid.ofRows
private theorem box7225_11_gram49_run32_eq : (box7225_11_gram49_run0.bind (run row7225Orientation.signs 32 0xb561b5416521b570b165b065b1949184b573756370638453815361536053b362b062652151302130532043103210b465b28454a342a3b57375638453a2534053b482513260324351823140316521432164504250325021303210b286826554a38453)) = box7225_11_gram49_run32 := by decide +kernel

private def box7225_11_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram49_run32.bind (run row7225Orientation.signs 17 0xb561b5416521b570b165b065b1949184b573756370638453815361536053b362b062))).map Grid.toRows)
private def box7225_11_gram49_run64 : Option (Grid 12) := box7225_11_gram49_run64Rows.map Grid.ofRows
private theorem box7225_11_gram49_run64_eq : (box7225_11_gram49_run32.bind (run row7225Orientation.signs 17 0xb561b5416521b570b165b065b1949184b573756370638453815361536053b362b062)) = box7225_11_gram49_run64 := by decide +kernel

private theorem box7225_11_gram49_run : box7225_11_gram48_left.bind (run row7225Orientation.signs 81 0xb561b5416521b570b165b065b1949184b573756370638453815361536053b362b062652151302130532043103210b465b28454a342a3b57375638453a2534053b482513260324351823140316521432164504250325021303210b286826554a384536053435132518231403165214321425021304210321054a33251843164314031a2502130541043103210a063a6538153425132514051652121505130a0535170) = box7225_11_gram49_run64 :=
  run_from_eq row7225Orientation.signs 32 49 0xb561b5416521b570b165b065b1949184b573756370638453815361536053b362b062652151302130532043103210b465b28454a342a3b57375638453a2534053b482513260324351823140316521432164504250325021303210b286826554a384536053435132518231403165214321425021304210321054a33251843164314031a2502130541043103210a063a6538153425132514051652121505130a0535170 box7225_11_gram49_run0_eq (run_from_eq row7225Orientation.signs 32 17 0xb561b5416521b570b165b065b1949184b573756370638453815361536053b362b062652151302130532043103210b465b28454a342a3b57375638453a2534053b482513260324351823140316521432164504250325021303210b286826554a38453 box7225_11_gram49_run32_eq (box7225_11_gram49_run64_eq))

def box7225_11_gram49 : Tree 12 := .close 81 0xb561b5416521b570b165b065b1949184b573756370638453815361536053b362b062652151302130532043103210b465b28454a342a3b57375638453a2534053b482513260324351823140316521432164504250325021303210b286826554a384536053435132518231403165214321425021304210321054a33251843164314031a2502130541043103210a063a6538153425132514051652121505130a0535170
private theorem box7225_11_gram49_checked : box7225_11_gram49.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram49_run (by decide +kernel)

private def box7225_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram48_right.bind (run row7225Orientation.signs 7 0xa2509073a0637063a05360525120))).map Grid.toRows)
private def box7225_11_gram50_run0 : Option (Grid 12) := box7225_11_gram50_run0Rows.map Grid.ofRows
private theorem box7225_11_gram50_run0_eq : (box7225_11_gram48_right.bind (run row7225Orientation.signs 7 0xa2509073a0637063a05360525120)) = box7225_11_gram50_run0 := by decide +kernel

private theorem box7225_11_gram50_run : box7225_11_gram48_right.bind (run row7225Orientation.signs 7 0xa2509073a0637063a05360525120) = box7225_11_gram50_run0 :=
  box7225_11_gram50_run0_eq

private def box7225_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram50_run0 0 0 3 5 (-59756934833213) false).map Grid.toRows)
private def box7225_11_gram50_left : Option (Grid 12) := box7225_11_gram50_leftRows.map Grid.ofRows
private theorem box7225_11_gram50_left_eq : splitChild? row7225Orientation.signs box7225_11_gram50_run0 0 0 3 5 (-59756934833213) false = box7225_11_gram50_left := by decide +kernel

private def box7225_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram50_run0 0 0 3 5 (-59756934833213) true).map Grid.toRows)
private def box7225_11_gram50_right : Option (Grid 12) := box7225_11_gram50_rightRows.map Grid.ofRows
private theorem box7225_11_gram50_right_eq : splitChild? row7225Orientation.signs box7225_11_gram50_run0 0 0 3 5 (-59756934833213) true = box7225_11_gram50_right := by decide +kernel

private def box7225_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram50_left.bind (run row7225Orientation.signs 32 0x90a440316521217043107261326172514251403121704310726172514051403121704310516381537261725140516130826575a3a9835163a063a853a6536453615360536521))).map Grid.toRows)
private def box7225_11_gram51_run0 : Option (Grid 12) := box7225_11_gram51_run0Rows.map Grid.ofRows
private theorem box7225_11_gram51_run0_eq : (box7225_11_gram50_left.bind (run row7225Orientation.signs 32 0x90a440316521217043107261326172514251403121704310726172514051403121704310516381537261725140516130826575a3a9835163a063a853a6536453615360536521)) = box7225_11_gram51_run0 := by decide +kernel

private def box7225_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram51_run0.bind (run row7225Orientation.signs 3 0x90a440316521))).map Grid.toRows)
private def box7225_11_gram51_run32 : Option (Grid 12) := box7225_11_gram51_run32Rows.map Grid.ofRows
private theorem box7225_11_gram51_run32_eq : (box7225_11_gram51_run0.bind (run row7225Orientation.signs 3 0x90a440316521)) = box7225_11_gram51_run32 := by decide +kernel

private theorem box7225_11_gram51_run : box7225_11_gram50_left.bind (run row7225Orientation.signs 35 0x90a440316521217043107261326172514251403121704310726172514051403121704310516381537261725140516130826575a3a9835163a063a853a6536453615360536521) = box7225_11_gram51_run32 :=
  run_from_eq row7225Orientation.signs 32 3 0x90a440316521217043107261326172514251403121704310726172514051403121704310516381537261725140516130826575a3a9835163a063a853a6536453615360536521 box7225_11_gram51_run0_eq (box7225_11_gram51_run32_eq)

private def box7225_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram51_run32 0 0 3 10 (-36081668078996) false).map Grid.toRows)
private def box7225_11_gram51_left : Option (Grid 12) := box7225_11_gram51_leftRows.map Grid.ofRows
private theorem box7225_11_gram51_left_eq : splitChild? row7225Orientation.signs box7225_11_gram51_run32 0 0 3 10 (-36081668078996) false = box7225_11_gram51_left := by decide +kernel

private def box7225_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram51_run32 0 0 3 10 (-36081668078996) true).map Grid.toRows)
private def box7225_11_gram51_right : Option (Grid 12) := box7225_11_gram51_rightRows.map Grid.ofRows
private theorem box7225_11_gram51_right_eq : splitChild? row7225Orientation.signs box7225_11_gram51_run32 0 0 3 10 (-36081668078996) true = box7225_11_gram51_right := by decide +kernel

private def box7225_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram51_left.bind (run row7225Orientation.signs 3 0x605265a3a673))).map Grid.toRows)
private def box7225_11_gram52_run0 : Option (Grid 12) := box7225_11_gram52_run0Rows.map Grid.ofRows
private theorem box7225_11_gram52_run0_eq : (box7225_11_gram51_left.bind (run row7225Orientation.signs 3 0x605265a3a673)) = box7225_11_gram52_run0 := by decide +kernel

private theorem box7225_11_gram52_run : box7225_11_gram51_left.bind (run row7225Orientation.signs 3 0x605265a3a673) = box7225_11_gram52_run0 :=
  box7225_11_gram52_run0_eq

def box7225_11_gram52 : Tree 12 := .close 3 0x605265a3a673
private theorem box7225_11_gram52_checked : box7225_11_gram52.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram52_run (by decide +kernel)

private def box7225_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram51_right.bind (run row7225Orientation.signs 32 0xb561b541654165212170b5a764b5b465b16551b4b194b4a354a3ba73b563b4537261645143517251652191702170b365b16590a454a3a983b57390737653725164314031432154a042a0978093704310b3a893a8b3a7b187b586a28590a487a386a375a340a3a983ba73a063a853a653a2534031937043103210))).map Grid.toRows)
private def box7225_11_gram53_run0 : Option (Grid 12) := box7225_11_gram53_run0Rows.map Grid.ofRows
private theorem box7225_11_gram53_run0_eq : (box7225_11_gram51_right.bind (run row7225Orientation.signs 32 0xb561b541654165212170b5a764b5b465b16551b4b194b4a354a3ba73b563b4537261645143517251652191702170b365b16590a454a3a983b57390737653725164314031432154a042a0978093704310b3a893a8b3a7b187b586a28590a487a386a375a340a3a983ba73a063a853a653a2534031937043103210)) = box7225_11_gram53_run0 := by decide +kernel

private def box7225_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram53_run0.bind (run row7225Orientation.signs 29 0xb561b541654165212170b5a764b5b465b16551b4b194b4a354a3ba73b563b4537261645143517251652191702170b365b16590a454a3a983b573))).map Grid.toRows)
private def box7225_11_gram53_run32 : Option (Grid 12) := box7225_11_gram53_run32Rows.map Grid.ofRows
private theorem box7225_11_gram53_run32_eq : (box7225_11_gram53_run0.bind (run row7225Orientation.signs 29 0xb561b541654165212170b5a764b5b465b16551b4b194b4a354a3ba73b563b4537261645143517251652191702170b365b16590a454a3a983b573)) = box7225_11_gram53_run32 := by decide +kernel

private theorem box7225_11_gram53_run : box7225_11_gram51_right.bind (run row7225Orientation.signs 61 0xb561b541654165212170b5a764b5b465b16551b4b194b4a354a3ba73b563b4537261645143517251652191702170b365b16590a454a3a983b57390737653725164314031432154a042a0978093704310b3a893a8b3a7b187b586a28590a487a386a375a340a3a983ba73a063a853a653a2534031937043103210) = box7225_11_gram53_run32 :=
  run_from_eq row7225Orientation.signs 32 29 0xb561b541654165212170b5a764b5b465b16551b4b194b4a354a3ba73b563b4537261645143517251652191702170b365b16590a454a3a983b57390737653725164314031432154a042a0978093704310b3a893a8b3a7b187b586a28590a487a386a375a340a3a983ba73a063a853a653a2534031937043103210 box7225_11_gram53_run0_eq (box7225_11_gram53_run32_eq)

def box7225_11_gram53 : Tree 12 := .close 61 0xb561b541654165212170b5a764b5b465b16551b4b194b4a354a3ba73b563b4537261645143517251652191702170b365b16590a454a3a983b57390737653725164314031432154a042a0978093704310b3a893a8b3a7b187b586a28590a487a386a375a340a3a983ba73a063a853a653a2534031937043103210
private theorem box7225_11_gram53_checked : box7225_11_gram53.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box7225_11_gram53_run (by decide +kernel)

def box7225_11_gram51 : Tree 12 := .split 35 0x90a440316521217043107261326172514251403121704310726172514051403121704310516381537261725140516130826575a3a9835163a063a853a6536453615360536521 3 10 (-36081668078996) box7225_11_gram52 box7225_11_gram53
private theorem box7225_11_gram51_checked : box7225_11_gram51.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box7225_11_gram51_run box7225_11_gram51_left_eq box7225_11_gram51_right_eq box7225_11_gram52_checked box7225_11_gram53_checked

private def box7225_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram50_right.bind (run row7225Orientation.signs 32 0xa6b7ba73a063a6537653a253603272613261425140316521217043103210b365b573726172514031652121704310b376765372617251405165215170217072a5a28575a3a8536453a2536153))).map Grid.toRows)
private def box7225_11_gram54_run0 : Option (Grid 12) := box7225_11_gram54_run0Rows.map Grid.ofRows
private theorem box7225_11_gram54_run0_eq : (box7225_11_gram50_right.bind (run row7225Orientation.signs 32 0xa6b7ba73a063a6537653a253603272613261425140316521217043103210b365b573726172514031652121704310b376765372617251405165215170217072a5a28575a3a8536453a2536153)) = box7225_11_gram54_run0 := by decide +kernel

private def box7225_11_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram54_run0.bind (run row7225Orientation.signs 6 0xa6b7ba73a063a6537653a253))).map Grid.toRows)
private def box7225_11_gram54_run32 : Option (Grid 12) := box7225_11_gram54_run32Rows.map Grid.ofRows
private theorem box7225_11_gram54_run32_eq : (box7225_11_gram54_run0.bind (run row7225Orientation.signs 6 0xa6b7ba73a063a6537653a253)) = box7225_11_gram54_run32 := by decide +kernel

private theorem box7225_11_gram54_run : box7225_11_gram50_right.bind (run row7225Orientation.signs 38 0xa6b7ba73a063a6537653a253603272613261425140316521217043103210b365b573726172514031652121704310b376765372617251405165215170217072a5a28575a3a8536453a2536153) = box7225_11_gram54_run32 :=
  run_from_eq row7225Orientation.signs 32 6 0xa6b7ba73a063a6537653a253603272613261425140316521217043103210b365b573726172514031652121704310b376765372617251405165215170217072a5a28575a3a8536453a2536153 box7225_11_gram54_run0_eq (box7225_11_gram54_run32_eq)

private def box7225_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram54_run32 0 0 3 10 (-36081668078996) false).map Grid.toRows)
private def box7225_11_gram54_left : Option (Grid 12) := box7225_11_gram54_leftRows.map Grid.ofRows
private theorem box7225_11_gram54_left_eq : splitChild? row7225Orientation.signs box7225_11_gram54_run32 0 0 3 10 (-36081668078996) false = box7225_11_gram54_left := by decide +kernel

private def box7225_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram54_run32 0 0 3 10 (-36081668078996) true).map Grid.toRows)
private def box7225_11_gram54_right : Option (Grid 12) := box7225_11_gram54_rightRows.map Grid.ofRows
private theorem box7225_11_gram54_right_eq : splitChild? row7225Orientation.signs box7225_11_gram54_run32 0 0 3 10 (-36081668078996) true = box7225_11_gram54_right := by decide +kernel

private def box7225_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram54_left.bind (run row7225Orientation.signs 6 0x32858265326565a382a3a673))).map Grid.toRows)
private def box7225_11_gram55_run0 : Option (Grid 12) := box7225_11_gram55_run0Rows.map Grid.ofRows
private theorem box7225_11_gram55_run0_eq : (box7225_11_gram54_left.bind (run row7225Orientation.signs 6 0x32858265326565a382a3a673)) = box7225_11_gram55_run0 := by decide +kernel

private theorem box7225_11_gram55_run : box7225_11_gram54_left.bind (run row7225Orientation.signs 6 0x32858265326565a382a3a673) = box7225_11_gram55_run0 :=
  box7225_11_gram55_run0_eq

def box7225_11_gram55 : Tree 12 := .close 6 0x32858265326565a382a3a673
private theorem box7225_11_gram55_checked : box7225_11_gram55.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram54_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram55_run (by decide +kernel)

private def box7225_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram54_right.bind (run row7225Orientation.signs 32 0x216565b454a3b563b453b5436451435165212170b36554a3b56372516521432154a042a051704310b5a7b3a7b586a285826586a375a340a3a063a8536452403142a04310))).map Grid.toRows)
private def box7225_11_gram56_run0 : Option (Grid 12) := box7225_11_gram56_run0Rows.map Grid.ofRows
private theorem box7225_11_gram56_run0_eq : (box7225_11_gram54_right.bind (run row7225Orientation.signs 32 0x216565b454a3b563b453b5436451435165212170b36554a3b56372516521432154a042a051704310b5a7b3a7b586a285826586a375a340a3a063a8536452403142a04310)) = box7225_11_gram56_run0 := by decide +kernel

private def box7225_11_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram56_run0.bind (run row7225Orientation.signs 2 0x216565b4))).map Grid.toRows)
private def box7225_11_gram56_run32 : Option (Grid 12) := box7225_11_gram56_run32Rows.map Grid.ofRows
private theorem box7225_11_gram56_run32_eq : (box7225_11_gram56_run0.bind (run row7225Orientation.signs 2 0x216565b4)) = box7225_11_gram56_run32 := by decide +kernel

private theorem box7225_11_gram56_run : box7225_11_gram54_right.bind (run row7225Orientation.signs 34 0x216565b454a3b563b453b5436451435165212170b36554a3b56372516521432154a042a051704310b5a7b3a7b586a285826586a375a340a3a063a8536452403142a04310) = box7225_11_gram56_run32 :=
  run_from_eq row7225Orientation.signs 32 2 0x216565b454a3b563b453b5436451435165212170b36554a3b56372516521432154a042a051704310b5a7b3a7b586a285826586a375a340a3a063a8536452403142a04310 box7225_11_gram56_run0_eq (box7225_11_gram56_run32_eq)

def box7225_11_gram56 : Tree 12 := .close 34 0x216565b454a3b563b453b5436451435165212170b36554a3b56372516521432154a042a051704310b5a7b3a7b586a285826586a375a340a3a063a8536452403142a04310
private theorem box7225_11_gram56_checked : box7225_11_gram56.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box7225_11_gram56_run (by decide +kernel)

def box7225_11_gram54 : Tree 12 := .split 38 0xa6b7ba73a063a6537653a253603272613261425140316521217043103210b365b573726172514031652121704310b376765372617251405165215170217072a5a28575a3a8536453a2536153 3 10 (-36081668078996) box7225_11_gram55 box7225_11_gram56
private theorem box7225_11_gram54_checked : box7225_11_gram54.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram54_run box7225_11_gram54_left_eq box7225_11_gram54_right_eq box7225_11_gram55_checked box7225_11_gram56_checked

def box7225_11_gram50 : Tree 12 := .split 7 0xa2509073a0637063a05360525120 3 5 (-59756934833213) box7225_11_gram51 box7225_11_gram54
private theorem box7225_11_gram50_checked : box7225_11_gram50.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram50_run box7225_11_gram50_left_eq box7225_11_gram50_right_eq box7225_11_gram51_checked box7225_11_gram54_checked

def box7225_11_gram48 : Tree 12 := .split 4 0xb8a775a3a673a853 0 5 (120939316550417) box7225_11_gram49 box7225_11_gram50
private theorem box7225_11_gram48_checked : box7225_11_gram48.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram46_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram48_run box7225_11_gram48_left_eq box7225_11_gram48_right_eq box7225_11_gram49_checked box7225_11_gram50_checked

def box7225_11_gram46 : Tree 12 := .split 1 0x6453 3 10 (-46667365752894) box7225_11_gram47 box7225_11_gram48
private theorem box7225_11_gram46_checked : box7225_11_gram46.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box7225_11_gram46_run box7225_11_gram46_left_eq box7225_11_gram46_right_eq box7225_11_gram47_checked box7225_11_gram48_checked

private def box7225_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram45_right.bind (run row7225Orientation.signs 6 0xa6856521517075a35183a853))).map Grid.toRows)
private def box7225_11_gram57_run0 : Option (Grid 12) := box7225_11_gram57_run0Rows.map Grid.ofRows
private theorem box7225_11_gram57_run0_eq : (box7225_11_gram45_right.bind (run row7225Orientation.signs 6 0xa6856521517075a35183a853)) = box7225_11_gram57_run0 := by decide +kernel

private theorem box7225_11_gram57_run : box7225_11_gram45_right.bind (run row7225Orientation.signs 6 0xa6856521517075a35183a853) = box7225_11_gram57_run0 :=
  box7225_11_gram57_run0_eq

private def box7225_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram57_run0 0 0 3 10 (-46667365752894) false).map Grid.toRows)
private def box7225_11_gram57_left : Option (Grid 12) := box7225_11_gram57_leftRows.map Grid.ofRows
private theorem box7225_11_gram57_left_eq : splitChild? row7225Orientation.signs box7225_11_gram57_run0 0 0 3 10 (-46667365752894) false = box7225_11_gram57_left := by decide +kernel

private def box7225_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram57_run0 0 0 3 10 (-46667365752894) true).map Grid.toRows)
private def box7225_11_gram57_right : Option (Grid 12) := box7225_11_gram57_rightRows.map Grid.ofRows
private theorem box7225_11_gram57_right_eq : splitChild? row7225Orientation.signs box7225_11_gram57_run0 0 0 3 10 (-46667365752894) true = box7225_11_gram57_right := by decide +kernel

private def box7225_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram57_left.bind (run row7225Orientation.signs 4 0x605265a3a673a653))).map Grid.toRows)
private def box7225_11_gram58_run0 : Option (Grid 12) := box7225_11_gram58_run0Rows.map Grid.ofRows
private theorem box7225_11_gram58_run0_eq : (box7225_11_gram57_left.bind (run row7225Orientation.signs 4 0x605265a3a673a653)) = box7225_11_gram58_run0 := by decide +kernel

private theorem box7225_11_gram58_run : box7225_11_gram57_left.bind (run row7225Orientation.signs 4 0x605265a3a673a653) = box7225_11_gram58_run0 :=
  box7225_11_gram58_run0_eq

def box7225_11_gram58 : Tree 12 := .close 4 0x605265a3a673a653
private theorem box7225_11_gram58_checked : box7225_11_gram58.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram58_run (by decide +kernel)

private def box7225_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram57_right.bind (run row7225Orientation.signs 9 0x3150513232513210215332515130517075a3))).map Grid.toRows)
private def box7225_11_gram59_run0 : Option (Grid 12) := box7225_11_gram59_run0Rows.map Grid.ofRows
private theorem box7225_11_gram59_run0_eq : (box7225_11_gram57_right.bind (run row7225Orientation.signs 9 0x3150513232513210215332515130517075a3)) = box7225_11_gram59_run0 := by decide +kernel

private theorem box7225_11_gram59_run : box7225_11_gram57_right.bind (run row7225Orientation.signs 9 0x3150513232513210215332515130517075a3) = box7225_11_gram59_run0 :=
  box7225_11_gram59_run0_eq

def box7225_11_gram59 : Tree 12 := .close 9 0x3150513232513210215332515130517075a3
private theorem box7225_11_gram59_checked : box7225_11_gram59.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box7225_11_gram59_run (by decide +kernel)

def box7225_11_gram57 : Tree 12 := .split 6 0xa6856521517075a35183a853 3 10 (-46667365752894) box7225_11_gram58 box7225_11_gram59
private theorem box7225_11_gram57_checked : box7225_11_gram57.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram45_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram57_run box7225_11_gram57_left_eq box7225_11_gram57_right_eq box7225_11_gram58_checked box7225_11_gram59_checked

def box7225_11_gram45 : Tree 12 := .split 0 0x0 3 5 (-48336613357175) box7225_11_gram46 box7225_11_gram57
private theorem box7225_11_gram45_checked : box7225_11_gram45.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box7225_11_gram45_run box7225_11_gram45_left_eq box7225_11_gram45_right_eq box7225_11_gram46_checked box7225_11_gram57_checked

private def box7225_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram44_right.bind (run row7225Orientation.signs 32 0xb154b4a354a3b453b172536254b154a1ba71b5714351b25172517521652154a0b480b27051607230613021305320612043103210b086b365b165a165a06575a3a1838163a063a853a653b172536250626032b571b25172514051403175216521b870b570b2703260516072306130213043103210a6b7b086b16575a3ba53b172536250626032b5714051403175216521b8704370b270326051608730723071306130213076103210b286b086b365b16551637063b1725062603272613261823140316521b870b5704370213061203210b08675636521b8702130b387b18732605160873081306130761080637063b062a05260525120))).map Grid.toRows)
private def box7225_11_gram60_run0 : Option (Grid 12) := box7225_11_gram60_run0Rows.map Grid.ofRows
private theorem box7225_11_gram60_run0_eq : (box7225_11_gram44_right.bind (run row7225Orientation.signs 32 0xb154b4a354a3b453b172536254b154a1ba71b5714351b25172517521652154a0b480b27051607230613021305320612043103210b086b365b165a165a06575a3a1838163a063a853a653b172536250626032b571b25172514051403175216521b870b570b2703260516072306130213043103210a6b7b086b16575a3ba53b172536250626032b5714051403175216521b8704370b270326051608730723071306130213076103210b286b086b365b16551637063b1725062603272613261823140316521b870b5704370213061203210b08675636521b8702130b387b18732605160873081306130761080637063b062a05260525120)) = box7225_11_gram60_run0 := by decide +kernel

private def box7225_11_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram60_run0.bind (run row7225Orientation.signs 32 0xb154b4a354a3b453b172536254b154a1ba71b5714351b25172517521652154a0b480b27051607230613021305320612043103210b086b365b165a165a06575a3a1838163a063a853a653b172536250626032b571b25172514051403175216521b870b570b2703260516072306130213043103210a6b7b086b16575a3ba53b172536250626032b5714051403175216521b8704370b270326051608730723071306130213076103210b286b086b365b16551637063b172))).map Grid.toRows)
private def box7225_11_gram60_run32 : Option (Grid 12) := box7225_11_gram60_run32Rows.map Grid.ofRows
private theorem box7225_11_gram60_run32_eq : (box7225_11_gram60_run0.bind (run row7225Orientation.signs 32 0xb154b4a354a3b453b172536254b154a1ba71b5714351b25172517521652154a0b480b27051607230613021305320612043103210b086b365b165a165a06575a3a1838163a063a853a653b172536250626032b571b25172514051403175216521b870b570b2703260516072306130213043103210a6b7b086b16575a3ba53b172536250626032b5714051403175216521b8704370b270326051608730723071306130213076103210b286b086b365b16551637063b172)) = box7225_11_gram60_run32 := by decide +kernel

private def box7225_11_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram60_run32.bind (run row7225Orientation.signs 32 0xb154b4a354a3b453b172536254b154a1ba71b5714351b25172517521652154a0b480b27051607230613021305320612043103210b086b365b165a165a06575a3a1838163a063a853a653b172536250626032b571b25172514051403175216521b870b570b2703260516072306130213043103210a6b7))).map Grid.toRows)
private def box7225_11_gram60_run64 : Option (Grid 12) := box7225_11_gram60_run64Rows.map Grid.ofRows
private theorem box7225_11_gram60_run64_eq : (box7225_11_gram60_run32.bind (run row7225Orientation.signs 32 0xb154b4a354a3b453b172536254b154a1ba71b5714351b25172517521652154a0b480b27051607230613021305320612043103210b086b365b165a165a06575a3a1838163a063a853a653b172536250626032b571b25172514051403175216521b870b570b2703260516072306130213043103210a6b7)) = box7225_11_gram60_run64 := by decide +kernel

private def box7225_11_gram60_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram60_run64.bind (run row7225Orientation.signs 27 0xb154b4a354a3b453b172536254b154a1ba71b5714351b25172517521652154a0b480b27051607230613021305320612043103210b086))).map Grid.toRows)
private def box7225_11_gram60_run96 : Option (Grid 12) := box7225_11_gram60_run96Rows.map Grid.ofRows
private theorem box7225_11_gram60_run96_eq : (box7225_11_gram60_run64.bind (run row7225Orientation.signs 27 0xb154b4a354a3b453b172536254b154a1ba71b5714351b25172517521652154a0b480b27051607230613021305320612043103210b086)) = box7225_11_gram60_run96 := by decide +kernel

private theorem box7225_11_gram60_run : box7225_11_gram44_right.bind (run row7225Orientation.signs 123 0xb154b4a354a3b453b172536254b154a1ba71b5714351b25172517521652154a0b480b27051607230613021305320612043103210b086b365b165a165a06575a3a1838163a063a853a653b172536250626032b571b25172514051403175216521b870b570b2703260516072306130213043103210a6b7b086b16575a3ba53b172536250626032b5714051403175216521b8704370b270326051608730723071306130213076103210b286b086b365b16551637063b1725062603272613261823140316521b870b5704370213061203210b08675636521b8702130b387b18732605160873081306130761080637063b062a05260525120) = box7225_11_gram60_run96 :=
  run_from_eq row7225Orientation.signs 32 91 0xb154b4a354a3b453b172536254b154a1ba71b5714351b25172517521652154a0b480b27051607230613021305320612043103210b086b365b165a165a06575a3a1838163a063a853a653b172536250626032b571b25172514051403175216521b870b570b2703260516072306130213043103210a6b7b086b16575a3ba53b172536250626032b5714051403175216521b8704370b270326051608730723071306130213076103210b286b086b365b16551637063b1725062603272613261823140316521b870b5704370213061203210b08675636521b8702130b387b18732605160873081306130761080637063b062a05260525120 box7225_11_gram60_run0_eq (run_from_eq row7225Orientation.signs 32 59 0xb154b4a354a3b453b172536254b154a1ba71b5714351b25172517521652154a0b480b27051607230613021305320612043103210b086b365b165a165a06575a3a1838163a063a853a653b172536250626032b571b25172514051403175216521b870b570b2703260516072306130213043103210a6b7b086b16575a3ba53b172536250626032b5714051403175216521b8704370b270326051608730723071306130213076103210b286b086b365b16551637063b172 box7225_11_gram60_run32_eq (run_from_eq row7225Orientation.signs 32 27 0xb154b4a354a3b453b172536254b154a1ba71b5714351b25172517521652154a0b480b27051607230613021305320612043103210b086b365b165a165a06575a3a1838163a063a853a653b172536250626032b571b25172514051403175216521b870b570b2703260516072306130213043103210a6b7 box7225_11_gram60_run64_eq (box7225_11_gram60_run96_eq)))

def box7225_11_gram60 : Tree 12 := .close 123 0xb154b4a354a3b453b172536254b154a1ba71b5714351b25172517521652154a0b480b27051607230613021305320612043103210b086b365b165a165a06575a3a1838163a063a853a653b172536250626032b571b25172514051403175216521b870b570b2703260516072306130213043103210a6b7b086b16575a3ba53b172536250626032b5714051403175216521b8704370b270326051608730723071306130213076103210b286b086b365b16551637063b1725062603272613261823140316521b870b5704370213061203210b08675636521b8702130b387b18732605160873081306130761080637063b062a05260525120
private theorem box7225_11_gram60_checked : box7225_11_gram60.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box7225_11_gram60_run (by decide +kernel)

def box7225_11_gram44 : Tree 12 := .split 0 0x0 0 5 (140027985779481) box7225_11_gram45 box7225_11_gram60
private theorem box7225_11_gram44_checked : box7225_11_gram44.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram44_run box7225_11_gram44_left_eq box7225_11_gram44_right_eq box7225_11_gram45_checked box7225_11_gram60_checked

def box7225_11_gram42 : Tree 12 := .split 0 0x0 3 10 (-67838761100689) box7225_11_gram43 box7225_11_gram44
theorem box7225_11_gram42_checked : box7225_11_gram42.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram42_run box7225_11_gram42_left_eq box7225_11_gram42_right_eq box7225_11_gram43_checked box7225_11_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
