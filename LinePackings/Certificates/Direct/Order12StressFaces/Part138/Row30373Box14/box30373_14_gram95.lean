module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.Bounds

/-! # Gram checks for row 30373 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram85_right.bind (run row30373Orientation.signs 11 0x40939172439092104093917243909210409391729210))).map Grid.toRows)
private def box30373_14_gram95_run0 : Option (Grid 12) := box30373_14_gram95_run0Rows.map Grid.ofRows
private theorem box30373_14_gram95_run0_eq : (box30373_14_gram85_right.bind (run row30373Orientation.signs 11 0x40939172439092104093917243909210409391729210)) = box30373_14_gram95_run0 := by decide +kernel

private theorem box30373_14_gram95_run : box30373_14_gram85_right.bind (run row30373Orientation.signs 11 0x40939172439092104093917243909210409391729210) = box30373_14_gram95_run0 :=
  box30373_14_gram95_run0_eq

private def box30373_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram95_run0 0 0 0 5 (126057493010595) false).map Grid.toRows)
private def box30373_14_gram95_left : Option (Grid 12) := box30373_14_gram95_leftRows.map Grid.ofRows
private theorem box30373_14_gram95_left_eq : splitChild? row30373Orientation.signs box30373_14_gram95_run0 0 0 0 5 (126057493010595) false = box30373_14_gram95_left := by decide +kernel

private def box30373_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram95_run0 0 0 0 5 (126057493010595) true).map Grid.toRows)
private def box30373_14_gram95_right : Option (Grid 12) := box30373_14_gram95_rightRows.map Grid.ofRows
private theorem box30373_14_gram95_right_eq : splitChild? row30373Orientation.signs box30373_14_gram95_run0 0 0 0 5 (126057493010595) true = box30373_14_gram95_right := by decide +kernel

private def box30373_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram95_left.bind (run row30373Orientation.signs 17 0x43924231541040934392439092104210409342314390319032509150315021509510))).map Grid.toRows)
private def box30373_14_gram96_run0 : Option (Grid 12) := box30373_14_gram96_run0Rows.map Grid.ofRows
private theorem box30373_14_gram96_run0_eq : (box30373_14_gram95_left.bind (run row30373Orientation.signs 17 0x43924231541040934392439092104210409342314390319032509150315021509510)) = box30373_14_gram96_run0 := by decide +kernel

private theorem box30373_14_gram96_run : box30373_14_gram95_left.bind (run row30373Orientation.signs 17 0x43924231541040934392439092104210409342314390319032509150315021509510) = box30373_14_gram96_run0 :=
  box30373_14_gram96_run0_eq

private def box30373_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram96_run0 0 0 0 9 (204338131404556) false).map Grid.toRows)
private def box30373_14_gram96_left : Option (Grid 12) := box30373_14_gram96_leftRows.map Grid.ofRows
private theorem box30373_14_gram96_left_eq : splitChild? row30373Orientation.signs box30373_14_gram96_run0 0 0 0 9 (204338131404556) false = box30373_14_gram96_left := by decide +kernel

private def box30373_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram96_run0 0 0 0 9 (204338131404556) true).map Grid.toRows)
private def box30373_14_gram96_right : Option (Grid 12) := box30373_14_gram96_rightRows.map Grid.ofRows
private theorem box30373_14_gram96_right_eq : splitChild? row30373Orientation.signs box30373_14_gram96_run0 0 0 0 9 (204338131404556) true = box30373_14_gram96_right := by decide +kernel

private def box30373_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram96_left.bind (run row30373Orientation.signs 32 0x84b940724231b48084b974b9b780b48084b9409384534392b4724231b297b09784757453439254314231b7804392a9724231b097729580939783985343924231319095109210))).map Grid.toRows)
private def box30373_14_gram97_run0 : Option (Grid 12) := box30373_14_gram97_run0Rows.map Grid.ofRows
private theorem box30373_14_gram97_run0_eq : (box30373_14_gram96_left.bind (run row30373Orientation.signs 32 0x84b940724231b48084b974b9b780b48084b9409384534392b4724231b297b09784757453439254314231b7804392a9724231b097729580939783985343924231319095109210)) = box30373_14_gram97_run0 := by decide +kernel

private def box30373_14_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram97_run0.bind (run row30373Orientation.signs 3 0x84b940724231))).map Grid.toRows)
private def box30373_14_gram97_run32 : Option (Grid 12) := box30373_14_gram97_run32Rows.map Grid.ofRows
private theorem box30373_14_gram97_run32_eq : (box30373_14_gram97_run0.bind (run row30373Orientation.signs 3 0x84b940724231)) = box30373_14_gram97_run32 := by decide +kernel

private theorem box30373_14_gram97_run : box30373_14_gram96_left.bind (run row30373Orientation.signs 35 0x84b940724231b48084b974b9b780b48084b9409384534392b4724231b297b09784757453439254314231b7804392a9724231b097729580939783985343924231319095109210) = box30373_14_gram97_run32 :=
  run_from_eq row30373Orientation.signs 32 3 0x84b940724231b48084b974b9b780b48084b9409384534392b4724231b297b09784757453439254314231b7804392a9724231b097729580939783985343924231319095109210 box30373_14_gram97_run0_eq (box30373_14_gram97_run32_eq)

private def box30373_14_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram97_run32 0 0 0 5 (122155548097923) false).map Grid.toRows)
private def box30373_14_gram97_left : Option (Grid 12) := box30373_14_gram97_leftRows.map Grid.ofRows
private theorem box30373_14_gram97_left_eq : splitChild? row30373Orientation.signs box30373_14_gram97_run32 0 0 0 5 (122155548097923) false = box30373_14_gram97_left := by decide +kernel

private def box30373_14_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram97_run32 0 0 0 5 (122155548097923) true).map Grid.toRows)
private def box30373_14_gram97_right : Option (Grid 12) := box30373_14_gram97_rightRows.map Grid.ofRows
private theorem box30373_14_gram97_right_eq : splitChild? row30373Orientation.signs box30373_14_gram97_run32 0 0 0 5 (122155548097923) true = box30373_14_gram97_right := by decide +kernel

private def box30373_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram97_left.bind (run row30373Orientation.signs 32 0xa072a081a2b6a192ba97a9424231b210a2b6b194b780b480b210ba9784534392a94254314231b297b097a2b6b19443924231b780b480b180b210ba97b297b0977285b1944392a94240814231b780b4808210b097a2b6817543924231ba80b7807120b210b297b0977285b194845382534392a081408154314231b780b480b1808210b0978175b194a1844093845371534392407254314231b780712084b974b9b097729543924231b780b4809210321084b9b097a0974095a19480934093978398538453439254314231b48032509150315021509510))).map Grid.toRows)
private def box30373_14_gram98_run0 : Option (Grid 12) := box30373_14_gram98_run0Rows.map Grid.ofRows
private theorem box30373_14_gram98_run0_eq : (box30373_14_gram97_left.bind (run row30373Orientation.signs 32 0xa072a081a2b6a192ba97a9424231b210a2b6b194b780b480b210ba9784534392a94254314231b297b097a2b6b19443924231b780b480b180b210ba97b297b0977285b1944392a94240814231b780b4808210b097a2b6817543924231ba80b7807120b210b297b0977285b194845382534392a081408154314231b780b480b1808210b0978175b194a1844093845371534392407254314231b780712084b974b9b097729543924231b780b4809210321084b9b097a0974095a19480934093978398538453439254314231b48032509150315021509510)) = box30373_14_gram98_run0 := by decide +kernel

private def box30373_14_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram98_run0.bind (run row30373Orientation.signs 32 0xa072a081a2b6a192ba97a9424231b210a2b6b194b780b480b210ba9784534392a94254314231b297b097a2b6b19443924231b780b480b180b210ba97b297b0977285b1944392a94240814231b780b4808210b097a2b6817543924231ba80b7807120b210b297b0977285b194845382534392a081408154314231b780b480b1808210b0978175b194a184409384537153439240725431))).map Grid.toRows)
private def box30373_14_gram98_run32 : Option (Grid 12) := box30373_14_gram98_run32Rows.map Grid.ofRows
private theorem box30373_14_gram98_run32_eq : (box30373_14_gram98_run0.bind (run row30373Orientation.signs 32 0xa072a081a2b6a192ba97a9424231b210a2b6b194b780b480b210ba9784534392a94254314231b297b097a2b6b19443924231b780b480b180b210ba97b297b0977285b1944392a94240814231b780b4808210b097a2b6817543924231ba80b7807120b210b297b0977285b194845382534392a081408154314231b780b480b1808210b0978175b194a184409384537153439240725431)) = box30373_14_gram98_run32 := by decide +kernel

private def box30373_14_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram98_run32.bind (run row30373Orientation.signs 32 0xa072a081a2b6a192ba97a9424231b210a2b6b194b780b480b210ba9784534392a94254314231b297b097a2b6b19443924231b780b480b180b210ba97b297b0977285b1944392a94240814231b780b4808210b097a2b6))).map Grid.toRows)
private def box30373_14_gram98_run64 : Option (Grid 12) := box30373_14_gram98_run64Rows.map Grid.ofRows
private theorem box30373_14_gram98_run64_eq : (box30373_14_gram98_run32.bind (run row30373Orientation.signs 32 0xa072a081a2b6a192ba97a9424231b210a2b6b194b780b480b210ba9784534392a94254314231b297b097a2b6b19443924231b780b480b180b210ba97b297b0977285b1944392a94240814231b780b4808210b097a2b6)) = box30373_14_gram98_run64 := by decide +kernel

private def box30373_14_gram98_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram98_run64.bind (run row30373Orientation.signs 11 0xa072a081a2b6a192ba97a9424231b210a2b6b194b780))).map Grid.toRows)
private def box30373_14_gram98_run96 : Option (Grid 12) := box30373_14_gram98_run96Rows.map Grid.ofRows
private theorem box30373_14_gram98_run96_eq : (box30373_14_gram98_run64.bind (run row30373Orientation.signs 11 0xa072a081a2b6a192ba97a9424231b210a2b6b194b780)) = box30373_14_gram98_run96 := by decide +kernel

private theorem box30373_14_gram98_run : box30373_14_gram97_left.bind (run row30373Orientation.signs 107 0xa072a081a2b6a192ba97a9424231b210a2b6b194b780b480b210ba9784534392a94254314231b297b097a2b6b19443924231b780b480b180b210ba97b297b0977285b1944392a94240814231b780b4808210b097a2b6817543924231ba80b7807120b210b297b0977285b194845382534392a081408154314231b780b480b1808210b0978175b194a1844093845371534392407254314231b780712084b974b9b097729543924231b780b4809210321084b9b097a0974095a19480934093978398538453439254314231b48032509150315021509510) = box30373_14_gram98_run96 :=
  run_from_eq row30373Orientation.signs 32 75 0xa072a081a2b6a192ba97a9424231b210a2b6b194b780b480b210ba9784534392a94254314231b297b097a2b6b19443924231b780b480b180b210ba97b297b0977285b1944392a94240814231b780b4808210b097a2b6817543924231ba80b7807120b210b297b0977285b194845382534392a081408154314231b780b480b1808210b0978175b194a1844093845371534392407254314231b780712084b974b9b097729543924231b780b4809210321084b9b097a0974095a19480934093978398538453439254314231b48032509150315021509510 box30373_14_gram98_run0_eq (run_from_eq row30373Orientation.signs 32 43 0xa072a081a2b6a192ba97a9424231b210a2b6b194b780b480b210ba9784534392a94254314231b297b097a2b6b19443924231b780b480b180b210ba97b297b0977285b1944392a94240814231b780b4808210b097a2b6817543924231ba80b7807120b210b297b0977285b194845382534392a081408154314231b780b480b1808210b0978175b194a184409384537153439240725431 box30373_14_gram98_run32_eq (run_from_eq row30373Orientation.signs 32 11 0xa072a081a2b6a192ba97a9424231b210a2b6b194b780b480b210ba9784534392a94254314231b297b097a2b6b19443924231b780b480b180b210ba97b297b0977285b1944392a94240814231b780b4808210b097a2b6 box30373_14_gram98_run64_eq (box30373_14_gram98_run96_eq)))

private def box30373_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram98_run96 0 0 0 9 (201842486235581) false).map Grid.toRows)
private def box30373_14_gram98_left : Option (Grid 12) := box30373_14_gram98_leftRows.map Grid.ofRows
private theorem box30373_14_gram98_left_eq : splitChild? row30373Orientation.signs box30373_14_gram98_run96 0 0 0 9 (201842486235581) false = box30373_14_gram98_left := by decide +kernel

private def box30373_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram98_run96 0 0 0 9 (201842486235581) true).map Grid.toRows)
private def box30373_14_gram98_right : Option (Grid 12) := box30373_14_gram98_rightRows.map Grid.ofRows
private theorem box30373_14_gram98_right_eq : splitChild? row30373Orientation.signs box30373_14_gram98_run96 0 0 0 9 (201842486235581) true = box30373_14_gram98_right := by decide +kernel

private def box30373_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram98_left.bind (run row30373Orientation.signs 32 0x709474a2749240524231542172a942a7a297a2b64392a9424231ba70b21074b942a7b297a297b097a097a2b67285b1944392a072a9424231b780b480b180b2108210321084b974b9ba97b297b097a2b681758093409397839853845371534392a942543142313190ba70915095109210))).map Grid.toRows)
private def box30373_14_gram99_run0 : Option (Grid 12) := box30373_14_gram99_run0Rows.map Grid.ofRows
private theorem box30373_14_gram99_run0_eq : (box30373_14_gram98_left.bind (run row30373Orientation.signs 32 0x709474a2749240524231542172a942a7a297a2b64392a9424231ba70b21074b942a7b297a297b097a097a2b67285b1944392a072a9424231b780b480b180b2108210321084b974b9ba97b297b097a2b681758093409397839853845371534392a942543142313190ba70915095109210)) = box30373_14_gram99_run0 := by decide +kernel

private def box30373_14_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram99_run0.bind (run row30373Orientation.signs 24 0x709474a2749240524231542172a942a7a297a2b64392a9424231ba70b21074b942a7b297a297b097a097a2b67285b194))).map Grid.toRows)
private def box30373_14_gram99_run32 : Option (Grid 12) := box30373_14_gram99_run32Rows.map Grid.ofRows
private theorem box30373_14_gram99_run32_eq : (box30373_14_gram99_run0.bind (run row30373Orientation.signs 24 0x709474a2749240524231542172a942a7a297a2b64392a9424231ba70b21074b942a7b297a297b097a097a2b67285b194)) = box30373_14_gram99_run32 := by decide +kernel

private theorem box30373_14_gram99_run : box30373_14_gram98_left.bind (run row30373Orientation.signs 56 0x709474a2749240524231542172a942a7a297a2b64392a9424231ba70b21074b942a7b297a297b097a097a2b67285b1944392a072a9424231b780b480b180b2108210321084b974b9ba97b297b097a2b681758093409397839853845371534392a942543142313190ba70915095109210) = box30373_14_gram99_run32 :=
  run_from_eq row30373Orientation.signs 32 24 0x709474a2749240524231542172a942a7a297a2b64392a9424231ba70b21074b942a7b297a297b097a097a2b67285b1944392a072a9424231b780b480b180b2108210321084b974b9ba97b297b097a2b681758093409397839853845371534392a942543142313190ba70915095109210 box30373_14_gram99_run0_eq (box30373_14_gram99_run32_eq)

def box30373_14_gram99 : Tree 12 := .close 56 0x709474a2749240524231542172a942a7a297a2b64392a9424231ba70b21074b942a7b297a297b097a097a2b67285b1944392a072a9424231b780b480b180b2108210321084b974b9ba97b297b097a2b681758093409397839853845371534392a942543142313190ba70915095109210
private theorem box30373_14_gram99_checked : box30373_14_gram99.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram98_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram99_run (by decide +kernel)

private def box30373_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram98_right.bind (run row30373Orientation.signs 32 0x42a74297a2b6b2a67295957397a274a2a94242313190ba7042a7a297a097a2b691434392a072a9424231ba7074b942a7b297b097a2b6728582534392a072b780b2108210321074b9ba97b297b097a2b6809397839853a94242313190ba7095109210))).map Grid.toRows)
private def box30373_14_gram100_run0 : Option (Grid 12) := box30373_14_gram100_run0Rows.map Grid.ofRows
private theorem box30373_14_gram100_run0_eq : (box30373_14_gram98_right.bind (run row30373Orientation.signs 32 0x42a74297a2b6b2a67295957397a274a2a94242313190ba7042a7a297a097a2b691434392a072a9424231ba7074b942a7b297b097a2b6728582534392a072b780b2108210321074b9ba97b297b097a2b6809397839853a94242313190ba7095109210)) = box30373_14_gram100_run0 := by decide +kernel

private def box30373_14_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram100_run0.bind (run row30373Orientation.signs 17 0x42a74297a2b6b2a67295957397a274a2a94242313190ba7042a7a297a097a2b69143))).map Grid.toRows)
private def box30373_14_gram100_run32 : Option (Grid 12) := box30373_14_gram100_run32Rows.map Grid.ofRows
private theorem box30373_14_gram100_run32_eq : (box30373_14_gram100_run0.bind (run row30373Orientation.signs 17 0x42a74297a2b6b2a67295957397a274a2a94242313190ba7042a7a297a097a2b69143)) = box30373_14_gram100_run32 := by decide +kernel

private theorem box30373_14_gram100_run : box30373_14_gram98_right.bind (run row30373Orientation.signs 49 0x42a74297a2b6b2a67295957397a274a2a94242313190ba7042a7a297a097a2b691434392a072a9424231ba7074b942a7b297b097a2b6728582534392a072b780b2108210321074b9ba97b297b097a2b6809397839853a94242313190ba7095109210) = box30373_14_gram100_run32 :=
  run_from_eq row30373Orientation.signs 32 17 0x42a74297a2b6b2a67295957397a274a2a94242313190ba7042a7a297a097a2b691434392a072a9424231ba7074b942a7b297b097a2b6728582534392a072b780b2108210321074b9ba97b297b097a2b6809397839853a94242313190ba7095109210 box30373_14_gram100_run0_eq (box30373_14_gram100_run32_eq)

def box30373_14_gram100 : Tree 12 := .close 49 0x42a74297a2b6b2a67295957397a274a2a94242313190ba7042a7a297a097a2b691434392a072a9424231ba7074b942a7b297b097a2b6728582534392a072b780b2108210321074b9ba97b297b097a2b6809397839853a94242313190ba7095109210
private theorem box30373_14_gram100_checked : box30373_14_gram100.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram98_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram100_run (by decide +kernel)

def box30373_14_gram98 : Tree 12 := .split 107 0xa072a081a2b6a192ba97a9424231b210a2b6b194b780b480b210ba9784534392a94254314231b297b097a2b6b19443924231b780b480b180b210ba97b297b0977285b1944392a94240814231b780b4808210b097a2b6817543924231ba80b7807120b210b297b0977285b194845382534392a081408154314231b780b480b1808210b0978175b194a1844093845371534392407254314231b780712084b974b9b097729543924231b780b4809210321084b9b097a0974095a19480934093978398538453439254314231b48032509150315021509510 0 9 (201842486235581) box30373_14_gram99 box30373_14_gram100
private theorem box30373_14_gram98_checked : box30373_14_gram98.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram97_left = true :=
  Tree.checkToFrom_split_eq box30373_14_gram98_run box30373_14_gram98_left_eq box30373_14_gram98_right_eq box30373_14_gram99_checked box30373_14_gram100_checked

private def box30373_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram97_right.bind (run row30373Orientation.signs 32 0x742142a7a2b674a24231ba7074b9b297b097a2b67285825371534392a0814231b780b480ba7071203120b21092108210321084b9b297b097a097b194a19480934093978398537253815380537053439240724231b480325091503150215095309510))).map Grid.toRows)
private def box30373_14_gram101_run0 : Option (Grid 12) := box30373_14_gram101_run0Rows.map Grid.ofRows
private theorem box30373_14_gram101_run0_eq : (box30373_14_gram97_right.bind (run row30373Orientation.signs 32 0x742142a7a2b674a24231ba7074b9b297b097a2b67285825371534392a0814231b780b480ba7071203120b21092108210321084b9b297b097a097b194a19480934093978398537253815380537053439240724231b480325091503150215095309510)) = box30373_14_gram101_run0 := by decide +kernel

private def box30373_14_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram101_run0.bind (run row30373Orientation.signs 17 0x742142a7a2b674a24231ba7074b9b297b097a2b67285825371534392a0814231b780))).map Grid.toRows)
private def box30373_14_gram101_run32 : Option (Grid 12) := box30373_14_gram101_run32Rows.map Grid.ofRows
private theorem box30373_14_gram101_run32_eq : (box30373_14_gram101_run0.bind (run row30373Orientation.signs 17 0x742142a7a2b674a24231ba7074b9b297b097a2b67285825371534392a0814231b780)) = box30373_14_gram101_run32 := by decide +kernel

private theorem box30373_14_gram101_run : box30373_14_gram97_right.bind (run row30373Orientation.signs 49 0x742142a7a2b674a24231ba7074b9b297b097a2b67285825371534392a0814231b780b480ba7071203120b21092108210321084b9b297b097a097b194a19480934093978398537253815380537053439240724231b480325091503150215095309510) = box30373_14_gram101_run32 :=
  run_from_eq row30373Orientation.signs 32 17 0x742142a7a2b674a24231ba7074b9b297b097a2b67285825371534392a0814231b780b480ba7071203120b21092108210321084b9b297b097a097b194a19480934093978398537253815380537053439240724231b480325091503150215095309510 box30373_14_gram101_run0_eq (box30373_14_gram101_run32_eq)

def box30373_14_gram101 : Tree 12 := .close 49 0x742142a7a2b674a24231ba7074b9b297b097a2b67285825371534392a0814231b780b480ba7071203120b21092108210321084b9b297b097a097b194a19480934093978398537253815380537053439240724231b480325091503150215095309510
private theorem box30373_14_gram101_checked : box30373_14_gram101.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram97_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram101_run (by decide +kernel)

def box30373_14_gram97 : Tree 12 := .split 35 0x84b940724231b48084b974b9b780b48084b9409384534392b4724231b297b09784757453439254314231b7804392a9724231b097729580939783985343924231319095109210 0 5 (122155548097923) box30373_14_gram98 box30373_14_gram101
private theorem box30373_14_gram97_checked : box30373_14_gram97.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram96_left = true :=
  Tree.checkToFrom_split_eq box30373_14_gram97_run box30373_14_gram97_left_eq box30373_14_gram97_right_eq box30373_14_gram98_checked box30373_14_gram101_checked

private def box30373_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram96_right.bind (run row30373Orientation.signs 28 0xb48084b9b48084b9b097409384534392a972b472543142317190b7803210b297b09784758093978398537453439254314231319095109210))).map Grid.toRows)
private def box30373_14_gram102_run0 : Option (Grid 12) := box30373_14_gram102_run0Rows.map Grid.ofRows
private theorem box30373_14_gram102_run0_eq : (box30373_14_gram96_right.bind (run row30373Orientation.signs 28 0xb48084b9b48084b9b097409384534392a972b472543142317190b7803210b297b09784758093978398537453439254314231319095109210)) = box30373_14_gram102_run0 := by decide +kernel

private theorem box30373_14_gram102_run : box30373_14_gram96_right.bind (run row30373Orientation.signs 28 0xb48084b9b48084b9b097409384534392a972b472543142317190b7803210b297b09784758093978398537453439254314231319095109210) = box30373_14_gram102_run0 :=
  box30373_14_gram102_run0_eq

private def box30373_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram102_run0 0 0 0 5 (122155548097923) false).map Grid.toRows)
private def box30373_14_gram102_left : Option (Grid 12) := box30373_14_gram102_leftRows.map Grid.ofRows
private theorem box30373_14_gram102_left_eq : splitChild? row30373Orientation.signs box30373_14_gram102_run0 0 0 0 5 (122155548097923) false = box30373_14_gram102_left := by decide +kernel

private def box30373_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram102_run0 0 0 0 5 (122155548097923) true).map Grid.toRows)
private def box30373_14_gram102_right : Option (Grid 12) := box30373_14_gram102_rightRows.map Grid.ofRows
private theorem box30373_14_gram102_right_eq : splitChild? row30373Orientation.signs box30373_14_gram102_run0 0 0 0 5 (122155548097923) true = box30373_14_gram102_right := by decide +kernel

private def box30373_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram102_left.bind (run row30373Orientation.signs 15 0xb180b194b780b48040818175a19484537153439254314231325031502150))).map Grid.toRows)
private def box30373_14_gram103_run0 : Option (Grid 12) := box30373_14_gram103_run0Rows.map Grid.ofRows
private theorem box30373_14_gram103_run0_eq : (box30373_14_gram102_left.bind (run row30373Orientation.signs 15 0xb180b194b780b48040818175a19484537153439254314231325031502150)) = box30373_14_gram103_run0 := by decide +kernel

private theorem box30373_14_gram103_run : box30373_14_gram102_left.bind (run row30373Orientation.signs 15 0xb180b194b780b48040818175a19484537153439254314231325031502150) = box30373_14_gram103_run0 :=
  box30373_14_gram103_run0_eq

private def box30373_14_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram103_run0 0 0 0 9 (206833776573531) false).map Grid.toRows)
private def box30373_14_gram103_left : Option (Grid 12) := box30373_14_gram103_leftRows.map Grid.ofRows
private theorem box30373_14_gram103_left_eq : splitChild? row30373Orientation.signs box30373_14_gram103_run0 0 0 0 9 (206833776573531) false = box30373_14_gram103_left := by decide +kernel

private def box30373_14_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram103_run0 0 0 0 9 (206833776573531) true).map Grid.toRows)
private def box30373_14_gram103_right : Option (Grid 12) := box30373_14_gram103_rightRows.map Grid.ofRows
private theorem box30373_14_gram103_right_eq : splitChild? row30373Orientation.signs box30373_14_gram103_run0 0 0 0 9 (206833776573531) true = box30373_14_gram103_right := by decide +kernel

private def box30373_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram103_left.bind (run row30373Orientation.signs 29 0xb2a6a27474924231ba703150b210921074b9b498b097a09743957295b19470939783985384534392a08132515431423131909150953095109210))).map Grid.toRows)
private def box30373_14_gram104_run0 : Option (Grid 12) := box30373_14_gram104_run0Rows.map Grid.ofRows
private theorem box30373_14_gram104_run0_eq : (box30373_14_gram103_left.bind (run row30373Orientation.signs 29 0xb2a6a27474924231ba703150b210921074b9b498b097a09743957295b19470939783985384534392a08132515431423131909150953095109210)) = box30373_14_gram104_run0 := by decide +kernel

private theorem box30373_14_gram104_run : box30373_14_gram103_left.bind (run row30373Orientation.signs 29 0xb2a6a27474924231ba703150b210921074b9b498b097a09743957295b19470939783985384534392a08132515431423131909150953095109210) = box30373_14_gram104_run0 :=
  box30373_14_gram104_run0_eq

def box30373_14_gram104 : Tree 12 := .close 29 0xb2a6a27474924231ba703150b210921074b9b498b097a09743957295b19470939783985384534392a08132515431423131909150953095109210
private theorem box30373_14_gram104_checked : box30373_14_gram104.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram103_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram104_run (by decide +kernel)

private def box30373_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram103_right.bind (run row30373Orientation.signs 29 0xb2a6a27474537253438154314231ba7032503150b21084b974b9b097a09743958175b1947093978398537153a081325154313190915095309510))).map Grid.toRows)
private def box30373_14_gram105_run0 : Option (Grid 12) := box30373_14_gram105_run0Rows.map Grid.ofRows
private theorem box30373_14_gram105_run0_eq : (box30373_14_gram103_right.bind (run row30373Orientation.signs 29 0xb2a6a27474537253438154314231ba7032503150b21084b974b9b097a09743958175b1947093978398537153a081325154313190915095309510)) = box30373_14_gram105_run0 := by decide +kernel

private theorem box30373_14_gram105_run : box30373_14_gram103_right.bind (run row30373Orientation.signs 29 0xb2a6a27474537253438154314231ba7032503150b21084b974b9b097a09743958175b1947093978398537153a081325154313190915095309510) = box30373_14_gram105_run0 :=
  box30373_14_gram105_run0_eq

def box30373_14_gram105 : Tree 12 := .close 29 0xb2a6a27474537253438154314231ba7032503150b21084b974b9b097a09743958175b1947093978398537153a081325154313190915095309510
private theorem box30373_14_gram105_checked : box30373_14_gram105.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram103_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram105_run (by decide +kernel)

def box30373_14_gram103 : Tree 12 := .split 15 0xb180b194b780b48040818175a19484537153439254314231325031502150 0 9 (206833776573531) box30373_14_gram104 box30373_14_gram105
private theorem box30373_14_gram103_checked : box30373_14_gram103.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram102_left = true :=
  Tree.checkToFrom_split_eq box30373_14_gram103_run box30373_14_gram103_left_eq box30373_14_gram103_right_eq box30373_14_gram104_checked box30373_14_gram105_checked

private def box30373_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram102_right.bind (run row30373Orientation.signs 32 0x402142a7a2b64081ba7074b9b297b097728581758253a081b780b480712092108210321084b9b097a0978175a1948093978398538453715380537053439254314231325091503150215095309510))).map Grid.toRows)
private def box30373_14_gram106_run0 : Option (Grid 12) := box30373_14_gram106_run0Rows.map Grid.ofRows
private theorem box30373_14_gram106_run0_eq : (box30373_14_gram102_right.bind (run row30373Orientation.signs 32 0x402142a7a2b64081ba7074b9b297b097728581758253a081b780b480712092108210321084b9b097a0978175a1948093978398538453715380537053439254314231325091503150215095309510)) = box30373_14_gram106_run0 := by decide +kernel

private def box30373_14_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram106_run0.bind (run row30373Orientation.signs 7 0x402142a7a2b64081ba7074b9b297))).map Grid.toRows)
private def box30373_14_gram106_run32 : Option (Grid 12) := box30373_14_gram106_run32Rows.map Grid.ofRows
private theorem box30373_14_gram106_run32_eq : (box30373_14_gram106_run0.bind (run row30373Orientation.signs 7 0x402142a7a2b64081ba7074b9b297)) = box30373_14_gram106_run32 := by decide +kernel

private theorem box30373_14_gram106_run : box30373_14_gram102_right.bind (run row30373Orientation.signs 39 0x402142a7a2b64081ba7074b9b297b097728581758253a081b780b480712092108210321084b9b097a0978175a1948093978398538453715380537053439254314231325091503150215095309510) = box30373_14_gram106_run32 :=
  run_from_eq row30373Orientation.signs 32 7 0x402142a7a2b64081ba7074b9b297b097728581758253a081b780b480712092108210321084b9b097a0978175a1948093978398538453715380537053439254314231325091503150215095309510 box30373_14_gram106_run0_eq (box30373_14_gram106_run32_eq)

def box30373_14_gram106 : Tree 12 := .close 39 0x402142a7a2b64081ba7074b9b297b097728581758253a081b780b480712092108210321084b9b097a0978175a1948093978398538453715380537053439254314231325091503150215095309510
private theorem box30373_14_gram106_checked : box30373_14_gram106.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram106_run (by decide +kernel)

def box30373_14_gram102 : Tree 12 := .split 28 0xb48084b9b48084b9b097409384534392a972b472543142317190b7803210b297b09784758093978398537453439254314231319095109210 0 5 (122155548097923) box30373_14_gram103 box30373_14_gram106
private theorem box30373_14_gram102_checked : box30373_14_gram102.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram96_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram102_run box30373_14_gram102_left_eq box30373_14_gram102_right_eq box30373_14_gram103_checked box30373_14_gram106_checked

def box30373_14_gram96 : Tree 12 := .split 17 0x43924231541040934392439092104210409342314390319032509150315021509510 0 9 (204338131404556) box30373_14_gram97 box30373_14_gram102
private theorem box30373_14_gram96_checked : box30373_14_gram96.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram95_left = true :=
  Tree.checkToFrom_split_eq box30373_14_gram96_run box30373_14_gram96_left_eq box30373_14_gram96_right_eq box30373_14_gram97_checked box30373_14_gram102_checked

private def box30373_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram95_right.bind (run row30373Orientation.signs 32 0x74a2423174b9a2b672854392b4314231b780b180ba70b27092108210b398b297b197b097a09797839853825372538153805370534391823132509150315021509530))).map Grid.toRows)
private def box30373_14_gram107_run0 : Option (Grid 12) := box30373_14_gram107_run0Rows.map Grid.ofRows
private theorem box30373_14_gram107_run0_eq : (box30373_14_gram95_right.bind (run row30373Orientation.signs 32 0x74a2423174b9a2b672854392b4314231b780b180ba70b27092108210b398b297b197b097a09797839853825372538153805370534391823132509150315021509530)) = box30373_14_gram107_run0 := by decide +kernel

private def box30373_14_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram107_run0.bind (run row30373Orientation.signs 1 0x74a2))).map Grid.toRows)
private def box30373_14_gram107_run32 : Option (Grid 12) := box30373_14_gram107_run32Rows.map Grid.ofRows
private theorem box30373_14_gram107_run32_eq : (box30373_14_gram107_run0.bind (run row30373Orientation.signs 1 0x74a2)) = box30373_14_gram107_run32 := by decide +kernel

private theorem box30373_14_gram107_run : box30373_14_gram95_right.bind (run row30373Orientation.signs 33 0x74a2423174b9a2b672854392b4314231b780b180ba70b27092108210b398b297b197b097a09797839853825372538153805370534391823132509150315021509530) = box30373_14_gram107_run32 :=
  run_from_eq row30373Orientation.signs 32 1 0x74a2423174b9a2b672854392b4314231b780b180ba70b27092108210b398b297b197b097a09797839853825372538153805370534391823132509150315021509530 box30373_14_gram107_run0_eq (box30373_14_gram107_run32_eq)

def box30373_14_gram107 : Tree 12 := .close 33 0x74a2423174b9a2b672854392b4314231b780b180ba70b27092108210b398b297b197b097a09797839853825372538153805370534391823132509150315021509530
private theorem box30373_14_gram107_checked : box30373_14_gram107.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram107_run (by decide +kernel)

def box30373_14_gram95 : Tree 12 := .split 11 0x40939172439092104093917243909210409391729210 0 5 (126057493010595) box30373_14_gram96 box30373_14_gram107
theorem box30373_14_gram95_checked : box30373_14_gram95.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram95_run box30373_14_gram95_left_eq box30373_14_gram95_right_eq box30373_14_gram96_checked box30373_14_gram107_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
