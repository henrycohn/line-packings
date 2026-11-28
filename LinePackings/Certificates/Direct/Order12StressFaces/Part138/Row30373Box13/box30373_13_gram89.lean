module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13.Bounds

/-! # Gram checks for row 30373 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30373_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram79_right.bind (run row30373Orientation.signs 18 0xb297b0974093978391724390b7809210b097409398539172439095109210409391729210))).map Grid.toRows)
private def box30373_13_gram89_run0 : Option (Grid 12) := box30373_13_gram89_run0Rows.map Grid.ofRows
private theorem box30373_13_gram89_run0_eq : (box30373_13_gram79_right.bind (run row30373Orientation.signs 18 0xb297b0974093978391724390b7809210b097409398539172439095109210409391729210)) = box30373_13_gram89_run0 := by decide +kernel

private theorem box30373_13_gram89_run : box30373_13_gram79_right.bind (run row30373Orientation.signs 18 0xb297b0974093978391724390b7809210b097409398539172439095109210409391729210) = box30373_13_gram89_run0 :=
  box30373_13_gram89_run0_eq

private def box30373_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram89_run0 0 0 0 5 (126886712420066) false).map Grid.toRows)
private def box30373_13_gram89_left : Option (Grid 12) := box30373_13_gram89_leftRows.map Grid.ofRows
private theorem box30373_13_gram89_left_eq : splitChild? row30373Orientation.signs box30373_13_gram89_run0 0 0 0 5 (126886712420066) false = box30373_13_gram89_left := by decide +kernel

private def box30373_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram89_run0 0 0 0 5 (126886712420066) true).map Grid.toRows)
private def box30373_13_gram89_right : Option (Grid 12) := box30373_13_gram89_rightRows.map Grid.ofRows
private theorem box30373_13_gram89_right_eq : splitChild? row30373Orientation.signs box30373_13_gram89_run0 0 0 0 5 (126886712420066) true = box30373_13_gram89_right := by decide +kernel

private def box30373_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram89_left.bind (run row30373Orientation.signs 17 0x54104093439242314392439092104093423143903190325091503150215095104210))).map Grid.toRows)
private def box30373_13_gram90_run0 : Option (Grid 12) := box30373_13_gram90_run0Rows.map Grid.ofRows
private theorem box30373_13_gram90_run0_eq : (box30373_13_gram89_left.bind (run row30373Orientation.signs 17 0x54104093439242314392439092104093423143903190325091503150215095104210)) = box30373_13_gram90_run0 := by decide +kernel

private theorem box30373_13_gram90_run : box30373_13_gram89_left.bind (run row30373Orientation.signs 17 0x54104093439242314392439092104093423143903190325091503150215095104210) = box30373_13_gram90_run0 :=
  box30373_13_gram90_run0_eq

private def box30373_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram90_run0 0 0 0 9 (203921278885457) false).map Grid.toRows)
private def box30373_13_gram90_left : Option (Grid 12) := box30373_13_gram90_leftRows.map Grid.ofRows
private theorem box30373_13_gram90_left_eq : splitChild? row30373Orientation.signs box30373_13_gram90_run0 0 0 0 9 (203921278885457) false = box30373_13_gram90_left := by decide +kernel

private def box30373_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram90_run0 0 0 0 9 (203921278885457) true).map Grid.toRows)
private def box30373_13_gram90_right : Option (Grid 12) := box30373_13_gram90_rightRows.map Grid.ofRows
private theorem box30373_13_gram90_right_eq : splitChild? row30373Orientation.signs box30373_13_gram90_run0 0 0 0 9 (203921278885457) true = box30373_13_gram90_right := by decide +kernel

private def box30373_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram90_left.bind (run row30373Orientation.signs 32 0xb480a0814081b78084b974b9b097b780b48084b9b097b780b48084b9b097845343925431423184754093745381534392a972b472543142317190b78031203210b297b097a1948093978398537453439254314231319095109210))).map Grid.toRows)
private def box30373_13_gram91_run0 : Option (Grid 12) := box30373_13_gram91_run0Rows.map Grid.ofRows
private theorem box30373_13_gram91_run0_eq : (box30373_13_gram90_left.bind (run row30373Orientation.signs 32 0xb480a0814081b78084b974b9b097b780b48084b9b097b780b48084b9b097845343925431423184754093745381534392a972b472543142317190b78031203210b297b097a1948093978398537453439254314231319095109210)) = box30373_13_gram91_run0 := by decide +kernel

private def box30373_13_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram91_run0.bind (run row30373Orientation.signs 13 0xb480a0814081b78084b974b9b097b780b48084b9b097b780b480))).map Grid.toRows)
private def box30373_13_gram91_run32 : Option (Grid 12) := box30373_13_gram91_run32Rows.map Grid.ofRows
private theorem box30373_13_gram91_run32_eq : (box30373_13_gram91_run0.bind (run row30373Orientation.signs 13 0xb480a0814081b78084b974b9b097b780b48084b9b097b780b480)) = box30373_13_gram91_run32 := by decide +kernel

private theorem box30373_13_gram91_run : box30373_13_gram90_left.bind (run row30373Orientation.signs 45 0xb480a0814081b78084b974b9b097b780b48084b9b097b780b48084b9b097845343925431423184754093745381534392a972b472543142317190b78031203210b297b097a1948093978398537453439254314231319095109210) = box30373_13_gram91_run32 :=
  run_from_eq row30373Orientation.signs 32 13 0xb480a0814081b78084b974b9b097b780b48084b9b097b780b48084b9b097845343925431423184754093745381534392a972b472543142317190b78031203210b297b097a1948093978398537453439254314231319095109210 box30373_13_gram91_run0_eq (box30373_13_gram91_run32_eq)

private def box30373_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram91_run32 0 0 0 5 (122879933314405) false).map Grid.toRows)
private def box30373_13_gram91_left : Option (Grid 12) := box30373_13_gram91_leftRows.map Grid.ofRows
private theorem box30373_13_gram91_left_eq : splitChild? row30373Orientation.signs box30373_13_gram91_run32 0 0 0 5 (122879933314405) false = box30373_13_gram91_left := by decide +kernel

private def box30373_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram91_run32 0 0 0 5 (122879933314405) true).map Grid.toRows)
private def box30373_13_gram91_right : Option (Grid 12) := box30373_13_gram91_rightRows.map Grid.ofRows
private theorem box30373_13_gram91_right_eq : splitChild? row30373Orientation.signs box30373_13_gram91_run32 0 0 0 5 (122879933314405) true = box30373_13_gram91_right := by decide +kernel

private def box30373_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram91_left.bind (run row30373Orientation.signs 32 0x50414021421054a742a74097a2b6b2a6a274409397a274a2a5924392a94240814231ba7042a7b297a2b64392a072a0814231ba70a2b672854392a192a072a942a081821042a7ba97a2b68175a192a94242317120b21074b9ba97b297b097a2b67285b1944392a9424231ba80b780b480b180b2108210b297b097a2b640958175b194409384537153439254314231ba80b780b48071203120b2103210b297b09772954095b1944392a08154314231b780b4809210b097a0974095a19480934093978398538453815343925431423132509150315021509510))).map Grid.toRows)
private def box30373_13_gram92_run0 : Option (Grid 12) := box30373_13_gram92_run0Rows.map Grid.ofRows
private theorem box30373_13_gram92_run0_eq : (box30373_13_gram91_left.bind (run row30373Orientation.signs 32 0x50414021421054a742a74097a2b6b2a6a274409397a274a2a5924392a94240814231ba7042a7b297a2b64392a072a0814231ba70a2b672854392a192a072a942a081821042a7ba97a2b68175a192a94242317120b21074b9ba97b297b097a2b67285b1944392a9424231ba80b780b480b180b2108210b297b097a2b640958175b194409384537153439254314231ba80b780b48071203120b2103210b297b09772954095b1944392a08154314231b780b4809210b097a0974095a19480934093978398538453815343925431423132509150315021509510)) = box30373_13_gram92_run0 := by decide +kernel

private def box30373_13_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram92_run0.bind (run row30373Orientation.signs 32 0x50414021421054a742a74097a2b6b2a6a274409397a274a2a5924392a94240814231ba7042a7b297a2b64392a072a0814231ba70a2b672854392a192a072a942a081821042a7ba97a2b68175a192a94242317120b21074b9ba97b297b097a2b67285b1944392a9424231ba80b780b480b180b2108210b297b097a2b640958175b194409384537153439254314231ba80b780b48071203120))).map Grid.toRows)
private def box30373_13_gram92_run32 : Option (Grid 12) := box30373_13_gram92_run32Rows.map Grid.ofRows
private theorem box30373_13_gram92_run32_eq : (box30373_13_gram92_run0.bind (run row30373Orientation.signs 32 0x50414021421054a742a74097a2b6b2a6a274409397a274a2a5924392a94240814231ba7042a7b297a2b64392a072a0814231ba70a2b672854392a192a072a942a081821042a7ba97a2b68175a192a94242317120b21074b9ba97b297b097a2b67285b1944392a9424231ba80b780b480b180b2108210b297b097a2b640958175b194409384537153439254314231ba80b780b48071203120)) = box30373_13_gram92_run32 := by decide +kernel

private def box30373_13_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram92_run32.bind (run row30373Orientation.signs 32 0x50414021421054a742a74097a2b6b2a6a274409397a274a2a5924392a94240814231ba7042a7b297a2b64392a072a0814231ba70a2b672854392a192a072a942a081821042a7ba97a2b68175a192a94242317120b21074b9))).map Grid.toRows)
private def box30373_13_gram92_run64 : Option (Grid 12) := box30373_13_gram92_run64Rows.map Grid.ofRows
private theorem box30373_13_gram92_run64_eq : (box30373_13_gram92_run32.bind (run row30373Orientation.signs 32 0x50414021421054a742a74097a2b6b2a6a274409397a274a2a5924392a94240814231ba7042a7b297a2b64392a072a0814231ba70a2b672854392a192a072a942a081821042a7ba97a2b68175a192a94242317120b21074b9)) = box30373_13_gram92_run64 := by decide +kernel

private def box30373_13_gram92_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram92_run64.bind (run row30373Orientation.signs 12 0x50414021421054a742a74097a2b6b2a6a274409397a274a2))).map Grid.toRows)
private def box30373_13_gram92_run96 : Option (Grid 12) := box30373_13_gram92_run96Rows.map Grid.ofRows
private theorem box30373_13_gram92_run96_eq : (box30373_13_gram92_run64.bind (run row30373Orientation.signs 12 0x50414021421054a742a74097a2b6b2a6a274409397a274a2)) = box30373_13_gram92_run96 := by decide +kernel

private theorem box30373_13_gram92_run : box30373_13_gram91_left.bind (run row30373Orientation.signs 108 0x50414021421054a742a74097a2b6b2a6a274409397a274a2a5924392a94240814231ba7042a7b297a2b64392a072a0814231ba70a2b672854392a192a072a942a081821042a7ba97a2b68175a192a94242317120b21074b9ba97b297b097a2b67285b1944392a9424231ba80b780b480b180b2108210b297b097a2b640958175b194409384537153439254314231ba80b780b48071203120b2103210b297b09772954095b1944392a08154314231b780b4809210b097a0974095a19480934093978398538453815343925431423132509150315021509510) = box30373_13_gram92_run96 :=
  run_from_eq row30373Orientation.signs 32 76 0x50414021421054a742a74097a2b6b2a6a274409397a274a2a5924392a94240814231ba7042a7b297a2b64392a072a0814231ba70a2b672854392a192a072a942a081821042a7ba97a2b68175a192a94242317120b21074b9ba97b297b097a2b67285b1944392a9424231ba80b780b480b180b2108210b297b097a2b640958175b194409384537153439254314231ba80b780b48071203120b2103210b297b09772954095b1944392a08154314231b780b4809210b097a0974095a19480934093978398538453815343925431423132509150315021509510 box30373_13_gram92_run0_eq (run_from_eq row30373Orientation.signs 32 44 0x50414021421054a742a74097a2b6b2a6a274409397a274a2a5924392a94240814231ba7042a7b297a2b64392a072a0814231ba70a2b672854392a192a072a942a081821042a7ba97a2b68175a192a94242317120b21074b9ba97b297b097a2b67285b1944392a9424231ba80b780b480b180b2108210b297b097a2b640958175b194409384537153439254314231ba80b780b48071203120 box30373_13_gram92_run32_eq (run_from_eq row30373Orientation.signs 32 12 0x50414021421054a742a74097a2b6b2a6a274409397a274a2a5924392a94240814231ba7042a7b297a2b64392a072a0814231ba70a2b672854392a192a072a942a081821042a7ba97a2b68175a192a94242317120b21074b9 box30373_13_gram92_run64_eq (box30373_13_gram92_run96_eq)))

def box30373_13_gram92 : Tree 12 := .close 108 0x50414021421054a742a74097a2b6b2a6a274409397a274a2a5924392a94240814231ba7042a7b297a2b64392a072a0814231ba70a2b672854392a192a072a942a081821042a7ba97a2b68175a192a94242317120b21074b9ba97b297b097a2b67285b1944392a9424231ba80b780b480b180b2108210b297b097a2b640958175b194409384537153439254314231ba80b780b48071203120b2103210b297b09772954095b1944392a08154314231b780b4809210b097a0974095a19480934093978398538453815343925431423132509150315021509510
private theorem box30373_13_gram92_checked : box30373_13_gram92.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram91_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram92_run (by decide +kernel)

private def box30373_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram91_right.bind (run row30373Orientation.signs 32 0x402142a7a2b6b2a6a27474a240814231ba7074b942a7b297b097a2b672858175825371534392a0814231b780b480ba707120312092108210321084b974b9b297b097a09772958175a19480939783985371538053705343924072423132509150315021509510))).map Grid.toRows)
private def box30373_13_gram93_run0 : Option (Grid 12) := box30373_13_gram93_run0Rows.map Grid.ofRows
private theorem box30373_13_gram93_run0_eq : (box30373_13_gram91_right.bind (run row30373Orientation.signs 32 0x402142a7a2b6b2a6a27474a240814231ba7074b942a7b297b097a2b672858175825371534392a0814231b780b480ba707120312092108210321084b974b9b297b097a09772958175a19480939783985371538053705343924072423132509150315021509510)) = box30373_13_gram93_run0 := by decide +kernel

private def box30373_13_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram93_run0.bind (run row30373Orientation.signs 19 0x402142a7a2b6b2a6a27474a240814231ba7074b942a7b297b097a2b672858175825371534392))).map Grid.toRows)
private def box30373_13_gram93_run32 : Option (Grid 12) := box30373_13_gram93_run32Rows.map Grid.ofRows
private theorem box30373_13_gram93_run32_eq : (box30373_13_gram93_run0.bind (run row30373Orientation.signs 19 0x402142a7a2b6b2a6a27474a240814231ba7074b942a7b297b097a2b672858175825371534392)) = box30373_13_gram93_run32 := by decide +kernel

private theorem box30373_13_gram93_run : box30373_13_gram91_right.bind (run row30373Orientation.signs 51 0x402142a7a2b6b2a6a27474a240814231ba7074b942a7b297b097a2b672858175825371534392a0814231b780b480ba707120312092108210321084b974b9b297b097a09772958175a19480939783985371538053705343924072423132509150315021509510) = box30373_13_gram93_run32 :=
  run_from_eq row30373Orientation.signs 32 19 0x402142a7a2b6b2a6a27474a240814231ba7074b942a7b297b097a2b672858175825371534392a0814231b780b480ba707120312092108210321084b974b9b297b097a09772958175a19480939783985371538053705343924072423132509150315021509510 box30373_13_gram93_run0_eq (box30373_13_gram93_run32_eq)

def box30373_13_gram93 : Tree 12 := .close 51 0x402142a7a2b6b2a6a27474a240814231ba7074b942a7b297b097a2b672858175825371534392a0814231b780b480ba707120312092108210321084b974b9b297b097a09772958175a19480939783985371538053705343924072423132509150315021509510
private theorem box30373_13_gram93_checked : box30373_13_gram93.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram91_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram93_run (by decide +kernel)

def box30373_13_gram91 : Tree 12 := .split 45 0xb480a0814081b78084b974b9b097b780b48084b9b097b780b48084b9b097845343925431423184754093745381534392a972b472543142317190b78031203210b297b097a1948093978398537453439254314231319095109210 0 5 (122879933314405) box30373_13_gram92 box30373_13_gram93
private theorem box30373_13_gram91_checked : box30373_13_gram91.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram90_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram91_run box30373_13_gram91_left_eq box30373_13_gram91_right_eq box30373_13_gram92_checked box30373_13_gram93_checked

private def box30373_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram90_right.bind (run row30373Orientation.signs 32 0xb480a0814081b78084b9b097b48084b940938453439254314231b780b097a276815376924392a972b4724231b7807120312092103210439572958475a19480939783985374534392543142313190915095109210))).map Grid.toRows)
private def box30373_13_gram94_run0 : Option (Grid 12) := box30373_13_gram94_run0Rows.map Grid.ofRows
private theorem box30373_13_gram94_run0_eq : (box30373_13_gram90_right.bind (run row30373Orientation.signs 32 0xb480a0814081b78084b9b097b48084b940938453439254314231b780b097a276815376924392a972b4724231b7807120312092103210439572958475a19480939783985374534392543142313190915095109210)) = box30373_13_gram94_run0 := by decide +kernel

private def box30373_13_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram94_run0.bind (run row30373Orientation.signs 10 0xb480a0814081b78084b9b097b48084b940938453))).map Grid.toRows)
private def box30373_13_gram94_run32 : Option (Grid 12) := box30373_13_gram94_run32Rows.map Grid.ofRows
private theorem box30373_13_gram94_run32_eq : (box30373_13_gram94_run0.bind (run row30373Orientation.signs 10 0xb480a0814081b78084b9b097b48084b940938453)) = box30373_13_gram94_run32 := by decide +kernel

private theorem box30373_13_gram94_run : box30373_13_gram90_right.bind (run row30373Orientation.signs 42 0xb480a0814081b78084b9b097b48084b940938453439254314231b780b097a276815376924392a972b4724231b7807120312092103210439572958475a19480939783985374534392543142313190915095109210) = box30373_13_gram94_run32 :=
  run_from_eq row30373Orientation.signs 32 10 0xb480a0814081b78084b9b097b48084b940938453439254314231b780b097a276815376924392a972b4724231b7807120312092103210439572958475a19480939783985374534392543142313190915095109210 box30373_13_gram94_run0_eq (box30373_13_gram94_run32_eq)

private def box30373_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram94_run32 0 0 0 5 (122879933314405) false).map Grid.toRows)
private def box30373_13_gram94_left : Option (Grid 12) := box30373_13_gram94_leftRows.map Grid.ofRows
private theorem box30373_13_gram94_left_eq : splitChild? row30373Orientation.signs box30373_13_gram94_run32 0 0 0 5 (122879933314405) false = box30373_13_gram94_left := by decide +kernel

private def box30373_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_13_gram94_run32 0 0 0 5 (122879933314405) true).map Grid.toRows)
private def box30373_13_gram94_right : Option (Grid 12) := box30373_13_gram94_rightRows.map Grid.ofRows
private theorem box30373_13_gram94_right_eq : splitChild? row30373Orientation.signs box30373_13_gram94_run32 0 0 0 5 (122879933314405) true = box30373_13_gram94_right := by decide +kernel

private def box30373_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram94_left.bind (run row30373Orientation.signs 32 0xb2a6a295a574a9545483745343815431ba7031503120921084b974b9a597b297b097a0974395729581757093978398537153a592a94254314231319032509150315021509530))).map Grid.toRows)
private def box30373_13_gram95_run0 : Option (Grid 12) := box30373_13_gram95_run0Rows.map Grid.ofRows
private theorem box30373_13_gram95_run0_eq : (box30373_13_gram94_left.bind (run row30373Orientation.signs 32 0xb2a6a295a574a9545483745343815431ba7031503120921084b974b9a597b297b097a0974395729581757093978398537153a592a94254314231319032509150315021509530)) = box30373_13_gram95_run0 := by decide +kernel

private def box30373_13_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram95_run0.bind (run row30373Orientation.signs 3 0xb2a6a295a574))).map Grid.toRows)
private def box30373_13_gram95_run32 : Option (Grid 12) := box30373_13_gram95_run32Rows.map Grid.ofRows
private theorem box30373_13_gram95_run32_eq : (box30373_13_gram95_run0.bind (run row30373Orientation.signs 3 0xb2a6a295a574)) = box30373_13_gram95_run32 := by decide +kernel

private theorem box30373_13_gram95_run : box30373_13_gram94_left.bind (run row30373Orientation.signs 35 0xb2a6a295a574a9545483745343815431ba7031503120921084b974b9a597b297b097a0974395729581757093978398537153a592a94254314231319032509150315021509530) = box30373_13_gram95_run32 :=
  run_from_eq row30373Orientation.signs 32 3 0xb2a6a295a574a9545483745343815431ba7031503120921084b974b9a597b297b097a0974395729581757093978398537153a592a94254314231319032509150315021509530 box30373_13_gram95_run0_eq (box30373_13_gram95_run32_eq)

def box30373_13_gram95 : Tree 12 := .close 35 0xb2a6a295a574a9545483745343815431ba7031503120921084b974b9a597b297b097a0974395729581757093978398537153a592a94254314231319032509150315021509530
private theorem box30373_13_gram95_checked : box30373_13_gram95.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram94_left = true :=
  Tree.checkToFrom_close_eq box30373_13_gram95_run (by decide +kernel)

private def box30373_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram94_right.bind (run row30373Orientation.signs 31 0x402142a7a2b64081ba7074b9b297b0977285817582537153a081b780b480712092108210321084b9b097a097a19481538053705332509150315021509530))).map Grid.toRows)
private def box30373_13_gram96_run0 : Option (Grid 12) := box30373_13_gram96_run0Rows.map Grid.ofRows
private theorem box30373_13_gram96_run0_eq : (box30373_13_gram94_right.bind (run row30373Orientation.signs 31 0x402142a7a2b64081ba7074b9b297b0977285817582537153a081b780b480712092108210321084b9b097a097a19481538053705332509150315021509530)) = box30373_13_gram96_run0 := by decide +kernel

private theorem box30373_13_gram96_run : box30373_13_gram94_right.bind (run row30373Orientation.signs 31 0x402142a7a2b64081ba7074b9b297b0977285817582537153a081b780b480712092108210321084b9b097a097a19481538053705332509150315021509530) = box30373_13_gram96_run0 :=
  box30373_13_gram96_run0_eq

def box30373_13_gram96 : Tree 12 := .close 31 0x402142a7a2b64081ba7074b9b297b0977285817582537153a081b780b480712092108210321084b9b097a097a19481538053705332509150315021509530
private theorem box30373_13_gram96_checked : box30373_13_gram96.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram94_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram96_run (by decide +kernel)

def box30373_13_gram94 : Tree 12 := .split 42 0xb480a0814081b78084b9b097b48084b940938453439254314231b780b097a276815376924392a972b4724231b7807120312092103210439572958475a19480939783985374534392543142313190915095109210 0 5 (122879933314405) box30373_13_gram95 box30373_13_gram96
private theorem box30373_13_gram94_checked : box30373_13_gram94.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram90_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram94_run box30373_13_gram94_left_eq box30373_13_gram94_right_eq box30373_13_gram95_checked box30373_13_gram96_checked

def box30373_13_gram90 : Tree 12 := .split 17 0x54104093439242314392439092104093423143903190325091503150215095104210 0 9 (203921278885457) box30373_13_gram91 box30373_13_gram94
private theorem box30373_13_gram90_checked : box30373_13_gram90.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram89_left = true :=
  Tree.checkToFrom_split_eq box30373_13_gram90_run box30373_13_gram90_left_eq box30373_13_gram90_right_eq box30373_13_gram91_checked box30373_13_gram94_checked

private def box30373_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram89_right.bind (run row30373Orientation.signs 32 0xb2a6a27474a24231ba7074b9b297b097a2b643957285a081b4315431b780b180ba70b270541092108210b398b397b297b097a0978175a194409397839853825372537153805370534392b17242314390b1907190b7803250915031502150953092104210))).map Grid.toRows)
private def box30373_13_gram97_run0 : Option (Grid 12) := box30373_13_gram97_run0Rows.map Grid.ofRows
private theorem box30373_13_gram97_run0_eq : (box30373_13_gram89_right.bind (run row30373Orientation.signs 32 0xb2a6a27474a24231ba7074b9b297b097a2b643957285a081b4315431b780b180ba70b270541092108210b398b397b297b097a0978175a194409397839853825372537153805370534392b17242314390b1907190b7803250915031502150953092104210)) = box30373_13_gram97_run0 := by decide +kernel

private def box30373_13_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_13_gram97_run0.bind (run row30373Orientation.signs 18 0xb2a6a27474a24231ba7074b9b297b097a2b643957285a081b4315431b780b180ba70b270))).map Grid.toRows)
private def box30373_13_gram97_run32 : Option (Grid 12) := box30373_13_gram97_run32Rows.map Grid.ofRows
private theorem box30373_13_gram97_run32_eq : (box30373_13_gram97_run0.bind (run row30373Orientation.signs 18 0xb2a6a27474a24231ba7074b9b297b097a2b643957285a081b4315431b780b180ba70b270)) = box30373_13_gram97_run32 := by decide +kernel

private theorem box30373_13_gram97_run : box30373_13_gram89_right.bind (run row30373Orientation.signs 50 0xb2a6a27474a24231ba7074b9b297b097a2b643957285a081b4315431b780b180ba70b270541092108210b398b397b297b097a0978175a194409397839853825372537153805370534392b17242314390b1907190b7803250915031502150953092104210) = box30373_13_gram97_run32 :=
  run_from_eq row30373Orientation.signs 32 18 0xb2a6a27474a24231ba7074b9b297b097a2b643957285a081b4315431b780b180ba70b270541092108210b398b397b297b097a0978175a194409397839853825372537153805370534392b17242314390b1907190b7803250915031502150953092104210 box30373_13_gram97_run0_eq (box30373_13_gram97_run32_eq)

def box30373_13_gram97 : Tree 12 := .close 50 0xb2a6a27474a24231ba7074b9b297b097a2b643957285a081b4315431b780b180ba70b270541092108210b398b397b297b097a0978175a194409397839853825372537153805370534392b17242314390b1907190b7803250915031502150953092104210
private theorem box30373_13_gram97_checked : box30373_13_gram97.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram89_right = true :=
  Tree.checkToFrom_close_eq box30373_13_gram97_run (by decide +kernel)

def box30373_13_gram89 : Tree 12 := .split 18 0xb297b0974093978391724390b7809210b097409398539172439095109210409391729210 0 5 (126886712420066) box30373_13_gram90 box30373_13_gram97
theorem box30373_13_gram89_checked : box30373_13_gram89.checkToFrom row30373Orientation.signs (fun _ => false) box30373_13_gram79_right = true :=
  Tree.checkToFrom_split_eq box30373_13_gram89_run box30373_13_gram89_left_eq box30373_13_gram89_right_eq box30373_13_gram90_checked box30373_13_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
