module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram226_left.bind (run row17503Orientation.signs 2 0x91a887a1))).map Grid.toRows)
private def box17503_15_gram227_run0 : Option (Grid 11) := box17503_15_gram227_run0Rows.map Grid.ofRows
private theorem box17503_15_gram227_run0_eq : (box17503_15_gram226_left.bind (run row17503Orientation.signs 2 0x91a887a1)) = box17503_15_gram227_run0 := by decide +kernel

private theorem box17503_15_gram227_run : box17503_15_gram226_left.bind (run row17503Orientation.signs 2 0x91a887a1) = box17503_15_gram227_run0 :=
  box17503_15_gram227_run0_eq

private def box17503_15_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram227_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram227_left : Option (Grid 11) := box17503_15_gram227_leftRows.map Grid.ofRows
private theorem box17503_15_gram227_left_eq : splitChild? row17503Orientation.signs box17503_15_gram227_run0 0 0 1 8 (129488755795221) false = box17503_15_gram227_left := by decide +kernel

private def box17503_15_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram227_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram227_right : Option (Grid 11) := box17503_15_gram227_rightRows.map Grid.ofRows
private theorem box17503_15_gram227_right_eq : splitChild? row17503Orientation.signs box17503_15_gram227_run0 0 0 1 8 (129488755795221) true = box17503_15_gram227_right := by decide +kernel

private def box17503_15_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram227_left.bind (run row17503Orientation.signs 8 0x74834381a0419041a98484a1a08140818031))).map Grid.toRows)
private def box17503_15_gram228_run0 : Option (Grid 11) := box17503_15_gram228_run0Rows.map Grid.ofRows
private theorem box17503_15_gram228_run0_eq : (box17503_15_gram227_left.bind (run row17503Orientation.signs 8 0x74834381a0419041a98484a1a08140818031)) = box17503_15_gram228_run0 := by decide +kernel

private def box17503_15_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram228_run0.bind (run row17503Orientation.signs 1 0x7483))).map Grid.toRows)
private def box17503_15_gram228_run8 : Option (Grid 11) := box17503_15_gram228_run8Rows.map Grid.ofRows
private theorem box17503_15_gram228_run8_eq : (box17503_15_gram228_run0.bind (run row17503Orientation.signs 1 0x7483)) = box17503_15_gram228_run8 := by decide +kernel

private theorem box17503_15_gram228_run : box17503_15_gram227_left.bind (run row17503Orientation.signs 9 0x74834381a0419041a98484a1a08140818031) = box17503_15_gram228_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x74834381a0419041a98484a1a08140818031 box17503_15_gram228_run0_eq (box17503_15_gram228_run8_eq)

private def box17503_15_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram228_run8 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram228_left : Option (Grid 11) := box17503_15_gram228_leftRows.map Grid.ofRows
private theorem box17503_15_gram228_left_eq : splitChild? row17503Orientation.signs box17503_15_gram228_run8 0 0 1 10 (90587810997658) false = box17503_15_gram228_left := by decide +kernel

private def box17503_15_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram228_run8 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram228_right : Option (Grid 11) := box17503_15_gram228_rightRows.map Grid.ofRows
private theorem box17503_15_gram228_right_eq : splitChild? row17503Orientation.signs box17503_15_gram228_run8 0 0 1 10 (90587810997658) true = box17503_15_gram228_right := by decide +kernel

private def box17503_15_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram228_left.bind (run row17503Orientation.signs 5 0x64a9a98097a190a1a041))).map Grid.toRows)
private def box17503_15_gram229_run0 : Option (Grid 11) := box17503_15_gram229_run0Rows.map Grid.ofRows
private theorem box17503_15_gram229_run0_eq : (box17503_15_gram228_left.bind (run row17503Orientation.signs 5 0x64a9a98097a190a1a041)) = box17503_15_gram229_run0 := by decide +kernel

private theorem box17503_15_gram229_run : box17503_15_gram228_left.bind (run row17503Orientation.signs 5 0x64a9a98097a190a1a041) = box17503_15_gram229_run0 :=
  box17503_15_gram229_run0_eq

private def box17503_15_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram229_run0 0 0 8 10 (-188816934543098) false).map Grid.toRows)
private def box17503_15_gram229_left : Option (Grid 11) := box17503_15_gram229_leftRows.map Grid.ofRows
private theorem box17503_15_gram229_left_eq : splitChild? row17503Orientation.signs box17503_15_gram229_run0 0 0 8 10 (-188816934543098) false = box17503_15_gram229_left := by decide +kernel

private def box17503_15_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram229_run0 0 0 8 10 (-188816934543098) true).map Grid.toRows)
private def box17503_15_gram229_right : Option (Grid 11) := box17503_15_gram229_rightRows.map Grid.ofRows
private theorem box17503_15_gram229_right_eq : splitChild? row17503Orientation.signs box17503_15_gram229_run0 0 0 8 10 (-188816934543098) true = box17503_15_gram229_right := by decide +kernel

private def box17503_15_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram229_left.bind (run row17503Orientation.signs 8 0x52a1a27172612180824061a951a95198429682a5a28595a192a142814081a6712180824084a964a961a995a8429661947183518392a042a021a0a98064a953a891a851a890a8a098a38487a190a1a3814381a08184a0a980))).map Grid.toRows)
private def box17503_15_gram230_run0 : Option (Grid 11) := box17503_15_gram230_run0Rows.map Grid.ofRows
private theorem box17503_15_gram230_run0_eq : (box17503_15_gram229_left.bind (run row17503Orientation.signs 8 0x52a1a27172612180824061a951a95198429682a5a28595a192a142814081a6712180824084a964a961a995a8429661947183518392a042a021a0a98064a953a891a851a890a8a098a38487a190a1a3814381a08184a0a980)) = box17503_15_gram230_run0 := by decide +kernel

private def box17503_15_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram230_run0.bind (run row17503Orientation.signs 8 0x52a1a27172612180824061a951a95198429682a5a28595a192a142814081a6712180824084a964a961a995a8429661947183518392a042a021a0a98064a953a891a851a890a8a098))).map Grid.toRows)
private def box17503_15_gram230_run8 : Option (Grid 11) := box17503_15_gram230_run8Rows.map Grid.ofRows
private theorem box17503_15_gram230_run8_eq : (box17503_15_gram230_run0.bind (run row17503Orientation.signs 8 0x52a1a27172612180824061a951a95198429682a5a28595a192a142814081a6712180824084a964a961a995a8429661947183518392a042a021a0a98064a953a891a851a890a8a098)) = box17503_15_gram230_run8 := by decide +kernel

private def box17503_15_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram230_run8.bind (run row17503Orientation.signs 8 0x52a1a27172612180824061a951a95198429682a5a28595a192a142814081a6712180824084a964a961a995a8429661947183518392a042a0))).map Grid.toRows)
private def box17503_15_gram230_run16 : Option (Grid 11) := box17503_15_gram230_run16Rows.map Grid.ofRows
private theorem box17503_15_gram230_run16_eq : (box17503_15_gram230_run8.bind (run row17503Orientation.signs 8 0x52a1a27172612180824061a951a95198429682a5a28595a192a142814081a6712180824084a964a961a995a8429661947183518392a042a0)) = box17503_15_gram230_run16 := by decide +kernel

private def box17503_15_gram230_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram230_run16.bind (run row17503Orientation.signs 8 0x52a1a27172612180824061a951a95198429682a5a28595a192a142814081a6712180824084a964a9))).map Grid.toRows)
private def box17503_15_gram230_run24 : Option (Grid 11) := box17503_15_gram230_run24Rows.map Grid.ofRows
private theorem box17503_15_gram230_run24_eq : (box17503_15_gram230_run16.bind (run row17503Orientation.signs 8 0x52a1a27172612180824061a951a95198429682a5a28595a192a142814081a6712180824084a964a9)) = box17503_15_gram230_run24 := by decide +kernel

private def box17503_15_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram230_run24.bind (run row17503Orientation.signs 8 0x52a1a27172612180824061a951a95198429682a5a28595a1))).map Grid.toRows)
private def box17503_15_gram230_run32 : Option (Grid 11) := box17503_15_gram230_run32Rows.map Grid.ofRows
private theorem box17503_15_gram230_run32_eq : (box17503_15_gram230_run24.bind (run row17503Orientation.signs 8 0x52a1a27172612180824061a951a95198429682a5a28595a1)) = box17503_15_gram230_run32 := by decide +kernel

private def box17503_15_gram230_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram230_run32.bind (run row17503Orientation.signs 4 0x52a1a27172612180))).map Grid.toRows)
private def box17503_15_gram230_run40 : Option (Grid 11) := box17503_15_gram230_run40Rows.map Grid.ofRows
private theorem box17503_15_gram230_run40_eq : (box17503_15_gram230_run32.bind (run row17503Orientation.signs 4 0x52a1a27172612180)) = box17503_15_gram230_run40 := by decide +kernel

private theorem box17503_15_gram230_run : box17503_15_gram229_left.bind (run row17503Orientation.signs 44 0x52a1a27172612180824061a951a95198429682a5a28595a192a142814081a6712180824084a964a961a995a8429661947183518392a042a021a0a98064a953a891a851a890a8a098a38487a190a1a3814381a08184a0a980) = box17503_15_gram230_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x52a1a27172612180824061a951a95198429682a5a28595a192a142814081a6712180824084a964a961a995a8429661947183518392a042a021a0a98064a953a891a851a890a8a098a38487a190a1a3814381a08184a0a980 box17503_15_gram230_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x52a1a27172612180824061a951a95198429682a5a28595a192a142814081a6712180824084a964a961a995a8429661947183518392a042a021a0a98064a953a891a851a890a8a098 box17503_15_gram230_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x52a1a27172612180824061a951a95198429682a5a28595a192a142814081a6712180824084a964a961a995a8429661947183518392a042a0 box17503_15_gram230_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x52a1a27172612180824061a951a95198429682a5a28595a192a142814081a6712180824084a964a9 box17503_15_gram230_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x52a1a27172612180824061a951a95198429682a5a28595a1 box17503_15_gram230_run32_eq (box17503_15_gram230_run40_eq)))))

def box17503_15_gram230 : Tree 11 := .close 44 0x52a1a27172612180824061a951a95198429682a5a28595a192a142814081a6712180824084a964a961a995a8429661947183518392a042a021a0a98064a953a891a851a890a8a098a38487a190a1a3814381a08184a0a980
private theorem box17503_15_gram230_checked : box17503_15_gram230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram229_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram230_run (by decide +kernel)

private def box17503_15_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram229_right.bind (run row17503Orientation.signs 4 0xa38553a8a38553a8))).map Grid.toRows)
private def box17503_15_gram231_run0 : Option (Grid 11) := box17503_15_gram231_run0Rows.map Grid.ofRows
private theorem box17503_15_gram231_run0_eq : (box17503_15_gram229_right.bind (run row17503Orientation.signs 4 0xa38553a8a38553a8)) = box17503_15_gram231_run0 := by decide +kernel

private theorem box17503_15_gram231_run : box17503_15_gram229_right.bind (run row17503Orientation.signs 4 0xa38553a8a38553a8) = box17503_15_gram231_run0 :=
  box17503_15_gram231_run0_eq

private def box17503_15_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram231_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram231_left : Option (Grid 11) := box17503_15_gram231_leftRows.map Grid.ofRows
private theorem box17503_15_gram231_left_eq : splitChild? row17503Orientation.signs box17503_15_gram231_run0 0 0 1 8 (117554285930045) false = box17503_15_gram231_left := by decide +kernel

private def box17503_15_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram231_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram231_right : Option (Grid 11) := box17503_15_gram231_rightRows.map Grid.ofRows
private theorem box17503_15_gram231_right_eq : splitChild? row17503Orientation.signs box17503_15_gram231_run0 0 0 1 8 (117554285930045) true = box17503_15_gram231_right := by decide +kernel

private def box17503_15_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram231_left.bind (run row17503Orientation.signs 8 0x217661947183648272a1872182a0a28042802180824064a97296429682a5a28592a182a142a14081a25142a0a980218051a85183a08190818031))).map Grid.toRows)
private def box17503_15_gram232_run0 : Option (Grid 11) := box17503_15_gram232_run0Rows.map Grid.ofRows
private theorem box17503_15_gram232_run0_eq : (box17503_15_gram231_left.bind (run row17503Orientation.signs 8 0x217661947183648272a1872182a0a28042802180824064a97296429682a5a28592a182a142a14081a25142a0a980218051a85183a08190818031)) = box17503_15_gram232_run0 := by decide +kernel

private def box17503_15_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram232_run0.bind (run row17503Orientation.signs 8 0x217661947183648272a1872182a0a28042802180824064a97296429682a5a28592a182a142a14081a251))).map Grid.toRows)
private def box17503_15_gram232_run8 : Option (Grid 11) := box17503_15_gram232_run8Rows.map Grid.ofRows
private theorem box17503_15_gram232_run8_eq : (box17503_15_gram232_run0.bind (run row17503Orientation.signs 8 0x217661947183648272a1872182a0a28042802180824064a97296429682a5a28592a182a142a14081a251)) = box17503_15_gram232_run8 := by decide +kernel

private def box17503_15_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram232_run8.bind (run row17503Orientation.signs 8 0x217661947183648272a1872182a0a28042802180824064a97296))).map Grid.toRows)
private def box17503_15_gram232_run16 : Option (Grid 11) := box17503_15_gram232_run16Rows.map Grid.ofRows
private theorem box17503_15_gram232_run16_eq : (box17503_15_gram232_run8.bind (run row17503Orientation.signs 8 0x217661947183648272a1872182a0a28042802180824064a97296)) = box17503_15_gram232_run16 := by decide +kernel

private def box17503_15_gram232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram232_run16.bind (run row17503Orientation.signs 5 0x217661947183648272a1))).map Grid.toRows)
private def box17503_15_gram232_run24 : Option (Grid 11) := box17503_15_gram232_run24Rows.map Grid.ofRows
private theorem box17503_15_gram232_run24_eq : (box17503_15_gram232_run16.bind (run row17503Orientation.signs 5 0x217661947183648272a1)) = box17503_15_gram232_run24 := by decide +kernel

private theorem box17503_15_gram232_run : box17503_15_gram231_left.bind (run row17503Orientation.signs 29 0x217661947183648272a1872182a0a28042802180824064a97296429682a5a28592a182a142a14081a25142a0a980218051a85183a08190818031) = box17503_15_gram232_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x217661947183648272a1872182a0a28042802180824064a97296429682a5a28592a182a142a14081a25142a0a980218051a85183a08190818031 box17503_15_gram232_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x217661947183648272a1872182a0a28042802180824064a97296429682a5a28592a182a142a14081a251 box17503_15_gram232_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x217661947183648272a1872182a0a28042802180824064a97296 box17503_15_gram232_run16_eq (box17503_15_gram232_run24_eq)))

def box17503_15_gram232 : Tree 11 := .close 29 0x217661947183648272a1872182a0a28042802180824064a97296429682a5a28592a182a142a14081a25142a0a980218051a85183a08190818031
private theorem box17503_15_gram232_checked : box17503_15_gram232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram231_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram232_run (by decide +kernel)

private def box17503_15_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram231_right.bind (run row17503Orientation.signs 8 0x4296927692a172a1a2514280218064a951a8518397a142a021a0a98053a8718387a184a140a1a381a08190818031))).map Grid.toRows)
private def box17503_15_gram233_run0 : Option (Grid 11) := box17503_15_gram233_run0Rows.map Grid.ofRows
private theorem box17503_15_gram233_run0_eq : (box17503_15_gram231_right.bind (run row17503Orientation.signs 8 0x4296927692a172a1a2514280218064a951a8518397a142a021a0a98053a8718387a184a140a1a381a08190818031)) = box17503_15_gram233_run0 := by decide +kernel

private def box17503_15_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram233_run0.bind (run row17503Orientation.signs 8 0x4296927692a172a1a2514280218064a951a8518397a142a021a0a98053a8))).map Grid.toRows)
private def box17503_15_gram233_run8 : Option (Grid 11) := box17503_15_gram233_run8Rows.map Grid.ofRows
private theorem box17503_15_gram233_run8_eq : (box17503_15_gram233_run0.bind (run row17503Orientation.signs 8 0x4296927692a172a1a2514280218064a951a8518397a142a021a0a98053a8)) = box17503_15_gram233_run8 := by decide +kernel

private def box17503_15_gram233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram233_run8.bind (run row17503Orientation.signs 7 0x4296927692a172a1a25142802180))).map Grid.toRows)
private def box17503_15_gram233_run16 : Option (Grid 11) := box17503_15_gram233_run16Rows.map Grid.ofRows
private theorem box17503_15_gram233_run16_eq : (box17503_15_gram233_run8.bind (run row17503Orientation.signs 7 0x4296927692a172a1a25142802180)) = box17503_15_gram233_run16 := by decide +kernel

private theorem box17503_15_gram233_run : box17503_15_gram231_right.bind (run row17503Orientation.signs 23 0x4296927692a172a1a2514280218064a951a8518397a142a021a0a98053a8718387a184a140a1a381a08190818031) = box17503_15_gram233_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x4296927692a172a1a2514280218064a951a8518397a142a021a0a98053a8718387a184a140a1a381a08190818031 box17503_15_gram233_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x4296927692a172a1a2514280218064a951a8518397a142a021a0a98053a8 box17503_15_gram233_run8_eq (box17503_15_gram233_run16_eq))

def box17503_15_gram233 : Tree 11 := .close 23 0x4296927692a172a1a2514280218064a951a8518397a142a021a0a98053a8718387a184a140a1a381a08190818031
private theorem box17503_15_gram233_checked : box17503_15_gram233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram231_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram233_run (by decide +kernel)

def box17503_15_gram231 : Tree 11 := .split 4 0xa38553a8a38553a8 1 8 (117554285930045) box17503_15_gram232 box17503_15_gram233
private theorem box17503_15_gram231_checked : box17503_15_gram231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram229_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram231_run box17503_15_gram231_left_eq box17503_15_gram231_right_eq box17503_15_gram232_checked box17503_15_gram233_checked

def box17503_15_gram229 : Tree 11 := .split 5 0x64a9a98097a190a1a041 8 10 (-188816934543098) box17503_15_gram230 box17503_15_gram231
private theorem box17503_15_gram229_checked : box17503_15_gram229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram228_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram229_run box17503_15_gram229_left_eq box17503_15_gram229_right_eq box17503_15_gram230_checked box17503_15_gram231_checked

private def box17503_15_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram228_right.bind (run row17503Orientation.signs 8 0x619464a9a98097a174a190a191a4718387a1a381a081))).map Grid.toRows)
private def box17503_15_gram234_run0 : Option (Grid 11) := box17503_15_gram234_run0Rows.map Grid.ofRows
private theorem box17503_15_gram234_run0_eq : (box17503_15_gram228_right.bind (run row17503Orientation.signs 8 0x619464a9a98097a174a190a191a4718387a1a381a081)) = box17503_15_gram234_run0 := by decide +kernel

private def box17503_15_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram234_run0.bind (run row17503Orientation.signs 3 0x619464a9a980))).map Grid.toRows)
private def box17503_15_gram234_run8 : Option (Grid 11) := box17503_15_gram234_run8Rows.map Grid.ofRows
private theorem box17503_15_gram234_run8_eq : (box17503_15_gram234_run0.bind (run row17503Orientation.signs 3 0x619464a9a980)) = box17503_15_gram234_run8 := by decide +kernel

private theorem box17503_15_gram234_run : box17503_15_gram228_right.bind (run row17503Orientation.signs 11 0x619464a9a98097a174a190a191a4718387a1a381a081) = box17503_15_gram234_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x619464a9a98097a174a190a191a4718387a1a381a081 box17503_15_gram234_run0_eq (box17503_15_gram234_run8_eq)

private def box17503_15_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram234_run8 0 0 8 10 (-188816934543098) false).map Grid.toRows)
private def box17503_15_gram234_left : Option (Grid 11) := box17503_15_gram234_leftRows.map Grid.ofRows
private theorem box17503_15_gram234_left_eq : splitChild? row17503Orientation.signs box17503_15_gram234_run8 0 0 8 10 (-188816934543098) false = box17503_15_gram234_left := by decide +kernel

private def box17503_15_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram234_run8 0 0 8 10 (-188816934543098) true).map Grid.toRows)
private def box17503_15_gram234_right : Option (Grid 11) := box17503_15_gram234_rightRows.map Grid.ofRows
private theorem box17503_15_gram234_right_eq : splitChild? row17503Orientation.signs box17503_15_gram234_run8 0 0 8 10 (-188816934543098) true = box17503_15_gram234_right := by decide +kernel

private def box17503_15_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram234_left.bind (run row17503Orientation.signs 8 0xa052a27172612180824081a950a9a098729642966194718342a190a192a042a021a0a98087a984a964a995a891a890a8a09887a190a1a081a980))).map Grid.toRows)
private def box17503_15_gram235_run0 : Option (Grid 11) := box17503_15_gram235_run0Rows.map Grid.ofRows
private theorem box17503_15_gram235_run0_eq : (box17503_15_gram234_left.bind (run row17503Orientation.signs 8 0xa052a27172612180824081a950a9a098729642966194718342a190a192a042a021a0a98087a984a964a995a891a890a8a09887a190a1a081a980)) = box17503_15_gram235_run0 := by decide +kernel

private def box17503_15_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram235_run0.bind (run row17503Orientation.signs 8 0xa052a27172612180824081a950a9a098729642966194718342a190a192a042a021a0a98087a984a964a9))).map Grid.toRows)
private def box17503_15_gram235_run8 : Option (Grid 11) := box17503_15_gram235_run8Rows.map Grid.ofRows
private theorem box17503_15_gram235_run8_eq : (box17503_15_gram235_run0.bind (run row17503Orientation.signs 8 0xa052a27172612180824081a950a9a098729642966194718342a190a192a042a021a0a98087a984a964a9)) = box17503_15_gram235_run8 := by decide +kernel

private def box17503_15_gram235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram235_run8.bind (run row17503Orientation.signs 8 0xa052a27172612180824081a950a9a098729642966194718342a1))).map Grid.toRows)
private def box17503_15_gram235_run16 : Option (Grid 11) := box17503_15_gram235_run16Rows.map Grid.ofRows
private theorem box17503_15_gram235_run16_eq : (box17503_15_gram235_run8.bind (run row17503Orientation.signs 8 0xa052a27172612180824081a950a9a098729642966194718342a1)) = box17503_15_gram235_run16 := by decide +kernel

private def box17503_15_gram235_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram235_run16.bind (run row17503Orientation.signs 5 0xa052a271726121808240))).map Grid.toRows)
private def box17503_15_gram235_run24 : Option (Grid 11) := box17503_15_gram235_run24Rows.map Grid.ofRows
private theorem box17503_15_gram235_run24_eq : (box17503_15_gram235_run16.bind (run row17503Orientation.signs 5 0xa052a271726121808240)) = box17503_15_gram235_run24 := by decide +kernel

private theorem box17503_15_gram235_run : box17503_15_gram234_left.bind (run row17503Orientation.signs 29 0xa052a27172612180824081a950a9a098729642966194718342a190a192a042a021a0a98087a984a964a995a891a890a8a09887a190a1a081a980) = box17503_15_gram235_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa052a27172612180824081a950a9a098729642966194718342a190a192a042a021a0a98087a984a964a995a891a890a8a09887a190a1a081a980 box17503_15_gram235_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa052a27172612180824081a950a9a098729642966194718342a190a192a042a021a0a98087a984a964a9 box17503_15_gram235_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa052a27172612180824081a950a9a098729642966194718342a1 box17503_15_gram235_run16_eq (box17503_15_gram235_run24_eq)))

def box17503_15_gram235 : Tree 11 := .close 29 0xa052a27172612180824081a950a9a098729642966194718342a190a192a042a021a0a98087a984a964a995a891a890a8a09887a190a1a081a980
private theorem box17503_15_gram235_checked : box17503_15_gram235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram234_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram235_run (by decide +kernel)

private def box17503_15_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram234_right.bind (run row17503Orientation.signs 8 0x518353a8a38553a8a38542a021a053a882a5a385a28595a8))).map Grid.toRows)
private def box17503_15_gram236_run0 : Option (Grid 11) := box17503_15_gram236_run0Rows.map Grid.ofRows
private theorem box17503_15_gram236_run0_eq : (box17503_15_gram234_right.bind (run row17503Orientation.signs 8 0x518353a8a38553a8a38542a021a053a882a5a385a28595a8)) = box17503_15_gram236_run0 := by decide +kernel

private def box17503_15_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram236_run0.bind (run row17503Orientation.signs 4 0x518353a8a38553a8))).map Grid.toRows)
private def box17503_15_gram236_run8 : Option (Grid 11) := box17503_15_gram236_run8Rows.map Grid.ofRows
private theorem box17503_15_gram236_run8_eq : (box17503_15_gram236_run0.bind (run row17503Orientation.signs 4 0x518353a8a38553a8)) = box17503_15_gram236_run8 := by decide +kernel

private theorem box17503_15_gram236_run : box17503_15_gram234_right.bind (run row17503Orientation.signs 12 0x518353a8a38553a8a38542a021a053a882a5a385a28595a8) = box17503_15_gram236_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x518353a8a38553a8a38542a021a053a882a5a385a28595a8 box17503_15_gram236_run0_eq (box17503_15_gram236_run8_eq)

private def box17503_15_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram236_run8 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram236_left : Option (Grid 11) := box17503_15_gram236_leftRows.map Grid.ofRows
private theorem box17503_15_gram236_left_eq : splitChild? row17503Orientation.signs box17503_15_gram236_run8 0 0 1 8 (117554285930045) false = box17503_15_gram236_left := by decide +kernel

private def box17503_15_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram236_run8 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram236_right : Option (Grid 11) := box17503_15_gram236_rightRows.map Grid.ofRows
private theorem box17503_15_gram236_right_eq : splitChild? row17503Orientation.signs box17503_15_gram236_run8 0 0 1 8 (117554285930045) true = box17503_15_gram236_right := by decide +kernel

private def box17503_15_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram236_left.bind (run row17503Orientation.signs 8 0x8642867187214280218082407296427682a5a28592a172a1a2512180824051a872964296518384a192a14281408180312180))).map Grid.toRows)
private def box17503_15_gram237_run0 : Option (Grid 11) := box17503_15_gram237_run0Rows.map Grid.ofRows
private theorem box17503_15_gram237_run0_eq : (box17503_15_gram236_left.bind (run row17503Orientation.signs 8 0x8642867187214280218082407296427682a5a28592a172a1a2512180824051a872964296518384a192a14281408180312180)) = box17503_15_gram237_run0 := by decide +kernel

private def box17503_15_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram237_run0.bind (run row17503Orientation.signs 8 0x8642867187214280218082407296427682a5a28592a172a1a2512180824051a87296))).map Grid.toRows)
private def box17503_15_gram237_run8 : Option (Grid 11) := box17503_15_gram237_run8Rows.map Grid.ofRows
private theorem box17503_15_gram237_run8_eq : (box17503_15_gram237_run0.bind (run row17503Orientation.signs 8 0x8642867187214280218082407296427682a5a28592a172a1a2512180824051a87296)) = box17503_15_gram237_run8 := by decide +kernel

private def box17503_15_gram237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram237_run8.bind (run row17503Orientation.signs 8 0x8642867187214280218082407296427682a5))).map Grid.toRows)
private def box17503_15_gram237_run16 : Option (Grid 11) := box17503_15_gram237_run16Rows.map Grid.ofRows
private theorem box17503_15_gram237_run16_eq : (box17503_15_gram237_run8.bind (run row17503Orientation.signs 8 0x8642867187214280218082407296427682a5)) = box17503_15_gram237_run16 := by decide +kernel

private def box17503_15_gram237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram237_run16.bind (run row17503Orientation.signs 1 0x8642))).map Grid.toRows)
private def box17503_15_gram237_run24 : Option (Grid 11) := box17503_15_gram237_run24Rows.map Grid.ofRows
private theorem box17503_15_gram237_run24_eq : (box17503_15_gram237_run16.bind (run row17503Orientation.signs 1 0x8642)) = box17503_15_gram237_run24 := by decide +kernel

private theorem box17503_15_gram237_run : box17503_15_gram236_left.bind (run row17503Orientation.signs 25 0x8642867187214280218082407296427682a5a28592a172a1a2512180824051a872964296518384a192a14281408180312180) = box17503_15_gram237_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8642867187214280218082407296427682a5a28592a172a1a2512180824051a872964296518384a192a14281408180312180 box17503_15_gram237_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8642867187214280218082407296427682a5a28592a172a1a2512180824051a87296 box17503_15_gram237_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8642867187214280218082407296427682a5 box17503_15_gram237_run16_eq (box17503_15_gram237_run24_eq)))

def box17503_15_gram237 : Tree 11 := .close 25 0x8642867187214280218082407296427682a5a28592a172a1a2512180824051a872964296518384a192a14281408180312180
private theorem box17503_15_gram237_checked : box17503_15_gram237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram236_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram237_run (by decide +kernel)

private def box17503_15_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram236_right.bind (run row17503Orientation.signs 8 0x864286718721842142802180824072964296927682a5a2856194824392a1a251725142802180321064a95198429695a397a175a19381438192a042a021a0a98091a851a890a8a398718387a184a1a3819381a081908140818031))).map Grid.toRows)
private def box17503_15_gram238_run0 : Option (Grid 11) := box17503_15_gram238_run0Rows.map Grid.ofRows
private theorem box17503_15_gram238_run0_eq : (box17503_15_gram236_right.bind (run row17503Orientation.signs 8 0x864286718721842142802180824072964296927682a5a2856194824392a1a251725142802180321064a95198429695a397a175a19381438192a042a021a0a98091a851a890a8a398718387a184a1a3819381a081908140818031)) = box17503_15_gram238_run0 := by decide +kernel

private def box17503_15_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram238_run0.bind (run row17503Orientation.signs 8 0x864286718721842142802180824072964296927682a5a2856194824392a1a251725142802180321064a95198429695a397a175a19381438192a042a021a0a98091a851a890a8a3987183))).map Grid.toRows)
private def box17503_15_gram238_run8 : Option (Grid 11) := box17503_15_gram238_run8Rows.map Grid.ofRows
private theorem box17503_15_gram238_run8_eq : (box17503_15_gram238_run0.bind (run row17503Orientation.signs 8 0x864286718721842142802180824072964296927682a5a2856194824392a1a251725142802180321064a95198429695a397a175a19381438192a042a021a0a98091a851a890a8a3987183)) = box17503_15_gram238_run8 := by decide +kernel

private def box17503_15_gram238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram238_run8.bind (run row17503Orientation.signs 8 0x864286718721842142802180824072964296927682a5a2856194824392a1a251725142802180321064a95198429695a397a175a19381438192a0))).map Grid.toRows)
private def box17503_15_gram238_run16 : Option (Grid 11) := box17503_15_gram238_run16Rows.map Grid.ofRows
private theorem box17503_15_gram238_run16_eq : (box17503_15_gram238_run8.bind (run row17503Orientation.signs 8 0x864286718721842142802180824072964296927682a5a2856194824392a1a251725142802180321064a95198429695a397a175a19381438192a0)) = box17503_15_gram238_run16 := by decide +kernel

private def box17503_15_gram238_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram238_run16.bind (run row17503Orientation.signs 8 0x864286718721842142802180824072964296927682a5a2856194824392a1a251725142802180321064a9))).map Grid.toRows)
private def box17503_15_gram238_run24 : Option (Grid 11) := box17503_15_gram238_run24Rows.map Grid.ofRows
private theorem box17503_15_gram238_run24_eq : (box17503_15_gram238_run16.bind (run row17503Orientation.signs 8 0x864286718721842142802180824072964296927682a5a2856194824392a1a251725142802180321064a9)) = box17503_15_gram238_run24 := by decide +kernel

private def box17503_15_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram238_run24.bind (run row17503Orientation.signs 8 0x864286718721842142802180824072964296927682a5a2856194))).map Grid.toRows)
private def box17503_15_gram238_run32 : Option (Grid 11) := box17503_15_gram238_run32Rows.map Grid.ofRows
private theorem box17503_15_gram238_run32_eq : (box17503_15_gram238_run24.bind (run row17503Orientation.signs 8 0x864286718721842142802180824072964296927682a5a2856194)) = box17503_15_gram238_run32 := by decide +kernel

private def box17503_15_gram238_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram238_run32.bind (run row17503Orientation.signs 5 0x86428671872184214280))).map Grid.toRows)
private def box17503_15_gram238_run40 : Option (Grid 11) := box17503_15_gram238_run40Rows.map Grid.ofRows
private theorem box17503_15_gram238_run40_eq : (box17503_15_gram238_run32.bind (run row17503Orientation.signs 5 0x86428671872184214280)) = box17503_15_gram238_run40 := by decide +kernel

private theorem box17503_15_gram238_run : box17503_15_gram236_right.bind (run row17503Orientation.signs 45 0x864286718721842142802180824072964296927682a5a2856194824392a1a251725142802180321064a95198429695a397a175a19381438192a042a021a0a98091a851a890a8a398718387a184a1a3819381a081908140818031) = box17503_15_gram238_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x864286718721842142802180824072964296927682a5a2856194824392a1a251725142802180321064a95198429695a397a175a19381438192a042a021a0a98091a851a890a8a398718387a184a1a3819381a081908140818031 box17503_15_gram238_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x864286718721842142802180824072964296927682a5a2856194824392a1a251725142802180321064a95198429695a397a175a19381438192a042a021a0a98091a851a890a8a3987183 box17503_15_gram238_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x864286718721842142802180824072964296927682a5a2856194824392a1a251725142802180321064a95198429695a397a175a19381438192a0 box17503_15_gram238_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x864286718721842142802180824072964296927682a5a2856194824392a1a251725142802180321064a9 box17503_15_gram238_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x864286718721842142802180824072964296927682a5a2856194 box17503_15_gram238_run32_eq (box17503_15_gram238_run40_eq)))))

def box17503_15_gram238 : Tree 11 := .close 45 0x864286718721842142802180824072964296927682a5a2856194824392a1a251725142802180321064a95198429695a397a175a19381438192a042a021a0a98091a851a890a8a398718387a184a1a3819381a081908140818031
private theorem box17503_15_gram238_checked : box17503_15_gram238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram236_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram238_run (by decide +kernel)

def box17503_15_gram236 : Tree 11 := .split 12 0x518353a8a38553a8a38542a021a053a882a5a385a28595a8 1 8 (117554285930045) box17503_15_gram237 box17503_15_gram238
private theorem box17503_15_gram236_checked : box17503_15_gram236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram234_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram236_run box17503_15_gram236_left_eq box17503_15_gram236_right_eq box17503_15_gram237_checked box17503_15_gram238_checked

def box17503_15_gram234 : Tree 11 := .split 11 0x619464a9a98097a174a190a191a4718387a1a381a081 8 10 (-188816934543098) box17503_15_gram235 box17503_15_gram236
private theorem box17503_15_gram234_checked : box17503_15_gram234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram228_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram234_run box17503_15_gram234_left_eq box17503_15_gram234_right_eq box17503_15_gram235_checked box17503_15_gram236_checked

def box17503_15_gram228 : Tree 11 := .split 9 0x74834381a0419041a98484a1a08140818031 1 10 (90587810997658) box17503_15_gram229 box17503_15_gram234
private theorem box17503_15_gram228_checked : box17503_15_gram228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram227_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram228_run box17503_15_gram228_left_eq box17503_15_gram228_right_eq box17503_15_gram229_checked box17503_15_gram234_checked

private def box17503_15_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram227_right.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a6716194a041403164a961a9a398a69797a193814381a94191a8718387a184a1a0818031))).map Grid.toRows)
private def box17503_15_gram239_run0 : Option (Grid 11) := box17503_15_gram239_run0Rows.map Grid.ofRows
private theorem box17503_15_gram239_run0_eq : (box17503_15_gram227_right.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a6716194a041403164a961a9a398a69797a193814381a94191a8718387a184a1a0818031)) = box17503_15_gram239_run0 := by decide +kernel

private def box17503_15_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram239_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a6716194a041403164a961a9a398a69797a19381))).map Grid.toRows)
private def box17503_15_gram239_run8 : Option (Grid 11) := box17503_15_gram239_run8Rows.map Grid.ofRows
private theorem box17503_15_gram239_run8_eq : (box17503_15_gram239_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a6716194a041403164a961a9a398a69797a19381)) = box17503_15_gram239_run8 := by decide +kernel

private def box17503_15_gram239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram239_run8.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a6716194))).map Grid.toRows)
private def box17503_15_gram239_run16 : Option (Grid 11) := box17503_15_gram239_run16Rows.map Grid.ofRows
private theorem box17503_15_gram239_run16_eq : (box17503_15_gram239_run8.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a6716194)) = box17503_15_gram239_run16 := by decide +kernel

private def box17503_15_gram239_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram239_run16.bind (run row17503Orientation.signs 1 0x61a9))).map Grid.toRows)
private def box17503_15_gram239_run24 : Option (Grid 11) := box17503_15_gram239_run24Rows.map Grid.ofRows
private theorem box17503_15_gram239_run24_eq : (box17503_15_gram239_run16.bind (run row17503Orientation.signs 1 0x61a9)) = box17503_15_gram239_run24 := by decide +kernel

private theorem box17503_15_gram239_run : box17503_15_gram227_right.bind (run row17503Orientation.signs 25 0x61a9a67161a9a67161a9a67161a9a6716194a041403164a961a9a398a69797a193814381a94191a8718387a184a1a0818031) = box17503_15_gram239_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x61a9a67161a9a67161a9a67161a9a6716194a041403164a961a9a398a69797a193814381a94191a8718387a184a1a0818031 box17503_15_gram239_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x61a9a67161a9a67161a9a67161a9a6716194a041403164a961a9a398a69797a19381 box17503_15_gram239_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x61a9a67161a9a67161a9a67161a9a6716194 box17503_15_gram239_run16_eq (box17503_15_gram239_run24_eq)))

private def box17503_15_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram239_run24 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram239_left : Option (Grid 11) := box17503_15_gram239_leftRows.map Grid.ofRows
private theorem box17503_15_gram239_left_eq : splitChild? row17503Orientation.signs box17503_15_gram239_run24 0 0 1 10 (90587810997658) false = box17503_15_gram239_left := by decide +kernel

private def box17503_15_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram239_run24 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram239_right : Option (Grid 11) := box17503_15_gram239_rightRows.map Grid.ofRows
private theorem box17503_15_gram239_right_eq : splitChild? row17503Orientation.signs box17503_15_gram239_run24 0 0 1 10 (90587810997658) true = box17503_15_gram239_right := by decide +kernel

private def box17503_15_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram239_left.bind (run row17503Orientation.signs 8 0x312021a992a8a298a29682a532a592a1a671a271726121a061a953a8729697a192a1a671a371a941a04121a0))).map Grid.toRows)
private def box17503_15_gram240_run0 : Option (Grid 11) := box17503_15_gram240_run0Rows.map Grid.ofRows
private theorem box17503_15_gram240_run0_eq : (box17503_15_gram239_left.bind (run row17503Orientation.signs 8 0x312021a992a8a298a29682a532a592a1a671a271726121a061a953a8729697a192a1a671a371a941a04121a0)) = box17503_15_gram240_run0 := by decide +kernel

private def box17503_15_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram240_run0.bind (run row17503Orientation.signs 8 0x312021a992a8a298a29682a532a592a1a671a271726121a061a953a8))).map Grid.toRows)
private def box17503_15_gram240_run8 : Option (Grid 11) := box17503_15_gram240_run8Rows.map Grid.ofRows
private theorem box17503_15_gram240_run8_eq : (box17503_15_gram240_run0.bind (run row17503Orientation.signs 8 0x312021a992a8a298a29682a532a592a1a671a271726121a061a953a8)) = box17503_15_gram240_run8 := by decide +kernel

private def box17503_15_gram240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram240_run8.bind (run row17503Orientation.signs 6 0x312021a992a8a298a29682a5))).map Grid.toRows)
private def box17503_15_gram240_run16 : Option (Grid 11) := box17503_15_gram240_run16Rows.map Grid.ofRows
private theorem box17503_15_gram240_run16_eq : (box17503_15_gram240_run8.bind (run row17503Orientation.signs 6 0x312021a992a8a298a29682a5)) = box17503_15_gram240_run16 := by decide +kernel

private theorem box17503_15_gram240_run : box17503_15_gram239_left.bind (run row17503Orientation.signs 22 0x312021a992a8a298a29682a532a592a1a671a271726121a061a953a8729697a192a1a671a371a941a04121a0) = box17503_15_gram240_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312021a992a8a298a29682a532a592a1a671a271726121a061a953a8729697a192a1a671a371a941a04121a0 box17503_15_gram240_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a992a8a298a29682a532a592a1a671a271726121a061a953a8 box17503_15_gram240_run8_eq (box17503_15_gram240_run16_eq))

def box17503_15_gram240 : Tree 11 := .close 22 0x312021a992a8a298a29682a532a592a1a671a271726121a061a953a8729697a192a1a671a371a941a04121a0
private theorem box17503_15_gram240_checked : box17503_15_gram240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram239_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram240_run (by decide +kernel)

private def box17503_15_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram239_right.bind (run row17503Orientation.signs 8 0x3210218682a532a58671a271726121a086a961a953a891a891a4718387a1a081a671a371a941a031))).map Grid.toRows)
private def box17503_15_gram241_run0 : Option (Grid 11) := box17503_15_gram241_run0Rows.map Grid.ofRows
private theorem box17503_15_gram241_run0_eq : (box17503_15_gram239_right.bind (run row17503Orientation.signs 8 0x3210218682a532a58671a271726121a086a961a953a891a891a4718387a1a081a671a371a941a031)) = box17503_15_gram241_run0 := by decide +kernel

private def box17503_15_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram241_run0.bind (run row17503Orientation.signs 8 0x3210218682a532a58671a271726121a086a961a953a891a8))).map Grid.toRows)
private def box17503_15_gram241_run8 : Option (Grid 11) := box17503_15_gram241_run8Rows.map Grid.ofRows
private theorem box17503_15_gram241_run8_eq : (box17503_15_gram241_run0.bind (run row17503Orientation.signs 8 0x3210218682a532a58671a271726121a086a961a953a891a8)) = box17503_15_gram241_run8 := by decide +kernel

private def box17503_15_gram241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram241_run8.bind (run row17503Orientation.signs 4 0x3210218682a532a5))).map Grid.toRows)
private def box17503_15_gram241_run16 : Option (Grid 11) := box17503_15_gram241_run16Rows.map Grid.ofRows
private theorem box17503_15_gram241_run16_eq : (box17503_15_gram241_run8.bind (run row17503Orientation.signs 4 0x3210218682a532a5)) = box17503_15_gram241_run16 := by decide +kernel

private theorem box17503_15_gram241_run : box17503_15_gram239_right.bind (run row17503Orientation.signs 20 0x3210218682a532a58671a271726121a086a961a953a891a891a4718387a1a081a671a371a941a031) = box17503_15_gram241_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x3210218682a532a58671a271726121a086a961a953a891a891a4718387a1a081a671a371a941a031 box17503_15_gram241_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x3210218682a532a58671a271726121a086a961a953a891a8 box17503_15_gram241_run8_eq (box17503_15_gram241_run16_eq))

def box17503_15_gram241 : Tree 11 := .close 20 0x3210218682a532a58671a271726121a086a961a953a891a891a4718387a1a081a671a371a941a031
private theorem box17503_15_gram241_checked : box17503_15_gram241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram239_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram241_run (by decide +kernel)

def box17503_15_gram239 : Tree 11 := .split 25 0x61a9a67161a9a67161a9a67161a9a6716194a041403164a961a9a398a69797a193814381a94191a8718387a184a1a0818031 1 10 (90587810997658) box17503_15_gram240 box17503_15_gram241
private theorem box17503_15_gram239_checked : box17503_15_gram239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram227_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram239_run box17503_15_gram239_left_eq box17503_15_gram239_right_eq box17503_15_gram240_checked box17503_15_gram241_checked

def box17503_15_gram227 : Tree 11 := .split 2 0x91a887a1 1 8 (129488755795221) box17503_15_gram228 box17503_15_gram239
theorem box17503_15_gram227_checked : box17503_15_gram227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram226_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram227_run box17503_15_gram227_left_eq box17503_15_gram227_right_eq box17503_15_gram228_checked box17503_15_gram239_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
