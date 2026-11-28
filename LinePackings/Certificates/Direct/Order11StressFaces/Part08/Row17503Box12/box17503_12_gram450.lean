module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram438_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_12_gram450_run0 : Option (Grid 11) := box17503_12_gram450_run0Rows.map Grid.ofRows
private theorem box17503_12_gram450_run0_eq : (box17503_12_gram438_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_12_gram450_run0 := by decide +kernel

private theorem box17503_12_gram450_run : box17503_12_gram438_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_12_gram450_run0 :=
  box17503_12_gram450_run0_eq

private def box17503_12_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram450_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram450_left : Option (Grid 11) := box17503_12_gram450_leftRows.map Grid.ofRows
private theorem box17503_12_gram450_left_eq : splitChild? row17503Orientation.signs box17503_12_gram450_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram450_left := by decide +kernel

private def box17503_12_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram450_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram450_right : Option (Grid 11) := box17503_12_gram450_rightRows.map Grid.ofRows
private theorem box17503_12_gram450_right_eq : splitChild? row17503Orientation.signs box17503_12_gram450_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram450_right := by decide +kernel

private def box17503_12_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram450_left.bind (run row17503Orientation.signs 8 0x97a1a941904191a8a28584a140a1a081))).map Grid.toRows)
private def box17503_12_gram451_run0 : Option (Grid 11) := box17503_12_gram451_run0Rows.map Grid.ofRows
private theorem box17503_12_gram451_run0_eq : (box17503_12_gram450_left.bind (run row17503Orientation.signs 8 0x97a1a941904191a8a28584a140a1a081)) = box17503_12_gram451_run0 := by decide +kernel

private theorem box17503_12_gram451_run : box17503_12_gram450_left.bind (run row17503Orientation.signs 8 0x97a1a941904191a8a28584a140a1a081) = box17503_12_gram451_run0 :=
  box17503_12_gram451_run0_eq

private def box17503_12_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram451_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram451_left : Option (Grid 11) := box17503_12_gram451_leftRows.map Grid.ofRows
private theorem box17503_12_gram451_left_eq : splitChild? row17503Orientation.signs box17503_12_gram451_run0 0 0 1 8 (187740317091245) false = box17503_12_gram451_left := by decide +kernel

private def box17503_12_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram451_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram451_right : Option (Grid 11) := box17503_12_gram451_rightRows.map Grid.ofRows
private theorem box17503_12_gram451_right_eq : splitChild? row17503Orientation.signs box17503_12_gram451_run0 0 0 1 8 (187740317091245) true = box17503_12_gram451_right := by decide +kernel

private def box17503_12_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram451_left.bind (run row17503Orientation.signs 8 0x51987453954375a154a15198954354a190a14381a041403153a851a884a1a381938143818031))).map Grid.toRows)
private def box17503_12_gram452_run0 : Option (Grid 11) := box17503_12_gram452_run0Rows.map Grid.ofRows
private theorem box17503_12_gram452_run0_eq : (box17503_12_gram451_left.bind (run row17503Orientation.signs 8 0x51987453954375a154a15198954354a190a14381a041403153a851a884a1a381938143818031)) = box17503_12_gram452_run0 := by decide +kernel

private def box17503_12_gram452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram452_run0.bind (run row17503Orientation.signs 8 0x51987453954375a154a15198954354a190a14381a041))).map Grid.toRows)
private def box17503_12_gram452_run8 : Option (Grid 11) := box17503_12_gram452_run8Rows.map Grid.ofRows
private theorem box17503_12_gram452_run8_eq : (box17503_12_gram452_run0.bind (run row17503Orientation.signs 8 0x51987453954375a154a15198954354a190a14381a041)) = box17503_12_gram452_run8 := by decide +kernel

private def box17503_12_gram452_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram452_run8.bind (run row17503Orientation.signs 3 0x519874539543))).map Grid.toRows)
private def box17503_12_gram452_run16 : Option (Grid 11) := box17503_12_gram452_run16Rows.map Grid.ofRows
private theorem box17503_12_gram452_run16_eq : (box17503_12_gram452_run8.bind (run row17503Orientation.signs 3 0x519874539543)) = box17503_12_gram452_run16 := by decide +kernel

private theorem box17503_12_gram452_run : box17503_12_gram451_left.bind (run row17503Orientation.signs 19 0x51987453954375a154a15198954354a190a14381a041403153a851a884a1a381938143818031) = box17503_12_gram452_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x51987453954375a154a15198954354a190a14381a041403153a851a884a1a381938143818031 box17503_12_gram452_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x51987453954375a154a15198954354a190a14381a041 box17503_12_gram452_run8_eq (box17503_12_gram452_run16_eq))

private def box17503_12_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram452_run16 0 0 1 10 (94175265809088) false).map Grid.toRows)
private def box17503_12_gram452_left : Option (Grid 11) := box17503_12_gram452_leftRows.map Grid.ofRows
private theorem box17503_12_gram452_left_eq : splitChild? row17503Orientation.signs box17503_12_gram452_run16 0 0 1 10 (94175265809088) false = box17503_12_gram452_left := by decide +kernel

private def box17503_12_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram452_run16 0 0 1 10 (94175265809088) true).map Grid.toRows)
private def box17503_12_gram452_right : Option (Grid 11) := box17503_12_gram452_rightRows.map Grid.ofRows
private theorem box17503_12_gram452_right_eq : splitChild? row17503Orientation.signs box17503_12_gram452_run16 0 0 1 10 (94175265809088) true = box17503_12_gram452_right := by decide +kernel

private def box17503_12_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram452_left.bind (run row17503Orientation.signs 8 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276905292a1502121a0321064977296927691a2976292a1a251725121a07296927692a1a251725121a09084a251403142a021a0954375a154a14381a25121a053a851a850a897a184a174a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram453_run0 : Option (Grid 11) := box17503_12_gram453_run0Rows.map Grid.ofRows
private theorem box17503_12_gram453_run0_eq : (box17503_12_gram452_left.bind (run row17503Orientation.signs 8 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276905292a1502121a0321064977296927691a2976292a1a251725121a07296927692a1a251725121a09084a251403142a021a0954375a154a14381a25121a053a851a850a897a184a174a1a381a081a941)) = box17503_12_gram453_run0 := by decide +kernel

private def box17503_12_gram453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram453_run0.bind (run row17503Orientation.signs 8 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276905292a1502121a0321064977296927691a2976292a1a251725121a07296927692a1a251725121a09084a251403142a021a0954375a154a14381a25121a053a8))).map Grid.toRows)
private def box17503_12_gram453_run8 : Option (Grid 11) := box17503_12_gram453_run8Rows.map Grid.ofRows
private theorem box17503_12_gram453_run8_eq : (box17503_12_gram453_run0.bind (run row17503Orientation.signs 8 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276905292a1502121a0321064977296927691a2976292a1a251725121a07296927692a1a251725121a09084a251403142a021a0954375a154a14381a25121a053a8)) = box17503_12_gram453_run8 := by decide +kernel

private def box17503_12_gram453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram453_run8.bind (run row17503Orientation.signs 8 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276905292a1502121a0321064977296927691a2976292a1a251725121a07296927692a1a251725121a09084a251403142a0))).map Grid.toRows)
private def box17503_12_gram453_run16 : Option (Grid 11) := box17503_12_gram453_run16Rows.map Grid.ofRows
private theorem box17503_12_gram453_run16_eq : (box17503_12_gram453_run8.bind (run row17503Orientation.signs 8 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276905292a1502121a0321064977296927691a2976292a1a251725121a07296927692a1a251725121a09084a251403142a0)) = box17503_12_gram453_run16 := by decide +kernel

private def box17503_12_gram453_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram453_run16.bind (run row17503Orientation.signs 8 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276905292a1502121a0321064977296927691a2976292a1a251725121a072969276))).map Grid.toRows)
private def box17503_12_gram453_run24 : Option (Grid 11) := box17503_12_gram453_run24Rows.map Grid.ofRows
private theorem box17503_12_gram453_run24_eq : (box17503_12_gram453_run16.bind (run row17503Orientation.signs 8 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276905292a1502121a0321064977296927691a2976292a1a251725121a072969276)) = box17503_12_gram453_run24 := by decide +kernel

private def box17503_12_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram453_run24.bind (run row17503Orientation.signs 8 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276905292a1502121a03210649772969276))).map Grid.toRows)
private def box17503_12_gram453_run32 : Option (Grid 11) := box17503_12_gram453_run32Rows.map Grid.ofRows
private theorem box17503_12_gram453_run32_eq : (box17503_12_gram453_run24.bind (run row17503Orientation.signs 8 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276905292a1502121a03210649772969276)) = box17503_12_gram453_run32 := by decide +kernel

private def box17503_12_gram453_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram453_run32.bind (run row17503Orientation.signs 8 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276))).map Grid.toRows)
private def box17503_12_gram453_run40 : Option (Grid 11) := box17503_12_gram453_run40Rows.map Grid.ofRows
private theorem box17503_12_gram453_run40_eq : (box17503_12_gram453_run32.bind (run row17503Orientation.signs 8 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276)) = box17503_12_gram453_run40 := by decide +kernel

private def box17503_12_gram453_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram453_run40.bind (run row17503Orientation.signs 8 0xa92191802130321021a99276a28532544293824390529342))).map Grid.toRows)
private def box17503_12_gram453_run48 : Option (Grid 11) := box17503_12_gram453_run48Rows.map Grid.ofRows
private theorem box17503_12_gram453_run48_eq : (box17503_12_gram453_run40.bind (run row17503Orientation.signs 8 0xa92191802130321021a99276a28532544293824390529342)) = box17503_12_gram453_run48 := by decide +kernel

private def box17503_12_gram453_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram453_run48.bind (run row17503Orientation.signs 4 0xa921918021303210))).map Grid.toRows)
private def box17503_12_gram453_run56 : Option (Grid 11) := box17503_12_gram453_run56Rows.map Grid.ofRows
private theorem box17503_12_gram453_run56_eq : (box17503_12_gram453_run48.bind (run row17503Orientation.signs 4 0xa921918021303210)) = box17503_12_gram453_run56 := by decide +kernel

private theorem box17503_12_gram453_run : box17503_12_gram452_left.bind (run row17503Orientation.signs 60 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276905292a1502121a0321064977296927691a2976292a1a251725121a07296927692a1a251725121a09084a251403142a021a0954375a154a14381a25121a053a851a850a897a184a174a1a381a081a941) = box17503_12_gram453_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276905292a1502121a0321064977296927691a2976292a1a251725121a07296927692a1a251725121a09084a251403142a021a0954375a154a14381a25121a053a851a850a897a184a174a1a381a081a941 box17503_12_gram453_run0_eq (run_from_eq row17503Orientation.signs 8 44 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276905292a1502121a0321064977296927691a2976292a1a251725121a07296927692a1a251725121a09084a251403142a021a0954375a154a14381a25121a053a8 box17503_12_gram453_run8_eq (run_from_eq row17503Orientation.signs 8 36 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276905292a1502121a0321064977296927691a2976292a1a251725121a07296927692a1a251725121a09084a251403142a0 box17503_12_gram453_run16_eq (run_from_eq row17503Orientation.signs 8 28 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276905292a1502121a0321064977296927691a2976292a1a251725121a072969276 box17503_12_gram453_run24_eq (run_from_eq row17503Orientation.signs 8 20 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276905292a1502121a03210649772969276 box17503_12_gram453_run32_eq (run_from_eq row17503Orientation.signs 8 12 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276 box17503_12_gram453_run40_eq (run_from_eq row17503Orientation.signs 8 4 0xa92191802130321021a99276a28532544293824390529342 box17503_12_gram453_run48_eq (box17503_12_gram453_run56_eq)))))))

def box17503_12_gram453 : Tree 11 := .close 60 0xa92191802130321021a99276a28532544293824390529342504292a142a193817251a94191804276905292a1502121a0321064977296927691a2976292a1a251725121a07296927692a1a251725121a09084a251403142a021a0954375a154a14381a25121a053a851a850a897a184a174a1a381a081a941
private theorem box17503_12_gram453_checked : box17503_12_gram453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram452_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram453_run (by decide +kernel)

private def box17503_12_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram452_right.bind (run row17503Orientation.signs 8 0x4276729692a1725121a0a25121a0a2514251a041403121a064a987a597a175a14381a251a94121a091a851a8519891a4954384a174a154a1a081))).map Grid.toRows)
private def box17503_12_gram454_run0 : Option (Grid 11) := box17503_12_gram454_run0Rows.map Grid.ofRows
private theorem box17503_12_gram454_run0_eq : (box17503_12_gram452_right.bind (run row17503Orientation.signs 8 0x4276729692a1725121a0a25121a0a2514251a041403121a064a987a597a175a14381a251a94121a091a851a8519891a4954384a174a154a1a081)) = box17503_12_gram454_run0 := by decide +kernel

private def box17503_12_gram454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram454_run0.bind (run row17503Orientation.signs 8 0x4276729692a1725121a0a25121a0a2514251a041403121a064a987a597a175a14381a251a94121a091a8))).map Grid.toRows)
private def box17503_12_gram454_run8 : Option (Grid 11) := box17503_12_gram454_run8Rows.map Grid.ofRows
private theorem box17503_12_gram454_run8_eq : (box17503_12_gram454_run0.bind (run row17503Orientation.signs 8 0x4276729692a1725121a0a25121a0a2514251a041403121a064a987a597a175a14381a251a94121a091a8)) = box17503_12_gram454_run8 := by decide +kernel

private def box17503_12_gram454_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram454_run8.bind (run row17503Orientation.signs 8 0x4276729692a1725121a0a25121a0a2514251a041403121a064a9))).map Grid.toRows)
private def box17503_12_gram454_run16 : Option (Grid 11) := box17503_12_gram454_run16Rows.map Grid.ofRows
private theorem box17503_12_gram454_run16_eq : (box17503_12_gram454_run8.bind (run row17503Orientation.signs 8 0x4276729692a1725121a0a25121a0a2514251a041403121a064a9)) = box17503_12_gram454_run16 := by decide +kernel

private def box17503_12_gram454_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram454_run16.bind (run row17503Orientation.signs 5 0x4276729692a1725121a0))).map Grid.toRows)
private def box17503_12_gram454_run24 : Option (Grid 11) := box17503_12_gram454_run24Rows.map Grid.ofRows
private theorem box17503_12_gram454_run24_eq : (box17503_12_gram454_run16.bind (run row17503Orientation.signs 5 0x4276729692a1725121a0)) = box17503_12_gram454_run24 := by decide +kernel

private theorem box17503_12_gram454_run : box17503_12_gram452_right.bind (run row17503Orientation.signs 29 0x4276729692a1725121a0a25121a0a2514251a041403121a064a987a597a175a14381a251a94121a091a851a8519891a4954384a174a154a1a081) = box17503_12_gram454_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x4276729692a1725121a0a25121a0a2514251a041403121a064a987a597a175a14381a251a94121a091a851a8519891a4954384a174a154a1a081 box17503_12_gram454_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x4276729692a1725121a0a25121a0a2514251a041403121a064a987a597a175a14381a251a94121a091a8 box17503_12_gram454_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x4276729692a1725121a0a25121a0a2514251a041403121a064a9 box17503_12_gram454_run16_eq (box17503_12_gram454_run24_eq)))

private def box17503_12_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram454_run24 0 0 8 10 (-119029551451255) false).map Grid.toRows)
private def box17503_12_gram454_left : Option (Grid 11) := box17503_12_gram454_leftRows.map Grid.ofRows
private theorem box17503_12_gram454_left_eq : splitChild? row17503Orientation.signs box17503_12_gram454_run24 0 0 8 10 (-119029551451255) false = box17503_12_gram454_left := by decide +kernel

private def box17503_12_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram454_run24 0 0 8 10 (-119029551451255) true).map Grid.toRows)
private def box17503_12_gram454_right : Option (Grid 11) := box17503_12_gram454_rightRows.map Grid.ofRows
private theorem box17503_12_gram454_right_eq : splitChild? row17503Orientation.signs box17503_12_gram454_run24 0 0 8 10 (-119029551451255) true = box17503_12_gram454_right := by decide +kernel

private def box17503_12_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram454_left.bind (run row17503Orientation.signs 8 0x21766194718364536592637292a14351a25172513251213032107296927687a597a175a154a192a1a25172513251a94121a053a891a851a8a2857183824387a184a142a1a381a081a2513210))).map Grid.toRows)
private def box17503_12_gram455_run0 : Option (Grid 11) := box17503_12_gram455_run0Rows.map Grid.ofRows
private theorem box17503_12_gram455_run0_eq : (box17503_12_gram454_left.bind (run row17503Orientation.signs 8 0x21766194718364536592637292a14351a25172513251213032107296927687a597a175a154a192a1a25172513251a94121a053a891a851a8a2857183824387a184a142a1a381a081a2513210)) = box17503_12_gram455_run0 := by decide +kernel

private def box17503_12_gram455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram455_run0.bind (run row17503Orientation.signs 8 0x21766194718364536592637292a14351a25172513251213032107296927687a597a175a154a192a1a25172513251a94121a053a891a851a8a2857183))).map Grid.toRows)
private def box17503_12_gram455_run8 : Option (Grid 11) := box17503_12_gram455_run8Rows.map Grid.ofRows
private theorem box17503_12_gram455_run8_eq : (box17503_12_gram455_run0.bind (run row17503Orientation.signs 8 0x21766194718364536592637292a14351a25172513251213032107296927687a597a175a154a192a1a25172513251a94121a053a891a851a8a2857183)) = box17503_12_gram455_run8 := by decide +kernel

private def box17503_12_gram455_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram455_run8.bind (run row17503Orientation.signs 8 0x21766194718364536592637292a14351a25172513251213032107296927687a597a175a154a192a1a2517251))).map Grid.toRows)
private def box17503_12_gram455_run16 : Option (Grid 11) := box17503_12_gram455_run16Rows.map Grid.ofRows
private theorem box17503_12_gram455_run16_eq : (box17503_12_gram455_run8.bind (run row17503Orientation.signs 8 0x21766194718364536592637292a14351a25172513251213032107296927687a597a175a154a192a1a2517251)) = box17503_12_gram455_run16 := by decide +kernel

private def box17503_12_gram455_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram455_run16.bind (run row17503Orientation.signs 8 0x21766194718364536592637292a14351a25172513251213032107296))).map Grid.toRows)
private def box17503_12_gram455_run24 : Option (Grid 11) := box17503_12_gram455_run24Rows.map Grid.ofRows
private theorem box17503_12_gram455_run24_eq : (box17503_12_gram455_run16.bind (run row17503Orientation.signs 8 0x21766194718364536592637292a14351a25172513251213032107296)) = box17503_12_gram455_run24 := by decide +kernel

private def box17503_12_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram455_run24.bind (run row17503Orientation.signs 6 0x217661947183645365926372))).map Grid.toRows)
private def box17503_12_gram455_run32 : Option (Grid 11) := box17503_12_gram455_run32Rows.map Grid.ofRows
private theorem box17503_12_gram455_run32_eq : (box17503_12_gram455_run24.bind (run row17503Orientation.signs 6 0x217661947183645365926372)) = box17503_12_gram455_run32 := by decide +kernel

private theorem box17503_12_gram455_run : box17503_12_gram454_left.bind (run row17503Orientation.signs 38 0x21766194718364536592637292a14351a25172513251213032107296927687a597a175a154a192a1a25172513251a94121a053a891a851a8a2857183824387a184a142a1a381a081a2513210) = box17503_12_gram455_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x21766194718364536592637292a14351a25172513251213032107296927687a597a175a154a192a1a25172513251a94121a053a891a851a8a2857183824387a184a142a1a381a081a2513210 box17503_12_gram455_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x21766194718364536592637292a14351a25172513251213032107296927687a597a175a154a192a1a25172513251a94121a053a891a851a8a2857183 box17503_12_gram455_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x21766194718364536592637292a14351a25172513251213032107296927687a597a175a154a192a1a2517251 box17503_12_gram455_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x21766194718364536592637292a14351a25172513251213032107296 box17503_12_gram455_run24_eq (box17503_12_gram455_run32_eq))))

def box17503_12_gram455 : Tree 11 := .close 38 0x21766194718364536592637292a14351a25172513251213032107296927687a597a175a154a192a1a25172513251a94121a053a891a851a8a2857183824387a184a142a1a381a081a2513210
private theorem box17503_12_gram455_checked : box17503_12_gram455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram454_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram455_run (by decide +kernel)

private def box17503_12_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram454_right.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251213032107296927675a154a192a17251325121a053a851a8a381a081))).map Grid.toRows)
private def box17503_12_gram456_run0 : Option (Grid 11) := box17503_12_gram456_run0Rows.map Grid.ofRows
private theorem box17503_12_gram456_run0_eq : (box17503_12_gram454_right.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251213032107296927675a154a192a17251325121a053a851a8a381a081)) = box17503_12_gram456_run0 := by decide +kernel

private def box17503_12_gram456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram456_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251213032107296927675a154a1))).map Grid.toRows)
private def box17503_12_gram456_run8 : Option (Grid 11) := box17503_12_gram456_run8Rows.map Grid.ofRows
private theorem box17503_12_gram456_run8_eq : (box17503_12_gram456_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251213032107296927675a154a1)) = box17503_12_gram456_run8 := by decide +kernel

private def box17503_12_gram456_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram456_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a251))).map Grid.toRows)
private def box17503_12_gram456_run16 : Option (Grid 11) := box17503_12_gram456_run16Rows.map Grid.ofRows
private theorem box17503_12_gram456_run16_eq : (box17503_12_gram456_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a251)) = box17503_12_gram456_run16 := by decide +kernel

private theorem box17503_12_gram456_run : box17503_12_gram454_right.bind (run row17503Orientation.signs 24 0x21766194645391a26592637292a1a25172513251213032107296927675a154a192a17251325121a053a851a8a381a081) = box17503_12_gram456_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21766194645391a26592637292a1a25172513251213032107296927675a154a192a17251325121a053a851a8a381a081 box17503_12_gram456_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21766194645391a26592637292a1a25172513251213032107296927675a154a1 box17503_12_gram456_run8_eq (box17503_12_gram456_run16_eq))

def box17503_12_gram456 : Tree 11 := .close 24 0x21766194645391a26592637292a1a25172513251213032107296927675a154a192a17251325121a053a851a8a381a081
private theorem box17503_12_gram456_checked : box17503_12_gram456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram454_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram456_run (by decide +kernel)

def box17503_12_gram454 : Tree 11 := .split 29 0x4276729692a1725121a0a25121a0a2514251a041403121a064a987a597a175a14381a251a94121a091a851a8519891a4954384a174a154a1a081 8 10 (-119029551451255) box17503_12_gram455 box17503_12_gram456
private theorem box17503_12_gram454_checked : box17503_12_gram454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram452_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram454_run box17503_12_gram454_left_eq box17503_12_gram454_right_eq box17503_12_gram455_checked box17503_12_gram456_checked

def box17503_12_gram452 : Tree 11 := .split 19 0x51987453954375a154a15198954354a190a14381a041403153a851a884a1a381938143818031 1 10 (94175265809088) box17503_12_gram453 box17503_12_gram454
private theorem box17503_12_gram452_checked : box17503_12_gram452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram451_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram452_run box17503_12_gram452_left_eq box17503_12_gram452_right_eq box17503_12_gram453_checked box17503_12_gram454_checked

private def box17503_12_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram451_right.bind (run row17503Orientation.signs 8 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a2853251823121303210325121303251321032a8a285823121a03210a285823121a03210a251425121a053a85198a341a041403195a882a5954354a193814381a941a21053a891a851a8748387a184a1a3814381a0818431))).map Grid.toRows)
private def box17503_12_gram457_run0 : Option (Grid 11) := box17503_12_gram457_run0Rows.map Grid.ofRows
private theorem box17503_12_gram457_run0_eq : (box17503_12_gram451_right.bind (run row17503Orientation.signs 8 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a2853251823121303210325121303251321032a8a285823121a03210a285823121a03210a251425121a053a85198a341a041403195a882a5954354a193814381a941a21053a891a851a8748387a184a1a3814381a0818431)) = box17503_12_gram457_run0 := by decide +kernel

private def box17503_12_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram457_run0.bind (run row17503Orientation.signs 8 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a2853251823121303210325121303251321032a8a285823121a03210a285823121a03210a251425121a053a85198a341a041403195a882a5954354a193814381a941a21053a891a8))).map Grid.toRows)
private def box17503_12_gram457_run8 : Option (Grid 11) := box17503_12_gram457_run8Rows.map Grid.ofRows
private theorem box17503_12_gram457_run8_eq : (box17503_12_gram457_run0.bind (run row17503Orientation.signs 8 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a2853251823121303210325121303251321032a8a285823121a03210a285823121a03210a251425121a053a85198a341a041403195a882a5954354a193814381a941a21053a891a8)) = box17503_12_gram457_run8 := by decide +kernel

private def box17503_12_gram457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram457_run8.bind (run row17503Orientation.signs 8 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a2853251823121303210325121303251321032a8a285823121a03210a285823121a03210a251425121a053a85198a341a041403195a882a5))).map Grid.toRows)
private def box17503_12_gram457_run16 : Option (Grid 11) := box17503_12_gram457_run16Rows.map Grid.ofRows
private theorem box17503_12_gram457_run16_eq : (box17503_12_gram457_run8.bind (run row17503Orientation.signs 8 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a2853251823121303210325121303251321032a8a285823121a03210a285823121a03210a251425121a053a85198a341a041403195a882a5)) = box17503_12_gram457_run16 := by decide +kernel

private def box17503_12_gram457_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram457_run16.bind (run row17503Orientation.signs 8 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a2853251823121303210325121303251321032a8a285823121a03210a285823121a03210a2514251))).map Grid.toRows)
private def box17503_12_gram457_run24 : Option (Grid 11) := box17503_12_gram457_run24Rows.map Grid.ofRows
private theorem box17503_12_gram457_run24_eq : (box17503_12_gram457_run16.bind (run row17503Orientation.signs 8 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a2853251823121303210325121303251321032a8a285823121a03210a285823121a03210a2514251)) = box17503_12_gram457_run24 := by decide +kernel

private def box17503_12_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram457_run24.bind (run row17503Orientation.signs 8 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a2853251823121303210325121303251321032a8a2858231))).map Grid.toRows)
private def box17503_12_gram457_run32 : Option (Grid 11) := box17503_12_gram457_run32Rows.map Grid.ofRows
private theorem box17503_12_gram457_run32_eq : (box17503_12_gram457_run24.bind (run row17503Orientation.signs 8 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a2853251823121303210325121303251321032a8a2858231)) = box17503_12_gram457_run32 := by decide +kernel

private def box17503_12_gram457_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram457_run32.bind (run row17503Orientation.signs 8 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a285325182312130))).map Grid.toRows)
private def box17503_12_gram457_run40 : Option (Grid 11) := box17503_12_gram457_run40Rows.map Grid.ofRows
private theorem box17503_12_gram457_run40_eq : (box17503_12_gram457_run32.bind (run row17503Orientation.signs 8 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a285325182312130)) = box17503_12_gram457_run40 := by decide +kernel

private def box17503_12_gram457_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram457_run40.bind (run row17503Orientation.signs 8 0x7296a28592a1325182312130321053a83251a3212130321053a8a2853251))).map Grid.toRows)
private def box17503_12_gram457_run48 : Option (Grid 11) := box17503_12_gram457_run48Rows.map Grid.ofRows
private theorem box17503_12_gram457_run48_eq : (box17503_12_gram457_run40.bind (run row17503Orientation.signs 8 0x7296a28592a1325182312130321053a83251a3212130321053a8a2853251)) = box17503_12_gram457_run48 := by decide +kernel

private def box17503_12_gram457_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram457_run48.bind (run row17503Orientation.signs 7 0x7296a28592a13251823121303210))).map Grid.toRows)
private def box17503_12_gram457_run56 : Option (Grid 11) := box17503_12_gram457_run56Rows.map Grid.ofRows
private theorem box17503_12_gram457_run56_eq : (box17503_12_gram457_run48.bind (run row17503Orientation.signs 7 0x7296a28592a13251823121303210)) = box17503_12_gram457_run56 := by decide +kernel

private theorem box17503_12_gram457_run : box17503_12_gram451_right.bind (run row17503Orientation.signs 63 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a2853251823121303210325121303251321032a8a285823121a03210a285823121a03210a251425121a053a85198a341a041403195a882a5954354a193814381a941a21053a891a851a8748387a184a1a3814381a0818431) = box17503_12_gram457_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a2853251823121303210325121303251321032a8a285823121a03210a285823121a03210a251425121a053a85198a341a041403195a882a5954354a193814381a941a21053a891a851a8748387a184a1a3814381a0818431 box17503_12_gram457_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a2853251823121303210325121303251321032a8a285823121a03210a285823121a03210a251425121a053a85198a341a041403195a882a5954354a193814381a941a21053a891a8 box17503_12_gram457_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a2853251823121303210325121303251321032a8a285823121a03210a285823121a03210a251425121a053a85198a341a041403195a882a5 box17503_12_gram457_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a2853251823121303210325121303251321032a8a285823121a03210a285823121a03210a2514251 box17503_12_gram457_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a2853251823121303210325121303251321032a8a2858231 box17503_12_gram457_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a285325182312130 box17503_12_gram457_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x7296a28592a1325182312130321053a83251a3212130321053a8a2853251 box17503_12_gram457_run48_eq (box17503_12_gram457_run56_eq)))))))

private def box17503_12_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram457_run56 0 0 1 10 (94175265809088) false).map Grid.toRows)
private def box17503_12_gram457_left : Option (Grid 11) := box17503_12_gram457_leftRows.map Grid.ofRows
private theorem box17503_12_gram457_left_eq : splitChild? row17503Orientation.signs box17503_12_gram457_run56 0 0 1 10 (94175265809088) false = box17503_12_gram457_left := by decide +kernel

private def box17503_12_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram457_run56 0 0 1 10 (94175265809088) true).map Grid.toRows)
private def box17503_12_gram457_right : Option (Grid 11) := box17503_12_gram457_rightRows.map Grid.ofRows
private theorem box17503_12_gram457_right_eq : splitChild? row17503Orientation.signs box17503_12_gram457_run56 0 0 1 10 (94175265809088) true = box17503_12_gram457_right := by decide +kernel

private def box17503_12_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram457_left.bind (run row17503Orientation.signs 8 0x4298927682a597a172a142a12130a2103210))).map Grid.toRows)
private def box17503_12_gram458_run0 : Option (Grid 11) := box17503_12_gram458_run0Rows.map Grid.ofRows
private theorem box17503_12_gram458_run0_eq : (box17503_12_gram457_left.bind (run row17503Orientation.signs 8 0x4298927682a597a172a142a12130a2103210)) = box17503_12_gram458_run0 := by decide +kernel

private def box17503_12_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram458_run0.bind (run row17503Orientation.signs 1 0x4298))).map Grid.toRows)
private def box17503_12_gram458_run8 : Option (Grid 11) := box17503_12_gram458_run8Rows.map Grid.ofRows
private theorem box17503_12_gram458_run8_eq : (box17503_12_gram458_run0.bind (run row17503Orientation.signs 1 0x4298)) = box17503_12_gram458_run8 := by decide +kernel

private theorem box17503_12_gram458_run : box17503_12_gram457_left.bind (run row17503Orientation.signs 9 0x4298927682a597a172a142a12130a2103210) = box17503_12_gram458_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x4298927682a597a172a142a12130a2103210 box17503_12_gram458_run0_eq (box17503_12_gram458_run8_eq)

def box17503_12_gram458 : Tree 11 := .close 9 0x4298927682a597a172a142a12130a2103210
private theorem box17503_12_gram458_checked : box17503_12_gram458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram457_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram458_run (by decide +kernel)

private def box17503_12_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram457_right.bind (run row17503Orientation.signs 8 0x829482644263864386926492639263729342643292a182a172a142a143813251a94182312130a210321032a953a891a851a84298519864a772969276a28591a49384a692637297a184a174a192a182a172a1a381a0813251a9418231a32121303210))).map Grid.toRows)
private def box17503_12_gram459_run0 : Option (Grid 11) := box17503_12_gram459_run0Rows.map Grid.ofRows
private theorem box17503_12_gram459_run0_eq : (box17503_12_gram457_right.bind (run row17503Orientation.signs 8 0x829482644263864386926492639263729342643292a182a172a142a143813251a94182312130a210321032a953a891a851a84298519864a772969276a28591a49384a692637297a184a174a192a182a172a1a381a0813251a9418231a32121303210)) = box17503_12_gram459_run0 := by decide +kernel

private def box17503_12_gram459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram459_run0.bind (run row17503Orientation.signs 8 0x829482644263864386926492639263729342643292a182a172a142a143813251a94182312130a210321032a953a891a851a84298519864a772969276a28591a49384a692637297a184a174a192a182a172a1))).map Grid.toRows)
private def box17503_12_gram459_run8 : Option (Grid 11) := box17503_12_gram459_run8Rows.map Grid.ofRows
private theorem box17503_12_gram459_run8_eq : (box17503_12_gram459_run0.bind (run row17503Orientation.signs 8 0x829482644263864386926492639263729342643292a182a172a142a143813251a94182312130a210321032a953a891a851a84298519864a772969276a28591a49384a692637297a184a174a192a182a172a1)) = box17503_12_gram459_run8 := by decide +kernel

private def box17503_12_gram459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram459_run8.bind (run row17503Orientation.signs 8 0x829482644263864386926492639263729342643292a182a172a142a143813251a94182312130a210321032a953a891a851a84298519864a772969276a28591a49384))).map Grid.toRows)
private def box17503_12_gram459_run16 : Option (Grid 11) := box17503_12_gram459_run16Rows.map Grid.ofRows
private theorem box17503_12_gram459_run16_eq : (box17503_12_gram459_run8.bind (run row17503Orientation.signs 8 0x829482644263864386926492639263729342643292a182a172a142a143813251a94182312130a210321032a953a891a851a84298519864a772969276a28591a49384)) = box17503_12_gram459_run16 := by decide +kernel

private def box17503_12_gram459_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram459_run16.bind (run row17503Orientation.signs 8 0x829482644263864386926492639263729342643292a182a172a142a143813251a94182312130a210321032a953a891a851a8))).map Grid.toRows)
private def box17503_12_gram459_run24 : Option (Grid 11) := box17503_12_gram459_run24Rows.map Grid.ofRows
private theorem box17503_12_gram459_run24_eq : (box17503_12_gram459_run16.bind (run row17503Orientation.signs 8 0x829482644263864386926492639263729342643292a182a172a142a143813251a94182312130a210321032a953a891a851a8)) = box17503_12_gram459_run24 := by decide +kernel

private def box17503_12_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram459_run24.bind (run row17503Orientation.signs 8 0x829482644263864386926492639263729342643292a182a172a142a143813251a941))).map Grid.toRows)
private def box17503_12_gram459_run32 : Option (Grid 11) := box17503_12_gram459_run32Rows.map Grid.ofRows
private theorem box17503_12_gram459_run32_eq : (box17503_12_gram459_run24.bind (run row17503Orientation.signs 8 0x829482644263864386926492639263729342643292a182a172a142a143813251a941)) = box17503_12_gram459_run32 := by decide +kernel

private def box17503_12_gram459_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram459_run32.bind (run row17503Orientation.signs 8 0x829482644263864386926492639263729342))).map Grid.toRows)
private def box17503_12_gram459_run40 : Option (Grid 11) := box17503_12_gram459_run40Rows.map Grid.ofRows
private theorem box17503_12_gram459_run40_eq : (box17503_12_gram459_run32.bind (run row17503Orientation.signs 8 0x829482644263864386926492639263729342)) = box17503_12_gram459_run40 := by decide +kernel

private def box17503_12_gram459_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram459_run40.bind (run row17503Orientation.signs 1 0x8294))).map Grid.toRows)
private def box17503_12_gram459_run48 : Option (Grid 11) := box17503_12_gram459_run48Rows.map Grid.ofRows
private theorem box17503_12_gram459_run48_eq : (box17503_12_gram459_run40.bind (run row17503Orientation.signs 1 0x8294)) = box17503_12_gram459_run48 := by decide +kernel

private theorem box17503_12_gram459_run : box17503_12_gram457_right.bind (run row17503Orientation.signs 49 0x829482644263864386926492639263729342643292a182a172a142a143813251a94182312130a210321032a953a891a851a84298519864a772969276a28591a49384a692637297a184a174a192a182a172a1a381a0813251a9418231a32121303210) = box17503_12_gram459_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x829482644263864386926492639263729342643292a182a172a142a143813251a94182312130a210321032a953a891a851a84298519864a772969276a28591a49384a692637297a184a174a192a182a172a1a381a0813251a9418231a32121303210 box17503_12_gram459_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x829482644263864386926492639263729342643292a182a172a142a143813251a94182312130a210321032a953a891a851a84298519864a772969276a28591a49384a692637297a184a174a192a182a172a1 box17503_12_gram459_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x829482644263864386926492639263729342643292a182a172a142a143813251a94182312130a210321032a953a891a851a84298519864a772969276a28591a49384 box17503_12_gram459_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x829482644263864386926492639263729342643292a182a172a142a143813251a94182312130a210321032a953a891a851a8 box17503_12_gram459_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x829482644263864386926492639263729342643292a182a172a142a143813251a941 box17503_12_gram459_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x829482644263864386926492639263729342 box17503_12_gram459_run40_eq (box17503_12_gram459_run48_eq))))))

def box17503_12_gram459 : Tree 11 := .close 49 0x829482644263864386926492639263729342643292a182a172a142a143813251a94182312130a210321032a953a891a851a84298519864a772969276a28591a49384a692637297a184a174a192a182a172a1a381a0813251a9418231a32121303210
private theorem box17503_12_gram459_checked : box17503_12_gram459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram457_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram459_run (by decide +kernel)

def box17503_12_gram457 : Tree 11 := .split 63 0x7296a28592a1325182312130321053a83251a3212130321053a8a28532518231a32121303210a2853251823121303210325121303251321032a8a285823121a03210a285823121a03210a251425121a053a85198a341a041403195a882a5954354a193814381a941a21053a891a851a8748387a184a1a3814381a0818431 1 10 (94175265809088) box17503_12_gram458 box17503_12_gram459
private theorem box17503_12_gram457_checked : box17503_12_gram457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram451_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram457_run box17503_12_gram457_left_eq box17503_12_gram457_right_eq box17503_12_gram458_checked box17503_12_gram459_checked

def box17503_12_gram451 : Tree 11 := .split 8 0x97a1a941904191a8a28584a140a1a081 1 8 (187740317091245) box17503_12_gram452 box17503_12_gram457
private theorem box17503_12_gram451_checked : box17503_12_gram451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram450_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram451_run box17503_12_gram451_left_eq box17503_12_gram451_right_eq box17503_12_gram452_checked box17503_12_gram457_checked

private def box17503_12_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram450_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_12_gram460_run0 : Option (Grid 11) := box17503_12_gram460_run0Rows.map Grid.ofRows
private theorem box17503_12_gram460_run0_eq : (box17503_12_gram450_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_12_gram460_run0 := by decide +kernel

private theorem box17503_12_gram460_run : box17503_12_gram450_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_12_gram460_run0 :=
  box17503_12_gram460_run0_eq

private def box17503_12_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram460_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram460_left : Option (Grid 11) := box17503_12_gram460_leftRows.map Grid.ofRows
private theorem box17503_12_gram460_left_eq : splitChild? row17503Orientation.signs box17503_12_gram460_run0 0 0 1 8 (187740317091245) false = box17503_12_gram460_left := by decide +kernel

private def box17503_12_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram460_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram460_right : Option (Grid 11) := box17503_12_gram460_rightRows.map Grid.ofRows
private theorem box17503_12_gram460_right_eq : splitChild? row17503Orientation.signs box17503_12_gram460_run0 0 0 1 8 (187740317091245) true = box17503_12_gram460_right := by decide +kernel

private def box17503_12_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram460_left.bind (run row17503Orientation.signs 8 0x90a151a8a0839083a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram461_run0 : Option (Grid 11) := box17503_12_gram461_run0Rows.map Grid.ofRows
private theorem box17503_12_gram461_run0_eq : (box17503_12_gram460_left.bind (run row17503Orientation.signs 8 0x90a151a8a0839083a3819381a0818031)) = box17503_12_gram461_run0 := by decide +kernel

private theorem box17503_12_gram461_run : box17503_12_gram460_left.bind (run row17503Orientation.signs 8 0x90a151a8a0839083a3819381a0818031) = box17503_12_gram461_run0 :=
  box17503_12_gram461_run0_eq

private def box17503_12_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram461_run0 0 0 1 10 (94175265809088) false).map Grid.toRows)
private def box17503_12_gram461_left : Option (Grid 11) := box17503_12_gram461_leftRows.map Grid.ofRows
private theorem box17503_12_gram461_left_eq : splitChild? row17503Orientation.signs box17503_12_gram461_run0 0 0 1 10 (94175265809088) false = box17503_12_gram461_left := by decide +kernel

private def box17503_12_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram461_run0 0 0 1 10 (94175265809088) true).map Grid.toRows)
private def box17503_12_gram461_right : Option (Grid 11) := box17503_12_gram461_rightRows.map Grid.ofRows
private theorem box17503_12_gram461_right_eq : splitChild? row17503Orientation.signs box17503_12_gram461_run0 0 0 1 10 (94175265809088) true = box17503_12_gram461_right := by decide +kernel

private def box17503_12_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram461_left.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a097a175a1a251a94151a8918484a1a081))).map Grid.toRows)
private def box17503_12_gram462_run0 : Option (Grid 11) := box17503_12_gram462_run0Rows.map Grid.ofRows
private theorem box17503_12_gram462_run0_eq : (box17503_12_gram461_left.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a097a175a1a251a94151a8918484a1a081)) = box17503_12_gram462_run0 := by decide +kernel

private def box17503_12_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram462_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a251725121a0))).map Grid.toRows)
private def box17503_12_gram462_run8 : Option (Grid 11) := box17503_12_gram462_run8Rows.map Grid.ofRows
private theorem box17503_12_gram462_run8_eq : (box17503_12_gram462_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a251725121a0)) = box17503_12_gram462_run8 := by decide +kernel

private theorem box17503_12_gram462_run : box17503_12_gram461_left.bind (run row17503Orientation.signs 14 0xa21021a99276a251725121a097a175a1a251a94151a8918484a1a081) = box17503_12_gram462_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a251725121a097a175a1a251a94151a8918484a1a081 box17503_12_gram462_run0_eq (box17503_12_gram462_run8_eq)

def box17503_12_gram462 : Tree 11 := .close 14 0xa21021a99276a251725121a097a175a1a251a94151a8918484a1a081
private theorem box17503_12_gram462_checked : box17503_12_gram462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram461_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram462_run (by decide +kernel)

private def box17503_12_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram461_right.bind (run row17503Orientation.signs 8 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a2517251502121a0321042987296927682a592a1a2517251425121a0a25121a093849543904397a175a174a154a1938143817451a251a941215075a853a891a851a850a891a451a484a154a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram463_run0 : Option (Grid 11) := box17503_12_gram463_run0Rows.map Grid.ofRows
private theorem box17503_12_gram463_run0_eq : (box17503_12_gram461_right.bind (run row17503Orientation.signs 8 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a2517251502121a0321042987296927682a592a1a2517251425121a0a25121a093849543904397a175a174a154a1938143817451a251a941215075a853a891a851a850a891a451a484a154a140a1a381a081)) = box17503_12_gram463_run0 := by decide +kernel

private def box17503_12_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram463_run0.bind (run row17503Orientation.signs 8 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a2517251502121a0321042987296927682a592a1a2517251425121a0a25121a093849543904397a175a174a154a1938143817451a251a941215075a853a891a851a8))).map Grid.toRows)
private def box17503_12_gram463_run8 : Option (Grid 11) := box17503_12_gram463_run8Rows.map Grid.ofRows
private theorem box17503_12_gram463_run8_eq : (box17503_12_gram463_run0.bind (run row17503Orientation.signs 8 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a2517251502121a0321042987296927682a592a1a2517251425121a0a25121a093849543904397a175a174a154a1938143817451a251a941215075a853a891a851a8)) = box17503_12_gram463_run8 := by decide +kernel

private def box17503_12_gram463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram463_run8.bind (run row17503Orientation.signs 8 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a2517251502121a0321042987296927682a592a1a2517251425121a0a25121a093849543904397a175a174a154a193814381))).map Grid.toRows)
private def box17503_12_gram463_run16 : Option (Grid 11) := box17503_12_gram463_run16Rows.map Grid.ofRows
private theorem box17503_12_gram463_run16_eq : (box17503_12_gram463_run8.bind (run row17503Orientation.signs 8 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a2517251502121a0321042987296927682a592a1a2517251425121a0a25121a093849543904397a175a174a154a193814381)) = box17503_12_gram463_run16 := by decide +kernel

private def box17503_12_gram463_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram463_run16.bind (run row17503Orientation.signs 8 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a2517251502121a0321042987296927682a592a1a2517251425121a0a25121a09384))).map Grid.toRows)
private def box17503_12_gram463_run24 : Option (Grid 11) := box17503_12_gram463_run24Rows.map Grid.ofRows
private theorem box17503_12_gram463_run24_eq : (box17503_12_gram463_run16.bind (run row17503Orientation.signs 8 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a2517251502121a0321042987296927682a592a1a2517251425121a0a25121a09384)) = box17503_12_gram463_run24 := by decide +kernel

private def box17503_12_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram463_run24.bind (run row17503Orientation.signs 8 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a2517251502121a0321042987296927682a5))).map Grid.toRows)
private def box17503_12_gram463_run32 : Option (Grid 11) := box17503_12_gram463_run32Rows.map Grid.ofRows
private theorem box17503_12_gram463_run32_eq : (box17503_12_gram463_run24.bind (run row17503Orientation.signs 8 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a2517251502121a0321042987296927682a5)) = box17503_12_gram463_run32 := by decide +kernel

private def box17503_12_gram463_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram463_run32.bind (run row17503Orientation.signs 8 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a251))).map Grid.toRows)
private def box17503_12_gram463_run40 : Option (Grid 11) := box17503_12_gram463_run40Rows.map Grid.ofRows
private theorem box17503_12_gram463_run40_eq : (box17503_12_gram463_run32.bind (run row17503Orientation.signs 8 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a251)) = box17503_12_gram463_run40 := by decide +kernel

private def box17503_12_gram463_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram463_run40.bind (run row17503Orientation.signs 8 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a04190419180213043104210321040986497729692763294))).map Grid.toRows)
private def box17503_12_gram463_run48 : Option (Grid 11) := box17503_12_gram463_run48Rows.map Grid.ofRows
private theorem box17503_12_gram463_run48_eq : (box17503_12_gram463_run40.bind (run row17503Orientation.signs 8 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a04190419180213043104210321040986497729692763294)) = box17503_12_gram463_run48 := by decide +kernel

private def box17503_12_gram463_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram463_run48.bind (run row17503Orientation.signs 8 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a041904191802130))).map Grid.toRows)
private def box17503_12_gram463_run56 : Option (Grid 11) := box17503_12_gram463_run56Rows.map Grid.ofRows
private theorem box17503_12_gram463_run56_eq : (box17503_12_gram463_run48.bind (run row17503Orientation.signs 8 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a041904191802130)) = box17503_12_gram463_run56 := by decide +kernel

private def box17503_12_gram463_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram463_run56.bind (run row17503Orientation.signs 8 0x706460436492709260926372907260729762643292a142a170a1))).map Grid.toRows)
private def box17503_12_gram463_run64 : Option (Grid 11) := box17503_12_gram463_run64Rows.map Grid.ofRows
private theorem box17503_12_gram463_run64_eq : (box17503_12_gram463_run56.bind (run row17503Orientation.signs 8 0x706460436492709260926372907260729762643292a142a170a1)) = box17503_12_gram463_run64 := by decide +kernel

private def box17503_12_gram463_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram463_run64.bind (run row17503Orientation.signs 5 0x70646043649270926092))).map Grid.toRows)
private def box17503_12_gram463_run72 : Option (Grid 11) := box17503_12_gram463_run72Rows.map Grid.ofRows
private theorem box17503_12_gram463_run72_eq : (box17503_12_gram463_run64.bind (run row17503Orientation.signs 5 0x70646043649270926092)) = box17503_12_gram463_run72 := by decide +kernel

private theorem box17503_12_gram463_run : box17503_12_gram461_right.bind (run row17503Orientation.signs 77 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a2517251502121a0321042987296927682a592a1a2517251425121a0a25121a093849543904397a175a174a154a1938143817451a251a941215075a853a891a851a850a891a451a484a154a140a1a381a081) = box17503_12_gram463_run72 :=
  run_from_eq row17503Orientation.signs 8 69 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a2517251502121a0321042987296927682a592a1a2517251425121a0a25121a093849543904397a175a174a154a1938143817451a251a941215075a853a891a851a850a891a451a484a154a140a1a381a081 box17503_12_gram463_run0_eq (run_from_eq row17503Orientation.signs 8 61 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a2517251502121a0321042987296927682a592a1a2517251425121a0a25121a093849543904397a175a174a154a1938143817451a251a941215075a853a891a851a8 box17503_12_gram463_run8_eq (run_from_eq row17503Orientation.signs 8 53 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a2517251502121a0321042987296927682a592a1a2517251425121a0a25121a093849543904397a175a174a154a193814381 box17503_12_gram463_run16_eq (run_from_eq row17503Orientation.signs 8 45 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a2517251502121a0321042987296927682a592a1a2517251425121a0a25121a09384 box17503_12_gram463_run24_eq (run_from_eq row17503Orientation.signs 8 37 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a2517251502121a0321042987296927682a5 box17503_12_gram463_run32_eq (run_from_eq row17503Orientation.signs 8 29 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a251 box17503_12_gram463_run40_eq (run_from_eq row17503Orientation.signs 8 21 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a04190419180213043104210321040986497729692763294 box17503_12_gram463_run48_eq (run_from_eq row17503Orientation.signs 8 13 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a041904191802130 box17503_12_gram463_run56_eq (run_from_eq row17503Orientation.signs 8 5 0x706460436492709260926372907260729762643292a142a170a1 box17503_12_gram463_run64_eq (box17503_12_gram463_run72_eq)))))))))

def box17503_12_gram463 : Tree 11 := .close 77 0x706460436492709260926372907260729762643292a142a170a1a271a2517251a941a0419041918021304310421032104098649772969276329491a290a263729762905292a142a1a2517251502121a0321042987296927682a592a1a2517251425121a0a25121a093849543904397a175a174a154a1938143817451a251a941215075a853a891a851a850a891a451a484a154a140a1a381a081
private theorem box17503_12_gram463_checked : box17503_12_gram463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram461_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram463_run (by decide +kernel)

def box17503_12_gram461 : Tree 11 := .split 8 0x90a151a8a0839083a3819381a0818031 1 10 (94175265809088) box17503_12_gram462 box17503_12_gram463
private theorem box17503_12_gram461_checked : box17503_12_gram461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram460_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram461_run box17503_12_gram461_left_eq box17503_12_gram461_right_eq box17503_12_gram462_checked box17503_12_gram463_checked

private def box17503_12_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram460_right.bind (run row17503Orientation.signs 8 0x95a851987453954375a154a15198954354a193814381a941904153a891a851a887a184a140a1a381a08184318031))).map Grid.toRows)
private def box17503_12_gram464_run0 : Option (Grid 11) := box17503_12_gram464_run0Rows.map Grid.ofRows
private theorem box17503_12_gram464_run0_eq : (box17503_12_gram460_right.bind (run row17503Orientation.signs 8 0x95a851987453954375a154a15198954354a193814381a941904153a891a851a887a184a140a1a381a08184318031)) = box17503_12_gram464_run0 := by decide +kernel

private def box17503_12_gram464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram464_run0.bind (run row17503Orientation.signs 8 0x95a851987453954375a154a15198954354a193814381a941904153a891a8))).map Grid.toRows)
private def box17503_12_gram464_run8 : Option (Grid 11) := box17503_12_gram464_run8Rows.map Grid.ofRows
private theorem box17503_12_gram464_run8_eq : (box17503_12_gram464_run0.bind (run row17503Orientation.signs 8 0x95a851987453954375a154a15198954354a193814381a941904153a891a8)) = box17503_12_gram464_run8 := by decide +kernel

private def box17503_12_gram464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram464_run8.bind (run row17503Orientation.signs 7 0x95a851987453954375a154a15198))).map Grid.toRows)
private def box17503_12_gram464_run16 : Option (Grid 11) := box17503_12_gram464_run16Rows.map Grid.ofRows
private theorem box17503_12_gram464_run16_eq : (box17503_12_gram464_run8.bind (run row17503Orientation.signs 7 0x95a851987453954375a154a15198)) = box17503_12_gram464_run16 := by decide +kernel

private theorem box17503_12_gram464_run : box17503_12_gram460_right.bind (run row17503Orientation.signs 23 0x95a851987453954375a154a15198954354a193814381a941904153a891a851a887a184a140a1a381a08184318031) = box17503_12_gram464_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x95a851987453954375a154a15198954354a193814381a941904153a891a851a887a184a140a1a381a08184318031 box17503_12_gram464_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x95a851987453954375a154a15198954354a193814381a941904153a891a8 box17503_12_gram464_run8_eq (box17503_12_gram464_run16_eq))

private def box17503_12_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram464_run16 0 0 1 10 (94175265809088) false).map Grid.toRows)
private def box17503_12_gram464_left : Option (Grid 11) := box17503_12_gram464_leftRows.map Grid.ofRows
private theorem box17503_12_gram464_left_eq : splitChild? row17503Orientation.signs box17503_12_gram464_run16 0 0 1 10 (94175265809088) false = box17503_12_gram464_left := by decide +kernel

private def box17503_12_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram464_run16 0 0 1 10 (94175265809088) true).map Grid.toRows)
private def box17503_12_gram464_right : Option (Grid 11) := box17503_12_gram464_rightRows.map Grid.ofRows
private theorem box17503_12_gram464_right_eq : splitChild? row17503Orientation.signs box17503_12_gram464_run16 0 0 1 10 (94175265809088) true = box17503_12_gram464_right := by decide +kernel

private def box17503_12_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram464_left.bind (run row17503Orientation.signs 8 0xa25121a0a041403187a575a154a14381a25151a897a184a1))).map Grid.toRows)
private def box17503_12_gram465_run0 : Option (Grid 11) := box17503_12_gram465_run0Rows.map Grid.ofRows
private theorem box17503_12_gram465_run0_eq : (box17503_12_gram464_left.bind (run row17503Orientation.signs 8 0xa25121a0a041403187a575a154a14381a25151a897a184a1)) = box17503_12_gram465_run0 := by decide +kernel

private def box17503_12_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram465_run0.bind (run row17503Orientation.signs 4 0xa25121a0a0414031))).map Grid.toRows)
private def box17503_12_gram465_run8 : Option (Grid 11) := box17503_12_gram465_run8Rows.map Grid.ofRows
private theorem box17503_12_gram465_run8_eq : (box17503_12_gram465_run0.bind (run row17503Orientation.signs 4 0xa25121a0a0414031)) = box17503_12_gram465_run8 := by decide +kernel

private theorem box17503_12_gram465_run : box17503_12_gram464_left.bind (run row17503Orientation.signs 12 0xa25121a0a041403187a575a154a14381a25151a897a184a1) = box17503_12_gram465_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa25121a0a041403187a575a154a14381a25151a897a184a1 box17503_12_gram465_run0_eq (box17503_12_gram465_run8_eq)

private def box17503_12_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram465_run8 0 0 8 10 (-106602408630173) false).map Grid.toRows)
private def box17503_12_gram465_left : Option (Grid 11) := box17503_12_gram465_leftRows.map Grid.ofRows
private theorem box17503_12_gram465_left_eq : splitChild? row17503Orientation.signs box17503_12_gram465_run8 0 0 8 10 (-106602408630173) false = box17503_12_gram465_left := by decide +kernel

private def box17503_12_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram465_run8 0 0 8 10 (-106602408630173) true).map Grid.toRows)
private def box17503_12_gram465_right : Option (Grid 11) := box17503_12_gram465_rightRows.map Grid.ofRows
private theorem box17503_12_gram465_right_eq : splitChild? row17503Orientation.signs box17503_12_gram465_run8 0 0 8 10 (-106602408630173) true = box17503_12_gram465_right := by decide +kernel

private def box17503_12_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram465_left.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976292a170a1a271a2517251a0414031213032107296927675a192a14351a25172513251a94121a053a891a851a89084708387a184a170a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram466_run0 : Option (Grid 11) := box17503_12_gram466_run0Rows.map Grid.ofRows
private theorem box17503_12_gram466_run0_eq : (box17503_12_gram465_left.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976292a170a1a271a2517251a0414031213032107296927675a192a14351a25172513251a94121a053a891a851a89084708387a184a170a140a1a381a081a25121a0)) = box17503_12_gram466_run0 := by decide +kernel

private def box17503_12_gram466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram466_run0.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976292a170a1a271a2517251a0414031213032107296927675a192a14351a25172513251a94121a053a891a851a890847083))).map Grid.toRows)
private def box17503_12_gram466_run8 : Option (Grid 11) := box17503_12_gram466_run8Rows.map Grid.ofRows
private theorem box17503_12_gram466_run8_eq : (box17503_12_gram466_run0.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976292a170a1a271a2517251a0414031213032107296927675a192a14351a25172513251a94121a053a891a851a890847083)) = box17503_12_gram466_run8 := by decide +kernel

private def box17503_12_gram466_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram466_run8.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976292a170a1a271a2517251a0414031213032107296927675a192a14351a2517251))).map Grid.toRows)
private def box17503_12_gram466_run16 : Option (Grid 11) := box17503_12_gram466_run16Rows.map Grid.ofRows
private theorem box17503_12_gram466_run16_eq : (box17503_12_gram466_run8.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976292a170a1a271a2517251a0414031213032107296927675a192a14351a2517251)) = box17503_12_gram466_run16 := by decide +kernel

private def box17503_12_gram466_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram466_run16.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976292a170a1a271a2517251a04140312130))).map Grid.toRows)
private def box17503_12_gram466_run24 : Option (Grid 11) := box17503_12_gram466_run24Rows.map Grid.ofRows
private theorem box17503_12_gram466_run24_eq : (box17503_12_gram466_run16.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976292a170a1a271a2517251a04140312130)) = box17503_12_gram466_run24 := by decide +kernel

private def box17503_12_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram466_run24.bind (run row17503Orientation.signs 8 0x60946453659260926372907260729762))).map Grid.toRows)
private def box17503_12_gram466_run32 : Option (Grid 11) := box17503_12_gram466_run32Rows.map Grid.ofRows
private theorem box17503_12_gram466_run32_eq : (box17503_12_gram466_run24.bind (run row17503Orientation.signs 8 0x60946453659260926372907260729762)) = box17503_12_gram466_run32 := by decide +kernel

private theorem box17503_12_gram466_run : box17503_12_gram465_left.bind (run row17503Orientation.signs 40 0x6094645365926092637290726072976292a170a1a271a2517251a0414031213032107296927675a192a14351a25172513251a94121a053a891a851a89084708387a184a170a140a1a381a081a25121a0) = box17503_12_gram466_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x6094645365926092637290726072976292a170a1a271a2517251a0414031213032107296927675a192a14351a25172513251a94121a053a891a851a89084708387a184a170a140a1a381a081a25121a0 box17503_12_gram466_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x6094645365926092637290726072976292a170a1a271a2517251a0414031213032107296927675a192a14351a25172513251a94121a053a891a851a890847083 box17503_12_gram466_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x6094645365926092637290726072976292a170a1a271a2517251a0414031213032107296927675a192a14351a2517251 box17503_12_gram466_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x6094645365926092637290726072976292a170a1a271a2517251a04140312130 box17503_12_gram466_run24_eq (box17503_12_gram466_run32_eq))))

def box17503_12_gram466 : Tree 11 := .close 40 0x6094645365926092637290726072976292a170a1a271a2517251a0414031213032107296927675a192a14351a25172513251a94121a053a891a851a89084708387a184a170a140a1a381a081a25121a0
private theorem box17503_12_gram466_checked : box17503_12_gram466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram465_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram466_run (by decide +kernel)

private def box17503_12_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram465_right.bind (run row17503Orientation.signs 8 0x609440936453659260926372907260729762905292a1a2517251a9412130321072969276708397a175a154a192a1a2517251325121a053a851a89184908487a384a170a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram467_run0 : Option (Grid 11) := box17503_12_gram467_run0Rows.map Grid.ofRows
private theorem box17503_12_gram467_run0_eq : (box17503_12_gram465_right.bind (run row17503Orientation.signs 8 0x609440936453659260926372907260729762905292a1a2517251a9412130321072969276708397a175a154a192a1a2517251325121a053a851a89184908487a384a170a1a381a081a25121a0)) = box17503_12_gram467_run0 := by decide +kernel

private def box17503_12_gram467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram467_run0.bind (run row17503Orientation.signs 8 0x609440936453659260926372907260729762905292a1a2517251a9412130321072969276708397a175a154a192a1a2517251325121a053a851a89184))).map Grid.toRows)
private def box17503_12_gram467_run8 : Option (Grid 11) := box17503_12_gram467_run8Rows.map Grid.ofRows
private theorem box17503_12_gram467_run8_eq : (box17503_12_gram467_run0.bind (run row17503Orientation.signs 8 0x609440936453659260926372907260729762905292a1a2517251a9412130321072969276708397a175a154a192a1a2517251325121a053a851a89184)) = box17503_12_gram467_run8 := by decide +kernel

private def box17503_12_gram467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram467_run8.bind (run row17503Orientation.signs 8 0x609440936453659260926372907260729762905292a1a2517251a9412130321072969276708397a175a154a1))).map Grid.toRows)
private def box17503_12_gram467_run16 : Option (Grid 11) := box17503_12_gram467_run16Rows.map Grid.ofRows
private theorem box17503_12_gram467_run16_eq : (box17503_12_gram467_run8.bind (run row17503Orientation.signs 8 0x609440936453659260926372907260729762905292a1a2517251a9412130321072969276708397a175a154a1)) = box17503_12_gram467_run16 := by decide +kernel

private def box17503_12_gram467_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram467_run16.bind (run row17503Orientation.signs 8 0x609440936453659260926372907260729762905292a1a2517251a941))).map Grid.toRows)
private def box17503_12_gram467_run24 : Option (Grid 11) := box17503_12_gram467_run24Rows.map Grid.ofRows
private theorem box17503_12_gram467_run24_eq : (box17503_12_gram467_run16.bind (run row17503Orientation.signs 8 0x609440936453659260926372907260729762905292a1a2517251a941)) = box17503_12_gram467_run24 := by decide +kernel

private def box17503_12_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram467_run24.bind (run row17503Orientation.signs 6 0x609440936453659260926372))).map Grid.toRows)
private def box17503_12_gram467_run32 : Option (Grid 11) := box17503_12_gram467_run32Rows.map Grid.ofRows
private theorem box17503_12_gram467_run32_eq : (box17503_12_gram467_run24.bind (run row17503Orientation.signs 6 0x609440936453659260926372)) = box17503_12_gram467_run32 := by decide +kernel

private theorem box17503_12_gram467_run : box17503_12_gram465_right.bind (run row17503Orientation.signs 38 0x609440936453659260926372907260729762905292a1a2517251a9412130321072969276708397a175a154a192a1a2517251325121a053a851a89184908487a384a170a1a381a081a25121a0) = box17503_12_gram467_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x609440936453659260926372907260729762905292a1a2517251a9412130321072969276708397a175a154a192a1a2517251325121a053a851a89184908487a384a170a1a381a081a25121a0 box17503_12_gram467_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x609440936453659260926372907260729762905292a1a2517251a9412130321072969276708397a175a154a192a1a2517251325121a053a851a89184 box17503_12_gram467_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x609440936453659260926372907260729762905292a1a2517251a9412130321072969276708397a175a154a1 box17503_12_gram467_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x609440936453659260926372907260729762905292a1a2517251a941 box17503_12_gram467_run24_eq (box17503_12_gram467_run32_eq))))

def box17503_12_gram467 : Tree 11 := .close 38 0x609440936453659260926372907260729762905292a1a2517251a9412130321072969276708397a175a154a192a1a2517251325121a053a851a89184908487a384a170a1a381a081a25121a0
private theorem box17503_12_gram467_checked : box17503_12_gram467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram465_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram467_run (by decide +kernel)

def box17503_12_gram465 : Tree 11 := .split 12 0xa25121a0a041403187a575a154a14381a25151a897a184a1 8 10 (-106602408630173) box17503_12_gram466 box17503_12_gram467
private theorem box17503_12_gram465_checked : box17503_12_gram465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram464_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram465_run box17503_12_gram465_left_eq box17503_12_gram465_right_eq box17503_12_gram466_checked box17503_12_gram467_checked

private def box17503_12_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram464_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a04251a341a041403197a154a14381a25151a8519891a487a184a174a170a140a1a081))).map Grid.toRows)
private def box17503_12_gram468_run0 : Option (Grid 11) := box17503_12_gram468_run0Rows.map Grid.ofRows
private theorem box17503_12_gram468_run0_eq : (box17503_12_gram464_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a04251a341a041403197a154a14381a25151a8519891a487a184a174a170a140a1a081)) = box17503_12_gram468_run0 := by decide +kernel

private def box17503_12_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram468_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a04251a341a041403197a154a14381a25151a8))).map Grid.toRows)
private def box17503_12_gram468_run8 : Option (Grid 11) := box17503_12_gram468_run8Rows.map Grid.ofRows
private theorem box17503_12_gram468_run8_eq : (box17503_12_gram468_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a04251a341a041403197a154a14381a25151a8)) = box17503_12_gram468_run8 := by decide +kernel

private def box17503_12_gram468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram468_run8.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25121a04251))).map Grid.toRows)
private def box17503_12_gram468_run16 : Option (Grid 11) := box17503_12_gram468_run16Rows.map Grid.ofRows
private theorem box17503_12_gram468_run16_eq : (box17503_12_gram468_run8.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25121a04251)) = box17503_12_gram468_run16 := by decide +kernel

private theorem box17503_12_gram468_run : box17503_12_gram464_right.bind (run row17503Orientation.signs 23 0xa25121a0a25121a0a25121a04251a341a041403197a154a14381a25151a8519891a487a184a174a170a140a1a081) = box17503_12_gram468_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa25121a0a25121a0a25121a04251a341a041403197a154a14381a25151a8519891a487a184a174a170a140a1a081 box17503_12_gram468_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa25121a0a25121a0a25121a04251a341a041403197a154a14381a25151a8 box17503_12_gram468_run8_eq (box17503_12_gram468_run16_eq))

private def box17503_12_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram468_run16 0 0 8 10 (-106602408630173) false).map Grid.toRows)
private def box17503_12_gram468_left : Option (Grid 11) := box17503_12_gram468_leftRows.map Grid.ofRows
private theorem box17503_12_gram468_left_eq : splitChild? row17503Orientation.signs box17503_12_gram468_run16 0 0 8 10 (-106602408630173) false = box17503_12_gram468_left := by decide +kernel

private def box17503_12_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram468_run16 0 0 8 10 (-106602408630173) true).map Grid.toRows)
private def box17503_12_gram468_right : Option (Grid 11) := box17503_12_gram468_rightRows.map Grid.ofRows
private theorem box17503_12_gram468_right_eq : splitChild? row17503Orientation.signs box17503_12_gram468_run16 0 0 8 10 (-106602408630173) true = box17503_12_gram468_right := by decide +kernel

private def box17503_12_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram468_left.bind (run row17503Orientation.signs 8 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a32121306120321082a932a8729692764276a2858692976292a1a2517251a34182312130321064a9729682a5605275a192a193814381a2513251a94121a0a21053a891a851a850a884a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram469_run0 : Option (Grid 11) := box17503_12_gram469_run0Rows.map Grid.ofRows
private theorem box17503_12_gram469_run0_eq : (box17503_12_gram468_left.bind (run row17503Orientation.signs 8 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a32121306120321082a932a8729692764276a2858692976292a1a2517251a34182312130321064a9729682a5605275a192a193814381a2513251a94121a0a21053a891a851a850a884a1a381a081a25121a0)) = box17503_12_gram469_run0 := by decide +kernel

private def box17503_12_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram469_run0.bind (run row17503Orientation.signs 8 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a32121306120321082a932a8729692764276a2858692976292a1a2517251a34182312130321064a9729682a5605275a192a193814381a2513251a94121a0a21053a8))).map Grid.toRows)
private def box17503_12_gram469_run8 : Option (Grid 11) := box17503_12_gram469_run8Rows.map Grid.ofRows
private theorem box17503_12_gram469_run8_eq : (box17503_12_gram469_run0.bind (run row17503Orientation.signs 8 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a32121306120321082a932a8729692764276a2858692976292a1a2517251a34182312130321064a9729682a5605275a192a193814381a2513251a94121a0a21053a8)) = box17503_12_gram469_run8 := by decide +kernel

private def box17503_12_gram469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram469_run8.bind (run row17503Orientation.signs 8 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a32121306120321082a932a8729692764276a2858692976292a1a2517251a34182312130321064a9729682a5605275a192a1))).map Grid.toRows)
private def box17503_12_gram469_run16 : Option (Grid 11) := box17503_12_gram469_run16Rows.map Grid.ofRows
private theorem box17503_12_gram469_run16_eq : (box17503_12_gram469_run8.bind (run row17503Orientation.signs 8 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a32121306120321082a932a8729692764276a2858692976292a1a2517251a34182312130321064a9729682a5605275a192a1)) = box17503_12_gram469_run16 := by decide +kernel

private def box17503_12_gram469_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram469_run16.bind (run row17503Orientation.signs 8 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a32121306120321082a932a8729692764276a2858692976292a1a2517251a3418231))).map Grid.toRows)
private def box17503_12_gram469_run24 : Option (Grid 11) := box17503_12_gram469_run24Rows.map Grid.ofRows
private theorem box17503_12_gram469_run24_eq : (box17503_12_gram469_run16.bind (run row17503Orientation.signs 8 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a32121306120321082a932a8729692764276a2858692976292a1a2517251a3418231)) = box17503_12_gram469_run24 := by decide +kernel

private def box17503_12_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram469_run24.bind (run row17503Orientation.signs 8 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a32121306120321082a932a8729692764276))).map Grid.toRows)
private def box17503_12_gram469_run32 : Option (Grid 11) := box17503_12_gram469_run32Rows.map Grid.ofRows
private theorem box17503_12_gram469_run32_eq : (box17503_12_gram469_run24.bind (run row17503Orientation.signs 8 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a32121306120321082a932a8729692764276)) = box17503_12_gram469_run32 := by decide +kernel

private def box17503_12_gram469_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram469_run32.bind (run row17503Orientation.signs 8 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a321))).map Grid.toRows)
private def box17503_12_gram469_run40 : Option (Grid 11) := box17503_12_gram469_run40Rows.map Grid.ofRows
private theorem box17503_12_gram469_run40_eq : (box17503_12_gram469_run32.bind (run row17503Orientation.signs 8 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a321)) = box17503_12_gram469_run40 := by decide +kernel

private def box17503_12_gram469_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram469_run40.bind (run row17503Orientation.signs 8 0xa164a6936493a973a673a69264926482a3726372617297629342))).map Grid.toRows)
private def box17503_12_gram469_run48 : Option (Grid 11) := box17503_12_gram469_run48Rows.map Grid.ofRows
private theorem box17503_12_gram469_run48_eq : (box17503_12_gram469_run40.bind (run row17503Orientation.signs 8 0xa164a6936493a973a673a69264926482a3726372617297629342)) = box17503_12_gram469_run48 := by decide +kernel

private def box17503_12_gram469_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram469_run48.bind (run row17503Orientation.signs 5 0xa164a6936493a973a673))).map Grid.toRows)
private def box17503_12_gram469_run56 : Option (Grid 11) := box17503_12_gram469_run56Rows.map Grid.ofRows
private theorem box17503_12_gram469_run56_eq : (box17503_12_gram469_run48.bind (run row17503Orientation.signs 5 0xa164a6936493a973a673)) = box17503_12_gram469_run56 := by decide +kernel

private theorem box17503_12_gram469_run : box17503_12_gram468_left.bind (run row17503Orientation.signs 61 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a32121306120321082a932a8729692764276a2858692976292a1a2517251a34182312130321064a9729682a5605275a192a193814381a2513251a94121a0a21053a891a851a850a884a1a381a081a25121a0) = box17503_12_gram469_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a32121306120321082a932a8729692764276a2858692976292a1a2517251a34182312130321064a9729682a5605275a192a193814381a2513251a94121a0a21053a891a851a850a884a1a381a081a25121a0 box17503_12_gram469_run0_eq (run_from_eq row17503Orientation.signs 8 45 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a32121306120321082a932a8729692764276a2858692976292a1a2517251a34182312130321064a9729682a5605275a192a193814381a2513251a94121a0a21053a8 box17503_12_gram469_run8_eq (run_from_eq row17503Orientation.signs 8 37 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a32121306120321082a932a8729692764276a2858692976292a1a2517251a34182312130321064a9729682a5605275a192a1 box17503_12_gram469_run16_eq (run_from_eq row17503Orientation.signs 8 29 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a32121306120321082a932a8729692764276a2858692976292a1a2517251a3418231 box17503_12_gram469_run24_eq (run_from_eq row17503Orientation.signs 8 21 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a32121306120321082a932a8729692764276 box17503_12_gram469_run32_eq (run_from_eq row17503Orientation.signs 8 13 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a321 box17503_12_gram469_run40_eq (run_from_eq row17503Orientation.signs 8 5 0xa164a6936493a973a673a69264926482a3726372617297629342 box17503_12_gram469_run48_eq (box17503_12_gram469_run56_eq)))))))

def box17503_12_gram469 : Tree 11 := .close 61 0xa164a6936493a973a673a69264926482a3726372617297629342634292a172a142a1a27132518231a32121306120321082a932a8729692764276a2858692976292a1a2517251a34182312130321064a9729682a5605275a192a193814381a2513251a94121a0a21053a891a851a850a884a1a381a081a25121a0
private theorem box17503_12_gram469_checked : box17503_12_gram469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram468_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram469_run (by decide +kernel)

private def box17503_12_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram468_right.bind (run row17503Orientation.signs 8 0x60436392439260926372907260729762973292a142a1a271a25172513251403121303210729692769084708392a14351a2517251425132514031213093a887a575a154a143513251a94153a891a851a8a38121a03210))).map Grid.toRows)
private def box17503_12_gram470_run0 : Option (Grid 11) := box17503_12_gram470_run0Rows.map Grid.ofRows
private theorem box17503_12_gram470_run0_eq : (box17503_12_gram468_right.bind (run row17503Orientation.signs 8 0x60436392439260926372907260729762973292a142a1a271a25172513251403121303210729692769084708392a14351a2517251425132514031213093a887a575a154a143513251a94153a891a851a8a38121a03210)) = box17503_12_gram470_run0 := by decide +kernel

private def box17503_12_gram470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram470_run0.bind (run row17503Orientation.signs 8 0x60436392439260926372907260729762973292a142a1a271a25172513251403121303210729692769084708392a14351a2517251425132514031213093a887a575a154a14351))).map Grid.toRows)
private def box17503_12_gram470_run8 : Option (Grid 11) := box17503_12_gram470_run8Rows.map Grid.ofRows
private theorem box17503_12_gram470_run8_eq : (box17503_12_gram470_run0.bind (run row17503Orientation.signs 8 0x60436392439260926372907260729762973292a142a1a271a25172513251403121303210729692769084708392a14351a2517251425132514031213093a887a575a154a14351)) = box17503_12_gram470_run8 := by decide +kernel

private def box17503_12_gram470_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram470_run8.bind (run row17503Orientation.signs 8 0x60436392439260926372907260729762973292a142a1a271a25172513251403121303210729692769084708392a14351a25172514251))).map Grid.toRows)
private def box17503_12_gram470_run16 : Option (Grid 11) := box17503_12_gram470_run16Rows.map Grid.ofRows
private theorem box17503_12_gram470_run16_eq : (box17503_12_gram470_run8.bind (run row17503Orientation.signs 8 0x60436392439260926372907260729762973292a142a1a271a25172513251403121303210729692769084708392a14351a25172514251)) = box17503_12_gram470_run16 := by decide +kernel

private def box17503_12_gram470_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram470_run16.bind (run row17503Orientation.signs 8 0x60436392439260926372907260729762973292a142a1a271a251725132514031213032107296))).map Grid.toRows)
private def box17503_12_gram470_run24 : Option (Grid 11) := box17503_12_gram470_run24Rows.map Grid.ofRows
private theorem box17503_12_gram470_run24_eq : (box17503_12_gram470_run16.bind (run row17503Orientation.signs 8 0x60436392439260926372907260729762973292a142a1a271a251725132514031213032107296)) = box17503_12_gram470_run24 := by decide +kernel

private def box17503_12_gram470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram470_run24.bind (run row17503Orientation.signs 8 0x60436392439260926372907260729762973292a142a1))).map Grid.toRows)
private def box17503_12_gram470_run32 : Option (Grid 11) := box17503_12_gram470_run32Rows.map Grid.ofRows
private theorem box17503_12_gram470_run32_eq : (box17503_12_gram470_run24.bind (run row17503Orientation.signs 8 0x60436392439260926372907260729762973292a142a1)) = box17503_12_gram470_run32 := by decide +kernel

private def box17503_12_gram470_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram470_run32.bind (run row17503Orientation.signs 3 0x604363924392))).map Grid.toRows)
private def box17503_12_gram470_run40 : Option (Grid 11) := box17503_12_gram470_run40Rows.map Grid.ofRows
private theorem box17503_12_gram470_run40_eq : (box17503_12_gram470_run32.bind (run row17503Orientation.signs 3 0x604363924392)) = box17503_12_gram470_run40 := by decide +kernel

private theorem box17503_12_gram470_run : box17503_12_gram468_right.bind (run row17503Orientation.signs 43 0x60436392439260926372907260729762973292a142a1a271a25172513251403121303210729692769084708392a14351a2517251425132514031213093a887a575a154a143513251a94153a891a851a8a38121a03210) = box17503_12_gram470_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x60436392439260926372907260729762973292a142a1a271a25172513251403121303210729692769084708392a14351a2517251425132514031213093a887a575a154a143513251a94153a891a851a8a38121a03210 box17503_12_gram470_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x60436392439260926372907260729762973292a142a1a271a25172513251403121303210729692769084708392a14351a2517251425132514031213093a887a575a154a14351 box17503_12_gram470_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x60436392439260926372907260729762973292a142a1a271a25172513251403121303210729692769084708392a14351a25172514251 box17503_12_gram470_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x60436392439260926372907260729762973292a142a1a271a251725132514031213032107296 box17503_12_gram470_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x60436392439260926372907260729762973292a142a1 box17503_12_gram470_run32_eq (box17503_12_gram470_run40_eq)))))

def box17503_12_gram470 : Tree 11 := .close 43 0x60436392439260926372907260729762973292a142a1a271a25172513251403121303210729692769084708392a14351a2517251425132514031213093a887a575a154a143513251a94153a891a851a8a38121a03210
private theorem box17503_12_gram470_checked : box17503_12_gram470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram468_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram470_run (by decide +kernel)

def box17503_12_gram468 : Tree 11 := .split 23 0xa25121a0a25121a0a25121a04251a341a041403197a154a14381a25151a8519891a487a184a174a170a140a1a081 8 10 (-106602408630173) box17503_12_gram469 box17503_12_gram470
private theorem box17503_12_gram468_checked : box17503_12_gram468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram464_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram468_run box17503_12_gram468_left_eq box17503_12_gram468_right_eq box17503_12_gram469_checked box17503_12_gram470_checked

def box17503_12_gram464 : Tree 11 := .split 23 0x95a851987453954375a154a15198954354a193814381a941904153a891a851a887a184a140a1a381a08184318031 1 10 (94175265809088) box17503_12_gram465 box17503_12_gram468
private theorem box17503_12_gram464_checked : box17503_12_gram464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram460_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram464_run box17503_12_gram464_left_eq box17503_12_gram464_right_eq box17503_12_gram465_checked box17503_12_gram468_checked

def box17503_12_gram460 : Tree 11 := .split 2 0xa94191a8 1 8 (187740317091245) box17503_12_gram461 box17503_12_gram464
private theorem box17503_12_gram460_checked : box17503_12_gram460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram450_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram460_run box17503_12_gram460_left_eq box17503_12_gram460_right_eq box17503_12_gram461_checked box17503_12_gram464_checked

def box17503_12_gram450 : Tree 11 := .split 2 0x91a451a4 8 10 (-112815980040714) box17503_12_gram451 box17503_12_gram460
theorem box17503_12_gram450_checked : box17503_12_gram450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram438_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram450_run box17503_12_gram450_left_eq box17503_12_gram450_right_eq box17503_12_gram451_checked box17503_12_gram460_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
