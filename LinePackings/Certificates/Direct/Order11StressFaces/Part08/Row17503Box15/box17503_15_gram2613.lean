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
private theorem box17503_15_gram2613_run : box17503_15_gram2583_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2583_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2583_right

private def box17503_15_gram2613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2583_right 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram2613_left : Option (Grid 11) := box17503_15_gram2613_leftRows.map Grid.ofRows
private theorem box17503_15_gram2613_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2583_right 0 0 1 8 (129488755795221) false = box17503_15_gram2613_left := by decide +kernel

private def box17503_15_gram2613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2583_right 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram2613_right : Option (Grid 11) := box17503_15_gram2613_rightRows.map Grid.ofRows
private theorem box17503_15_gram2613_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2583_right 0 0 1 8 (129488755795221) true = box17503_15_gram2613_right := by decide +kernel

private def box17503_15_gram2614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2613_left.bind (run row17503Orientation.signs 8 0x9381908191849084904184a0918484a140a1a0818031))).map Grid.toRows)
private def box17503_15_gram2614_run0 : Option (Grid 11) := box17503_15_gram2614_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2614_run0_eq : (box17503_15_gram2613_left.bind (run row17503Orientation.signs 8 0x9381908191849084904184a0918484a140a1a0818031)) = box17503_15_gram2614_run0 := by decide +kernel

private def box17503_15_gram2614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2614_run0.bind (run row17503Orientation.signs 3 0x938190819184))).map Grid.toRows)
private def box17503_15_gram2614_run8 : Option (Grid 11) := box17503_15_gram2614_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2614_run8_eq : (box17503_15_gram2614_run0.bind (run row17503Orientation.signs 3 0x938190819184)) = box17503_15_gram2614_run8 := by decide +kernel

private theorem box17503_15_gram2614_run : box17503_15_gram2613_left.bind (run row17503Orientation.signs 11 0x9381908191849084904184a0918484a140a1a0818031) = box17503_15_gram2614_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9381908191849084904184a0918484a140a1a0818031 box17503_15_gram2614_run0_eq (box17503_15_gram2614_run8_eq)

private def box17503_15_gram2614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2614_run8 0 0 1 10 (188816934543098) false).map Grid.toRows)
private def box17503_15_gram2614_left : Option (Grid 11) := box17503_15_gram2614_leftRows.map Grid.ofRows
private theorem box17503_15_gram2614_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2614_run8 0 0 1 10 (188816934543098) false = box17503_15_gram2614_left := by decide +kernel

private def box17503_15_gram2614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2614_run8 0 0 1 10 (188816934543098) true).map Grid.toRows)
private def box17503_15_gram2614_right : Option (Grid 11) := box17503_15_gram2614_rightRows.map Grid.ofRows
private theorem box17503_15_gram2614_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2614_run8 0 0 1 10 (188816934543098) true = box17503_15_gram2614_right := by decide +kernel

private def box17503_15_gram2615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2614_left.bind (run row17503Orientation.signs 8 0x403143104031431040314310a981938140319184438184a0a310431050a840a1a081))).map Grid.toRows)
private def box17503_15_gram2615_run0 : Option (Grid 11) := box17503_15_gram2615_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2615_run0_eq : (box17503_15_gram2614_left.bind (run row17503Orientation.signs 8 0x403143104031431040314310a981938140319184438184a0a310431050a840a1a081)) = box17503_15_gram2615_run0 := by decide +kernel

private def box17503_15_gram2615_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2615_run0.bind (run row17503Orientation.signs 8 0x403143104031431040314310a98193814031))).map Grid.toRows)
private def box17503_15_gram2615_run8 : Option (Grid 11) := box17503_15_gram2615_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2615_run8_eq : (box17503_15_gram2615_run0.bind (run row17503Orientation.signs 8 0x403143104031431040314310a98193814031)) = box17503_15_gram2615_run8 := by decide +kernel

private def box17503_15_gram2615_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2615_run8.bind (run row17503Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17503_15_gram2615_run16 : Option (Grid 11) := box17503_15_gram2615_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2615_run16_eq : (box17503_15_gram2615_run8.bind (run row17503Orientation.signs 1 0x4031)) = box17503_15_gram2615_run16 := by decide +kernel

private theorem box17503_15_gram2615_run : box17503_15_gram2614_left.bind (run row17503Orientation.signs 17 0x403143104031431040314310a981938140319184438184a0a310431050a840a1a081) = box17503_15_gram2615_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x403143104031431040314310a981938140319184438184a0a310431050a840a1a081 box17503_15_gram2615_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x403143104031431040314310a98193814031 box17503_15_gram2615_run8_eq (box17503_15_gram2615_run16_eq))

private def box17503_15_gram2615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2615_run16 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram2615_left : Option (Grid 11) := box17503_15_gram2615_leftRows.map Grid.ofRows
private theorem box17503_15_gram2615_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2615_run16 0 0 8 10 (-16915968338578) false = box17503_15_gram2615_left := by decide +kernel

private def box17503_15_gram2615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2615_run16 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram2615_right : Option (Grid 11) := box17503_15_gram2615_rightRows.map Grid.ofRows
private theorem box17503_15_gram2615_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2615_run16 0 0 8 10 (-16915968338578) true = box17503_15_gram2615_right := by decide +kernel

private def box17503_15_gram2616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2615_left.bind (run row17503Orientation.signs 8 0xa0949052a932923132a021303210a28595a3a293219382a032a0a25095a893a853a850a8a28550a49184a943843140314310))).map Grid.toRows)
private def box17503_15_gram2616_run0 : Option (Grid 11) := box17503_15_gram2616_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2616_run0_eq : (box17503_15_gram2615_left.bind (run row17503Orientation.signs 8 0xa0949052a932923132a021303210a28595a3a293219382a032a0a25095a893a853a850a8a28550a49184a943843140314310)) = box17503_15_gram2616_run0 := by decide +kernel

private def box17503_15_gram2616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2616_run0.bind (run row17503Orientation.signs 8 0xa0949052a932923132a021303210a28595a3a293219382a032a0a25095a893a853a8))).map Grid.toRows)
private def box17503_15_gram2616_run8 : Option (Grid 11) := box17503_15_gram2616_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2616_run8_eq : (box17503_15_gram2616_run0.bind (run row17503Orientation.signs 8 0xa0949052a932923132a021303210a28595a3a293219382a032a0a25095a893a853a8)) = box17503_15_gram2616_run8 := by decide +kernel

private def box17503_15_gram2616_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2616_run8.bind (run row17503Orientation.signs 8 0xa0949052a932923132a021303210a28595a3))).map Grid.toRows)
private def box17503_15_gram2616_run16 : Option (Grid 11) := box17503_15_gram2616_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2616_run16_eq : (box17503_15_gram2616_run8.bind (run row17503Orientation.signs 8 0xa0949052a932923132a021303210a28595a3)) = box17503_15_gram2616_run16 := by decide +kernel

private def box17503_15_gram2616_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2616_run16.bind (run row17503Orientation.signs 1 0xa094))).map Grid.toRows)
private def box17503_15_gram2616_run24 : Option (Grid 11) := box17503_15_gram2616_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2616_run24_eq : (box17503_15_gram2616_run16.bind (run row17503Orientation.signs 1 0xa094)) = box17503_15_gram2616_run24 := by decide +kernel

private theorem box17503_15_gram2616_run : box17503_15_gram2615_left.bind (run row17503Orientation.signs 25 0xa0949052a932923132a021303210a28595a3a293219382a032a0a25095a893a853a850a8a28550a49184a943843140314310) = box17503_15_gram2616_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa0949052a932923132a021303210a28595a3a293219382a032a0a25095a893a853a850a8a28550a49184a943843140314310 box17503_15_gram2616_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa0949052a932923132a021303210a28595a3a293219382a032a0a25095a893a853a8 box17503_15_gram2616_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa0949052a932923132a021303210a28595a3 box17503_15_gram2616_run16_eq (box17503_15_gram2616_run24_eq)))

def box17503_15_gram2616 : Tree 11 := .close 25 0xa0949052a932923132a021303210a28595a3a293219382a032a0a25095a893a853a850a8a28550a49184a943843140314310
private theorem box17503_15_gram2616_checked : box17503_15_gram2616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2615_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2616_run (by decide +kernel)

private def box17503_15_gram2617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2615_right.bind (run row17503Orientation.signs 8 0x54a0542050a44293509290529231403154a042a032a09580a25021304310321093a890a850a49184a9434381403184a054a021a0a310431095a850a8a28550a4a9814381a081843184a054a0))).map Grid.toRows)
private def box17503_15_gram2617_run0 : Option (Grid 11) := box17503_15_gram2617_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2617_run0_eq : (box17503_15_gram2615_right.bind (run row17503Orientation.signs 8 0x54a0542050a44293509290529231403154a042a032a09580a25021304310321093a890a850a49184a9434381403184a054a021a0a310431095a850a8a28550a4a9814381a081843184a054a0)) = box17503_15_gram2617_run0 := by decide +kernel

private def box17503_15_gram2617_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2617_run0.bind (run row17503Orientation.signs 8 0x54a0542050a44293509290529231403154a042a032a09580a25021304310321093a890a850a49184a9434381403184a054a021a0a310431095a850a8))).map Grid.toRows)
private def box17503_15_gram2617_run8 : Option (Grid 11) := box17503_15_gram2617_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2617_run8_eq : (box17503_15_gram2617_run0.bind (run row17503Orientation.signs 8 0x54a0542050a44293509290529231403154a042a032a09580a25021304310321093a890a850a49184a9434381403184a054a021a0a310431095a850a8)) = box17503_15_gram2617_run8 := by decide +kernel

private def box17503_15_gram2617_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2617_run8.bind (run row17503Orientation.signs 8 0x54a0542050a44293509290529231403154a042a032a09580a25021304310321093a890a850a49184a9434381))).map Grid.toRows)
private def box17503_15_gram2617_run16 : Option (Grid 11) := box17503_15_gram2617_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2617_run16_eq : (box17503_15_gram2617_run8.bind (run row17503Orientation.signs 8 0x54a0542050a44293509290529231403154a042a032a09580a25021304310321093a890a850a49184a9434381)) = box17503_15_gram2617_run16 := by decide +kernel

private def box17503_15_gram2617_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2617_run16.bind (run row17503Orientation.signs 8 0x54a0542050a44293509290529231403154a042a032a09580a2502130))).map Grid.toRows)
private def box17503_15_gram2617_run24 : Option (Grid 11) := box17503_15_gram2617_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2617_run24_eq : (box17503_15_gram2617_run16.bind (run row17503Orientation.signs 8 0x54a0542050a44293509290529231403154a042a032a09580a2502130)) = box17503_15_gram2617_run24 := by decide +kernel

private def box17503_15_gram2617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2617_run24.bind (run row17503Orientation.signs 6 0x54a0542050a4429350929052))).map Grid.toRows)
private def box17503_15_gram2617_run32 : Option (Grid 11) := box17503_15_gram2617_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2617_run32_eq : (box17503_15_gram2617_run24.bind (run row17503Orientation.signs 6 0x54a0542050a4429350929052)) = box17503_15_gram2617_run32 := by decide +kernel

private theorem box17503_15_gram2617_run : box17503_15_gram2615_right.bind (run row17503Orientation.signs 38 0x54a0542050a44293509290529231403154a042a032a09580a25021304310321093a890a850a49184a9434381403184a054a021a0a310431095a850a8a28550a4a9814381a081843184a054a0) = box17503_15_gram2617_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x54a0542050a44293509290529231403154a042a032a09580a25021304310321093a890a850a49184a9434381403184a054a021a0a310431095a850a8a28550a4a9814381a081843184a054a0 box17503_15_gram2617_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x54a0542050a44293509290529231403154a042a032a09580a25021304310321093a890a850a49184a9434381403184a054a021a0a310431095a850a8 box17503_15_gram2617_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x54a0542050a44293509290529231403154a042a032a09580a25021304310321093a890a850a49184a9434381 box17503_15_gram2617_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x54a0542050a44293509290529231403154a042a032a09580a2502130 box17503_15_gram2617_run24_eq (box17503_15_gram2617_run32_eq))))

def box17503_15_gram2617 : Tree 11 := .close 38 0x54a0542050a44293509290529231403154a042a032a09580a25021304310321093a890a850a49184a9434381403184a054a021a0a310431095a850a8a28550a4a9814381a081843184a054a0
private theorem box17503_15_gram2617_checked : box17503_15_gram2617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2615_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2617_run (by decide +kernel)

def box17503_15_gram2615 : Tree 11 := .split 17 0x403143104031431040314310a981938140319184438184a0a310431050a840a1a081 8 10 (-16915968338578) box17503_15_gram2616 box17503_15_gram2617
private theorem box17503_15_gram2615_checked : box17503_15_gram2615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2614_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2615_run box17503_15_gram2615_left_eq box17503_15_gram2615_right_eq box17503_15_gram2616_checked box17503_15_gram2617_checked

private def box17503_15_gram2618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2614_right.bind (run row17503Orientation.signs 8 0xa142a2712130321021a4429342a1a2712130321021a742a592a3a29332a093a8a293a943a271213093a871a3a943438142a032a0a980a310431040a1a271a041))).map Grid.toRows)
private def box17503_15_gram2618_run0 : Option (Grid 11) := box17503_15_gram2618_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2618_run0_eq : (box17503_15_gram2614_right.bind (run row17503Orientation.signs 8 0xa142a2712130321021a4429342a1a2712130321021a742a592a3a29332a093a8a293a943a271213093a871a3a943438142a032a0a980a310431040a1a271a041)) = box17503_15_gram2618_run0 := by decide +kernel

private def box17503_15_gram2618_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2618_run0.bind (run row17503Orientation.signs 8 0xa142a2712130321021a4429342a1a2712130321021a742a592a3a29332a093a8a293a943a271213093a871a3a9434381))).map Grid.toRows)
private def box17503_15_gram2618_run8 : Option (Grid 11) := box17503_15_gram2618_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2618_run8_eq : (box17503_15_gram2618_run0.bind (run row17503Orientation.signs 8 0xa142a2712130321021a4429342a1a2712130321021a742a592a3a29332a093a8a293a943a271213093a871a3a9434381)) = box17503_15_gram2618_run8 := by decide +kernel

private def box17503_15_gram2618_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2618_run8.bind (run row17503Orientation.signs 8 0xa142a2712130321021a4429342a1a2712130321021a742a592a3a29332a093a8))).map Grid.toRows)
private def box17503_15_gram2618_run16 : Option (Grid 11) := box17503_15_gram2618_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2618_run16_eq : (box17503_15_gram2618_run8.bind (run row17503Orientation.signs 8 0xa142a2712130321021a4429342a1a2712130321021a742a592a3a29332a093a8)) = box17503_15_gram2618_run16 := by decide +kernel

private def box17503_15_gram2618_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2618_run16.bind (run row17503Orientation.signs 8 0xa142a2712130321021a4429342a1a271))).map Grid.toRows)
private def box17503_15_gram2618_run24 : Option (Grid 11) := box17503_15_gram2618_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2618_run24_eq : (box17503_15_gram2618_run16.bind (run row17503Orientation.signs 8 0xa142a2712130321021a4429342a1a271)) = box17503_15_gram2618_run24 := by decide +kernel

private theorem box17503_15_gram2618_run : box17503_15_gram2614_right.bind (run row17503Orientation.signs 32 0xa142a2712130321021a4429342a1a2712130321021a742a592a3a29332a093a8a293a943a271213093a871a3a943438142a032a0a980a310431040a1a271a041) = box17503_15_gram2618_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa142a2712130321021a4429342a1a2712130321021a742a592a3a29332a093a8a293a943a271213093a871a3a943438142a032a0a980a310431040a1a271a041 box17503_15_gram2618_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa142a2712130321021a4429342a1a2712130321021a742a592a3a29332a093a8a293a943a271213093a871a3a9434381 box17503_15_gram2618_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa142a2712130321021a4429342a1a2712130321021a742a592a3a29332a093a8 box17503_15_gram2618_run16_eq (box17503_15_gram2618_run24_eq)))

def box17503_15_gram2618 : Tree 11 := .close 32 0xa142a2712130321021a4429342a1a2712130321021a742a592a3a29332a093a8a293a943a271213093a871a3a943438142a032a0a980a310431040a1a271a041
private theorem box17503_15_gram2618_checked : box17503_15_gram2618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2614_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2618_run (by decide +kernel)

def box17503_15_gram2614 : Tree 11 := .split 11 0x9381908191849084904184a0918484a140a1a0818031 1 10 (188816934543098) box17503_15_gram2615 box17503_15_gram2618
private theorem box17503_15_gram2614_checked : box17503_15_gram2614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2613_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2614_run box17503_15_gram2614_left_eq box17503_15_gram2614_right_eq box17503_15_gram2615_checked box17503_15_gram2618_checked

private theorem box17503_15_gram2619_run : box17503_15_gram2613_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2613_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2613_right

private def box17503_15_gram2619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2613_right 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram2619_left : Option (Grid 11) := box17503_15_gram2619_leftRows.map Grid.ofRows
private theorem box17503_15_gram2619_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2613_right 0 0 8 10 (-16915968338578) false = box17503_15_gram2619_left := by decide +kernel

private def box17503_15_gram2619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2613_right 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram2619_right : Option (Grid 11) := box17503_15_gram2619_rightRows.map Grid.ofRows
private theorem box17503_15_gram2619_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2613_right 0 0 8 10 (-16915968338578) true = box17503_15_gram2619_right := by decide +kernel

private def box17503_15_gram2620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2619_left.bind (run row17503Orientation.signs 7 0x51a454a151a454a151a495a851a8))).map Grid.toRows)
private def box17503_15_gram2620_run0 : Option (Grid 11) := box17503_15_gram2620_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2620_run0_eq : (box17503_15_gram2619_left.bind (run row17503Orientation.signs 7 0x51a454a151a454a151a495a851a8)) = box17503_15_gram2620_run0 := by decide +kernel

private theorem box17503_15_gram2620_run : box17503_15_gram2619_left.bind (run row17503Orientation.signs 7 0x51a454a151a454a151a495a851a8) = box17503_15_gram2620_run0 :=
  box17503_15_gram2620_run0_eq

private def box17503_15_gram2620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2620_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2620_left : Option (Grid 11) := box17503_15_gram2620_leftRows.map Grid.ofRows
private theorem box17503_15_gram2620_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2620_run0 0 0 1 8 (141423225660397) false = box17503_15_gram2620_left := by decide +kernel

private def box17503_15_gram2620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2620_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2620_right : Option (Grid 11) := box17503_15_gram2620_rightRows.map Grid.ofRows
private theorem box17503_15_gram2620_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2620_run0 0 0 1 8 (141423225660397) true = box17503_15_gram2620_right := by decide +kernel

private def box17503_15_gram2621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2620_left.bind (run row17503Orientation.signs 8 0x93814381918484a1904151a8a183a08340818031))).map Grid.toRows)
private def box17503_15_gram2621_run0 : Option (Grid 11) := box17503_15_gram2621_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2621_run0_eq : (box17503_15_gram2620_left.bind (run row17503Orientation.signs 8 0x93814381918484a1904151a8a183a08340818031)) = box17503_15_gram2621_run0 := by decide +kernel

private def box17503_15_gram2621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2621_run0.bind (run row17503Orientation.signs 2 0x93814381))).map Grid.toRows)
private def box17503_15_gram2621_run8 : Option (Grid 11) := box17503_15_gram2621_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2621_run8_eq : (box17503_15_gram2621_run0.bind (run row17503Orientation.signs 2 0x93814381)) = box17503_15_gram2621_run8 := by decide +kernel

private theorem box17503_15_gram2621_run : box17503_15_gram2620_left.bind (run row17503Orientation.signs 10 0x93814381918484a1904151a8a183a08340818031) = box17503_15_gram2621_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93814381918484a1904151a8a183a08340818031 box17503_15_gram2621_run0_eq (box17503_15_gram2621_run8_eq)

private def box17503_15_gram2621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2621_run8 0 0 1 10 (186894809221416) false).map Grid.toRows)
private def box17503_15_gram2621_left : Option (Grid 11) := box17503_15_gram2621_leftRows.map Grid.ofRows
private theorem box17503_15_gram2621_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2621_run8 0 0 1 10 (186894809221416) false = box17503_15_gram2621_left := by decide +kernel

private def box17503_15_gram2621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2621_run8 0 0 1 10 (186894809221416) true).map Grid.toRows)
private def box17503_15_gram2621_right : Option (Grid 11) := box17503_15_gram2621_rightRows.map Grid.ofRows
private theorem box17503_15_gram2621_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2621_run8 0 0 1 10 (186894809221416) true = box17503_15_gram2621_right := by decide +kernel

private def box17503_15_gram2622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2621_left.bind (run row17503Orientation.signs 8 0x8430841043104098905292a8a28592a382a032a0958090a8a285a943a981938182a0a250431050a850a4918484a154a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2622_run0 : Option (Grid 11) := box17503_15_gram2622_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2622_run0_eq : (box17503_15_gram2621_left.bind (run row17503Orientation.signs 8 0x8430841043104098905292a8a28592a382a032a0958090a8a285a943a981938182a0a250431050a850a4918484a154a140a1a381a081)) = box17503_15_gram2622_run0 := by decide +kernel

private def box17503_15_gram2622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2622_run0.bind (run row17503Orientation.signs 8 0x8430841043104098905292a8a28592a382a032a0958090a8a285a943a981938182a0a2504310))).map Grid.toRows)
private def box17503_15_gram2622_run8 : Option (Grid 11) := box17503_15_gram2622_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2622_run8_eq : (box17503_15_gram2622_run0.bind (run row17503Orientation.signs 8 0x8430841043104098905292a8a28592a382a032a0958090a8a285a943a981938182a0a2504310)) = box17503_15_gram2622_run8 := by decide +kernel

private def box17503_15_gram2622_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2622_run8.bind (run row17503Orientation.signs 8 0x8430841043104098905292a8a28592a382a032a09580))).map Grid.toRows)
private def box17503_15_gram2622_run16 : Option (Grid 11) := box17503_15_gram2622_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2622_run16_eq : (box17503_15_gram2622_run8.bind (run row17503Orientation.signs 8 0x8430841043104098905292a8a28592a382a032a09580)) = box17503_15_gram2622_run16 := by decide +kernel

private def box17503_15_gram2622_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2622_run16.bind (run row17503Orientation.signs 3 0x843084104310))).map Grid.toRows)
private def box17503_15_gram2622_run24 : Option (Grid 11) := box17503_15_gram2622_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2622_run24_eq : (box17503_15_gram2622_run16.bind (run row17503Orientation.signs 3 0x843084104310)) = box17503_15_gram2622_run24 := by decide +kernel

private theorem box17503_15_gram2622_run : box17503_15_gram2621_left.bind (run row17503Orientation.signs 27 0x8430841043104098905292a8a28592a382a032a0958090a8a285a943a981938182a0a250431050a850a4918484a154a140a1a381a081) = box17503_15_gram2622_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8430841043104098905292a8a28592a382a032a0958090a8a285a943a981938182a0a250431050a850a4918484a154a140a1a381a081 box17503_15_gram2622_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8430841043104098905292a8a28592a382a032a0958090a8a285a943a981938182a0a2504310 box17503_15_gram2622_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8430841043104098905292a8a28592a382a032a09580 box17503_15_gram2622_run16_eq (box17503_15_gram2622_run24_eq)))

def box17503_15_gram2622 : Tree 11 := .close 27 0x8430841043104098905292a8a28592a382a032a0958090a8a285a943a981938182a0a250431050a850a4918484a154a140a1a381a081
private theorem box17503_15_gram2622_checked : box17503_15_gram2622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2621_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2622_run (by decide +kernel)

private def box17503_15_gram2623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2621_right.bind (run row17503Orientation.signs 8 0x809490524081849092a8a2859052927182a0217090a870a8a285728587a395a3a943978182a0431075a893a853a850a850a491847183a94387a184a154a140a1a981a381a271a041))).map Grid.toRows)
private def box17503_15_gram2623_run0 : Option (Grid 11) := box17503_15_gram2623_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2623_run0_eq : (box17503_15_gram2621_right.bind (run row17503Orientation.signs 8 0x809490524081849092a8a2859052927182a0217090a870a8a285728587a395a3a943978182a0431075a893a853a850a850a491847183a94387a184a154a140a1a981a381a271a041)) = box17503_15_gram2623_run0 := by decide +kernel

private def box17503_15_gram2623_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2623_run0.bind (run row17503Orientation.signs 8 0x809490524081849092a8a2859052927182a0217090a870a8a285728587a395a3a943978182a0431075a893a853a850a850a491847183a943))).map Grid.toRows)
private def box17503_15_gram2623_run8 : Option (Grid 11) := box17503_15_gram2623_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2623_run8_eq : (box17503_15_gram2623_run0.bind (run row17503Orientation.signs 8 0x809490524081849092a8a2859052927182a0217090a870a8a285728587a395a3a943978182a0431075a893a853a850a850a491847183a943)) = box17503_15_gram2623_run8 := by decide +kernel

private def box17503_15_gram2623_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2623_run8.bind (run row17503Orientation.signs 8 0x809490524081849092a8a2859052927182a0217090a870a8a285728587a395a3a943978182a04310))).map Grid.toRows)
private def box17503_15_gram2623_run16 : Option (Grid 11) := box17503_15_gram2623_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2623_run16_eq : (box17503_15_gram2623_run8.bind (run row17503Orientation.signs 8 0x809490524081849092a8a2859052927182a0217090a870a8a285728587a395a3a943978182a04310)) = box17503_15_gram2623_run16 := by decide +kernel

private def box17503_15_gram2623_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2623_run16.bind (run row17503Orientation.signs 8 0x809490524081849092a8a2859052927182a0217090a870a8))).map Grid.toRows)
private def box17503_15_gram2623_run24 : Option (Grid 11) := box17503_15_gram2623_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2623_run24_eq : (box17503_15_gram2623_run16.bind (run row17503Orientation.signs 8 0x809490524081849092a8a2859052927182a0217090a870a8)) = box17503_15_gram2623_run24 := by decide +kernel

private def box17503_15_gram2623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2623_run24.bind (run row17503Orientation.signs 4 0x8094905240818490))).map Grid.toRows)
private def box17503_15_gram2623_run32 : Option (Grid 11) := box17503_15_gram2623_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2623_run32_eq : (box17503_15_gram2623_run24.bind (run row17503Orientation.signs 4 0x8094905240818490)) = box17503_15_gram2623_run32 := by decide +kernel

private theorem box17503_15_gram2623_run : box17503_15_gram2621_right.bind (run row17503Orientation.signs 36 0x809490524081849092a8a2859052927182a0217090a870a8a285728587a395a3a943978182a0431075a893a853a850a850a491847183a94387a184a154a140a1a981a381a271a041) = box17503_15_gram2623_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x809490524081849092a8a2859052927182a0217090a870a8a285728587a395a3a943978182a0431075a893a853a850a850a491847183a94387a184a154a140a1a981a381a271a041 box17503_15_gram2623_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x809490524081849092a8a2859052927182a0217090a870a8a285728587a395a3a943978182a0431075a893a853a850a850a491847183a943 box17503_15_gram2623_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x809490524081849092a8a2859052927182a0217090a870a8a285728587a395a3a943978182a04310 box17503_15_gram2623_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x809490524081849092a8a2859052927182a0217090a870a8 box17503_15_gram2623_run24_eq (box17503_15_gram2623_run32_eq))))

def box17503_15_gram2623 : Tree 11 := .close 36 0x809490524081849092a8a2859052927182a0217090a870a8a285728587a395a3a943978182a0431075a893a853a850a850a491847183a94387a184a154a140a1a981a381a271a041
private theorem box17503_15_gram2623_checked : box17503_15_gram2623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2621_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2623_run (by decide +kernel)

def box17503_15_gram2621 : Tree 11 := .split 10 0x93814381918484a1904151a8a183a08340818031 1 10 (186894809221416) box17503_15_gram2622 box17503_15_gram2623
private theorem box17503_15_gram2621_checked : box17503_15_gram2621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2620_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2621_run box17503_15_gram2621_left_eq box17503_15_gram2621_right_eq box17503_15_gram2622_checked box17503_15_gram2623_checked

private def box17503_15_gram2624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2620_right.bind (run row17503Orientation.signs 8 0x51a454a1508151a454a151a454a15183904153a8a183a083a38140818031))).map Grid.toRows)
private def box17503_15_gram2624_run0 : Option (Grid 11) := box17503_15_gram2624_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2624_run0_eq : (box17503_15_gram2620_right.bind (run row17503Orientation.signs 8 0x51a454a1508151a454a151a454a15183904153a8a183a083a38140818031)) = box17503_15_gram2624_run0 := by decide +kernel

private def box17503_15_gram2624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2624_run0.bind (run row17503Orientation.signs 7 0x51a454a1508151a454a151a454a1))).map Grid.toRows)
private def box17503_15_gram2624_run8 : Option (Grid 11) := box17503_15_gram2624_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2624_run8_eq : (box17503_15_gram2624_run0.bind (run row17503Orientation.signs 7 0x51a454a1508151a454a151a454a1)) = box17503_15_gram2624_run8 := by decide +kernel

private theorem box17503_15_gram2624_run : box17503_15_gram2620_right.bind (run row17503Orientation.signs 15 0x51a454a1508151a454a151a454a15183904153a8a183a083a38140818031) = box17503_15_gram2624_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x51a454a1508151a454a151a454a15183904153a8a183a083a38140818031 box17503_15_gram2624_run0_eq (box17503_15_gram2624_run8_eq)

private def box17503_15_gram2624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2624_run8 0 0 1 10 (186484198286638) false).map Grid.toRows)
private def box17503_15_gram2624_left : Option (Grid 11) := box17503_15_gram2624_leftRows.map Grid.ofRows
private theorem box17503_15_gram2624_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2624_run8 0 0 1 10 (186484198286638) false = box17503_15_gram2624_left := by decide +kernel

private def box17503_15_gram2624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2624_run8 0 0 1 10 (186484198286638) true).map Grid.toRows)
private def box17503_15_gram2624_right : Option (Grid 11) := box17503_15_gram2624_rightRows.map Grid.ofRows
private theorem box17503_15_gram2624_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2624_run8 0 0 1 10 (186484198286638) true = box17503_15_gram2624_right := by decide +kernel

private def box17503_15_gram2625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2624_left.bind (run row17503Orientation.signs 8 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8a285954354a182a0a28551a454a182a0a28551a492a354a182a032a0a28551a454a182a093a8a28551a4a94354a182a093a8a285a9819381438182a053a851a850a851a4918484a154a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram2625_run0 : Option (Grid 11) := box17503_15_gram2625_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2625_run0_eq : (box17503_15_gram2624_left.bind (run row17503Orientation.signs 8 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8a285954354a182a0a28551a454a182a0a28551a492a354a182a032a0a28551a454a182a093a8a28551a4a94354a182a093a8a285a9819381438182a053a851a850a851a4918484a154a1a381a081a251)) = box17503_15_gram2625_run0 := by decide +kernel

private def box17503_15_gram2625_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2625_run0.bind (run row17503Orientation.signs 8 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8a285954354a182a0a28551a454a182a0a28551a492a354a182a032a0a28551a454a182a093a8a28551a4a94354a182a093a8a285a9819381438182a053a851a8))).map Grid.toRows)
private def box17503_15_gram2625_run8 : Option (Grid 11) := box17503_15_gram2625_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2625_run8_eq : (box17503_15_gram2625_run0.bind (run row17503Orientation.signs 8 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8a285954354a182a0a28551a454a182a0a28551a492a354a182a032a0a28551a454a182a093a8a28551a4a94354a182a093a8a285a9819381438182a053a851a8)) = box17503_15_gram2625_run8 := by decide +kernel

private def box17503_15_gram2625_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2625_run8.bind (run row17503Orientation.signs 8 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8a285954354a182a0a28551a454a182a0a28551a492a354a182a032a0a28551a454a182a093a8a28551a4a94354a182a0))).map Grid.toRows)
private def box17503_15_gram2625_run16 : Option (Grid 11) := box17503_15_gram2625_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2625_run16_eq : (box17503_15_gram2625_run8.bind (run row17503Orientation.signs 8 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8a285954354a182a0a28551a454a182a0a28551a492a354a182a032a0a28551a454a182a093a8a28551a4a94354a182a0)) = box17503_15_gram2625_run16 := by decide +kernel

private def box17503_15_gram2625_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2625_run16.bind (run row17503Orientation.signs 8 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8a285954354a182a0a28551a454a182a0a28551a492a354a182a032a0a28551a4))).map Grid.toRows)
private def box17503_15_gram2625_run24 : Option (Grid 11) := box17503_15_gram2625_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2625_run24_eq : (box17503_15_gram2625_run16.bind (run row17503Orientation.signs 8 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8a285954354a182a0a28551a454a182a0a28551a492a354a182a032a0a28551a4)) = box17503_15_gram2625_run24 := by decide +kernel

private def box17503_15_gram2625_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2625_run24.bind (run row17503Orientation.signs 8 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8a285954354a182a0a28551a454a182a0))).map Grid.toRows)
private def box17503_15_gram2625_run32 : Option (Grid 11) := box17503_15_gram2625_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2625_run32_eq : (box17503_15_gram2625_run24.bind (run row17503Orientation.signs 8 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8a285954354a182a0a28551a454a182a0)) = box17503_15_gram2625_run32 := by decide +kernel

private def box17503_15_gram2625_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2625_run32.bind (run row17503Orientation.signs 8 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8))).map Grid.toRows)
private def box17503_15_gram2625_run40 : Option (Grid 11) := box17503_15_gram2625_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2625_run40_eq : (box17503_15_gram2625_run32.bind (run row17503Orientation.signs 8 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8)) = box17503_15_gram2625_run40 := by decide +kernel

private def box17503_15_gram2625_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2625_run40.bind (run row17503Orientation.signs 8 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4))).map Grid.toRows)
private def box17503_15_gram2625_run48 : Option (Grid 11) := box17503_15_gram2625_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2625_run48_eq : (box17503_15_gram2625_run40.bind (run row17503Orientation.signs 8 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4)) = box17503_15_gram2625_run48 := by decide +kernel

private def box17503_15_gram2625_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2625_run48.bind (run row17503Orientation.signs 8 0x9052954190319580918091a450929052))).map Grid.toRows)
private def box17503_15_gram2625_run56 : Option (Grid 11) := box17503_15_gram2625_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2625_run56_eq : (box17503_15_gram2625_run48.bind (run row17503Orientation.signs 8 0x9052954190319580918091a450929052)) = box17503_15_gram2625_run56 := by decide +kernel

private theorem box17503_15_gram2625_run : box17503_15_gram2624_left.bind (run row17503Orientation.signs 64 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8a285954354a182a0a28551a454a182a0a28551a492a354a182a032a0a28551a454a182a093a8a28551a4a94354a182a093a8a285a9819381438182a053a851a850a851a4918484a154a1a381a081a251) = box17503_15_gram2625_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8a285954354a182a0a28551a454a182a0a28551a492a354a182a032a0a28551a454a182a093a8a28551a4a94354a182a093a8a285a9819381438182a053a851a850a851a4918484a154a1a381a081a251 box17503_15_gram2625_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8a285954354a182a0a28551a454a182a0a28551a492a354a182a032a0a28551a454a182a093a8a28551a4a94354a182a093a8a285a9819381438182a053a851a8 box17503_15_gram2625_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8a285954354a182a0a28551a454a182a0a28551a492a354a182a032a0a28551a454a182a093a8a28551a4a94354a182a0 box17503_15_gram2625_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8a285954354a182a0a28551a454a182a0a28551a492a354a182a032a0a28551a4 box17503_15_gram2625_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8a285954354a182a0a28551a454a182a0 box17503_15_gram2625_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8 box17503_15_gram2625_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4 box17503_15_gram2625_run48_eq (box17503_15_gram2625_run56_eq)))))))

def box17503_15_gram2625 : Tree 11 := .close 64 0x9052954190319580918091a45092905295819031a98095a892a891a8a28591a4905282a0a98092a8a285905282a092a8a285954354a182a0a28551a454a182a0a28551a492a354a182a032a0a28551a454a182a093a8a28551a4a94354a182a093a8a285a9819381438182a053a851a850a851a4918484a154a1a381a081a251
private theorem box17503_15_gram2625_checked : box17503_15_gram2625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2624_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2625_run (by decide +kernel)

private def box17503_15_gram2626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2624_right.bind (run row17503Orientation.signs 8 0x80944093906284a140a192717251217097a893a890a891a46054a1837183a94354a1938143816571a3717251a94175a891a861a851a870a850a851a4918487a3718387a184a154a140a1a041))).map Grid.toRows)
private def box17503_15_gram2626_run0 : Option (Grid 11) := box17503_15_gram2626_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2626_run0_eq : (box17503_15_gram2624_right.bind (run row17503Orientation.signs 8 0x80944093906284a140a192717251217097a893a890a891a46054a1837183a94354a1938143816571a3717251a94175a891a861a851a870a850a851a4918487a3718387a184a154a140a1a041)) = box17503_15_gram2626_run0 := by decide +kernel

private def box17503_15_gram2626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2626_run0.bind (run row17503Orientation.signs 8 0x80944093906284a140a192717251217097a893a890a891a46054a1837183a94354a1938143816571a3717251a94175a891a861a851a870a850a851a4))).map Grid.toRows)
private def box17503_15_gram2626_run8 : Option (Grid 11) := box17503_15_gram2626_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2626_run8_eq : (box17503_15_gram2626_run0.bind (run row17503Orientation.signs 8 0x80944093906284a140a192717251217097a893a890a891a46054a1837183a94354a1938143816571a3717251a94175a891a861a851a870a850a851a4)) = box17503_15_gram2626_run8 := by decide +kernel

private def box17503_15_gram2626_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2626_run8.bind (run row17503Orientation.signs 8 0x80944093906284a140a192717251217097a893a890a891a46054a1837183a94354a1938143816571a3717251))).map Grid.toRows)
private def box17503_15_gram2626_run16 : Option (Grid 11) := box17503_15_gram2626_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2626_run16_eq : (box17503_15_gram2626_run8.bind (run row17503Orientation.signs 8 0x80944093906284a140a192717251217097a893a890a891a46054a1837183a94354a1938143816571a3717251)) = box17503_15_gram2626_run16 := by decide +kernel

private def box17503_15_gram2626_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2626_run16.bind (run row17503Orientation.signs 8 0x80944093906284a140a192717251217097a893a890a891a46054a183))).map Grid.toRows)
private def box17503_15_gram2626_run24 : Option (Grid 11) := box17503_15_gram2626_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2626_run24_eq : (box17503_15_gram2626_run16.bind (run row17503Orientation.signs 8 0x80944093906284a140a192717251217097a893a890a891a46054a183)) = box17503_15_gram2626_run24 := by decide +kernel

private def box17503_15_gram2626_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2626_run24.bind (run row17503Orientation.signs 6 0x80944093906284a140a19271))).map Grid.toRows)
private def box17503_15_gram2626_run32 : Option (Grid 11) := box17503_15_gram2626_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2626_run32_eq : (box17503_15_gram2626_run24.bind (run row17503Orientation.signs 6 0x80944093906284a140a19271)) = box17503_15_gram2626_run32 := by decide +kernel

private theorem box17503_15_gram2626_run : box17503_15_gram2624_right.bind (run row17503Orientation.signs 38 0x80944093906284a140a192717251217097a893a890a891a46054a1837183a94354a1938143816571a3717251a94175a891a861a851a870a850a851a4918487a3718387a184a154a140a1a041) = box17503_15_gram2626_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x80944093906284a140a192717251217097a893a890a891a46054a1837183a94354a1938143816571a3717251a94175a891a861a851a870a850a851a4918487a3718387a184a154a140a1a041 box17503_15_gram2626_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x80944093906284a140a192717251217097a893a890a891a46054a1837183a94354a1938143816571a3717251a94175a891a861a851a870a850a851a4 box17503_15_gram2626_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x80944093906284a140a192717251217097a893a890a891a46054a1837183a94354a1938143816571a3717251 box17503_15_gram2626_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x80944093906284a140a192717251217097a893a890a891a46054a183 box17503_15_gram2626_run24_eq (box17503_15_gram2626_run32_eq))))

def box17503_15_gram2626 : Tree 11 := .close 38 0x80944093906284a140a192717251217097a893a890a891a46054a1837183a94354a1938143816571a3717251a94175a891a861a851a870a850a851a4918487a3718387a184a154a140a1a041
private theorem box17503_15_gram2626_checked : box17503_15_gram2626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2624_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2626_run (by decide +kernel)

def box17503_15_gram2624 : Tree 11 := .split 15 0x51a454a1508151a454a151a454a15183904153a8a183a083a38140818031 1 10 (186484198286638) box17503_15_gram2625 box17503_15_gram2626
private theorem box17503_15_gram2624_checked : box17503_15_gram2624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2620_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2624_run box17503_15_gram2624_left_eq box17503_15_gram2624_right_eq box17503_15_gram2625_checked box17503_15_gram2626_checked

def box17503_15_gram2620 : Tree 11 := .split 7 0x51a454a151a454a151a495a851a8 1 8 (141423225660397) box17503_15_gram2621 box17503_15_gram2624
private theorem box17503_15_gram2620_checked : box17503_15_gram2620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2619_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2620_run box17503_15_gram2620_left_eq box17503_15_gram2620_right_eq box17503_15_gram2621_checked box17503_15_gram2624_checked

private def box17503_15_gram2627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2619_right.bind (run row17503Orientation.signs 5 0x95a853a887a5a28540a1))).map Grid.toRows)
private def box17503_15_gram2627_run0 : Option (Grid 11) := box17503_15_gram2627_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2627_run0_eq : (box17503_15_gram2619_right.bind (run row17503Orientation.signs 5 0x95a853a887a5a28540a1)) = box17503_15_gram2627_run0 := by decide +kernel

private theorem box17503_15_gram2627_run : box17503_15_gram2619_right.bind (run row17503Orientation.signs 5 0x95a853a887a5a28540a1) = box17503_15_gram2627_run0 :=
  box17503_15_gram2627_run0_eq

private def box17503_15_gram2627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2627_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram2627_left : Option (Grid 11) := box17503_15_gram2627_leftRows.map Grid.ofRows
private theorem box17503_15_gram2627_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2627_run0 0 0 1 8 (141423225660397) false = box17503_15_gram2627_left := by decide +kernel

private def box17503_15_gram2627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2627_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram2627_right : Option (Grid 11) := box17503_15_gram2627_rightRows.map Grid.ofRows
private theorem box17503_15_gram2627_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2627_run0 0 0 1 8 (141423225660397) true = box17503_15_gram2627_right := by decide +kernel

private def box17503_15_gram2628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2627_left.bind (run row17503Orientation.signs 8 0x3285403182a0213043103285a251403182a051a454a1a25151a454a175a851a487a354a1a9819381438184a0a380431051a4918454a1a081408184a0a1835183a08390418031))).map Grid.toRows)
private def box17503_15_gram2628_run0 : Option (Grid 11) := box17503_15_gram2628_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2628_run0_eq : (box17503_15_gram2627_left.bind (run row17503Orientation.signs 8 0x3285403182a0213043103285a251403182a051a454a1a25151a454a175a851a487a354a1a9819381438184a0a380431051a4918454a1a081408184a0a1835183a08390418031)) = box17503_15_gram2628_run0 := by decide +kernel

private def box17503_15_gram2628_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2628_run0.bind (run row17503Orientation.signs 8 0x3285403182a0213043103285a251403182a051a454a1a25151a454a175a851a487a354a1a9819381438184a0a380431051a4918454a1))).map Grid.toRows)
private def box17503_15_gram2628_run8 : Option (Grid 11) := box17503_15_gram2628_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2628_run8_eq : (box17503_15_gram2628_run0.bind (run row17503Orientation.signs 8 0x3285403182a0213043103285a251403182a051a454a1a25151a454a175a851a487a354a1a9819381438184a0a380431051a4918454a1)) = box17503_15_gram2628_run8 := by decide +kernel

private def box17503_15_gram2628_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2628_run8.bind (run row17503Orientation.signs 8 0x3285403182a0213043103285a251403182a051a454a1a25151a454a175a851a487a354a1a981))).map Grid.toRows)
private def box17503_15_gram2628_run16 : Option (Grid 11) := box17503_15_gram2628_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2628_run16_eq : (box17503_15_gram2628_run8.bind (run row17503Orientation.signs 8 0x3285403182a0213043103285a251403182a051a454a1a25151a454a175a851a487a354a1a981)) = box17503_15_gram2628_run16 := by decide +kernel

private def box17503_15_gram2628_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2628_run16.bind (run row17503Orientation.signs 8 0x3285403182a0213043103285a251403182a051a454a1))).map Grid.toRows)
private def box17503_15_gram2628_run24 : Option (Grid 11) := box17503_15_gram2628_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2628_run24_eq : (box17503_15_gram2628_run16.bind (run row17503Orientation.signs 8 0x3285403182a0213043103285a251403182a051a454a1)) = box17503_15_gram2628_run24 := by decide +kernel

private def box17503_15_gram2628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2628_run24.bind (run row17503Orientation.signs 3 0x3285403182a0))).map Grid.toRows)
private def box17503_15_gram2628_run32 : Option (Grid 11) := box17503_15_gram2628_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2628_run32_eq : (box17503_15_gram2628_run24.bind (run row17503Orientation.signs 3 0x3285403182a0)) = box17503_15_gram2628_run32 := by decide +kernel

private theorem box17503_15_gram2628_run : box17503_15_gram2627_left.bind (run row17503Orientation.signs 35 0x3285403182a0213043103285a251403182a051a454a1a25151a454a175a851a487a354a1a9819381438184a0a380431051a4918454a1a081408184a0a1835183a08390418031) = box17503_15_gram2628_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x3285403182a0213043103285a251403182a051a454a1a25151a454a175a851a487a354a1a9819381438184a0a380431051a4918454a1a081408184a0a1835183a08390418031 box17503_15_gram2628_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x3285403182a0213043103285a251403182a051a454a1a25151a454a175a851a487a354a1a9819381438184a0a380431051a4918454a1 box17503_15_gram2628_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x3285403182a0213043103285a251403182a051a454a1a25151a454a175a851a487a354a1a981 box17503_15_gram2628_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x3285403182a0213043103285a251403182a051a454a1 box17503_15_gram2628_run24_eq (box17503_15_gram2628_run32_eq))))

private def box17503_15_gram2628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2628_run32 0 0 1 10 (186428753047260) false).map Grid.toRows)
private def box17503_15_gram2628_left : Option (Grid 11) := box17503_15_gram2628_leftRows.map Grid.ofRows
private theorem box17503_15_gram2628_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2628_run32 0 0 1 10 (186428753047260) false = box17503_15_gram2628_left := by decide +kernel

private def box17503_15_gram2628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2628_run32 0 0 1 10 (186428753047260) true).map Grid.toRows)
private def box17503_15_gram2628_right : Option (Grid 11) := box17503_15_gram2628_rightRows.map Grid.ofRows
private theorem box17503_15_gram2628_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2628_run32 0 0 1 10 (186428753047260) true = box17503_15_gram2628_right := by decide +kernel

private def box17503_15_gram2629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2628_left.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192312130321093a851a4639491842193a94354a1438184a032a064502130431093a851a850a851a450a491843254a94384a154a140a1a381a0816571a2514251213061204310))).map Grid.toRows)
private def box17503_15_gram2629_run0 : Option (Grid 11) := box17503_15_gram2629_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2629_run0_eq : (box17503_15_gram2628_left.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192312130321093a851a4639491842193a94354a1438184a032a064502130431093a851a850a851a450a491843254a94384a154a140a1a381a0816571a2514251213061204310)) = box17503_15_gram2629_run0 := by decide +kernel

private def box17503_15_gram2629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2629_run0.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192312130321093a851a4639491842193a94354a1438184a032a064502130431093a851a850a851a450a491843254a94384a154a140a1))).map Grid.toRows)
private def box17503_15_gram2629_run8 : Option (Grid 11) := box17503_15_gram2629_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2629_run8_eq : (box17503_15_gram2629_run0.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192312130321093a851a4639491842193a94354a1438184a032a064502130431093a851a850a851a450a491843254a94384a154a140a1)) = box17503_15_gram2629_run8 := by decide +kernel

private def box17503_15_gram2629_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2629_run8.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192312130321093a851a4639491842193a94354a1438184a032a064502130431093a851a850a8))).map Grid.toRows)
private def box17503_15_gram2629_run16 : Option (Grid 11) := box17503_15_gram2629_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2629_run16_eq : (box17503_15_gram2629_run8.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192312130321093a851a4639491842193a94354a1438184a032a064502130431093a851a850a8)) = box17503_15_gram2629_run16 := by decide +kernel

private def box17503_15_gram2629_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2629_run16.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192312130321093a851a4639491842193a94354a14381))).map Grid.toRows)
private def box17503_15_gram2629_run24 : Option (Grid 11) := box17503_15_gram2629_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2629_run24_eq : (box17503_15_gram2629_run16.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192312130321093a851a4639491842193a94354a14381)) = box17503_15_gram2629_run24 := by decide +kernel

private def box17503_15_gram2629_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2629_run24.bind (run row17503Orientation.signs 8 0x4210409821544293906260324251923121303210))).map Grid.toRows)
private def box17503_15_gram2629_run32 : Option (Grid 11) := box17503_15_gram2629_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2629_run32_eq : (box17503_15_gram2629_run24.bind (run row17503Orientation.signs 8 0x4210409821544293906260324251923121303210)) = box17503_15_gram2629_run32 := by decide +kernel

private def box17503_15_gram2629_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2629_run32.bind (run row17503Orientation.signs 2 0x42104098))).map Grid.toRows)
private def box17503_15_gram2629_run40 : Option (Grid 11) := box17503_15_gram2629_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2629_run40_eq : (box17503_15_gram2629_run32.bind (run row17503Orientation.signs 2 0x42104098)) = box17503_15_gram2629_run40 := by decide +kernel

private theorem box17503_15_gram2629_run : box17503_15_gram2628_left.bind (run row17503Orientation.signs 42 0x421040982154429390626032425192312130321093a851a4639491842193a94354a1438184a032a064502130431093a851a850a851a450a491843254a94384a154a140a1a381a0816571a2514251213061204310) = box17503_15_gram2629_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x421040982154429390626032425192312130321093a851a4639491842193a94354a1438184a032a064502130431093a851a850a851a450a491843254a94384a154a140a1a381a0816571a2514251213061204310 box17503_15_gram2629_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x421040982154429390626032425192312130321093a851a4639491842193a94354a1438184a032a064502130431093a851a850a851a450a491843254a94384a154a140a1 box17503_15_gram2629_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x421040982154429390626032425192312130321093a851a4639491842193a94354a1438184a032a064502130431093a851a850a8 box17503_15_gram2629_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x421040982154429390626032425192312130321093a851a4639491842193a94354a14381 box17503_15_gram2629_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x4210409821544293906260324251923121303210 box17503_15_gram2629_run32_eq (box17503_15_gram2629_run40_eq)))))

def box17503_15_gram2629 : Tree 11 := .close 42 0x421040982154429390626032425192312130321093a851a4639491842193a94354a1438184a032a064502130431093a851a850a851a450a491843254a94384a154a140a1a381a0816571a2514251213061204310
private theorem box17503_15_gram2629_checked : box17503_15_gram2629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2628_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2629_run (by decide +kernel)

private def box17503_15_gram2630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2628_right.bind (run row17503Orientation.signs 8 0x906292312130321090a860542193a94354a14381657132a021306120431075a893a850a851a450a4918432547183a94387a184a154a1a381a2714251))).map Grid.toRows)
private def box17503_15_gram2630_run0 : Option (Grid 11) := box17503_15_gram2630_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2630_run0_eq : (box17503_15_gram2628_right.bind (run row17503Orientation.signs 8 0x906292312130321090a860542193a94354a14381657132a021306120431075a893a850a851a450a4918432547183a94387a184a154a1a381a2714251)) = box17503_15_gram2630_run0 := by decide +kernel

private def box17503_15_gram2630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2630_run0.bind (run row17503Orientation.signs 8 0x906292312130321090a860542193a94354a14381657132a021306120431075a893a850a851a450a491843254))).map Grid.toRows)
private def box17503_15_gram2630_run8 : Option (Grid 11) := box17503_15_gram2630_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2630_run8_eq : (box17503_15_gram2630_run0.bind (run row17503Orientation.signs 8 0x906292312130321090a860542193a94354a14381657132a021306120431075a893a850a851a450a491843254)) = box17503_15_gram2630_run8 := by decide +kernel

private def box17503_15_gram2630_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2630_run8.bind (run row17503Orientation.signs 8 0x906292312130321090a860542193a94354a14381657132a021306120))).map Grid.toRows)
private def box17503_15_gram2630_run16 : Option (Grid 11) := box17503_15_gram2630_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2630_run16_eq : (box17503_15_gram2630_run8.bind (run row17503Orientation.signs 8 0x906292312130321090a860542193a94354a14381657132a021306120)) = box17503_15_gram2630_run16 := by decide +kernel

private def box17503_15_gram2630_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2630_run16.bind (run row17503Orientation.signs 6 0x906292312130321090a86054))).map Grid.toRows)
private def box17503_15_gram2630_run24 : Option (Grid 11) := box17503_15_gram2630_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2630_run24_eq : (box17503_15_gram2630_run16.bind (run row17503Orientation.signs 6 0x906292312130321090a86054)) = box17503_15_gram2630_run24 := by decide +kernel

private theorem box17503_15_gram2630_run : box17503_15_gram2628_right.bind (run row17503Orientation.signs 30 0x906292312130321090a860542193a94354a14381657132a021306120431075a893a850a851a450a4918432547183a94387a184a154a1a381a2714251) = box17503_15_gram2630_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x906292312130321090a860542193a94354a14381657132a021306120431075a893a850a851a450a4918432547183a94387a184a154a1a381a2714251 box17503_15_gram2630_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x906292312130321090a860542193a94354a14381657132a021306120431075a893a850a851a450a491843254 box17503_15_gram2630_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x906292312130321090a860542193a94354a14381657132a021306120 box17503_15_gram2630_run16_eq (box17503_15_gram2630_run24_eq)))

def box17503_15_gram2630 : Tree 11 := .close 30 0x906292312130321090a860542193a94354a14381657132a021306120431075a893a850a851a450a4918432547183a94387a184a154a1a381a2714251
private theorem box17503_15_gram2630_checked : box17503_15_gram2630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2628_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2630_run (by decide +kernel)

def box17503_15_gram2628 : Tree 11 := .split 35 0x3285403182a0213043103285a251403182a051a454a1a25151a454a175a851a487a354a1a9819381438184a0a380431051a4918454a1a081408184a0a1835183a08390418031 1 10 (186428753047260) box17503_15_gram2629 box17503_15_gram2630
private theorem box17503_15_gram2628_checked : box17503_15_gram2628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2627_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2628_run box17503_15_gram2628_left_eq box17503_15_gram2628_right_eq box17503_15_gram2629_checked box17503_15_gram2630_checked

private def box17503_15_gram2631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2627_right.bind (run row17503Orientation.signs 8 0x93a851a4a15484a154a1a38151a4a15454a151a454a151a4a15454a1a98151a49184a15454a151a454a1938184a0a1835183a0837083a38190418031))).map Grid.toRows)
private def box17503_15_gram2631_run0 : Option (Grid 11) := box17503_15_gram2631_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2631_run0_eq : (box17503_15_gram2627_right.bind (run row17503Orientation.signs 8 0x93a851a4a15484a154a1a38151a4a15454a151a454a151a4a15454a1a98151a49184a15454a151a454a1938184a0a1835183a0837083a38190418031)) = box17503_15_gram2631_run0 := by decide +kernel

private def box17503_15_gram2631_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2631_run0.bind (run row17503Orientation.signs 8 0x93a851a4a15484a154a1a38151a4a15454a151a454a151a4a15454a1a98151a49184a15454a151a454a19381))).map Grid.toRows)
private def box17503_15_gram2631_run8 : Option (Grid 11) := box17503_15_gram2631_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2631_run8_eq : (box17503_15_gram2631_run0.bind (run row17503Orientation.signs 8 0x93a851a4a15484a154a1a38151a4a15454a151a454a151a4a15454a1a98151a49184a15454a151a454a19381)) = box17503_15_gram2631_run8 := by decide +kernel

private def box17503_15_gram2631_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2631_run8.bind (run row17503Orientation.signs 8 0x93a851a4a15484a154a1a38151a4a15454a151a454a151a4a15454a1))).map Grid.toRows)
private def box17503_15_gram2631_run16 : Option (Grid 11) := box17503_15_gram2631_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2631_run16_eq : (box17503_15_gram2631_run8.bind (run row17503Orientation.signs 8 0x93a851a4a15484a154a1a38151a4a15454a151a454a151a4a15454a1)) = box17503_15_gram2631_run16 := by decide +kernel

private def box17503_15_gram2631_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2631_run16.bind (run row17503Orientation.signs 6 0x93a851a4a15484a154a1a381))).map Grid.toRows)
private def box17503_15_gram2631_run24 : Option (Grid 11) := box17503_15_gram2631_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2631_run24_eq : (box17503_15_gram2631_run16.bind (run row17503Orientation.signs 6 0x93a851a4a15484a154a1a381)) = box17503_15_gram2631_run24 := by decide +kernel

private theorem box17503_15_gram2631_run : box17503_15_gram2627_right.bind (run row17503Orientation.signs 30 0x93a851a4a15484a154a1a38151a4a15454a151a454a151a4a15454a1a98151a49184a15454a151a454a1938184a0a1835183a0837083a38190418031) = box17503_15_gram2631_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x93a851a4a15484a154a1a38151a4a15454a151a454a151a4a15454a1a98151a49184a15454a151a454a1938184a0a1835183a0837083a38190418031 box17503_15_gram2631_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x93a851a4a15484a154a1a38151a4a15454a151a454a151a4a15454a1a98151a49184a15454a151a454a19381 box17503_15_gram2631_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x93a851a4a15484a154a1a38151a4a15454a151a454a151a4a15454a1 box17503_15_gram2631_run16_eq (box17503_15_gram2631_run24_eq)))

private def box17503_15_gram2631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2631_run24 0 0 1 10 (185234997759713) false).map Grid.toRows)
private def box17503_15_gram2631_left : Option (Grid 11) := box17503_15_gram2631_leftRows.map Grid.ofRows
private theorem box17503_15_gram2631_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2631_run24 0 0 1 10 (185234997759713) false = box17503_15_gram2631_left := by decide +kernel

private def box17503_15_gram2631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2631_run24 0 0 1 10 (185234997759713) true).map Grid.toRows)
private def box17503_15_gram2631_right : Option (Grid 11) := box17503_15_gram2631_rightRows.map Grid.ofRows
private theorem box17503_15_gram2631_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2631_run24 0 0 1 10 (185234997759713) true = box17503_15_gram2631_right := by decide +kernel

private def box17503_15_gram2632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2631_left.bind (run row17503Orientation.signs 8 0x809490629231213093a86054a94354a143816571405132a075a893a851a850a8918487a384a154a1a381a0815081a251))).map Grid.toRows)
private def box17503_15_gram2632_run0 : Option (Grid 11) := box17503_15_gram2632_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2632_run0_eq : (box17503_15_gram2631_left.bind (run row17503Orientation.signs 8 0x809490629231213093a86054a94354a143816571405132a075a893a851a850a8918487a384a154a1a381a0815081a251)) = box17503_15_gram2632_run0 := by decide +kernel

private def box17503_15_gram2632_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2632_run0.bind (run row17503Orientation.signs 8 0x809490629231213093a86054a94354a143816571405132a075a893a851a850a8))).map Grid.toRows)
private def box17503_15_gram2632_run8 : Option (Grid 11) := box17503_15_gram2632_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2632_run8_eq : (box17503_15_gram2632_run0.bind (run row17503Orientation.signs 8 0x809490629231213093a86054a94354a143816571405132a075a893a851a850a8)) = box17503_15_gram2632_run8 := by decide +kernel

private def box17503_15_gram2632_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2632_run8.bind (run row17503Orientation.signs 8 0x809490629231213093a86054a94354a1))).map Grid.toRows)
private def box17503_15_gram2632_run16 : Option (Grid 11) := box17503_15_gram2632_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2632_run16_eq : (box17503_15_gram2632_run8.bind (run row17503Orientation.signs 8 0x809490629231213093a86054a94354a1)) = box17503_15_gram2632_run16 := by decide +kernel

private theorem box17503_15_gram2632_run : box17503_15_gram2631_left.bind (run row17503Orientation.signs 24 0x809490629231213093a86054a94354a143816571405132a075a893a851a850a8918487a384a154a1a381a0815081a251) = box17503_15_gram2632_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490629231213093a86054a94354a143816571405132a075a893a851a850a8918487a384a154a1a381a0815081a251 box17503_15_gram2632_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490629231213093a86054a94354a143816571405132a075a893a851a850a8 box17503_15_gram2632_run8_eq (box17503_15_gram2632_run16_eq))

def box17503_15_gram2632 : Tree 11 := .close 24 0x809490629231213093a86054a94354a143816571405132a075a893a851a850a8918487a384a154a1a381a0815081a251
private theorem box17503_15_gram2632_checked : box17503_15_gram2632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2631_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2632_run (by decide +kernel)

private def box17503_15_gram2633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2631_right.bind (run row17503Orientation.signs 8 0x80944093905284a195815081927143517251405153415031217097a875a893a890a870a8728551a49184a1547183a94387a175a184a154a1a38143815081a041))).map Grid.toRows)
private def box17503_15_gram2633_run0 : Option (Grid 11) := box17503_15_gram2633_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2633_run0_eq : (box17503_15_gram2631_right.bind (run row17503Orientation.signs 8 0x80944093905284a195815081927143517251405153415031217097a875a893a890a870a8728551a49184a1547183a94387a175a184a154a1a38143815081a041)) = box17503_15_gram2633_run0 := by decide +kernel

private def box17503_15_gram2633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2633_run0.bind (run row17503Orientation.signs 8 0x80944093905284a195815081927143517251405153415031217097a875a893a890a870a8728551a49184a1547183a943))).map Grid.toRows)
private def box17503_15_gram2633_run8 : Option (Grid 11) := box17503_15_gram2633_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2633_run8_eq : (box17503_15_gram2633_run0.bind (run row17503Orientation.signs 8 0x80944093905284a195815081927143517251405153415031217097a875a893a890a870a8728551a49184a1547183a943)) = box17503_15_gram2633_run8 := by decide +kernel

private def box17503_15_gram2633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2633_run8.bind (run row17503Orientation.signs 8 0x80944093905284a195815081927143517251405153415031217097a875a893a8))).map Grid.toRows)
private def box17503_15_gram2633_run16 : Option (Grid 11) := box17503_15_gram2633_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2633_run16_eq : (box17503_15_gram2633_run8.bind (run row17503Orientation.signs 8 0x80944093905284a195815081927143517251405153415031217097a875a893a8)) = box17503_15_gram2633_run16 := by decide +kernel

private def box17503_15_gram2633_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2633_run16.bind (run row17503Orientation.signs 8 0x80944093905284a19581508192714351))).map Grid.toRows)
private def box17503_15_gram2633_run24 : Option (Grid 11) := box17503_15_gram2633_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2633_run24_eq : (box17503_15_gram2633_run16.bind (run row17503Orientation.signs 8 0x80944093905284a19581508192714351)) = box17503_15_gram2633_run24 := by decide +kernel

private theorem box17503_15_gram2633_run : box17503_15_gram2631_right.bind (run row17503Orientation.signs 32 0x80944093905284a195815081927143517251405153415031217097a875a893a890a870a8728551a49184a1547183a94387a175a184a154a1a38143815081a041) = box17503_15_gram2633_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x80944093905284a195815081927143517251405153415031217097a875a893a890a870a8728551a49184a1547183a94387a175a184a154a1a38143815081a041 box17503_15_gram2633_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x80944093905284a195815081927143517251405153415031217097a875a893a890a870a8728551a49184a1547183a943 box17503_15_gram2633_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x80944093905284a195815081927143517251405153415031217097a875a893a8 box17503_15_gram2633_run16_eq (box17503_15_gram2633_run24_eq)))

def box17503_15_gram2633 : Tree 11 := .close 32 0x80944093905284a195815081927143517251405153415031217097a875a893a890a870a8728551a49184a1547183a94387a175a184a154a1a38143815081a041
private theorem box17503_15_gram2633_checked : box17503_15_gram2633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2631_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2633_run (by decide +kernel)

def box17503_15_gram2631 : Tree 11 := .split 30 0x93a851a4a15484a154a1a38151a4a15454a151a454a151a4a15454a1a98151a49184a15454a151a454a1938184a0a1835183a0837083a38190418031 1 10 (185234997759713) box17503_15_gram2632 box17503_15_gram2633
private theorem box17503_15_gram2631_checked : box17503_15_gram2631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2627_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2631_run box17503_15_gram2631_left_eq box17503_15_gram2631_right_eq box17503_15_gram2632_checked box17503_15_gram2633_checked

def box17503_15_gram2627 : Tree 11 := .split 5 0x95a853a887a5a28540a1 1 8 (141423225660397) box17503_15_gram2628 box17503_15_gram2631
private theorem box17503_15_gram2627_checked : box17503_15_gram2627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2619_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2627_run box17503_15_gram2627_left_eq box17503_15_gram2627_right_eq box17503_15_gram2628_checked box17503_15_gram2631_checked

def box17503_15_gram2619 : Tree 11 := .split 0 0x0 8 10 (-16915968338578) box17503_15_gram2620 box17503_15_gram2627
private theorem box17503_15_gram2619_checked : box17503_15_gram2619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2613_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2619_run box17503_15_gram2619_left_eq box17503_15_gram2619_right_eq box17503_15_gram2620_checked box17503_15_gram2627_checked

def box17503_15_gram2613 : Tree 11 := .split 0 0x0 1 8 (129488755795221) box17503_15_gram2614 box17503_15_gram2619
theorem box17503_15_gram2613_checked : box17503_15_gram2613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2583_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2613_run box17503_15_gram2613_left_eq box17503_15_gram2613_right_eq box17503_15_gram2614_checked box17503_15_gram2619_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
