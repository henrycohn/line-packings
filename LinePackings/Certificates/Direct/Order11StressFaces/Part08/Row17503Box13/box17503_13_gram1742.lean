module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1741_left.bind (run row17503Orientation.signs 2 0xa0838031))).map Grid.toRows)
private def box17503_13_gram1742_run0 : Option (Grid 11) := box17503_13_gram1742_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1742_run0_eq : (box17503_13_gram1741_left.bind (run row17503Orientation.signs 2 0xa0838031)) = box17503_13_gram1742_run0 := by decide +kernel

private theorem box17503_13_gram1742_run : box17503_13_gram1741_left.bind (run row17503Orientation.signs 2 0xa0838031) = box17503_13_gram1742_run0 :=
  box17503_13_gram1742_run0_eq

private def box17503_13_gram1742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1742_run0 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram1742_left : Option (Grid 11) := box17503_13_gram1742_leftRows.map Grid.ofRows
private theorem box17503_13_gram1742_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1742_run0 0 0 8 10 (-39324364909653) false = box17503_13_gram1742_left := by decide +kernel

private def box17503_13_gram1742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1742_run0 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram1742_right : Option (Grid 11) := box17503_13_gram1742_rightRows.map Grid.ofRows
private theorem box17503_13_gram1742_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1742_run0 0 0 8 10 (-39324364909653) true = box17503_13_gram1742_right := by decide +kernel

private theorem box17503_13_gram1743_run : box17503_13_gram1742_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1742_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1742_left

private def box17503_13_gram1743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1742_left 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1743_left : Option (Grid 11) := box17503_13_gram1743_leftRows.map Grid.ofRows
private theorem box17503_13_gram1743_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1742_left 0 0 1 10 (113591201807175) false = box17503_13_gram1743_left := by decide +kernel

private def box17503_13_gram1743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1742_left 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1743_right : Option (Grid 11) := box17503_13_gram1743_rightRows.map Grid.ofRows
private theorem box17503_13_gram1743_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1742_left 0 0 1 10 (113591201807175) true = box17503_13_gram1743_right := by decide +kernel

private def box17503_13_gram1744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1743_left.bind (run row17503Orientation.signs 8 0x93212130321021a9927697a491a4a974a92121a09276a2857285978182a0a285918484a082a0a28582a0a087a285918374a140a19381745182a075a871a870a8a08787a175a154a1a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_13_gram1744_run0 : Option (Grid 11) := box17503_13_gram1744_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1744_run0_eq : (box17503_13_gram1743_left.bind (run row17503Orientation.signs 8 0x93212130321021a9927697a491a4a974a92121a09276a2857285978182a0a285918484a082a0a28582a0a087a285918374a140a19381745182a075a871a870a8a08787a175a154a1a25151a8918487a384a1a381a081)) = box17503_13_gram1744_run0 := by decide +kernel

private def box17503_13_gram1744_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1744_run0.bind (run row17503Orientation.signs 8 0x93212130321021a9927697a491a4a974a92121a09276a2857285978182a0a285918484a082a0a28582a0a087a285918374a140a19381745182a075a871a870a8a08787a175a1))).map Grid.toRows)
private def box17503_13_gram1744_run8 : Option (Grid 11) := box17503_13_gram1744_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1744_run8_eq : (box17503_13_gram1744_run0.bind (run row17503Orientation.signs 8 0x93212130321021a9927697a491a4a974a92121a09276a2857285978182a0a285918484a082a0a28582a0a087a285918374a140a19381745182a075a871a870a8a08787a175a1)) = box17503_13_gram1744_run8 := by decide +kernel

private def box17503_13_gram1744_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1744_run8.bind (run row17503Orientation.signs 8 0x93212130321021a9927697a491a4a974a92121a09276a2857285978182a0a285918484a082a0a28582a0a087a285918374a140a19381))).map Grid.toRows)
private def box17503_13_gram1744_run16 : Option (Grid 11) := box17503_13_gram1744_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1744_run16_eq : (box17503_13_gram1744_run8.bind (run row17503Orientation.signs 8 0x93212130321021a9927697a491a4a974a92121a09276a2857285978182a0a285918484a082a0a28582a0a087a285918374a140a19381)) = box17503_13_gram1744_run16 := by decide +kernel

private def box17503_13_gram1744_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1744_run16.bind (run row17503Orientation.signs 8 0x93212130321021a9927697a491a4a974a92121a09276a2857285978182a0a285918484a082a0))).map Grid.toRows)
private def box17503_13_gram1744_run24 : Option (Grid 11) := box17503_13_gram1744_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1744_run24_eq : (box17503_13_gram1744_run16.bind (run row17503Orientation.signs 8 0x93212130321021a9927697a491a4a974a92121a09276a2857285978182a0a285918484a082a0)) = box17503_13_gram1744_run24 := by decide +kernel

private def box17503_13_gram1744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1744_run24.bind (run row17503Orientation.signs 8 0x93212130321021a9927697a491a4a974a92121a09276))).map Grid.toRows)
private def box17503_13_gram1744_run32 : Option (Grid 11) := box17503_13_gram1744_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1744_run32_eq : (box17503_13_gram1744_run24.bind (run row17503Orientation.signs 8 0x93212130321021a9927697a491a4a974a92121a09276)) = box17503_13_gram1744_run32 := by decide +kernel

private def box17503_13_gram1744_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1744_run32.bind (run row17503Orientation.signs 3 0x932121303210))).map Grid.toRows)
private def box17503_13_gram1744_run40 : Option (Grid 11) := box17503_13_gram1744_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1744_run40_eq : (box17503_13_gram1744_run32.bind (run row17503Orientation.signs 3 0x932121303210)) = box17503_13_gram1744_run40 := by decide +kernel

private theorem box17503_13_gram1744_run : box17503_13_gram1743_left.bind (run row17503Orientation.signs 43 0x93212130321021a9927697a491a4a974a92121a09276a2857285978182a0a285918484a082a0a28582a0a087a285918374a140a19381745182a075a871a870a8a08787a175a154a1a25151a8918487a384a1a381a081) = box17503_13_gram1744_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x93212130321021a9927697a491a4a974a92121a09276a2857285978182a0a285918484a082a0a28582a0a087a285918374a140a19381745182a075a871a870a8a08787a175a154a1a25151a8918487a384a1a381a081 box17503_13_gram1744_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x93212130321021a9927697a491a4a974a92121a09276a2857285978182a0a285918484a082a0a28582a0a087a285918374a140a19381745182a075a871a870a8a08787a175a1 box17503_13_gram1744_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x93212130321021a9927697a491a4a974a92121a09276a2857285978182a0a285918484a082a0a28582a0a087a285918374a140a19381 box17503_13_gram1744_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x93212130321021a9927697a491a4a974a92121a09276a2857285978182a0a285918484a082a0 box17503_13_gram1744_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x93212130321021a9927697a491a4a974a92121a09276 box17503_13_gram1744_run32_eq (box17503_13_gram1744_run40_eq)))))

def box17503_13_gram1744 : Tree 11 := .close 43 0x93212130321021a9927697a491a4a974a92121a09276a2857285978182a0a285918484a082a0a28582a0a087a285918374a140a19381745182a075a871a870a8a08787a175a154a1a25151a8918487a384a1a381a081
private theorem box17503_13_gram1744_checked : box17503_13_gram1744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1743_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1744_run (by decide +kernel)

private def box17503_13_gram1745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1743_right.bind (run row17503Orientation.signs 5 0x87a187a575a151a851a4))).map Grid.toRows)
private def box17503_13_gram1745_run0 : Option (Grid 11) := box17503_13_gram1745_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1745_run0_eq : (box17503_13_gram1743_right.bind (run row17503Orientation.signs 5 0x87a187a575a151a851a4)) = box17503_13_gram1745_run0 := by decide +kernel

private theorem box17503_13_gram1745_run : box17503_13_gram1743_right.bind (run row17503Orientation.signs 5 0x87a187a575a151a851a4) = box17503_13_gram1745_run0 :=
  box17503_13_gram1745_run0_eq

private def box17503_13_gram1745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1745_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1745_left : Option (Grid 11) := box17503_13_gram1745_leftRows.map Grid.ofRows
private theorem box17503_13_gram1745_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1745_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1745_left := by decide +kernel

private def box17503_13_gram1745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1745_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1745_right : Option (Grid 11) := box17503_13_gram1745_rightRows.map Grid.ofRows
private theorem box17503_13_gram1745_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1745_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1745_right := by decide +kernel

private def box17503_13_gram1746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1745_left.bind (run row17503Orientation.signs 8 0x43929342938142a0324042989276a285928572859184978143814081425184a082a09183954375a154a1938143814081a251215075a853a851a850a8a0879184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1746_run0 : Option (Grid 11) := box17503_13_gram1746_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1746_run0_eq : (box17503_13_gram1745_left.bind (run row17503Orientation.signs 8 0x43929342938142a0324042989276a285928572859184978143814081425184a082a09183954375a154a1938143814081a251215075a853a851a850a8a0879184918387a184a1a3819381a0818031)) = box17503_13_gram1746_run0 := by decide +kernel

private def box17503_13_gram1746_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1746_run0.bind (run row17503Orientation.signs 8 0x43929342938142a0324042989276a285928572859184978143814081425184a082a09183954375a154a1938143814081a251215075a853a851a850a8a087))).map Grid.toRows)
private def box17503_13_gram1746_run8 : Option (Grid 11) := box17503_13_gram1746_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1746_run8_eq : (box17503_13_gram1746_run0.bind (run row17503Orientation.signs 8 0x43929342938142a0324042989276a285928572859184978143814081425184a082a09183954375a154a1938143814081a251215075a853a851a850a8a087)) = box17503_13_gram1746_run8 := by decide +kernel

private def box17503_13_gram1746_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1746_run8.bind (run row17503Orientation.signs 8 0x43929342938142a0324042989276a285928572859184978143814081425184a082a09183954375a154a193814381))).map Grid.toRows)
private def box17503_13_gram1746_run16 : Option (Grid 11) := box17503_13_gram1746_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1746_run16_eq : (box17503_13_gram1746_run8.bind (run row17503Orientation.signs 8 0x43929342938142a0324042989276a285928572859184978143814081425184a082a09183954375a154a193814381)) = box17503_13_gram1746_run16 := by decide +kernel

private def box17503_13_gram1746_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1746_run16.bind (run row17503Orientation.signs 8 0x43929342938142a0324042989276a2859285728591849781438140814251))).map Grid.toRows)
private def box17503_13_gram1746_run24 : Option (Grid 11) := box17503_13_gram1746_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1746_run24_eq : (box17503_13_gram1746_run16.bind (run row17503Orientation.signs 8 0x43929342938142a0324042989276a2859285728591849781438140814251)) = box17503_13_gram1746_run24 := by decide +kernel

private def box17503_13_gram1746_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1746_run24.bind (run row17503Orientation.signs 7 0x43929342938142a0324042989276))).map Grid.toRows)
private def box17503_13_gram1746_run32 : Option (Grid 11) := box17503_13_gram1746_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1746_run32_eq : (box17503_13_gram1746_run24.bind (run row17503Orientation.signs 7 0x43929342938142a0324042989276)) = box17503_13_gram1746_run32 := by decide +kernel

private theorem box17503_13_gram1746_run : box17503_13_gram1745_left.bind (run row17503Orientation.signs 39 0x43929342938142a0324042989276a285928572859184978143814081425184a082a09183954375a154a1938143814081a251215075a853a851a850a8a0879184918387a184a1a3819381a0818031) = box17503_13_gram1746_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x43929342938142a0324042989276a285928572859184978143814081425184a082a09183954375a154a1938143814081a251215075a853a851a850a8a0879184918387a184a1a3819381a0818031 box17503_13_gram1746_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x43929342938142a0324042989276a285928572859184978143814081425184a082a09183954375a154a1938143814081a251215075a853a851a850a8a087 box17503_13_gram1746_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x43929342938142a0324042989276a285928572859184978143814081425184a082a09183954375a154a193814381 box17503_13_gram1746_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x43929342938142a0324042989276a2859285728591849781438140814251 box17503_13_gram1746_run24_eq (box17503_13_gram1746_run32_eq))))

def box17503_13_gram1746 : Tree 11 := .close 39 0x43929342938142a0324042989276a285928572859184978143814081425184a082a09183954375a154a1938143814081a251215075a853a851a850a8a0879184918387a184a1a3819381a0818031
private theorem box17503_13_gram1746_checked : box17503_13_gram1746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1745_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1746_run (by decide +kernel)

private def box17503_13_gram1747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1745_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285978182a091839381918393814381a25153a851a89184918384a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1747_run0 : Option (Grid 11) := box17503_13_gram1747_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1747_run0_eq : (box17503_13_gram1745_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285978182a091839381918393814381a25153a851a89184918384a1a381a0818031)) = box17503_13_gram1747_run0 := by decide +kernel

private def box17503_13_gram1747_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1747_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285978182a091839381918393814381a251))).map Grid.toRows)
private def box17503_13_gram1747_run8 : Option (Grid 11) := box17503_13_gram1747_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1747_run8_eq : (box17503_13_gram1747_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285978182a091839381918393814381a251)) = box17503_13_gram1747_run8 := by decide +kernel

private def box17503_13_gram1747_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1747_run8.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram1747_run16 : Option (Grid 11) := box17503_13_gram1747_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1747_run16_eq : (box17503_13_gram1747_run8.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_13_gram1747_run16 := by decide +kernel

private theorem box17503_13_gram1747_run : box17503_13_gram1745_right.bind (run row17503Orientation.signs 23 0xa28582a0a28582a0a28582a0a285978182a091839381918393814381a25153a851a89184918384a1a381a0818031) = box17503_13_gram1747_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa28582a0a28582a0a28582a0a285978182a091839381918393814381a25153a851a89184918384a1a381a0818031 box17503_13_gram1747_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a285978182a091839381918393814381a251 box17503_13_gram1747_run8_eq (box17503_13_gram1747_run16_eq))

private def box17503_13_gram1747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1747_run16 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1747_left : Option (Grid 11) := box17503_13_gram1747_leftRows.map Grid.ofRows
private theorem box17503_13_gram1747_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1747_run16 0 0 1 10 (119780104881968) false = box17503_13_gram1747_left := by decide +kernel

private def box17503_13_gram1747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1747_run16 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1747_right : Option (Grid 11) := box17503_13_gram1747_rightRows.map Grid.ofRows
private theorem box17503_13_gram1747_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1747_run16 0 0 1 10 (119780104881968) true = box17503_13_gram1747_right := by decide +kernel

private def box17503_13_gram1748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1747_left.bind (run row17503Orientation.signs 8 0x21a721977296927692859543976297a154a1a981978193814381725121a053a851a8729692859184954387a175a184a154a1a381))).map Grid.toRows)
private def box17503_13_gram1748_run0 : Option (Grid 11) := box17503_13_gram1748_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1748_run0_eq : (box17503_13_gram1747_left.bind (run row17503Orientation.signs 8 0x21a721977296927692859543976297a154a1a981978193814381725121a053a851a8729692859184954387a175a184a154a1a381)) = box17503_13_gram1748_run0 := by decide +kernel

private def box17503_13_gram1748_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1748_run0.bind (run row17503Orientation.signs 8 0x21a721977296927692859543976297a154a1a981978193814381725121a053a851a87296))).map Grid.toRows)
private def box17503_13_gram1748_run8 : Option (Grid 11) := box17503_13_gram1748_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1748_run8_eq : (box17503_13_gram1748_run0.bind (run row17503Orientation.signs 8 0x21a721977296927692859543976297a154a1a981978193814381725121a053a851a87296)) = box17503_13_gram1748_run8 := by decide +kernel

private def box17503_13_gram1748_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1748_run8.bind (run row17503Orientation.signs 8 0x21a721977296927692859543976297a154a1a981))).map Grid.toRows)
private def box17503_13_gram1748_run16 : Option (Grid 11) := box17503_13_gram1748_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1748_run16_eq : (box17503_13_gram1748_run8.bind (run row17503Orientation.signs 8 0x21a721977296927692859543976297a154a1a981)) = box17503_13_gram1748_run16 := by decide +kernel

private def box17503_13_gram1748_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1748_run16.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_13_gram1748_run24 : Option (Grid 11) := box17503_13_gram1748_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1748_run24_eq : (box17503_13_gram1748_run16.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_13_gram1748_run24 := by decide +kernel

private theorem box17503_13_gram1748_run : box17503_13_gram1747_left.bind (run row17503Orientation.signs 26 0x21a721977296927692859543976297a154a1a981978193814381725121a053a851a8729692859184954387a175a184a154a1a381) = box17503_13_gram1748_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a721977296927692859543976297a154a1a981978193814381725121a053a851a8729692859184954387a175a184a154a1a381 box17503_13_gram1748_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a721977296927692859543976297a154a1a981978193814381725121a053a851a87296 box17503_13_gram1748_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a721977296927692859543976297a154a1a981 box17503_13_gram1748_run16_eq (box17503_13_gram1748_run24_eq)))

def box17503_13_gram1748 : Tree 11 := .close 26 0x21a721977296927692859543976297a154a1a981978193814381725121a053a851a8729692859184954387a175a184a154a1a381
private theorem box17503_13_gram1748_checked : box17503_13_gram1748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1747_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1748_run (by decide +kernel)

private def box17503_13_gram1749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1747_right.bind (run row17503Orientation.signs 8 0x54204210409821979187729692769285976290529781725182a021a07296a285928591839543976275a154a1978193814381725182a021a053a851a850a87296a28592859184954375a184a154a140a1a381a08182a0))).map Grid.toRows)
private def box17503_13_gram1749_run0 : Option (Grid 11) := box17503_13_gram1749_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1749_run0_eq : (box17503_13_gram1747_right.bind (run row17503Orientation.signs 8 0x54204210409821979187729692769285976290529781725182a021a07296a285928591839543976275a154a1978193814381725182a021a053a851a850a87296a28592859184954375a184a154a140a1a381a08182a0)) = box17503_13_gram1749_run0 := by decide +kernel

private def box17503_13_gram1749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1749_run0.bind (run row17503Orientation.signs 8 0x54204210409821979187729692769285976290529781725182a021a07296a285928591839543976275a154a1978193814381725182a021a053a851a850a87296a28592859184))).map Grid.toRows)
private def box17503_13_gram1749_run8 : Option (Grid 11) := box17503_13_gram1749_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1749_run8_eq : (box17503_13_gram1749_run0.bind (run row17503Orientation.signs 8 0x54204210409821979187729692769285976290529781725182a021a07296a285928591839543976275a154a1978193814381725182a021a053a851a850a87296a28592859184)) = box17503_13_gram1749_run8 := by decide +kernel

private def box17503_13_gram1749_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1749_run8.bind (run row17503Orientation.signs 8 0x54204210409821979187729692769285976290529781725182a021a07296a285928591839543976275a154a1978193814381725182a0))).map Grid.toRows)
private def box17503_13_gram1749_run16 : Option (Grid 11) := box17503_13_gram1749_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1749_run16_eq : (box17503_13_gram1749_run8.bind (run row17503Orientation.signs 8 0x54204210409821979187729692769285976290529781725182a021a07296a285928591839543976275a154a1978193814381725182a0)) = box17503_13_gram1749_run16 := by decide +kernel

private def box17503_13_gram1749_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1749_run16.bind (run row17503Orientation.signs 8 0x54204210409821979187729692769285976290529781725182a021a07296a285928591839543))).map Grid.toRows)
private def box17503_13_gram1749_run24 : Option (Grid 11) := box17503_13_gram1749_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1749_run24_eq : (box17503_13_gram1749_run16.bind (run row17503Orientation.signs 8 0x54204210409821979187729692769285976290529781725182a021a07296a285928591839543)) = box17503_13_gram1749_run24 := by decide +kernel

private def box17503_13_gram1749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1749_run24.bind (run row17503Orientation.signs 8 0x54204210409821979187729692769285976290529781))).map Grid.toRows)
private def box17503_13_gram1749_run32 : Option (Grid 11) := box17503_13_gram1749_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1749_run32_eq : (box17503_13_gram1749_run24.bind (run row17503Orientation.signs 8 0x54204210409821979187729692769285976290529781)) = box17503_13_gram1749_run32 := by decide +kernel

private def box17503_13_gram1749_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1749_run32.bind (run row17503Orientation.signs 3 0x542042104098))).map Grid.toRows)
private def box17503_13_gram1749_run40 : Option (Grid 11) := box17503_13_gram1749_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1749_run40_eq : (box17503_13_gram1749_run32.bind (run row17503Orientation.signs 3 0x542042104098)) = box17503_13_gram1749_run40 := by decide +kernel

private theorem box17503_13_gram1749_run : box17503_13_gram1747_right.bind (run row17503Orientation.signs 43 0x54204210409821979187729692769285976290529781725182a021a07296a285928591839543976275a154a1978193814381725182a021a053a851a850a87296a28592859184954375a184a154a140a1a381a08182a0) = box17503_13_gram1749_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x54204210409821979187729692769285976290529781725182a021a07296a285928591839543976275a154a1978193814381725182a021a053a851a850a87296a28592859184954375a184a154a140a1a381a08182a0 box17503_13_gram1749_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x54204210409821979187729692769285976290529781725182a021a07296a285928591839543976275a154a1978193814381725182a021a053a851a850a87296a28592859184 box17503_13_gram1749_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x54204210409821979187729692769285976290529781725182a021a07296a285928591839543976275a154a1978193814381725182a0 box17503_13_gram1749_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x54204210409821979187729692769285976290529781725182a021a07296a285928591839543 box17503_13_gram1749_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x54204210409821979187729692769285976290529781 box17503_13_gram1749_run32_eq (box17503_13_gram1749_run40_eq)))))

def box17503_13_gram1749 : Tree 11 := .close 43 0x54204210409821979187729692769285976290529781725182a021a07296a285928591839543976275a154a1978193814381725182a021a053a851a850a87296a28592859184954375a184a154a140a1a381a08182a0
private theorem box17503_13_gram1749_checked : box17503_13_gram1749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1747_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1749_run (by decide +kernel)

def box17503_13_gram1747 : Tree 11 := .split 23 0xa28582a0a28582a0a28582a0a285978182a091839381918393814381a25153a851a89184918384a1a381a0818031 1 10 (119780104881968) box17503_13_gram1748 box17503_13_gram1749
private theorem box17503_13_gram1747_checked : box17503_13_gram1747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1745_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1747_run box17503_13_gram1747_left_eq box17503_13_gram1747_right_eq box17503_13_gram1748_checked box17503_13_gram1749_checked

def box17503_13_gram1745 : Tree 11 := .split 5 0x87a187a575a151a851a4 1 8 (164169362333132) box17503_13_gram1746 box17503_13_gram1747
private theorem box17503_13_gram1745_checked : box17503_13_gram1745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1743_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1745_run box17503_13_gram1745_left_eq box17503_13_gram1745_right_eq box17503_13_gram1746_checked box17503_13_gram1747_checked

def box17503_13_gram1743 : Tree 11 := .split 0 0x0 1 10 (113591201807175) box17503_13_gram1744 box17503_13_gram1745
private theorem box17503_13_gram1743_checked : box17503_13_gram1743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1742_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1743_run box17503_13_gram1743_left_eq box17503_13_gram1743_right_eq box17503_13_gram1744_checked box17503_13_gram1745_checked

private theorem box17503_13_gram1750_run : box17503_13_gram1742_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1742_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1742_right

private def box17503_13_gram1750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1742_right 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1750_left : Option (Grid 11) := box17503_13_gram1750_leftRows.map Grid.ofRows
private theorem box17503_13_gram1750_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1742_right 0 0 1 10 (113591201807175) false = box17503_13_gram1750_left := by decide +kernel

private def box17503_13_gram1750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1742_right 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1750_right : Option (Grid 11) := box17503_13_gram1750_rightRows.map Grid.ofRows
private theorem box17503_13_gram1750_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1742_right 0 0 1 10 (113591201807175) true = box17503_13_gram1750_right := by decide +kernel

private def box17503_13_gram1751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1750_left.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276a285728591a49781a92182a021a09276a2857285918491839781938184a082a0a285a974918374a140a197819381745182a075a871a8a0879183708387a175a154a1a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_13_gram1751_run0 : Option (Grid 11) := box17503_13_gram1751_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1751_run0_eq : (box17503_13_gram1750_left.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276a285728591a49781a92182a021a09276a2857285918491839781938184a082a0a285a974918374a140a197819381745182a075a871a8a0879183708387a175a154a1a25151a8918487a384a1a381a081)) = box17503_13_gram1751_run0 := by decide +kernel

private def box17503_13_gram1751_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1751_run0.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276a285728591a49781a92182a021a09276a2857285918491839781938184a082a0a285a974918374a140a197819381745182a075a871a8a0879183708387a175a1))).map Grid.toRows)
private def box17503_13_gram1751_run8 : Option (Grid 11) := box17503_13_gram1751_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1751_run8_eq : (box17503_13_gram1751_run0.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276a285728591a49781a92182a021a09276a2857285918491839781938184a082a0a285a974918374a140a197819381745182a075a871a8a0879183708387a175a1)) = box17503_13_gram1751_run8 := by decide +kernel

private def box17503_13_gram1751_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1751_run8.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276a285728591a49781a92182a021a09276a2857285918491839781938184a082a0a285a974918374a140a1978193817451))).map Grid.toRows)
private def box17503_13_gram1751_run16 : Option (Grid 11) := box17503_13_gram1751_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1751_run16_eq : (box17503_13_gram1751_run8.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276a285728591a49781a92182a021a09276a2857285918491839781938184a082a0a285a974918374a140a1978193817451)) = box17503_13_gram1751_run16 := by decide +kernel

private def box17503_13_gram1751_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1751_run16.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276a285728591a49781a92182a021a09276a2857285918491839781938184a082a0))).map Grid.toRows)
private def box17503_13_gram1751_run24 : Option (Grid 11) := box17503_13_gram1751_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1751_run24_eq : (box17503_13_gram1751_run16.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276a285728591a49781a92182a021a09276a2857285918491839781938184a082a0)) = box17503_13_gram1751_run24 := by decide +kernel

private def box17503_13_gram1751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1751_run24.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276a285728591a49781a92182a021a09276))).map Grid.toRows)
private def box17503_13_gram1751_run32 : Option (Grid 11) := box17503_13_gram1751_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1751_run32_eq : (box17503_13_gram1751_run24.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276a285728591a49781a92182a021a09276)) = box17503_13_gram1751_run32 := by decide +kernel

private def box17503_13_gram1751_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1751_run32.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276))).map Grid.toRows)
private def box17503_13_gram1751_run40 : Option (Grid 11) := box17503_13_gram1751_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1751_run40_eq : (box17503_13_gram1751_run32.bind (run row17503Orientation.signs 8 0x219772969276728597a491a492a1a92182a021a09276)) = box17503_13_gram1751_run40 := by decide +kernel

private def box17503_13_gram1751_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1751_run40.bind (run row17503Orientation.signs 3 0x219772969276))).map Grid.toRows)
private def box17503_13_gram1751_run48 : Option (Grid 11) := box17503_13_gram1751_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1751_run48_eq : (box17503_13_gram1751_run40.bind (run row17503Orientation.signs 3 0x219772969276)) = box17503_13_gram1751_run48 := by decide +kernel

private theorem box17503_13_gram1751_run : box17503_13_gram1750_left.bind (run row17503Orientation.signs 51 0x219772969276728597a491a492a1a92182a021a09276a285728591a49781a92182a021a09276a2857285918491839781938184a082a0a285a974918374a140a197819381745182a075a871a8a0879183708387a175a154a1a25151a8918487a384a1a381a081) = box17503_13_gram1751_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x219772969276728597a491a492a1a92182a021a09276a285728591a49781a92182a021a09276a2857285918491839781938184a082a0a285a974918374a140a197819381745182a075a871a8a0879183708387a175a154a1a25151a8918487a384a1a381a081 box17503_13_gram1751_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x219772969276728597a491a492a1a92182a021a09276a285728591a49781a92182a021a09276a2857285918491839781938184a082a0a285a974918374a140a197819381745182a075a871a8a0879183708387a175a1 box17503_13_gram1751_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x219772969276728597a491a492a1a92182a021a09276a285728591a49781a92182a021a09276a2857285918491839781938184a082a0a285a974918374a140a1978193817451 box17503_13_gram1751_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x219772969276728597a491a492a1a92182a021a09276a285728591a49781a92182a021a09276a2857285918491839781938184a082a0 box17503_13_gram1751_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x219772969276728597a491a492a1a92182a021a09276a285728591a49781a92182a021a09276 box17503_13_gram1751_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x219772969276728597a491a492a1a92182a021a09276 box17503_13_gram1751_run40_eq (box17503_13_gram1751_run48_eq))))))

def box17503_13_gram1751 : Tree 11 := .close 51 0x219772969276728597a491a492a1a92182a021a09276a285728591a49781a92182a021a09276a2857285918491839781938184a082a0a285a974918374a140a197819381745182a075a871a8a0879183708387a175a154a1a25151a8918487a384a1a381a081
private theorem box17503_13_gram1751_checked : box17503_13_gram1751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1750_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1751_run (by decide +kernel)

private def box17503_13_gram1752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1750_right.bind (run row17503Orientation.signs 8 0x87a175a887a575a154a1904151a851a4918484a140a1))).map Grid.toRows)
private def box17503_13_gram1752_run0 : Option (Grid 11) := box17503_13_gram1752_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1752_run0_eq : (box17503_13_gram1750_right.bind (run row17503Orientation.signs 8 0x87a175a887a575a154a1904151a851a4918484a140a1)) = box17503_13_gram1752_run0 := by decide +kernel

private def box17503_13_gram1752_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1752_run0.bind (run row17503Orientation.signs 3 0x87a175a887a5))).map Grid.toRows)
private def box17503_13_gram1752_run8 : Option (Grid 11) := box17503_13_gram1752_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1752_run8_eq : (box17503_13_gram1752_run0.bind (run row17503Orientation.signs 3 0x87a175a887a5)) = box17503_13_gram1752_run8 := by decide +kernel

private theorem box17503_13_gram1752_run : box17503_13_gram1750_right.bind (run row17503Orientation.signs 11 0x87a175a887a575a154a1904151a851a4918484a140a1) = box17503_13_gram1752_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x87a175a887a575a154a1904151a851a4918484a140a1 box17503_13_gram1752_run0_eq (box17503_13_gram1752_run8_eq)

private def box17503_13_gram1752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1752_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1752_left : Option (Grid 11) := box17503_13_gram1752_leftRows.map Grid.ofRows
private theorem box17503_13_gram1752_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1752_run8 0 0 1 8 (164169362333132) false = box17503_13_gram1752_left := by decide +kernel

private def box17503_13_gram1752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1752_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1752_right : Option (Grid 11) := box17503_13_gram1752_rightRows.map Grid.ofRows
private theorem box17503_13_gram1752_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1752_run8 0 0 1 8 (164169362333132) true = box17503_13_gram1752_right := by decide +kernel

private def box17503_13_gram1753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1752_left.bind (run row17503Orientation.signs 8 0x205442934093439250929582905293814081923184a082a042503240429892769285918490849183954354a19781938143814081a2517251425184a082a0a250215075a853a871a851a850a8a08791849183708387a184a1a3819381a08140818031))).map Grid.toRows)
private def box17503_13_gram1753_run0 : Option (Grid 11) := box17503_13_gram1753_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1753_run0_eq : (box17503_13_gram1752_left.bind (run row17503Orientation.signs 8 0x205442934093439250929582905293814081923184a082a042503240429892769285918490849183954354a19781938143814081a2517251425184a082a0a250215075a853a871a851a850a8a08791849183708387a184a1a3819381a08140818031)) = box17503_13_gram1753_run0 := by decide +kernel

private def box17503_13_gram1753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1753_run0.bind (run row17503Orientation.signs 8 0x205442934093439250929582905293814081923184a082a042503240429892769285918490849183954354a19781938143814081a2517251425184a082a0a250215075a853a871a851a850a8a08791849183))).map Grid.toRows)
private def box17503_13_gram1753_run8 : Option (Grid 11) := box17503_13_gram1753_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1753_run8_eq : (box17503_13_gram1753_run0.bind (run row17503Orientation.signs 8 0x205442934093439250929582905293814081923184a082a042503240429892769285918490849183954354a19781938143814081a2517251425184a082a0a250215075a853a871a851a850a8a08791849183)) = box17503_13_gram1753_run8 := by decide +kernel

private def box17503_13_gram1753_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1753_run8.bind (run row17503Orientation.signs 8 0x205442934093439250929582905293814081923184a082a042503240429892769285918490849183954354a19781938143814081a2517251425184a082a0a2502150))).map Grid.toRows)
private def box17503_13_gram1753_run16 : Option (Grid 11) := box17503_13_gram1753_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1753_run16_eq : (box17503_13_gram1753_run8.bind (run row17503Orientation.signs 8 0x205442934093439250929582905293814081923184a082a042503240429892769285918490849183954354a19781938143814081a2517251425184a082a0a2502150)) = box17503_13_gram1753_run16 := by decide +kernel

private def box17503_13_gram1753_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1753_run16.bind (run row17503Orientation.signs 8 0x205442934093439250929582905293814081923184a082a042503240429892769285918490849183954354a1978193814381))).map Grid.toRows)
private def box17503_13_gram1753_run24 : Option (Grid 11) := box17503_13_gram1753_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1753_run24_eq : (box17503_13_gram1753_run16.bind (run row17503Orientation.signs 8 0x205442934093439250929582905293814081923184a082a042503240429892769285918490849183954354a1978193814381)) = box17503_13_gram1753_run24 := by decide +kernel

private def box17503_13_gram1753_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1753_run24.bind (run row17503Orientation.signs 8 0x205442934093439250929582905293814081923184a082a042503240429892769285))).map Grid.toRows)
private def box17503_13_gram1753_run32 : Option (Grid 11) := box17503_13_gram1753_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1753_run32_eq : (box17503_13_gram1753_run24.bind (run row17503Orientation.signs 8 0x205442934093439250929582905293814081923184a082a042503240429892769285)) = box17503_13_gram1753_run32 := by decide +kernel

private def box17503_13_gram1753_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1753_run32.bind (run row17503Orientation.signs 8 0x205442934093439250929582905293814081))).map Grid.toRows)
private def box17503_13_gram1753_run40 : Option (Grid 11) := box17503_13_gram1753_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1753_run40_eq : (box17503_13_gram1753_run32.bind (run row17503Orientation.signs 8 0x205442934093439250929582905293814081)) = box17503_13_gram1753_run40 := by decide +kernel

private def box17503_13_gram1753_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1753_run40.bind (run row17503Orientation.signs 1 0x2054))).map Grid.toRows)
private def box17503_13_gram1753_run48 : Option (Grid 11) := box17503_13_gram1753_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1753_run48_eq : (box17503_13_gram1753_run40.bind (run row17503Orientation.signs 1 0x2054)) = box17503_13_gram1753_run48 := by decide +kernel

private theorem box17503_13_gram1753_run : box17503_13_gram1752_left.bind (run row17503Orientation.signs 49 0x205442934093439250929582905293814081923184a082a042503240429892769285918490849183954354a19781938143814081a2517251425184a082a0a250215075a853a871a851a850a8a08791849183708387a184a1a3819381a08140818031) = box17503_13_gram1753_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x205442934093439250929582905293814081923184a082a042503240429892769285918490849183954354a19781938143814081a2517251425184a082a0a250215075a853a871a851a850a8a08791849183708387a184a1a3819381a08140818031 box17503_13_gram1753_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x205442934093439250929582905293814081923184a082a042503240429892769285918490849183954354a19781938143814081a2517251425184a082a0a250215075a853a871a851a850a8a08791849183 box17503_13_gram1753_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x205442934093439250929582905293814081923184a082a042503240429892769285918490849183954354a19781938143814081a2517251425184a082a0a2502150 box17503_13_gram1753_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x205442934093439250929582905293814081923184a082a042503240429892769285918490849183954354a1978193814381 box17503_13_gram1753_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x205442934093439250929582905293814081923184a082a042503240429892769285 box17503_13_gram1753_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x205442934093439250929582905293814081 box17503_13_gram1753_run40_eq (box17503_13_gram1753_run48_eq))))))

def box17503_13_gram1753 : Tree 11 := .close 49 0x205442934093439250929582905293814081923184a082a042503240429892769285918490849183954354a19781938143814081a2517251425184a082a0a250215075a853a871a851a850a8a08791849183708387a184a1a3819381a08140818031
private theorem box17503_13_gram1753_checked : box17503_13_gram1753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1752_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1753_run (by decide +kernel)

private def box17503_13_gram1754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1752_right.bind (run row17503Orientation.signs 8 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a2853285918382a093a8a2854381a94184a082a0a28591849183408184a082a0a28582a093a8a2854081a94182a0a2859184918382a0a08775a19381a25153a871a851a870a8918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1754_run0 : Option (Grid 11) := box17503_13_gram1754_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1754_run0_eq : (box17503_13_gram1752_right.bind (run row17503Orientation.signs 8 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a2853285918382a093a8a2854381a94184a082a0a28591849183408184a082a0a28582a093a8a2854081a94182a0a2859184918382a0a08775a19381a25153a871a851a870a8918384a1a3819381a0818031)) = box17503_13_gram1754_run0 := by decide +kernel

private def box17503_13_gram1754_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1754_run0.bind (run row17503Orientation.signs 8 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a2853285918382a093a8a2854381a94184a082a0a28591849183408184a082a0a28582a093a8a2854081a94182a0a2859184918382a0a08775a19381a25153a871a8))).map Grid.toRows)
private def box17503_13_gram1754_run8 : Option (Grid 11) := box17503_13_gram1754_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1754_run8_eq : (box17503_13_gram1754_run0.bind (run row17503Orientation.signs 8 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a2853285918382a093a8a2854381a94184a082a0a28591849183408184a082a0a28582a093a8a2854081a94182a0a2859184918382a0a08775a19381a25153a871a8)) = box17503_13_gram1754_run8 := by decide +kernel

private def box17503_13_gram1754_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1754_run8.bind (run row17503Orientation.signs 8 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a2853285918382a093a8a2854381a94184a082a0a28591849183408184a082a0a28582a093a8a2854081a94182a0a2859184))).map Grid.toRows)
private def box17503_13_gram1754_run16 : Option (Grid 11) := box17503_13_gram1754_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1754_run16_eq : (box17503_13_gram1754_run8.bind (run row17503Orientation.signs 8 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a2853285918382a093a8a2854381a94184a082a0a28591849183408184a082a0a28582a093a8a2854081a94182a0a2859184)) = box17503_13_gram1754_run16 := by decide +kernel

private def box17503_13_gram1754_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1754_run16.bind (run row17503Orientation.signs 8 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a2853285918382a093a8a2854381a94184a082a0a28591849183408184a082a0a285))).map Grid.toRows)
private def box17503_13_gram1754_run24 : Option (Grid 11) := box17503_13_gram1754_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1754_run24_eq : (box17503_13_gram1754_run16.bind (run row17503Orientation.signs 8 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a2853285918382a093a8a2854381a94184a082a0a28591849183408184a082a0a285)) = box17503_13_gram1754_run24 := by decide +kernel

private def box17503_13_gram1754_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1754_run24.bind (run row17503Orientation.signs 8 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a2853285918382a093a8a2854381a94184a0))).map Grid.toRows)
private def box17503_13_gram1754_run32 : Option (Grid 11) := box17503_13_gram1754_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1754_run32_eq : (box17503_13_gram1754_run24.bind (run row17503Orientation.signs 8 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a2853285918382a093a8a2854381a94184a0)) = box17503_13_gram1754_run32 := by decide +kernel

private def box17503_13_gram1754_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1754_run32.bind (run row17503Orientation.signs 8 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a285))).map Grid.toRows)
private def box17503_13_gram1754_run40 : Option (Grid 11) := box17503_13_gram1754_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1754_run40_eq : (box17503_13_gram1754_run32.bind (run row17503Orientation.signs 8 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a285)) = box17503_13_gram1754_run40 := by decide +kernel

private def box17503_13_gram1754_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1754_run40.bind (run row17503Orientation.signs 8 0x4392934242a12130321021a44293924342a0324093a842989276a285))).map Grid.toRows)
private def box17503_13_gram1754_run48 : Option (Grid 11) := box17503_13_gram1754_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1754_run48_eq : (box17503_13_gram1754_run40.bind (run row17503Orientation.signs 8 0x4392934242a12130321021a44293924342a0324093a842989276a285)) = box17503_13_gram1754_run48 := by decide +kernel

private def box17503_13_gram1754_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1754_run48.bind (run row17503Orientation.signs 6 0x4392934242a12130321021a4))).map Grid.toRows)
private def box17503_13_gram1754_run56 : Option (Grid 11) := box17503_13_gram1754_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1754_run56_eq : (box17503_13_gram1754_run48.bind (run row17503Orientation.signs 6 0x4392934242a12130321021a4)) = box17503_13_gram1754_run56 := by decide +kernel

private theorem box17503_13_gram1754_run : box17503_13_gram1752_right.bind (run row17503Orientation.signs 62 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a2853285918382a093a8a2854381a94184a082a0a28591849183408184a082a0a28582a093a8a2854081a94182a0a2859184918382a0a08775a19381a25153a871a851a870a8918384a1a3819381a0818031) = box17503_13_gram1754_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a2853285918382a093a8a2854381a94184a082a0a28591849183408184a082a0a28582a093a8a2854081a94182a0a2859184918382a0a08775a19381a25153a871a851a870a8918384a1a3819381a0818031 box17503_13_gram1754_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a2853285918382a093a8a2854381a94184a082a0a28591849183408184a082a0a28582a093a8a2854081a94182a0a2859184918382a0a08775a19381a25153a871a8 box17503_13_gram1754_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a2853285918382a093a8a2854381a94184a082a0a28591849183408184a082a0a28582a093a8a2854081a94182a0a2859184 box17503_13_gram1754_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a2853285918382a093a8a2854381a94184a082a0a28591849183408184a082a0a285 box17503_13_gram1754_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a2853285918382a093a8a2854381a94184a0 box17503_13_gram1754_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a285 box17503_13_gram1754_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x4392934242a12130321021a44293924342a0324093a842989276a285 box17503_13_gram1754_run48_eq (box17503_13_gram1754_run56_eq)))))))

def box17503_13_gram1754 : Tree 11 := .close 62 0x4392934242a12130321021a44293924342a0324093a842989276a28572859781a941923182a042a021a0a2853285918382a093a8a2854381a94184a082a0a28591849183408184a082a0a28582a093a8a2854081a94182a0a2859184918382a0a08775a19381a25153a871a851a870a8918384a1a3819381a0818031
private theorem box17503_13_gram1754_checked : box17503_13_gram1754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1752_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1754_run (by decide +kernel)

def box17503_13_gram1752 : Tree 11 := .split 11 0x87a175a887a575a154a1904151a851a4918484a140a1 1 8 (164169362333132) box17503_13_gram1753 box17503_13_gram1754
private theorem box17503_13_gram1752_checked : box17503_13_gram1752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1750_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1752_run box17503_13_gram1752_left_eq box17503_13_gram1752_right_eq box17503_13_gram1753_checked box17503_13_gram1754_checked

def box17503_13_gram1750 : Tree 11 := .split 0 0x0 1 10 (113591201807175) box17503_13_gram1751 box17503_13_gram1752
private theorem box17503_13_gram1750_checked : box17503_13_gram1750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1742_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1750_run box17503_13_gram1750_left_eq box17503_13_gram1750_right_eq box17503_13_gram1751_checked box17503_13_gram1752_checked

def box17503_13_gram1742 : Tree 11 := .split 2 0xa0838031 8 10 (-39324364909653) box17503_13_gram1743 box17503_13_gram1750
theorem box17503_13_gram1742_checked : box17503_13_gram1742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1741_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1742_run box17503_13_gram1742_left_eq box17503_13_gram1742_right_eq box17503_13_gram1743_checked box17503_13_gram1750_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
