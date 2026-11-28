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
private theorem box17503_15_gram618_run : box17503_15_gram617_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram617_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram617_left

private def box17503_15_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram617_left 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram618_left : Option (Grid 11) := box17503_15_gram618_leftRows.map Grid.ofRows
private theorem box17503_15_gram618_left_eq : splitChild? row17503Orientation.signs box17503_15_gram617_left 0 0 1 8 (177226635255925) false = box17503_15_gram618_left := by decide +kernel

private def box17503_15_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram617_left 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram618_right : Option (Grid 11) := box17503_15_gram618_rightRows.map Grid.ofRows
private theorem box17503_15_gram618_right_eq : splitChild? row17503Orientation.signs box17503_15_gram617_left 0 0 1 8 (177226635255925) true = box17503_15_gram618_right := by decide +kernel

private def box17503_15_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram618_left.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a05187a285904182a0a285904375a154a1438182a05187a28575a184a184a082a0918340a19381a2515187a0879183708387a187a575a151a85183a08153a8a083a3818031))).map Grid.toRows)
private def box17503_15_gram619_run0 : Option (Grid 11) := box17503_15_gram619_run0Rows.map Grid.ofRows
private theorem box17503_15_gram619_run0_eq : (box17503_15_gram618_left.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a05187a285904182a0a285904375a154a1438182a05187a28575a184a184a082a0918340a19381a2515187a0879183708387a187a575a151a85183a08153a8a083a3818031)) = box17503_15_gram619_run0 := by decide +kernel

private def box17503_15_gram619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram619_run0.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a05187a285904182a0a285904375a154a1438182a05187a28575a184a184a082a0918340a19381a2515187a0879183708387a187a5))).map Grid.toRows)
private def box17503_15_gram619_run8 : Option (Grid 11) := box17503_15_gram619_run8Rows.map Grid.ofRows
private theorem box17503_15_gram619_run8_eq : (box17503_15_gram619_run0.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a05187a285904182a0a285904375a154a1438182a05187a28575a184a184a082a0918340a19381a2515187a0879183708387a187a5)) = box17503_15_gram619_run8 := by decide +kernel

private def box17503_15_gram619_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram619_run8.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a05187a285904182a0a285904375a154a1438182a05187a28575a184a184a082a0918340a1))).map Grid.toRows)
private def box17503_15_gram619_run16 : Option (Grid 11) := box17503_15_gram619_run16Rows.map Grid.ofRows
private theorem box17503_15_gram619_run16_eq : (box17503_15_gram619_run8.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a05187a285904182a0a285904375a154a1438182a05187a28575a184a184a082a0918340a1)) = box17503_15_gram619_run16 := by decide +kernel

private def box17503_15_gram619_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram619_run16.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a05187a285904182a0a285904375a154a1438182a0))).map Grid.toRows)
private def box17503_15_gram619_run24 : Option (Grid 11) := box17503_15_gram619_run24Rows.map Grid.ofRows
private theorem box17503_15_gram619_run24_eq : (box17503_15_gram619_run16.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a05187a285904182a0a285904375a154a1438182a0)) = box17503_15_gram619_run24 := by decide +kernel

private def box17503_15_gram619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram619_run24.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a05187a285))).map Grid.toRows)
private def box17503_15_gram619_run32 : Option (Grid 11) := box17503_15_gram619_run32Rows.map Grid.ofRows
private theorem box17503_15_gram619_run32_eq : (box17503_15_gram619_run24.bind (run row17503Orientation.signs 8 0xa28582a0a285425182a021a05187a285)) = box17503_15_gram619_run32 := by decide +kernel

private theorem box17503_15_gram619_run : box17503_15_gram618_left.bind (run row17503Orientation.signs 40 0xa28582a0a285425182a021a05187a285904182a0a285904375a154a1438182a05187a28575a184a184a082a0918340a19381a2515187a0879183708387a187a575a151a85183a08153a8a083a3818031) = box17503_15_gram619_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa28582a0a285425182a021a05187a285904182a0a285904375a154a1438182a05187a28575a184a184a082a0918340a19381a2515187a0879183708387a187a575a151a85183a08153a8a083a3818031 box17503_15_gram619_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa28582a0a285425182a021a05187a285904182a0a285904375a154a1438182a05187a28575a184a184a082a0918340a19381a2515187a0879183708387a187a5 box17503_15_gram619_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa28582a0a285425182a021a05187a285904182a0a285904375a154a1438182a05187a28575a184a184a082a0918340a1 box17503_15_gram619_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a285425182a021a05187a285904182a0a285904375a154a1438182a0 box17503_15_gram619_run24_eq (box17503_15_gram619_run32_eq))))

private def box17503_15_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram619_run32 0 0 1 10 (66030530111298) false).map Grid.toRows)
private def box17503_15_gram619_left : Option (Grid 11) := box17503_15_gram619_leftRows.map Grid.ofRows
private theorem box17503_15_gram619_left_eq : splitChild? row17503Orientation.signs box17503_15_gram619_run32 0 0 1 10 (66030530111298) false = box17503_15_gram619_left := by decide +kernel

private def box17503_15_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram619_run32 0 0 1 10 (66030530111298) true).map Grid.toRows)
private def box17503_15_gram619_right : Option (Grid 11) := box17503_15_gram619_rightRows.map Grid.ofRows
private theorem box17503_15_gram619_right_eq : splitChild? row17503Orientation.signs box17503_15_gram619_run32 0 0 1 10 (66030530111298) true = box17503_15_gram619_right := by decide +kernel

private def box17503_15_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram619_left.bind (run row17503Orientation.signs 8 0xa94242a1a251a92121a0a980429851879276904375a192a172a197814381a251904182a021a0a98071a85187a087a2859184708387a175a184a140a1a08182a0))).map Grid.toRows)
private def box17503_15_gram620_run0 : Option (Grid 11) := box17503_15_gram620_run0Rows.map Grid.ofRows
private theorem box17503_15_gram620_run0_eq : (box17503_15_gram619_left.bind (run row17503Orientation.signs 8 0xa94242a1a251a92121a0a980429851879276904375a192a172a197814381a251904182a021a0a98071a85187a087a2859184708387a175a184a140a1a08182a0)) = box17503_15_gram620_run0 := by decide +kernel

private def box17503_15_gram620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram620_run0.bind (run row17503Orientation.signs 8 0xa94242a1a251a92121a0a980429851879276904375a192a172a197814381a251904182a021a0a98071a85187a087a285))).map Grid.toRows)
private def box17503_15_gram620_run8 : Option (Grid 11) := box17503_15_gram620_run8Rows.map Grid.ofRows
private theorem box17503_15_gram620_run8_eq : (box17503_15_gram620_run0.bind (run row17503Orientation.signs 8 0xa94242a1a251a92121a0a980429851879276904375a192a172a197814381a251904182a021a0a98071a85187a087a285)) = box17503_15_gram620_run8 := by decide +kernel

private def box17503_15_gram620_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram620_run8.bind (run row17503Orientation.signs 8 0xa94242a1a251a92121a0a980429851879276904375a192a172a197814381a251))).map Grid.toRows)
private def box17503_15_gram620_run16 : Option (Grid 11) := box17503_15_gram620_run16Rows.map Grid.ofRows
private theorem box17503_15_gram620_run16_eq : (box17503_15_gram620_run8.bind (run row17503Orientation.signs 8 0xa94242a1a251a92121a0a980429851879276904375a192a172a197814381a251)) = box17503_15_gram620_run16 := by decide +kernel

private def box17503_15_gram620_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram620_run16.bind (run row17503Orientation.signs 8 0xa94242a1a251a92121a0a98042985187))).map Grid.toRows)
private def box17503_15_gram620_run24 : Option (Grid 11) := box17503_15_gram620_run24Rows.map Grid.ofRows
private theorem box17503_15_gram620_run24_eq : (box17503_15_gram620_run16.bind (run row17503Orientation.signs 8 0xa94242a1a251a92121a0a98042985187)) = box17503_15_gram620_run24 := by decide +kernel

private theorem box17503_15_gram620_run : box17503_15_gram619_left.bind (run row17503Orientation.signs 32 0xa94242a1a251a92121a0a980429851879276904375a192a172a197814381a251904182a021a0a98071a85187a087a2859184708387a175a184a140a1a08182a0) = box17503_15_gram620_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa94242a1a251a92121a0a980429851879276904375a192a172a197814381a251904182a021a0a98071a85187a087a2859184708387a175a184a140a1a08182a0 box17503_15_gram620_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa94242a1a251a92121a0a980429851879276904375a192a172a197814381a251904182a021a0a98071a85187a087a285 box17503_15_gram620_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa94242a1a251a92121a0a980429851879276904375a192a172a197814381a251 box17503_15_gram620_run16_eq (box17503_15_gram620_run24_eq)))

def box17503_15_gram620 : Tree 11 := .close 32 0xa94242a1a251a92121a0a980429851879276904375a192a172a197814381a251904182a021a0a98071a85187a087a2859184708387a175a184a140a1a08182a0
private theorem box17503_15_gram620_checked : box17503_15_gram620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram619_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram620_run (by decide +kernel)

private def box17503_15_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram619_right.bind (run row17503Orientation.signs 3 0x82a0a28582a0))).map Grid.toRows)
private def box17503_15_gram621_run0 : Option (Grid 11) := box17503_15_gram621_run0Rows.map Grid.ofRows
private theorem box17503_15_gram621_run0_eq : (box17503_15_gram619_right.bind (run row17503Orientation.signs 3 0x82a0a28582a0)) = box17503_15_gram621_run0 := by decide +kernel

private theorem box17503_15_gram621_run : box17503_15_gram619_right.bind (run row17503Orientation.signs 3 0x82a0a28582a0) = box17503_15_gram621_run0 :=
  box17503_15_gram621_run0_eq

private def box17503_15_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram621_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram621_left : Option (Grid 11) := box17503_15_gram621_leftRows.map Grid.ofRows
private theorem box17503_15_gram621_left_eq : splitChild? row17503Orientation.signs box17503_15_gram621_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram621_left := by decide +kernel

private def box17503_15_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram621_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram621_right : Option (Grid 11) := box17503_15_gram621_rightRows.map Grid.ofRows
private theorem box17503_15_gram621_right_eq : splitChild? row17503Orientation.signs box17503_15_gram621_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram621_right := by decide +kernel

private def box17503_15_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram621_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a19781a94191a282a021a0a9809276a285904372a197814381904182a021a082a5a285918484a1))).map Grid.toRows)
private def box17503_15_gram622_run0 : Option (Grid 11) := box17503_15_gram622_run0Rows.map Grid.ofRows
private theorem box17503_15_gram622_run0_eq : (box17503_15_gram621_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a19781a94191a282a021a0a9809276a285904372a197814381904182a021a082a5a285918484a1)) = box17503_15_gram622_run0 := by decide +kernel

private def box17503_15_gram622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram622_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a19781a94191a282a021a0a9809276a285904372a19781))).map Grid.toRows)
private def box17503_15_gram622_run8 : Option (Grid 11) := box17503_15_gram622_run8Rows.map Grid.ofRows
private theorem box17503_15_gram622_run8_eq : (box17503_15_gram622_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a19781a94191a282a021a0a9809276a285904372a19781)) = box17503_15_gram622_run8 := by decide +kernel

private def box17503_15_gram622_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram622_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a19781a94191a2))).map Grid.toRows)
private def box17503_15_gram622_run16 : Option (Grid 11) := box17503_15_gram622_run16Rows.map Grid.ofRows
private theorem box17503_15_gram622_run16_eq : (box17503_15_gram622_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a19781a94191a2)) = box17503_15_gram622_run16 := by decide +kernel

private def box17503_15_gram622_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram622_run16.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_15_gram622_run24 : Option (Grid 11) := box17503_15_gram622_run24Rows.map Grid.ofRows
private theorem box17503_15_gram622_run24_eq : (box17503_15_gram622_run16.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_15_gram622_run24 := by decide +kernel

private theorem box17503_15_gram622_run : box17503_15_gram621_left.bind (run row17503Orientation.signs 27 0x21a7219772969276a285976292a172a19781a94191a282a021a0a9809276a285904372a197814381904182a021a082a5a285918484a1) = box17503_15_gram622_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276a285976292a172a19781a94191a282a021a0a9809276a285904372a197814381904182a021a082a5a285918484a1 box17503_15_gram622_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a285976292a172a19781a94191a282a021a0a9809276a285904372a19781 box17503_15_gram622_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a285976292a172a19781a94191a2 box17503_15_gram622_run16_eq (box17503_15_gram622_run24_eq)))

def box17503_15_gram622 : Tree 11 := .close 27 0x21a7219772969276a285976292a172a19781a94191a282a021a0a9809276a285904372a197814381904182a021a082a5a285918484a1
private theorem box17503_15_gram622_checked : box17503_15_gram622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram621_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram622_run (by decide +kernel)

private def box17503_15_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram621_right.bind (run row17503Orientation.signs 8 0xa942a9214298927692a172a142a1978121a0a98071a8a087a285918487a184a1a08182a0))).map Grid.toRows)
private def box17503_15_gram623_run0 : Option (Grid 11) := box17503_15_gram623_run0Rows.map Grid.ofRows
private theorem box17503_15_gram623_run0_eq : (box17503_15_gram621_right.bind (run row17503Orientation.signs 8 0xa942a9214298927692a172a142a1978121a0a98071a8a087a285918487a184a1a08182a0)) = box17503_15_gram623_run0 := by decide +kernel

private def box17503_15_gram623_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram623_run0.bind (run row17503Orientation.signs 8 0xa942a9214298927692a172a142a1978121a0a980))).map Grid.toRows)
private def box17503_15_gram623_run8 : Option (Grid 11) := box17503_15_gram623_run8Rows.map Grid.ofRows
private theorem box17503_15_gram623_run8_eq : (box17503_15_gram623_run0.bind (run row17503Orientation.signs 8 0xa942a9214298927692a172a142a1978121a0a980)) = box17503_15_gram623_run8 := by decide +kernel

private def box17503_15_gram623_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram623_run8.bind (run row17503Orientation.signs 2 0xa942a921))).map Grid.toRows)
private def box17503_15_gram623_run16 : Option (Grid 11) := box17503_15_gram623_run16Rows.map Grid.ofRows
private theorem box17503_15_gram623_run16_eq : (box17503_15_gram623_run8.bind (run row17503Orientation.signs 2 0xa942a921)) = box17503_15_gram623_run16 := by decide +kernel

private theorem box17503_15_gram623_run : box17503_15_gram621_right.bind (run row17503Orientation.signs 18 0xa942a9214298927692a172a142a1978121a0a98071a8a087a285918487a184a1a08182a0) = box17503_15_gram623_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa942a9214298927692a172a142a1978121a0a98071a8a087a285918487a184a1a08182a0 box17503_15_gram623_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa942a9214298927692a172a142a1978121a0a980 box17503_15_gram623_run8_eq (box17503_15_gram623_run16_eq))

def box17503_15_gram623 : Tree 11 := .close 18 0xa942a9214298927692a172a142a1978121a0a98071a8a087a285918487a184a1a08182a0
private theorem box17503_15_gram623_checked : box17503_15_gram623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram621_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram623_run (by decide +kernel)

def box17503_15_gram621 : Tree 11 := .split 3 0x82a0a28582a0 8 10 (-90587810997658) box17503_15_gram622 box17503_15_gram623
private theorem box17503_15_gram621_checked : box17503_15_gram621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram619_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram621_run box17503_15_gram621_left_eq box17503_15_gram621_right_eq box17503_15_gram622_checked box17503_15_gram623_checked

def box17503_15_gram619 : Tree 11 := .split 40 0xa28582a0a285425182a021a05187a285904182a0a285904375a154a1438182a05187a28575a184a184a082a0918340a19381a2515187a0879183708387a187a575a151a85183a08153a8a083a3818031 1 10 (66030530111298) box17503_15_gram620 box17503_15_gram621
private theorem box17503_15_gram619_checked : box17503_15_gram619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram618_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram619_run box17503_15_gram619_left_eq box17503_15_gram619_right_eq box17503_15_gram620_checked box17503_15_gram621_checked

private def box17503_15_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram618_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_15_gram624_run0 : Option (Grid 11) := box17503_15_gram624_run0Rows.map Grid.ofRows
private theorem box17503_15_gram624_run0_eq : (box17503_15_gram618_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_15_gram624_run0 := by decide +kernel

private theorem box17503_15_gram624_run : box17503_15_gram618_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_15_gram624_run0 :=
  box17503_15_gram624_run0_eq

private def box17503_15_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram624_run0 0 0 1 10 (66030530111298) false).map Grid.toRows)
private def box17503_15_gram624_left : Option (Grid 11) := box17503_15_gram624_leftRows.map Grid.ofRows
private theorem box17503_15_gram624_left_eq : splitChild? row17503Orientation.signs box17503_15_gram624_run0 0 0 1 10 (66030530111298) false = box17503_15_gram624_left := by decide +kernel

private def box17503_15_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram624_run0 0 0 1 10 (66030530111298) true).map Grid.toRows)
private def box17503_15_gram624_right : Option (Grid 11) := box17503_15_gram624_rightRows.map Grid.ofRows
private theorem box17503_15_gram624_right_eq : splitChild? row17503Orientation.signs box17503_15_gram624_run0 0 0 1 10 (66030530111298) true = box17503_15_gram624_right := by decide +kernel

private theorem box17503_15_gram625_run : box17503_15_gram624_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram624_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram624_left

private def box17503_15_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram624_left 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram625_left : Option (Grid 11) := box17503_15_gram625_leftRows.map Grid.ofRows
private theorem box17503_15_gram625_left_eq : splitChild? row17503Orientation.signs box17503_15_gram624_left 0 0 8 10 (-90587810997658) false = box17503_15_gram625_left := by decide +kernel

private def box17503_15_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram624_left 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram625_right : Option (Grid 11) := box17503_15_gram625_rightRows.map Grid.ofRows
private theorem box17503_15_gram625_right_eq : splitChild? row17503Orientation.signs box17503_15_gram624_left 0 0 8 10 (-90587810997658) true = box17503_15_gram625_right := by decide +kernel

private def box17503_15_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram625_left.bind (run row17503Orientation.signs 8 0xa087708387a187a575a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_15_gram626_run0 : Option (Grid 11) := box17503_15_gram626_run0Rows.map Grid.ofRows
private theorem box17503_15_gram626_run0_eq : (box17503_15_gram625_left.bind (run row17503Orientation.signs 8 0xa087708387a187a575a1a25151a8518353a8a381)) = box17503_15_gram626_run0 := by decide +kernel

private def box17503_15_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram626_run0.bind (run row17503Orientation.signs 2 0xa0877083))).map Grid.toRows)
private def box17503_15_gram626_run8 : Option (Grid 11) := box17503_15_gram626_run8Rows.map Grid.ofRows
private theorem box17503_15_gram626_run8_eq : (box17503_15_gram626_run0.bind (run row17503Orientation.signs 2 0xa0877083)) = box17503_15_gram626_run8 := by decide +kernel

private theorem box17503_15_gram626_run : box17503_15_gram625_left.bind (run row17503Orientation.signs 10 0xa087708387a187a575a1a25151a8518353a8a381) = box17503_15_gram626_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa087708387a187a575a1a25151a8518353a8a381 box17503_15_gram626_run0_eq (box17503_15_gram626_run8_eq)

private def box17503_15_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram626_run8 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram626_left : Option (Grid 11) := box17503_15_gram626_leftRows.map Grid.ofRows
private theorem box17503_15_gram626_left_eq : splitChild? row17503Orientation.signs box17503_15_gram626_run8 0 0 1 8 (189161105121101) false = box17503_15_gram626_left := by decide +kernel

private def box17503_15_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram626_run8 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram626_right : Option (Grid 11) := box17503_15_gram626_rightRows.map Grid.ofRows
private theorem box17503_15_gram626_right_eq : splitChild? row17503Orientation.signs box17503_15_gram626_run8 0 0 1 8 (189161105121101) true = box17503_15_gram626_right := by decide +kernel

private def box17503_15_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram626_left.bind (run row17503Orientation.signs 8 0x421021a940989276a285905292a142a1a2517251425182a021a09276954397a175a154a1a9814381a25172519031215053a851a850a89384918484a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram627_run0 : Option (Grid 11) := box17503_15_gram627_run0Rows.map Grid.ofRows
private theorem box17503_15_gram627_run0_eq : (box17503_15_gram626_left.bind (run row17503Orientation.signs 8 0x421021a940989276a285905292a142a1a2517251425182a021a09276954397a175a154a1a9814381a25172519031215053a851a850a89384918484a1a3814381a0818031)) = box17503_15_gram627_run0 := by decide +kernel

private def box17503_15_gram627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram627_run0.bind (run row17503Orientation.signs 8 0x421021a940989276a285905292a142a1a2517251425182a021a09276954397a175a154a1a9814381a25172519031215053a851a8))).map Grid.toRows)
private def box17503_15_gram627_run8 : Option (Grid 11) := box17503_15_gram627_run8Rows.map Grid.ofRows
private theorem box17503_15_gram627_run8_eq : (box17503_15_gram627_run0.bind (run row17503Orientation.signs 8 0x421021a940989276a285905292a142a1a2517251425182a021a09276954397a175a154a1a9814381a25172519031215053a851a8)) = box17503_15_gram627_run8 := by decide +kernel

private def box17503_15_gram627_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram627_run8.bind (run row17503Orientation.signs 8 0x421021a940989276a285905292a142a1a2517251425182a021a09276954397a175a154a1))).map Grid.toRows)
private def box17503_15_gram627_run16 : Option (Grid 11) := box17503_15_gram627_run16Rows.map Grid.ofRows
private theorem box17503_15_gram627_run16_eq : (box17503_15_gram627_run8.bind (run row17503Orientation.signs 8 0x421021a940989276a285905292a142a1a2517251425182a021a09276954397a175a154a1)) = box17503_15_gram627_run16 := by decide +kernel

private def box17503_15_gram627_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram627_run16.bind (run row17503Orientation.signs 8 0x421021a940989276a285905292a142a1a2517251))).map Grid.toRows)
private def box17503_15_gram627_run24 : Option (Grid 11) := box17503_15_gram627_run24Rows.map Grid.ofRows
private theorem box17503_15_gram627_run24_eq : (box17503_15_gram627_run16.bind (run row17503Orientation.signs 8 0x421021a940989276a285905292a142a1a2517251)) = box17503_15_gram627_run24 := by decide +kernel

private def box17503_15_gram627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram627_run24.bind (run row17503Orientation.signs 2 0x421021a9))).map Grid.toRows)
private def box17503_15_gram627_run32 : Option (Grid 11) := box17503_15_gram627_run32Rows.map Grid.ofRows
private theorem box17503_15_gram627_run32_eq : (box17503_15_gram627_run24.bind (run row17503Orientation.signs 2 0x421021a9)) = box17503_15_gram627_run32 := by decide +kernel

private theorem box17503_15_gram627_run : box17503_15_gram626_left.bind (run row17503Orientation.signs 34 0x421021a940989276a285905292a142a1a2517251425182a021a09276954397a175a154a1a9814381a25172519031215053a851a850a89384918484a1a3814381a0818031) = box17503_15_gram627_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x421021a940989276a285905292a142a1a2517251425182a021a09276954397a175a154a1a9814381a25172519031215053a851a850a89384918484a1a3814381a0818031 box17503_15_gram627_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x421021a940989276a285905292a142a1a2517251425182a021a09276954397a175a154a1a9814381a25172519031215053a851a8 box17503_15_gram627_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x421021a940989276a285905292a142a1a2517251425182a021a09276954397a175a154a1 box17503_15_gram627_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x421021a940989276a285905292a142a1a2517251 box17503_15_gram627_run24_eq (box17503_15_gram627_run32_eq))))

def box17503_15_gram627 : Tree 11 := .close 34 0x421021a940989276a285905292a142a1a2517251425182a021a09276954397a175a154a1a9814381a25172519031215053a851a850a89384918484a1a3814381a0818031
private theorem box17503_15_gram627_checked : box17503_15_gram627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram626_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram627_run (by decide +kernel)

private def box17503_15_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram626_right.bind (run row17503Orientation.signs 8 0x21a72197729692769243976297a172a142a19781a980a28591a2905282a021a09276a285924342a1a251725182a021a03210a28582a021a0a980a285908495434251403182a021a09384904375a154a190a14381a251a941904121a051a850a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_15_gram628_run0 : Option (Grid 11) := box17503_15_gram628_run0Rows.map Grid.ofRows
private theorem box17503_15_gram628_run0_eq : (box17503_15_gram626_right.bind (run row17503Orientation.signs 8 0x21a72197729692769243976297a172a142a19781a980a28591a2905282a021a09276a285924342a1a251725182a021a03210a28582a021a0a980a285908495434251403182a021a09384904375a154a190a14381a251a941904121a051a850a8918484a140a1a0818031)) = box17503_15_gram628_run0 := by decide +kernel

private def box17503_15_gram628_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram628_run0.bind (run row17503Orientation.signs 8 0x21a72197729692769243976297a172a142a19781a980a28591a2905282a021a09276a285924342a1a251725182a021a03210a28582a021a0a980a285908495434251403182a021a09384904375a154a190a14381a251a9419041))).map Grid.toRows)
private def box17503_15_gram628_run8 : Option (Grid 11) := box17503_15_gram628_run8Rows.map Grid.ofRows
private theorem box17503_15_gram628_run8_eq : (box17503_15_gram628_run0.bind (run row17503Orientation.signs 8 0x21a72197729692769243976297a172a142a19781a980a28591a2905282a021a09276a285924342a1a251725182a021a03210a28582a021a0a980a285908495434251403182a021a09384904375a154a190a14381a251a9419041)) = box17503_15_gram628_run8 := by decide +kernel

private def box17503_15_gram628_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram628_run8.bind (run row17503Orientation.signs 8 0x21a72197729692769243976297a172a142a19781a980a28591a2905282a021a09276a285924342a1a251725182a021a03210a28582a021a0a980a285908495434251403182a021a09384))).map Grid.toRows)
private def box17503_15_gram628_run16 : Option (Grid 11) := box17503_15_gram628_run16Rows.map Grid.ofRows
private theorem box17503_15_gram628_run16_eq : (box17503_15_gram628_run8.bind (run row17503Orientation.signs 8 0x21a72197729692769243976297a172a142a19781a980a28591a2905282a021a09276a285924342a1a251725182a021a03210a28582a021a0a980a285908495434251403182a021a09384)) = box17503_15_gram628_run16 := by decide +kernel

private def box17503_15_gram628_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram628_run16.bind (run row17503Orientation.signs 8 0x21a72197729692769243976297a172a142a19781a980a28591a2905282a021a09276a285924342a1a251725182a021a03210a28582a021a0a980))).map Grid.toRows)
private def box17503_15_gram628_run24 : Option (Grid 11) := box17503_15_gram628_run24Rows.map Grid.ofRows
private theorem box17503_15_gram628_run24_eq : (box17503_15_gram628_run16.bind (run row17503Orientation.signs 8 0x21a72197729692769243976297a172a142a19781a980a28591a2905282a021a09276a285924342a1a251725182a021a03210a28582a021a0a980)) = box17503_15_gram628_run24 := by decide +kernel

private def box17503_15_gram628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram628_run24.bind (run row17503Orientation.signs 8 0x21a72197729692769243976297a172a142a19781a980a28591a2905282a021a09276a285924342a1a251))).map Grid.toRows)
private def box17503_15_gram628_run32 : Option (Grid 11) := box17503_15_gram628_run32Rows.map Grid.ofRows
private theorem box17503_15_gram628_run32_eq : (box17503_15_gram628_run24.bind (run row17503Orientation.signs 8 0x21a72197729692769243976297a172a142a19781a980a28591a2905282a021a09276a285924342a1a251)) = box17503_15_gram628_run32 := by decide +kernel

private def box17503_15_gram628_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram628_run32.bind (run row17503Orientation.signs 8 0x21a72197729692769243976297a172a142a19781a980a28591a2))).map Grid.toRows)
private def box17503_15_gram628_run40 : Option (Grid 11) := box17503_15_gram628_run40Rows.map Grid.ofRows
private theorem box17503_15_gram628_run40_eq : (box17503_15_gram628_run32.bind (run row17503Orientation.signs 8 0x21a72197729692769243976297a172a142a19781a980a28591a2)) = box17503_15_gram628_run40 := by decide +kernel

private def box17503_15_gram628_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram628_run40.bind (run row17503Orientation.signs 5 0x21a72197729692769243))).map Grid.toRows)
private def box17503_15_gram628_run48 : Option (Grid 11) := box17503_15_gram628_run48Rows.map Grid.ofRows
private theorem box17503_15_gram628_run48_eq : (box17503_15_gram628_run40.bind (run row17503Orientation.signs 5 0x21a72197729692769243)) = box17503_15_gram628_run48 := by decide +kernel

private theorem box17503_15_gram628_run : box17503_15_gram626_right.bind (run row17503Orientation.signs 53 0x21a72197729692769243976297a172a142a19781a980a28591a2905282a021a09276a285924342a1a251725182a021a03210a28582a021a0a980a285908495434251403182a021a09384904375a154a190a14381a251a941904121a051a850a8918484a140a1a0818031) = box17503_15_gram628_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x21a72197729692769243976297a172a142a19781a980a28591a2905282a021a09276a285924342a1a251725182a021a03210a28582a021a0a980a285908495434251403182a021a09384904375a154a190a14381a251a941904121a051a850a8918484a140a1a0818031 box17503_15_gram628_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x21a72197729692769243976297a172a142a19781a980a28591a2905282a021a09276a285924342a1a251725182a021a03210a28582a021a0a980a285908495434251403182a021a09384904375a154a190a14381a251a9419041 box17503_15_gram628_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x21a72197729692769243976297a172a142a19781a980a28591a2905282a021a09276a285924342a1a251725182a021a03210a28582a021a0a980a285908495434251403182a021a09384 box17503_15_gram628_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x21a72197729692769243976297a172a142a19781a980a28591a2905282a021a09276a285924342a1a251725182a021a03210a28582a021a0a980 box17503_15_gram628_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x21a72197729692769243976297a172a142a19781a980a28591a2905282a021a09276a285924342a1a251 box17503_15_gram628_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x21a72197729692769243976297a172a142a19781a980a28591a2 box17503_15_gram628_run40_eq (box17503_15_gram628_run48_eq))))))

def box17503_15_gram628 : Tree 11 := .close 53 0x21a72197729692769243976297a172a142a19781a980a28591a2905282a021a09276a285924342a1a251725182a021a03210a28582a021a0a980a285908495434251403182a021a09384904375a154a190a14381a251a941904121a051a850a8918484a140a1a0818031
private theorem box17503_15_gram628_checked : box17503_15_gram628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram626_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram628_run (by decide +kernel)

def box17503_15_gram626 : Tree 11 := .split 10 0xa087708387a187a575a1a25151a8518353a8a381 1 8 (189161105121101) box17503_15_gram627 box17503_15_gram628
private theorem box17503_15_gram626_checked : box17503_15_gram626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram625_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram626_run box17503_15_gram626_left_eq box17503_15_gram626_right_eq box17503_15_gram627_checked box17503_15_gram628_checked

private def box17503_15_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram625_right.bind (run row17503Orientation.signs 8 0xa087708387a187a575a151a8518353a8a381))).map Grid.toRows)
private def box17503_15_gram629_run0 : Option (Grid 11) := box17503_15_gram629_run0Rows.map Grid.ofRows
private theorem box17503_15_gram629_run0_eq : (box17503_15_gram625_right.bind (run row17503Orientation.signs 8 0xa087708387a187a575a151a8518353a8a381)) = box17503_15_gram629_run0 := by decide +kernel

private def box17503_15_gram629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram629_run0.bind (run row17503Orientation.signs 1 0xa087))).map Grid.toRows)
private def box17503_15_gram629_run8 : Option (Grid 11) := box17503_15_gram629_run8Rows.map Grid.ofRows
private theorem box17503_15_gram629_run8_eq : (box17503_15_gram629_run0.bind (run row17503Orientation.signs 1 0xa087)) = box17503_15_gram629_run8 := by decide +kernel

private theorem box17503_15_gram629_run : box17503_15_gram625_right.bind (run row17503Orientation.signs 9 0xa087708387a187a575a151a8518353a8a381) = box17503_15_gram629_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa087708387a187a575a151a8518353a8a381 box17503_15_gram629_run0_eq (box17503_15_gram629_run8_eq)

private def box17503_15_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram629_run8 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram629_left : Option (Grid 11) := box17503_15_gram629_leftRows.map Grid.ofRows
private theorem box17503_15_gram629_left_eq : splitChild? row17503Orientation.signs box17503_15_gram629_run8 0 0 1 8 (189161105121101) false = box17503_15_gram629_left := by decide +kernel

private def box17503_15_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram629_run8 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram629_right : Option (Grid 11) := box17503_15_gram629_rightRows.map Grid.ofRows
private theorem box17503_15_gram629_right_eq : splitChild? row17503Orientation.signs box17503_15_gram629_run8 0 0 1 8 (189161105121101) true = box17503_15_gram629_right := by decide +kernel

private def box17503_15_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram629_left.bind (run row17503Orientation.signs 8 0x8051502121a0512021a99276a9819781a2517251215071a851a850a8a0879184708387a184a1a0818031))).map Grid.toRows)
private def box17503_15_gram630_run0 : Option (Grid 11) := box17503_15_gram630_run0Rows.map Grid.ofRows
private theorem box17503_15_gram630_run0_eq : (box17503_15_gram629_left.bind (run row17503Orientation.signs 8 0x8051502121a0512021a99276a9819781a2517251215071a851a850a8a0879184708387a184a1a0818031)) = box17503_15_gram630_run0 := by decide +kernel

private def box17503_15_gram630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram630_run0.bind (run row17503Orientation.signs 8 0x8051502121a0512021a99276a9819781a2517251215071a851a8))).map Grid.toRows)
private def box17503_15_gram630_run8 : Option (Grid 11) := box17503_15_gram630_run8Rows.map Grid.ofRows
private theorem box17503_15_gram630_run8_eq : (box17503_15_gram630_run0.bind (run row17503Orientation.signs 8 0x8051502121a0512021a99276a9819781a2517251215071a851a8)) = box17503_15_gram630_run8 := by decide +kernel

private def box17503_15_gram630_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram630_run8.bind (run row17503Orientation.signs 5 0x8051502121a0512021a9))).map Grid.toRows)
private def box17503_15_gram630_run16 : Option (Grid 11) := box17503_15_gram630_run16Rows.map Grid.ofRows
private theorem box17503_15_gram630_run16_eq : (box17503_15_gram630_run8.bind (run row17503Orientation.signs 5 0x8051502121a0512021a9)) = box17503_15_gram630_run16 := by decide +kernel

private theorem box17503_15_gram630_run : box17503_15_gram629_left.bind (run row17503Orientation.signs 21 0x8051502121a0512021a99276a9819781a2517251215071a851a850a8a0879184708387a184a1a0818031) = box17503_15_gram630_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8051502121a0512021a99276a9819781a2517251215071a851a850a8a0879184708387a184a1a0818031 box17503_15_gram630_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8051502121a0512021a99276a9819781a2517251215071a851a8 box17503_15_gram630_run8_eq (box17503_15_gram630_run16_eq))

def box17503_15_gram630 : Tree 11 := .close 21 0x8051502121a0512021a99276a9819781a2517251215071a851a850a8a0879184708387a184a1a0818031
private theorem box17503_15_gram630_checked : box17503_15_gram630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram629_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram630_run (by decide +kernel)

private def box17503_15_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram629_right.bind (run row17503Orientation.signs 8 0x9276928582944293978395439243934242a1725121a0321042989276a285924342a17251425182a021a03210a285978182a021a0a285918382a0938475a154a14381a251215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram631_run0 : Option (Grid 11) := box17503_15_gram631_run0Rows.map Grid.ofRows
private theorem box17503_15_gram631_run0_eq : (box17503_15_gram629_right.bind (run row17503Orientation.signs 8 0x9276928582944293978395439243934242a1725121a0321042989276a285924342a17251425182a021a03210a285978182a021a0a285918382a0938475a154a14381a251215053a851a850a8918484a1a381a0818031)) = box17503_15_gram631_run0 := by decide +kernel

private def box17503_15_gram631_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram631_run0.bind (run row17503Orientation.signs 8 0x9276928582944293978395439243934242a1725121a0321042989276a285924342a17251425182a021a03210a285978182a021a0a285918382a0938475a154a14381a2512150))).map Grid.toRows)
private def box17503_15_gram631_run8 : Option (Grid 11) := box17503_15_gram631_run8Rows.map Grid.ofRows
private theorem box17503_15_gram631_run8_eq : (box17503_15_gram631_run0.bind (run row17503Orientation.signs 8 0x9276928582944293978395439243934242a1725121a0321042989276a285924342a17251425182a021a03210a285978182a021a0a285918382a0938475a154a14381a2512150)) = box17503_15_gram631_run8 := by decide +kernel

private def box17503_15_gram631_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram631_run8.bind (run row17503Orientation.signs 8 0x9276928582944293978395439243934242a1725121a0321042989276a285924342a17251425182a021a03210a285978182a021a0a285))).map Grid.toRows)
private def box17503_15_gram631_run16 : Option (Grid 11) := box17503_15_gram631_run16Rows.map Grid.ofRows
private theorem box17503_15_gram631_run16_eq : (box17503_15_gram631_run8.bind (run row17503Orientation.signs 8 0x9276928582944293978395439243934242a1725121a0321042989276a285924342a17251425182a021a03210a285978182a021a0a285)) = box17503_15_gram631_run16 := by decide +kernel

private def box17503_15_gram631_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram631_run16.bind (run row17503Orientation.signs 8 0x9276928582944293978395439243934242a1725121a0321042989276a285924342a172514251))).map Grid.toRows)
private def box17503_15_gram631_run24 : Option (Grid 11) := box17503_15_gram631_run24Rows.map Grid.ofRows
private theorem box17503_15_gram631_run24_eq : (box17503_15_gram631_run16.bind (run row17503Orientation.signs 8 0x9276928582944293978395439243934242a1725121a0321042989276a285924342a172514251)) = box17503_15_gram631_run24 := by decide +kernel

private def box17503_15_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram631_run24.bind (run row17503Orientation.signs 8 0x9276928582944293978395439243934242a1725121a0))).map Grid.toRows)
private def box17503_15_gram631_run32 : Option (Grid 11) := box17503_15_gram631_run32Rows.map Grid.ofRows
private theorem box17503_15_gram631_run32_eq : (box17503_15_gram631_run24.bind (run row17503Orientation.signs 8 0x9276928582944293978395439243934242a1725121a0)) = box17503_15_gram631_run32 := by decide +kernel

private def box17503_15_gram631_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram631_run32.bind (run row17503Orientation.signs 3 0x927692858294))).map Grid.toRows)
private def box17503_15_gram631_run40 : Option (Grid 11) := box17503_15_gram631_run40Rows.map Grid.ofRows
private theorem box17503_15_gram631_run40_eq : (box17503_15_gram631_run32.bind (run row17503Orientation.signs 3 0x927692858294)) = box17503_15_gram631_run40 := by decide +kernel

private theorem box17503_15_gram631_run : box17503_15_gram629_right.bind (run row17503Orientation.signs 43 0x9276928582944293978395439243934242a1725121a0321042989276a285924342a17251425182a021a03210a285978182a021a0a285918382a0938475a154a14381a251215053a851a850a8918484a1a381a0818031) = box17503_15_gram631_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x9276928582944293978395439243934242a1725121a0321042989276a285924342a17251425182a021a03210a285978182a021a0a285918382a0938475a154a14381a251215053a851a850a8918484a1a381a0818031 box17503_15_gram631_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x9276928582944293978395439243934242a1725121a0321042989276a285924342a17251425182a021a03210a285978182a021a0a285918382a0938475a154a14381a2512150 box17503_15_gram631_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x9276928582944293978395439243934242a1725121a0321042989276a285924342a17251425182a021a03210a285978182a021a0a285 box17503_15_gram631_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x9276928582944293978395439243934242a1725121a0321042989276a285924342a172514251 box17503_15_gram631_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x9276928582944293978395439243934242a1725121a0 box17503_15_gram631_run32_eq (box17503_15_gram631_run40_eq)))))

def box17503_15_gram631 : Tree 11 := .close 43 0x9276928582944293978395439243934242a1725121a0321042989276a285924342a17251425182a021a03210a285978182a021a0a285918382a0938475a154a14381a251215053a851a850a8918484a1a381a0818031
private theorem box17503_15_gram631_checked : box17503_15_gram631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram629_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram631_run (by decide +kernel)

def box17503_15_gram629 : Tree 11 := .split 9 0xa087708387a187a575a151a8518353a8a381 1 8 (189161105121101) box17503_15_gram630 box17503_15_gram631
private theorem box17503_15_gram629_checked : box17503_15_gram629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram625_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram629_run box17503_15_gram629_left_eq box17503_15_gram629_right_eq box17503_15_gram630_checked box17503_15_gram631_checked

def box17503_15_gram625 : Tree 11 := .split 0 0x0 8 10 (-90587810997658) box17503_15_gram626 box17503_15_gram629
private theorem box17503_15_gram625_checked : box17503_15_gram625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram624_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram625_run box17503_15_gram625_left_eq box17503_15_gram625_right_eq box17503_15_gram626_checked box17503_15_gram629_checked

private def box17503_15_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram624_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_15_gram632_run0 : Option (Grid 11) := box17503_15_gram632_run0Rows.map Grid.ofRows
private theorem box17503_15_gram632_run0_eq : (box17503_15_gram624_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_15_gram632_run0 := by decide +kernel

private theorem box17503_15_gram632_run : box17503_15_gram624_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_15_gram632_run0 :=
  box17503_15_gram632_run0_eq

private def box17503_15_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram632_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram632_left : Option (Grid 11) := box17503_15_gram632_leftRows.map Grid.ofRows
private theorem box17503_15_gram632_left_eq : splitChild? row17503Orientation.signs box17503_15_gram632_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram632_left := by decide +kernel

private def box17503_15_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram632_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram632_right : Option (Grid 11) := box17503_15_gram632_rightRows.map Grid.ofRows
private theorem box17503_15_gram632_right_eq : splitChild? row17503Orientation.signs box17503_15_gram632_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram632_right := by decide +kernel

private def box17503_15_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram632_left.bind (run row17503Orientation.signs 5 0xa0414031438153a8a381))).map Grid.toRows)
private def box17503_15_gram633_run0 : Option (Grid 11) := box17503_15_gram633_run0Rows.map Grid.ofRows
private theorem box17503_15_gram633_run0_eq : (box17503_15_gram632_left.bind (run row17503Orientation.signs 5 0xa0414031438153a8a381)) = box17503_15_gram633_run0 := by decide +kernel

private theorem box17503_15_gram633_run : box17503_15_gram632_left.bind (run row17503Orientation.signs 5 0xa0414031438153a8a381) = box17503_15_gram633_run0 :=
  box17503_15_gram633_run0_eq

private def box17503_15_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram633_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram633_left : Option (Grid 11) := box17503_15_gram633_leftRows.map Grid.ofRows
private theorem box17503_15_gram633_left_eq : splitChild? row17503Orientation.signs box17503_15_gram633_run0 0 0 1 8 (189161105121101) false = box17503_15_gram633_left := by decide +kernel

private def box17503_15_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram633_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram633_right : Option (Grid 11) := box17503_15_gram633_rightRows.map Grid.ofRows
private theorem box17503_15_gram633_right_eq : splitChild? row17503Orientation.signs box17503_15_gram633_run0 0 0 1 8 (189161105121101) true = box17503_15_gram633_right := by decide +kernel

private def box17503_15_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram633_left.bind (run row17503Orientation.signs 8 0xa941a9219180213032109276a285329491a290a2905292a142a1725182a021a042989276a28592a17251425182a021a0a2859543978182a082a59384908487a175a154a1a98143814081a2519031215051a850a89384918487a3518384a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram634_run0 : Option (Grid 11) := box17503_15_gram634_run0Rows.map Grid.ofRows
private theorem box17503_15_gram634_run0_eq : (box17503_15_gram633_left.bind (run row17503Orientation.signs 8 0xa941a9219180213032109276a285329491a290a2905292a142a1725182a021a042989276a28592a17251425182a021a0a2859543978182a082a59384908487a175a154a1a98143814081a2519031215051a850a89384918487a3518384a1a3814381a0818031)) = box17503_15_gram634_run0 := by decide +kernel

private def box17503_15_gram634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram634_run0.bind (run row17503Orientation.signs 8 0xa941a9219180213032109276a285329491a290a2905292a142a1725182a021a042989276a28592a17251425182a021a0a2859543978182a082a59384908487a175a154a1a98143814081a2519031215051a850a89384))).map Grid.toRows)
private def box17503_15_gram634_run8 : Option (Grid 11) := box17503_15_gram634_run8Rows.map Grid.ofRows
private theorem box17503_15_gram634_run8_eq : (box17503_15_gram634_run0.bind (run row17503Orientation.signs 8 0xa941a9219180213032109276a285329491a290a2905292a142a1725182a021a042989276a28592a17251425182a021a0a2859543978182a082a59384908487a175a154a1a98143814081a2519031215051a850a89384)) = box17503_15_gram634_run8 := by decide +kernel

private def box17503_15_gram634_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram634_run8.bind (run row17503Orientation.signs 8 0xa941a9219180213032109276a285329491a290a2905292a142a1725182a021a042989276a28592a17251425182a021a0a2859543978182a082a59384908487a175a154a1a981))).map Grid.toRows)
private def box17503_15_gram634_run16 : Option (Grid 11) := box17503_15_gram634_run16Rows.map Grid.ofRows
private theorem box17503_15_gram634_run16_eq : (box17503_15_gram634_run8.bind (run row17503Orientation.signs 8 0xa941a9219180213032109276a285329491a290a2905292a142a1725182a021a042989276a28592a17251425182a021a0a2859543978182a082a59384908487a175a154a1a981)) = box17503_15_gram634_run16 := by decide +kernel

private def box17503_15_gram634_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram634_run16.bind (run row17503Orientation.signs 8 0xa941a9219180213032109276a285329491a290a2905292a142a1725182a021a042989276a28592a17251425182a021a0a28595439781))).map Grid.toRows)
private def box17503_15_gram634_run24 : Option (Grid 11) := box17503_15_gram634_run24Rows.map Grid.ofRows
private theorem box17503_15_gram634_run24_eq : (box17503_15_gram634_run16.bind (run row17503Orientation.signs 8 0xa941a9219180213032109276a285329491a290a2905292a142a1725182a021a042989276a28592a17251425182a021a0a28595439781)) = box17503_15_gram634_run24 := by decide +kernel

private def box17503_15_gram634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram634_run24.bind (run row17503Orientation.signs 8 0xa941a9219180213032109276a285329491a290a2905292a142a1725182a021a042989276a285))).map Grid.toRows)
private def box17503_15_gram634_run32 : Option (Grid 11) := box17503_15_gram634_run32Rows.map Grid.ofRows
private theorem box17503_15_gram634_run32_eq : (box17503_15_gram634_run24.bind (run row17503Orientation.signs 8 0xa941a9219180213032109276a285329491a290a2905292a142a1725182a021a042989276a285)) = box17503_15_gram634_run32 := by decide +kernel

private def box17503_15_gram634_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram634_run32.bind (run row17503Orientation.signs 8 0xa941a9219180213032109276a285329491a290a29052))).map Grid.toRows)
private def box17503_15_gram634_run40 : Option (Grid 11) := box17503_15_gram634_run40Rows.map Grid.ofRows
private theorem box17503_15_gram634_run40_eq : (box17503_15_gram634_run32.bind (run row17503Orientation.signs 8 0xa941a9219180213032109276a285329491a290a29052)) = box17503_15_gram634_run40 := by decide +kernel

private def box17503_15_gram634_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram634_run40.bind (run row17503Orientation.signs 3 0xa941a9219180))).map Grid.toRows)
private def box17503_15_gram634_run48 : Option (Grid 11) := box17503_15_gram634_run48Rows.map Grid.ofRows
private theorem box17503_15_gram634_run48_eq : (box17503_15_gram634_run40.bind (run row17503Orientation.signs 3 0xa941a9219180)) = box17503_15_gram634_run48 := by decide +kernel

private theorem box17503_15_gram634_run : box17503_15_gram633_left.bind (run row17503Orientation.signs 51 0xa941a9219180213032109276a285329491a290a2905292a142a1725182a021a042989276a28592a17251425182a021a0a2859543978182a082a59384908487a175a154a1a98143814081a2519031215051a850a89384918487a3518384a1a3814381a0818031) = box17503_15_gram634_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0xa941a9219180213032109276a285329491a290a2905292a142a1725182a021a042989276a28592a17251425182a021a0a2859543978182a082a59384908487a175a154a1a98143814081a2519031215051a850a89384918487a3518384a1a3814381a0818031 box17503_15_gram634_run0_eq (run_from_eq row17503Orientation.signs 8 35 0xa941a9219180213032109276a285329491a290a2905292a142a1725182a021a042989276a28592a17251425182a021a0a2859543978182a082a59384908487a175a154a1a98143814081a2519031215051a850a89384 box17503_15_gram634_run8_eq (run_from_eq row17503Orientation.signs 8 27 0xa941a9219180213032109276a285329491a290a2905292a142a1725182a021a042989276a28592a17251425182a021a0a2859543978182a082a59384908487a175a154a1a981 box17503_15_gram634_run16_eq (run_from_eq row17503Orientation.signs 8 19 0xa941a9219180213032109276a285329491a290a2905292a142a1725182a021a042989276a28592a17251425182a021a0a28595439781 box17503_15_gram634_run24_eq (run_from_eq row17503Orientation.signs 8 11 0xa941a9219180213032109276a285329491a290a2905292a142a1725182a021a042989276a285 box17503_15_gram634_run32_eq (run_from_eq row17503Orientation.signs 8 3 0xa941a9219180213032109276a285329491a290a29052 box17503_15_gram634_run40_eq (box17503_15_gram634_run48_eq))))))

def box17503_15_gram634 : Tree 11 := .close 51 0xa941a9219180213032109276a285329491a290a2905292a142a1725182a021a042989276a28592a17251425182a021a0a2859543978182a082a59384908487a175a154a1a98143814081a2519031215051a850a89384918487a3518384a1a3814381a0818031
private theorem box17503_15_gram634_checked : box17503_15_gram634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram633_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram634_run (by decide +kernel)

private def box17503_15_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram633_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a251425121a0a25121a075a154a1a25151a893845183438153a891a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram635_run0 : Option (Grid 11) := box17503_15_gram635_run0Rows.map Grid.ofRows
private theorem box17503_15_gram635_run0_eq : (box17503_15_gram633_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a251425121a0a25121a075a154a1a25151a893845183438153a891a8918484a1a381a0818031)) = box17503_15_gram635_run0 := by decide +kernel

private def box17503_15_gram635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram635_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a251425121a0a25121a075a154a1a25151a893845183))).map Grid.toRows)
private def box17503_15_gram635_run8 : Option (Grid 11) := box17503_15_gram635_run8Rows.map Grid.ofRows
private theorem box17503_15_gram635_run8_eq : (box17503_15_gram635_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a251425121a0a25121a075a154a1a25151a893845183)) = box17503_15_gram635_run8 := by decide +kernel

private def box17503_15_gram635_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram635_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a251425121a0))).map Grid.toRows)
private def box17503_15_gram635_run16 : Option (Grid 11) := box17503_15_gram635_run16Rows.map Grid.ofRows
private theorem box17503_15_gram635_run16_eq : (box17503_15_gram635_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a251425121a0)) = box17503_15_gram635_run16 := by decide +kernel

private def box17503_15_gram635_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram635_run16.bind (run row17503Orientation.signs 3 0xa25121a0a251))).map Grid.toRows)
private def box17503_15_gram635_run24 : Option (Grid 11) := box17503_15_gram635_run24Rows.map Grid.ofRows
private theorem box17503_15_gram635_run24_eq : (box17503_15_gram635_run16.bind (run row17503Orientation.signs 3 0xa25121a0a251)) = box17503_15_gram635_run24 := by decide +kernel

private theorem box17503_15_gram635_run : box17503_15_gram633_right.bind (run row17503Orientation.signs 27 0xa25121a0a25121a0a25121a0a25121a0a251425121a0a25121a075a154a1a25151a893845183438153a891a8918484a1a381a0818031) = box17503_15_gram635_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa25121a0a25121a0a25121a0a25121a0a251425121a0a25121a075a154a1a25151a893845183438153a891a8918484a1a381a0818031 box17503_15_gram635_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa25121a0a25121a0a25121a0a25121a0a251425121a0a25121a075a154a1a25151a893845183 box17503_15_gram635_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a0a25121a0a25121a0a25121a0a251425121a0 box17503_15_gram635_run16_eq (box17503_15_gram635_run24_eq)))

private def box17503_15_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram635_run24 0 0 1 10 (72169850332888) false).map Grid.toRows)
private def box17503_15_gram635_left : Option (Grid 11) := box17503_15_gram635_leftRows.map Grid.ofRows
private theorem box17503_15_gram635_left_eq : splitChild? row17503Orientation.signs box17503_15_gram635_run24 0 0 1 10 (72169850332888) false = box17503_15_gram635_left := by decide +kernel

private def box17503_15_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram635_run24 0 0 1 10 (72169850332888) true).map Grid.toRows)
private def box17503_15_gram635_right : Option (Grid 11) := box17503_15_gram635_rightRows.map Grid.ofRows
private theorem box17503_15_gram635_right_eq : splitChild? row17503Orientation.signs box17503_15_gram635_run24 0 0 1 10 (72169850332888) true = box17503_15_gram635_right := by decide +kernel

private def box17503_15_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram635_left.bind (run row17503Orientation.signs 8 0x943292a1321021a94298927693849184924397a184a182a172a142a1a251a94182a021a03210))).map Grid.toRows)
private def box17503_15_gram636_run0 : Option (Grid 11) := box17503_15_gram636_run0Rows.map Grid.ofRows
private theorem box17503_15_gram636_run0_eq : (box17503_15_gram635_left.bind (run row17503Orientation.signs 8 0x943292a1321021a94298927693849184924397a184a182a172a142a1a251a94182a021a03210)) = box17503_15_gram636_run0 := by decide +kernel

private def box17503_15_gram636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram636_run0.bind (run row17503Orientation.signs 8 0x943292a1321021a94298927693849184924397a184a1))).map Grid.toRows)
private def box17503_15_gram636_run8 : Option (Grid 11) := box17503_15_gram636_run8Rows.map Grid.ofRows
private theorem box17503_15_gram636_run8_eq : (box17503_15_gram636_run0.bind (run row17503Orientation.signs 8 0x943292a1321021a94298927693849184924397a184a1)) = box17503_15_gram636_run8 := by decide +kernel

private def box17503_15_gram636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram636_run8.bind (run row17503Orientation.signs 3 0x943292a13210))).map Grid.toRows)
private def box17503_15_gram636_run16 : Option (Grid 11) := box17503_15_gram636_run16Rows.map Grid.ofRows
private theorem box17503_15_gram636_run16_eq : (box17503_15_gram636_run8.bind (run row17503Orientation.signs 3 0x943292a13210)) = box17503_15_gram636_run16 := by decide +kernel

private theorem box17503_15_gram636_run : box17503_15_gram635_left.bind (run row17503Orientation.signs 19 0x943292a1321021a94298927693849184924397a184a182a172a142a1a251a94182a021a03210) = box17503_15_gram636_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x943292a1321021a94298927693849184924397a184a182a172a142a1a251a94182a021a03210 box17503_15_gram636_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x943292a1321021a94298927693849184924397a184a1 box17503_15_gram636_run8_eq (box17503_15_gram636_run16_eq))

def box17503_15_gram636 : Tree 11 := .close 19 0x943292a1321021a94298927693849184924397a184a182a172a142a1a251a94182a021a03210
private theorem box17503_15_gram636_checked : box17503_15_gram636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram635_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram636_run (by decide +kernel)

private def box17503_15_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram635_right.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a051a8729692769184924397a184a142a1a081a2517251a94121a03210))).map Grid.toRows)
private def box17503_15_gram637_run0 : Option (Grid 11) := box17503_15_gram637_run0Rows.map Grid.ofRows
private theorem box17503_15_gram637_run0_eq : (box17503_15_gram635_right.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a051a8729692769184924397a184a142a1a081a2517251a94121a03210)) = box17503_15_gram637_run0 := by decide +kernel

private def box17503_15_gram637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram637_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a051a8729692769184924397a1))).map Grid.toRows)
private def box17503_15_gram637_run8 : Option (Grid 11) := box17503_15_gram637_run8Rows.map Grid.ofRows
private theorem box17503_15_gram637_run8_eq : (box17503_15_gram637_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a051a8729692769184924397a1)) = box17503_15_gram637_run8 := by decide +kernel

private def box17503_15_gram637_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram637_run8.bind (run row17503Orientation.signs 6 0x976297a192a1a2517251a941))).map Grid.toRows)
private def box17503_15_gram637_run16 : Option (Grid 11) := box17503_15_gram637_run16Rows.map Grid.ofRows
private theorem box17503_15_gram637_run16_eq : (box17503_15_gram637_run8.bind (run row17503Orientation.signs 6 0x976297a192a1a2517251a941)) = box17503_15_gram637_run16 := by decide +kernel

private theorem box17503_15_gram637_run : box17503_15_gram635_right.bind (run row17503Orientation.signs 22 0x976297a192a1a2517251a941a92121a051a8729692769184924397a184a142a1a081a2517251a94121a03210) = box17503_15_gram637_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x976297a192a1a2517251a941a92121a051a8729692769184924397a184a142a1a081a2517251a94121a03210 box17503_15_gram637_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x976297a192a1a2517251a941a92121a051a8729692769184924397a1 box17503_15_gram637_run8_eq (box17503_15_gram637_run16_eq))

def box17503_15_gram637 : Tree 11 := .close 22 0x976297a192a1a2517251a941a92121a051a8729692769184924397a184a142a1a081a2517251a94121a03210
private theorem box17503_15_gram637_checked : box17503_15_gram637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram635_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram637_run (by decide +kernel)

def box17503_15_gram635 : Tree 11 := .split 27 0xa25121a0a25121a0a25121a0a25121a0a251425121a0a25121a075a154a1a25151a893845183438153a891a8918484a1a381a0818031 1 10 (72169850332888) box17503_15_gram636 box17503_15_gram637
private theorem box17503_15_gram635_checked : box17503_15_gram635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram633_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram635_run box17503_15_gram635_left_eq box17503_15_gram635_right_eq box17503_15_gram636_checked box17503_15_gram637_checked

def box17503_15_gram633 : Tree 11 := .split 5 0xa0414031438153a8a381 1 8 (189161105121101) box17503_15_gram634 box17503_15_gram635
private theorem box17503_15_gram633_checked : box17503_15_gram633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram632_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram633_run box17503_15_gram633_left_eq box17503_15_gram633_right_eq box17503_15_gram634_checked box17503_15_gram635_checked

private def box17503_15_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram632_right.bind (run row17503Orientation.signs 8 0xa087708387a187a575a151a8518353a8a381))).map Grid.toRows)
private def box17503_15_gram638_run0 : Option (Grid 11) := box17503_15_gram638_run0Rows.map Grid.ofRows
private theorem box17503_15_gram638_run0_eq : (box17503_15_gram632_right.bind (run row17503Orientation.signs 8 0xa087708387a187a575a151a8518353a8a381)) = box17503_15_gram638_run0 := by decide +kernel

private def box17503_15_gram638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram638_run0.bind (run row17503Orientation.signs 1 0xa087))).map Grid.toRows)
private def box17503_15_gram638_run8 : Option (Grid 11) := box17503_15_gram638_run8Rows.map Grid.ofRows
private theorem box17503_15_gram638_run8_eq : (box17503_15_gram638_run0.bind (run row17503Orientation.signs 1 0xa087)) = box17503_15_gram638_run8 := by decide +kernel

private theorem box17503_15_gram638_run : box17503_15_gram632_right.bind (run row17503Orientation.signs 9 0xa087708387a187a575a151a8518353a8a381) = box17503_15_gram638_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa087708387a187a575a151a8518353a8a381 box17503_15_gram638_run0_eq (box17503_15_gram638_run8_eq)

private def box17503_15_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram638_run8 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram638_left : Option (Grid 11) := box17503_15_gram638_leftRows.map Grid.ofRows
private theorem box17503_15_gram638_left_eq : splitChild? row17503Orientation.signs box17503_15_gram638_run8 0 0 1 8 (189161105121101) false = box17503_15_gram638_left := by decide +kernel

private def box17503_15_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram638_run8 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram638_right : Option (Grid 11) := box17503_15_gram638_rightRows.map Grid.ofRows
private theorem box17503_15_gram638_right_eq : splitChild? row17503Orientation.signs box17503_15_gram638_run8 0 0 1 8 (189161105121101) true = box17503_15_gram638_right := by decide +kernel

private def box17503_15_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram638_left.bind (run row17503Orientation.signs 8 0x84934392934292a142a1a25121a0321021a99276a2857251425182a021a0938497a175a154a1a98197814381a251215051a850a8918487a184a1a0818031))).map Grid.toRows)
private def box17503_15_gram639_run0 : Option (Grid 11) := box17503_15_gram639_run0Rows.map Grid.ofRows
private theorem box17503_15_gram639_run0_eq : (box17503_15_gram638_left.bind (run row17503Orientation.signs 8 0x84934392934292a142a1a25121a0321021a99276a2857251425182a021a0938497a175a154a1a98197814381a251215051a850a8918487a184a1a0818031)) = box17503_15_gram639_run0 := by decide +kernel

private def box17503_15_gram639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram639_run0.bind (run row17503Orientation.signs 8 0x84934392934292a142a1a25121a0321021a99276a2857251425182a021a0938497a175a154a1a98197814381a251))).map Grid.toRows)
private def box17503_15_gram639_run8 : Option (Grid 11) := box17503_15_gram639_run8Rows.map Grid.ofRows
private theorem box17503_15_gram639_run8_eq : (box17503_15_gram639_run0.bind (run row17503Orientation.signs 8 0x84934392934292a142a1a25121a0321021a99276a2857251425182a021a0938497a175a154a1a98197814381a251)) = box17503_15_gram639_run8 := by decide +kernel

private def box17503_15_gram639_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram639_run8.bind (run row17503Orientation.signs 8 0x84934392934292a142a1a25121a0321021a99276a2857251425182a021a0))).map Grid.toRows)
private def box17503_15_gram639_run16 : Option (Grid 11) := box17503_15_gram639_run16Rows.map Grid.ofRows
private theorem box17503_15_gram639_run16_eq : (box17503_15_gram639_run8.bind (run row17503Orientation.signs 8 0x84934392934292a142a1a25121a0321021a99276a2857251425182a021a0)) = box17503_15_gram639_run16 := by decide +kernel

private def box17503_15_gram639_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram639_run16.bind (run row17503Orientation.signs 7 0x84934392934292a142a1a25121a0))).map Grid.toRows)
private def box17503_15_gram639_run24 : Option (Grid 11) := box17503_15_gram639_run24Rows.map Grid.ofRows
private theorem box17503_15_gram639_run24_eq : (box17503_15_gram639_run16.bind (run row17503Orientation.signs 7 0x84934392934292a142a1a25121a0)) = box17503_15_gram639_run24 := by decide +kernel

private theorem box17503_15_gram639_run : box17503_15_gram638_left.bind (run row17503Orientation.signs 31 0x84934392934292a142a1a25121a0321021a99276a2857251425182a021a0938497a175a154a1a98197814381a251215051a850a8918487a184a1a0818031) = box17503_15_gram639_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x84934392934292a142a1a25121a0321021a99276a2857251425182a021a0938497a175a154a1a98197814381a251215051a850a8918487a184a1a0818031 box17503_15_gram639_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x84934392934292a142a1a25121a0321021a99276a2857251425182a021a0938497a175a154a1a98197814381a251 box17503_15_gram639_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x84934392934292a142a1a25121a0321021a99276a2857251425182a021a0 box17503_15_gram639_run16_eq (box17503_15_gram639_run24_eq)))

def box17503_15_gram639 : Tree 11 := .close 31 0x84934392934292a142a1a25121a0321021a99276a2857251425182a021a0938497a175a154a1a98197814381a251215051a850a8918487a184a1a0818031
private theorem box17503_15_gram639_checked : box17503_15_gram639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram638_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram639_run (by decide +kernel)

private def box17503_15_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram638_right.bind (run row17503Orientation.signs 8 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0a28582a0a285425182a0a25121a0938454a14381a25151a884a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram640_run0 : Option (Grid 11) := box17503_15_gram640_run0Rows.map Grid.ofRows
private theorem box17503_15_gram640_run0_eq : (box17503_15_gram638_right.bind (run row17503Orientation.signs 8 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0a28582a0a285425182a0a25121a0938454a14381a25151a884a1a381a0818031)) = box17503_15_gram640_run0 := by decide +kernel

private def box17503_15_gram640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram640_run0.bind (run row17503Orientation.signs 8 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0a28582a0a285425182a0a25121a09384))).map Grid.toRows)
private def box17503_15_gram640_run8 : Option (Grid 11) := box17503_15_gram640_run8Rows.map Grid.ofRows
private theorem box17503_15_gram640_run8_eq : (box17503_15_gram640_run0.bind (run row17503Orientation.signs 8 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0a28582a0a285425182a0a25121a09384)) = box17503_15_gram640_run8 := by decide +kernel

private def box17503_15_gram640_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram640_run8.bind (run row17503Orientation.signs 8 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram640_run16 : Option (Grid 11) := box17503_15_gram640_run16Rows.map Grid.ofRows
private theorem box17503_15_gram640_run16_eq : (box17503_15_gram640_run8.bind (run row17503Orientation.signs 8 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0)) = box17503_15_gram640_run16 := by decide +kernel

private def box17503_15_gram640_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram640_run16.bind (run row17503Orientation.signs 5 0x53a8a285a32182a021a0))).map Grid.toRows)
private def box17503_15_gram640_run24 : Option (Grid 11) := box17503_15_gram640_run24Rows.map Grid.ofRows
private theorem box17503_15_gram640_run24_eq : (box17503_15_gram640_run16.bind (run row17503Orientation.signs 5 0x53a8a285a32182a021a0)) = box17503_15_gram640_run24 := by decide +kernel

private theorem box17503_15_gram640_run : box17503_15_gram638_right.bind (run row17503Orientation.signs 29 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0a28582a0a285425182a0a25121a0938454a14381a25151a884a1a381a0818031) = box17503_15_gram640_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0a28582a0a285425182a0a25121a0938454a14381a25151a884a1a381a0818031 box17503_15_gram640_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0a28582a0a285425182a0a25121a09384 box17503_15_gram640_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0 box17503_15_gram640_run16_eq (box17503_15_gram640_run24_eq)))

private def box17503_15_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram640_run24 0 0 1 10 (72169850332888) false).map Grid.toRows)
private def box17503_15_gram640_left : Option (Grid 11) := box17503_15_gram640_leftRows.map Grid.ofRows
private theorem box17503_15_gram640_left_eq : splitChild? row17503Orientation.signs box17503_15_gram640_run24 0 0 1 10 (72169850332888) false = box17503_15_gram640_left := by decide +kernel

private def box17503_15_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram640_run24 0 0 1 10 (72169850332888) true).map Grid.toRows)
private def box17503_15_gram640_right : Option (Grid 11) := box17503_15_gram640_rightRows.map Grid.ofRows
private theorem box17503_15_gram640_right_eq : splitChild? row17503Orientation.signs box17503_15_gram640_run24 0 0 1 10 (72169850332888) true = box17503_15_gram640_right := by decide +kernel

private def box17503_15_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram640_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a051a872969276978591849543924387a175a184a154a172a142a1a08121a03210))).map Grid.toRows)
private def box17503_15_gram641_run0 : Option (Grid 11) := box17503_15_gram641_run0Rows.map Grid.ofRows
private theorem box17503_15_gram641_run0_eq : (box17503_15_gram640_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a051a872969276978591849543924387a175a184a154a172a142a1a08121a03210)) = box17503_15_gram641_run0 := by decide +kernel

private def box17503_15_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram641_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a051a872969276978591849543924387a1))).map Grid.toRows)
private def box17503_15_gram641_run8 : Option (Grid 11) := box17503_15_gram641_run8Rows.map Grid.ofRows
private theorem box17503_15_gram641_run8_eq : (box17503_15_gram641_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a051a872969276978591849543924387a1)) = box17503_15_gram641_run8 := by decide +kernel

private def box17503_15_gram641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram641_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a0))).map Grid.toRows)
private def box17503_15_gram641_run16 : Option (Grid 11) := box17503_15_gram641_run16Rows.map Grid.ofRows
private theorem box17503_15_gram641_run16_eq : (box17503_15_gram641_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a0)) = box17503_15_gram641_run16 := by decide +kernel

private theorem box17503_15_gram641_run : box17503_15_gram640_left.bind (run row17503Orientation.signs 24 0x976297a192a1a2517251a941a92121a051a872969276978591849543924387a175a184a154a172a142a1a08121a03210) = box17503_15_gram641_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x976297a192a1a2517251a941a92121a051a872969276978591849543924387a175a184a154a172a142a1a08121a03210 box17503_15_gram641_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x976297a192a1a2517251a941a92121a051a872969276978591849543924387a1 box17503_15_gram641_run8_eq (box17503_15_gram641_run16_eq))

def box17503_15_gram641 : Tree 11 := .close 24 0x976297a192a1a2517251a941a92121a051a872969276978591849543924387a175a184a154a172a142a1a08121a03210
private theorem box17503_15_gram641_checked : box17503_15_gram641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram640_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram641_run (by decide +kernel)

private def box17503_15_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram640_right.bind (run row17503Orientation.signs 7 0x927697a192a17251a941918484a1))).map Grid.toRows)
private def box17503_15_gram642_run0 : Option (Grid 11) := box17503_15_gram642_run0Rows.map Grid.ofRows
private theorem box17503_15_gram642_run0_eq : (box17503_15_gram640_right.bind (run row17503Orientation.signs 7 0x927697a192a17251a941918484a1)) = box17503_15_gram642_run0 := by decide +kernel

private theorem box17503_15_gram642_run : box17503_15_gram640_right.bind (run row17503Orientation.signs 7 0x927697a192a17251a941918484a1) = box17503_15_gram642_run0 :=
  box17503_15_gram642_run0_eq

def box17503_15_gram642 : Tree 11 := .close 7 0x927697a192a17251a941918484a1
private theorem box17503_15_gram642_checked : box17503_15_gram642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram640_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram642_run (by decide +kernel)

def box17503_15_gram640 : Tree 11 := .split 29 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0a28582a0a285425182a0a25121a0938454a14381a25151a884a1a381a0818031 1 10 (72169850332888) box17503_15_gram641 box17503_15_gram642
private theorem box17503_15_gram640_checked : box17503_15_gram640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram638_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram640_run box17503_15_gram640_left_eq box17503_15_gram640_right_eq box17503_15_gram641_checked box17503_15_gram642_checked

def box17503_15_gram638 : Tree 11 := .split 9 0xa087708387a187a575a151a8518353a8a381 1 8 (189161105121101) box17503_15_gram639 box17503_15_gram640
private theorem box17503_15_gram638_checked : box17503_15_gram638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram632_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram638_run box17503_15_gram638_left_eq box17503_15_gram638_right_eq box17503_15_gram639_checked box17503_15_gram640_checked

def box17503_15_gram632 : Tree 11 := .split 1 0xa371 8 10 (-90587810997658) box17503_15_gram633 box17503_15_gram638
private theorem box17503_15_gram632_checked : box17503_15_gram632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram624_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram632_run box17503_15_gram632_left_eq box17503_15_gram632_right_eq box17503_15_gram633_checked box17503_15_gram638_checked

def box17503_15_gram624 : Tree 11 := .split 1 0x8431 1 10 (66030530111298) box17503_15_gram625 box17503_15_gram632
private theorem box17503_15_gram624_checked : box17503_15_gram624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram618_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram624_run box17503_15_gram624_left_eq box17503_15_gram624_right_eq box17503_15_gram625_checked box17503_15_gram632_checked

def box17503_15_gram618 : Tree 11 := .split 0 0x0 1 8 (177226635255925) box17503_15_gram619 box17503_15_gram624
theorem box17503_15_gram618_checked : box17503_15_gram618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram617_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram618_run box17503_15_gram618_left_eq box17503_15_gram618_right_eq box17503_15_gram619_checked box17503_15_gram624_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
