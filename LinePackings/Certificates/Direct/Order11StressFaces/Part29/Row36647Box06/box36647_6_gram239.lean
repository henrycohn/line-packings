module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_6_gram239_run : box36647_6_gram217_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram217_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram217_right

private def box36647_6_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram217_right 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram239_left : Option (Grid 11) := box36647_6_gram239_leftRows.map Grid.ofRows
private theorem box36647_6_gram239_left_eq : splitChild? row36647Orientation.signs box36647_6_gram217_right 0 0 4 6 (-171787356780043) false = box36647_6_gram239_left := by decide +kernel

private def box36647_6_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram217_right 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram239_right : Option (Grid 11) := box36647_6_gram239_rightRows.map Grid.ofRows
private theorem box36647_6_gram239_right_eq : splitChild? row36647Orientation.signs box36647_6_gram217_right 0 0 4 6 (-171787356780043) true = box36647_6_gram239_right := by decide +kernel

private def box36647_6_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram239_left.bind (run row36647Orientation.signs 5 0xa96482a6a49686949864))).map Grid.toRows)
private def box36647_6_gram240_run0 : Option (Grid 11) := box36647_6_gram240_run0Rows.map Grid.ofRows
private theorem box36647_6_gram240_run0_eq : (box36647_6_gram239_left.bind (run row36647Orientation.signs 5 0xa96482a6a49686949864)) = box36647_6_gram240_run0 := by decide +kernel

private theorem box36647_6_gram240_run : box36647_6_gram239_left.bind (run row36647Orientation.signs 5 0xa96482a6a49686949864) = box36647_6_gram240_run0 :=
  box36647_6_gram240_run0_eq

private def box36647_6_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram240_run0 0 0 4 5 (31870477412518) false).map Grid.toRows)
private def box36647_6_gram240_left : Option (Grid 11) := box36647_6_gram240_leftRows.map Grid.ofRows
private theorem box36647_6_gram240_left_eq : splitChild? row36647Orientation.signs box36647_6_gram240_run0 0 0 4 5 (31870477412518) false = box36647_6_gram240_left := by decide +kernel

private def box36647_6_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram240_run0 0 0 4 5 (31870477412518) true).map Grid.toRows)
private def box36647_6_gram240_right : Option (Grid 11) := box36647_6_gram240_rightRows.map Grid.ofRows
private theorem box36647_6_gram240_right_eq : splitChild? row36647Orientation.signs box36647_6_gram240_run0 0 0 4 5 (31870477412518) true = box36647_6_gram240_right := by decide +kernel

private def box36647_6_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram240_left.bind (run row36647Orientation.signs 4 0x6194915495644051))).map Grid.toRows)
private def box36647_6_gram241_run0 : Option (Grid 11) := box36647_6_gram241_run0Rows.map Grid.ofRows
private theorem box36647_6_gram241_run0_eq : (box36647_6_gram240_left.bind (run row36647Orientation.signs 4 0x6194915495644051)) = box36647_6_gram241_run0 := by decide +kernel

private theorem box36647_6_gram241_run : box36647_6_gram240_left.bind (run row36647Orientation.signs 4 0x6194915495644051) = box36647_6_gram241_run0 :=
  box36647_6_gram241_run0_eq

private def box36647_6_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram241_run0 0 0 5 6 (159067640473903) false).map Grid.toRows)
private def box36647_6_gram241_left : Option (Grid 11) := box36647_6_gram241_leftRows.map Grid.ofRows
private theorem box36647_6_gram241_left_eq : splitChild? row36647Orientation.signs box36647_6_gram241_run0 0 0 5 6 (159067640473903) false = box36647_6_gram241_left := by decide +kernel

private def box36647_6_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram241_run0 0 0 5 6 (159067640473903) true).map Grid.toRows)
private def box36647_6_gram241_right : Option (Grid 11) := box36647_6_gram241_rightRows.map Grid.ofRows
private theorem box36647_6_gram241_right_eq : splitChild? row36647Orientation.signs box36647_6_gram241_run0 0 0 5 6 (159067640473903) true = box36647_6_gram241_right := by decide +kernel

private def box36647_6_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram241_left.bind (run row36647Orientation.signs 7 0x426521a642a5a465a265a0626152))).map Grid.toRows)
private def box36647_6_gram242_run0 : Option (Grid 11) := box36647_6_gram242_run0Rows.map Grid.ofRows
private theorem box36647_6_gram242_run0_eq : (box36647_6_gram241_left.bind (run row36647Orientation.signs 7 0x426521a642a5a465a265a0626152)) = box36647_6_gram242_run0 := by decide +kernel

private theorem box36647_6_gram242_run : box36647_6_gram241_left.bind (run row36647Orientation.signs 7 0x426521a642a5a465a265a0626152) = box36647_6_gram242_run0 :=
  box36647_6_gram242_run0_eq

private def box36647_6_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram242_run0 0 0 4 6 (-184507073086181) false).map Grid.toRows)
private def box36647_6_gram242_left : Option (Grid 11) := box36647_6_gram242_leftRows.map Grid.ofRows
private theorem box36647_6_gram242_left_eq : splitChild? row36647Orientation.signs box36647_6_gram242_run0 0 0 4 6 (-184507073086181) false = box36647_6_gram242_left := by decide +kernel

private def box36647_6_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram242_run0 0 0 4 6 (-184507073086181) true).map Grid.toRows)
private def box36647_6_gram242_right : Option (Grid 11) := box36647_6_gram242_rightRows.map Grid.ofRows
private theorem box36647_6_gram242_right_eq : splitChild? row36647Orientation.signs box36647_6_gram242_run0 0 0 4 6 (-184507073086181) true = box36647_6_gram242_right := by decide +kernel

private def box36647_6_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram242_left.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180418120821082a9985480546052a9615061804185a6865486726152405150218230321082a981a985a686a598542154a9614251312085a6216586a461949154615221a6a465869461949564))).map Grid.toRows)
private def box36647_6_gram243_run0 : Option (Grid 11) := box36647_6_gram243_run0Rows.map Grid.ofRows
private theorem box36647_6_gram243_run0_eq : (box36647_6_gram242_left.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180418120821082a9985480546052a9615061804185a6865486726152405150218230321082a981a985a686a598542154a9614251312085a6216586a461949154615221a6a465869461949564)) = box36647_6_gram243_run0 := by decide +kernel

private def box36647_6_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram243_run0.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180418120821082a9985480546052a9615061804185a6865486726152405150218230321082a981a985a686a598542154a9614251312085a6216586a4))).map Grid.toRows)
private def box36647_6_gram243_run8 : Option (Grid 11) := box36647_6_gram243_run8Rows.map Grid.ofRows
private theorem box36647_6_gram243_run8_eq : (box36647_6_gram243_run0.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180418120821082a9985480546052a9615061804185a6865486726152405150218230321082a981a985a686a598542154a9614251312085a6216586a4)) = box36647_6_gram243_run8 := by decide +kernel

private def box36647_6_gram243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram243_run8.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180418120821082a9985480546052a9615061804185a6865486726152405150218230321082a981a985a686a5))).map Grid.toRows)
private def box36647_6_gram243_run16 : Option (Grid 11) := box36647_6_gram243_run16Rows.map Grid.ofRows
private theorem box36647_6_gram243_run16_eq : (box36647_6_gram243_run8.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180418120821082a9985480546052a9615061804185a6865486726152405150218230321082a981a985a686a5)) = box36647_6_gram243_run16 := by decide +kernel

private def box36647_6_gram243_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram243_run16.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180418120821082a9985480546052a9615061804185a6865486726152))).map Grid.toRows)
private def box36647_6_gram243_run24 : Option (Grid 11) := box36647_6_gram243_run24Rows.map Grid.ofRows
private theorem box36647_6_gram243_run24_eq : (box36647_6_gram243_run16.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180418120821082a9985480546052a9615061804185a6865486726152)) = box36647_6_gram243_run24 := by decide +kernel

private def box36647_6_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram243_run24.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180418120821082a998548054))).map Grid.toRows)
private def box36647_6_gram243_run32 : Option (Grid 11) := box36647_6_gram243_run32Rows.map Grid.ofRows
private theorem box36647_6_gram243_run32_eq : (box36647_6_gram243_run24.bind (run row36647Orientation.signs 8 0x40a8a065a08450845042408180418120821082a998548054)) = box36647_6_gram243_run32 := by decide +kernel

private def box36647_6_gram243_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram243_run32.bind (run row36647Orientation.signs 4 0x40a8a065a0845084))).map Grid.toRows)
private def box36647_6_gram243_run40 : Option (Grid 11) := box36647_6_gram243_run40Rows.map Grid.ofRows
private theorem box36647_6_gram243_run40_eq : (box36647_6_gram243_run32.bind (run row36647Orientation.signs 4 0x40a8a065a0845084)) = box36647_6_gram243_run40 := by decide +kernel

private theorem box36647_6_gram243_run : box36647_6_gram242_left.bind (run row36647Orientation.signs 44 0x40a8a065a08450845042408180418120821082a9985480546052a9615061804185a6865486726152405150218230321082a981a985a686a598542154a9614251312085a6216586a461949154615221a6a465869461949564) = box36647_6_gram243_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x40a8a065a08450845042408180418120821082a9985480546052a9615061804185a6865486726152405150218230321082a981a985a686a598542154a9614251312085a6216586a461949154615221a6a465869461949564 box36647_6_gram243_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x40a8a065a08450845042408180418120821082a9985480546052a9615061804185a6865486726152405150218230321082a981a985a686a598542154a9614251312085a6216586a4 box36647_6_gram243_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x40a8a065a08450845042408180418120821082a9985480546052a9615061804185a6865486726152405150218230321082a981a985a686a5 box36647_6_gram243_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x40a8a065a08450845042408180418120821082a9985480546052a9615061804185a6865486726152 box36647_6_gram243_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a065a08450845042408180418120821082a998548054 box36647_6_gram243_run32_eq (box36647_6_gram243_run40_eq)))))

def box36647_6_gram243 : Tree 11 := .close 44 0x40a8a065a08450845042408180418120821082a9985480546052a9615061804185a6865486726152405150218230321082a981a985a686a598542154a9614251312085a6216586a461949154615221a6a465869461949564
private theorem box36647_6_gram243_checked : box36647_6_gram243.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram242_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram243_run (by decide +kernel)

private def box36647_6_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram242_right.bind (run row36647Orientation.signs 8 0x81408120821082a940a88054a06140518041a021502181a985a686a4a964985491542154a4526452425185a6a4654265216561949564))).map Grid.toRows)
private def box36647_6_gram244_run0 : Option (Grid 11) := box36647_6_gram244_run0Rows.map Grid.ofRows
private theorem box36647_6_gram244_run0_eq : (box36647_6_gram242_right.bind (run row36647Orientation.signs 8 0x81408120821082a940a88054a06140518041a021502181a985a686a4a964985491542154a4526452425185a6a4654265216561949564)) = box36647_6_gram244_run0 := by decide +kernel

private def box36647_6_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram244_run0.bind (run row36647Orientation.signs 8 0x81408120821082a940a88054a06140518041a021502181a985a686a4a964985491542154a452))).map Grid.toRows)
private def box36647_6_gram244_run8 : Option (Grid 11) := box36647_6_gram244_run8Rows.map Grid.ofRows
private theorem box36647_6_gram244_run8_eq : (box36647_6_gram244_run0.bind (run row36647Orientation.signs 8 0x81408120821082a940a88054a06140518041a021502181a985a686a4a964985491542154a452)) = box36647_6_gram244_run8 := by decide +kernel

private def box36647_6_gram244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram244_run8.bind (run row36647Orientation.signs 8 0x81408120821082a940a88054a06140518041a0215021))).map Grid.toRows)
private def box36647_6_gram244_run16 : Option (Grid 11) := box36647_6_gram244_run16Rows.map Grid.ofRows
private theorem box36647_6_gram244_run16_eq : (box36647_6_gram244_run8.bind (run row36647Orientation.signs 8 0x81408120821082a940a88054a06140518041a0215021)) = box36647_6_gram244_run16 := by decide +kernel

private def box36647_6_gram244_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram244_run16.bind (run row36647Orientation.signs 3 0x814081208210))).map Grid.toRows)
private def box36647_6_gram244_run24 : Option (Grid 11) := box36647_6_gram244_run24Rows.map Grid.ofRows
private theorem box36647_6_gram244_run24_eq : (box36647_6_gram244_run16.bind (run row36647Orientation.signs 3 0x814081208210)) = box36647_6_gram244_run24 := by decide +kernel

private theorem box36647_6_gram244_run : box36647_6_gram242_right.bind (run row36647Orientation.signs 27 0x81408120821082a940a88054a06140518041a021502181a985a686a4a964985491542154a4526452425185a6a4654265216561949564) = box36647_6_gram244_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x81408120821082a940a88054a06140518041a021502181a985a686a4a964985491542154a4526452425185a6a4654265216561949564 box36647_6_gram244_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x81408120821082a940a88054a06140518041a021502181a985a686a4a964985491542154a452 box36647_6_gram244_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x81408120821082a940a88054a06140518041a0215021 box36647_6_gram244_run16_eq (box36647_6_gram244_run24_eq)))

def box36647_6_gram244 : Tree 11 := .close 27 0x81408120821082a940a88054a06140518041a021502181a985a686a4a964985491542154a4526452425185a6a4654265216561949564
private theorem box36647_6_gram244_checked : box36647_6_gram244.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram242_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram244_run (by decide +kernel)

def box36647_6_gram242 : Tree 11 := .split 7 0x426521a642a5a465a265a0626152 4 6 (-184507073086181) box36647_6_gram243 box36647_6_gram244
private theorem box36647_6_gram242_checked : box36647_6_gram242.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram241_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram242_run box36647_6_gram242_left_eq box36647_6_gram242_right_eq box36647_6_gram243_checked box36647_6_gram244_checked

private def box36647_6_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram241_right.bind (run row36647Orientation.signs 8 0xa452429692544265429692a1a961927676a59154a7526152a052425121a5a2659564))).map Grid.toRows)
private def box36647_6_gram245_run0 : Option (Grid 11) := box36647_6_gram245_run0Rows.map Grid.ofRows
private theorem box36647_6_gram245_run0_eq : (box36647_6_gram241_right.bind (run row36647Orientation.signs 8 0xa452429692544265429692a1a961927676a59154a7526152a052425121a5a2659564)) = box36647_6_gram245_run0 := by decide +kernel

private def box36647_6_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram245_run0.bind (run row36647Orientation.signs 8 0xa452429692544265429692a1a961927676a5))).map Grid.toRows)
private def box36647_6_gram245_run8 : Option (Grid 11) := box36647_6_gram245_run8Rows.map Grid.ofRows
private theorem box36647_6_gram245_run8_eq : (box36647_6_gram245_run0.bind (run row36647Orientation.signs 8 0xa452429692544265429692a1a961927676a5)) = box36647_6_gram245_run8 := by decide +kernel

private def box36647_6_gram245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram245_run8.bind (run row36647Orientation.signs 1 0xa452))).map Grid.toRows)
private def box36647_6_gram245_run16 : Option (Grid 11) := box36647_6_gram245_run16Rows.map Grid.ofRows
private theorem box36647_6_gram245_run16_eq : (box36647_6_gram245_run8.bind (run row36647Orientation.signs 1 0xa452)) = box36647_6_gram245_run16 := by decide +kernel

private theorem box36647_6_gram245_run : box36647_6_gram241_right.bind (run row36647Orientation.signs 17 0xa452429692544265429692a1a961927676a59154a7526152a052425121a5a2659564) = box36647_6_gram245_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0xa452429692544265429692a1a961927676a59154a7526152a052425121a5a2659564 box36647_6_gram245_run0_eq (run_from_eq row36647Orientation.signs 8 1 0xa452429692544265429692a1a961927676a5 box36647_6_gram245_run8_eq (box36647_6_gram245_run16_eq))

private def box36647_6_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram245_run16 0 0 4 6 (-184507073086181) false).map Grid.toRows)
private def box36647_6_gram245_left : Option (Grid 11) := box36647_6_gram245_leftRows.map Grid.ofRows
private theorem box36647_6_gram245_left_eq : splitChild? row36647Orientation.signs box36647_6_gram245_run16 0 0 4 6 (-184507073086181) false = box36647_6_gram245_left := by decide +kernel

private def box36647_6_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram245_run16 0 0 4 6 (-184507073086181) true).map Grid.toRows)
private def box36647_6_gram245_right : Option (Grid 11) := box36647_6_gram245_rightRows.map Grid.ofRows
private theorem box36647_6_gram245_right_eq : splitChild? row36647Orientation.signs box36647_6_gram245_run16 0 0 4 6 (-184507073086181) true = box36647_6_gram245_right := by decide +kernel

private def box36647_6_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram245_left.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9429698549254815421548054506261526052a96150614051804185a981a921a9429698549254506261526052a9615061425121a985a642966194a96492549154a46595646154))).map Grid.toRows)
private def box36647_6_gram246_run0 : Option (Grid 11) := box36647_6_gram246_run0Rows.map Grid.ofRows
private theorem box36647_6_gram246_run0_eq : (box36647_6_gram245_left.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9429698549254815421548054506261526052a96150614051804185a981a921a9429698549254506261526052a9615061425121a985a642966194a96492549154a46595646154)) = box36647_6_gram246_run0 := by decide +kernel

private def box36647_6_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram246_run0.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9429698549254815421548054506261526052a96150614051804185a981a921a9429698549254506261526052a9615061425121a985a6))).map Grid.toRows)
private def box36647_6_gram246_run8 : Option (Grid 11) := box36647_6_gram246_run8Rows.map Grid.ofRows
private theorem box36647_6_gram246_run8_eq : (box36647_6_gram246_run0.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9429698549254815421548054506261526052a96150614051804185a981a921a9429698549254506261526052a9615061425121a985a6)) = box36647_6_gram246_run8 := by decide +kernel

private def box36647_6_gram246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram246_run8.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9429698549254815421548054506261526052a96150614051804185a981a921a9429698549254))).map Grid.toRows)
private def box36647_6_gram246_run16 : Option (Grid 11) := box36647_6_gram246_run16Rows.map Grid.ofRows
private theorem box36647_6_gram246_run16_eq : (box36647_6_gram246_run8.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9429698549254815421548054506261526052a96150614051804185a981a921a9429698549254)) = box36647_6_gram246_run16 := by decide +kernel

private def box36647_6_gram246_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram246_run16.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9429698549254815421548054506261526052a9615061))).map Grid.toRows)
private def box36647_6_gram246_run24 : Option (Grid 11) := box36647_6_gram246_run24Rows.map Grid.ofRows
private theorem box36647_6_gram246_run24_eq : (box36647_6_gram246_run16.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9429698549254815421548054506261526052a9615061)) = box36647_6_gram246_run24 := by decide +kernel

private def box36647_6_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram246_run24.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9429698549254))).map Grid.toRows)
private def box36647_6_gram246_run32 : Option (Grid 11) := box36647_6_gram246_run32Rows.map Grid.ofRows
private theorem box36647_6_gram246_run32_eq : (box36647_6_gram246_run24.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9429698549254)) = box36647_6_gram246_run32 := by decide +kernel

private def box36647_6_gram246_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram246_run32.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a982605250424081506140518041))).map Grid.toRows)
private def box36647_6_gram246_run40 : Option (Grid 11) := box36647_6_gram246_run40Rows.map Grid.ofRows
private theorem box36647_6_gram246_run40_eq : (box36647_6_gram246_run32.bind (run row36647Orientation.signs 8 0x40a8a498a065a0845084a982605250424081506140518041)) = box36647_6_gram246_run40 := by decide +kernel

private def box36647_6_gram246_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram246_run40.bind (run row36647Orientation.signs 4 0x40a8a498a065a084))).map Grid.toRows)
private def box36647_6_gram246_run48 : Option (Grid 11) := box36647_6_gram246_run48Rows.map Grid.ofRows
private theorem box36647_6_gram246_run48_eq : (box36647_6_gram246_run40.bind (run row36647Orientation.signs 4 0x40a8a498a065a084)) = box36647_6_gram246_run48 := by decide +kernel

private theorem box36647_6_gram246_run : box36647_6_gram245_left.bind (run row36647Orientation.signs 52 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9429698549254815421548054506261526052a96150614051804185a981a921a9429698549254506261526052a9615061425121a985a642966194a96492549154a46595646154) = box36647_6_gram246_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9429698549254815421548054506261526052a96150614051804185a981a921a9429698549254506261526052a9615061425121a985a642966194a96492549154a46595646154 box36647_6_gram246_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9429698549254815421548054506261526052a96150614051804185a981a921a9429698549254506261526052a9615061425121a985a6 box36647_6_gram246_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9429698549254815421548054506261526052a96150614051804185a981a921a9429698549254 box36647_6_gram246_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9429698549254815421548054506261526052a9615061 box36647_6_gram246_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9429698549254 box36647_6_gram246_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a498a065a0845084a982605250424081506140518041 box36647_6_gram246_run40_eq (box36647_6_gram246_run48_eq))))))

def box36647_6_gram246 : Tree 11 := .close 52 0x40a8a498a065a0845084a98260525042408150614051804150218120821085a982a9429698549254815421548054506261526052a96150614051804185a981a921a9429698549254506261526052a9615061425121a985a642966194a96492549154a46595646154
private theorem box36647_6_gram246_checked : box36647_6_gram246.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram245_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram246_run (by decide +kernel)

private def box36647_6_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram245_right.bind (run row36647Orientation.signs 8 0x8140812040a8a0848054a45240518041a0215021823085a982a981a998542154a961429621656194925491546152425185a621a6a465426561949564))).map Grid.toRows)
private def box36647_6_gram247_run0 : Option (Grid 11) := box36647_6_gram247_run0Rows.map Grid.ofRows
private theorem box36647_6_gram247_run0_eq : (box36647_6_gram245_right.bind (run row36647Orientation.signs 8 0x8140812040a8a0848054a45240518041a0215021823085a982a981a998542154a961429621656194925491546152425185a621a6a465426561949564)) = box36647_6_gram247_run0 := by decide +kernel

private def box36647_6_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram247_run0.bind (run row36647Orientation.signs 8 0x8140812040a8a0848054a45240518041a0215021823085a982a981a998542154a96142962165619492549154))).map Grid.toRows)
private def box36647_6_gram247_run8 : Option (Grid 11) := box36647_6_gram247_run8Rows.map Grid.ofRows
private theorem box36647_6_gram247_run8_eq : (box36647_6_gram247_run0.bind (run row36647Orientation.signs 8 0x8140812040a8a0848054a45240518041a0215021823085a982a981a998542154a96142962165619492549154)) = box36647_6_gram247_run8 := by decide +kernel

private def box36647_6_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram247_run8.bind (run row36647Orientation.signs 8 0x8140812040a8a0848054a45240518041a0215021823085a982a981a9))).map Grid.toRows)
private def box36647_6_gram247_run16 : Option (Grid 11) := box36647_6_gram247_run16Rows.map Grid.ofRows
private theorem box36647_6_gram247_run16_eq : (box36647_6_gram247_run8.bind (run row36647Orientation.signs 8 0x8140812040a8a0848054a45240518041a0215021823085a982a981a9)) = box36647_6_gram247_run16 := by decide +kernel

private def box36647_6_gram247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram247_run16.bind (run row36647Orientation.signs 6 0x8140812040a8a0848054a452))).map Grid.toRows)
private def box36647_6_gram247_run24 : Option (Grid 11) := box36647_6_gram247_run24Rows.map Grid.ofRows
private theorem box36647_6_gram247_run24_eq : (box36647_6_gram247_run16.bind (run row36647Orientation.signs 6 0x8140812040a8a0848054a452)) = box36647_6_gram247_run24 := by decide +kernel

private theorem box36647_6_gram247_run : box36647_6_gram245_right.bind (run row36647Orientation.signs 30 0x8140812040a8a0848054a45240518041a0215021823085a982a981a998542154a961429621656194925491546152425185a621a6a465426561949564) = box36647_6_gram247_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x8140812040a8a0848054a45240518041a0215021823085a982a981a998542154a961429621656194925491546152425185a621a6a465426561949564 box36647_6_gram247_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x8140812040a8a0848054a45240518041a0215021823085a982a981a998542154a96142962165619492549154 box36647_6_gram247_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x8140812040a8a0848054a45240518041a0215021823085a982a981a9 box36647_6_gram247_run16_eq (box36647_6_gram247_run24_eq)))

def box36647_6_gram247 : Tree 11 := .close 30 0x8140812040a8a0848054a45240518041a0215021823085a982a981a998542154a961429621656194925491546152425185a621a6a465426561949564
private theorem box36647_6_gram247_checked : box36647_6_gram247.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram245_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram247_run (by decide +kernel)

def box36647_6_gram245 : Tree 11 := .split 17 0xa452429692544265429692a1a961927676a59154a7526152a052425121a5a2659564 4 6 (-184507073086181) box36647_6_gram246 box36647_6_gram247
private theorem box36647_6_gram245_checked : box36647_6_gram245.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram241_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram245_run box36647_6_gram245_left_eq box36647_6_gram245_right_eq box36647_6_gram246_checked box36647_6_gram247_checked

def box36647_6_gram241 : Tree 11 := .split 4 0x6194915495644051 5 6 (159067640473903) box36647_6_gram242 box36647_6_gram245
private theorem box36647_6_gram241_checked : box36647_6_gram241.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram240_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram241_run box36647_6_gram241_left_eq box36647_6_gram241_right_eq box36647_6_gram242_checked box36647_6_gram245_checked

private def box36647_6_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram240_right.bind (run row36647Orientation.signs 8 0x429692544296925442969254429692a161949154956442514051))).map Grid.toRows)
private def box36647_6_gram248_run0 : Option (Grid 11) := box36647_6_gram248_run0Rows.map Grid.ofRows
private theorem box36647_6_gram248_run0_eq : (box36647_6_gram240_right.bind (run row36647Orientation.signs 8 0x429692544296925442969254429692a161949154956442514051)) = box36647_6_gram248_run0 := by decide +kernel

private def box36647_6_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram248_run0.bind (run row36647Orientation.signs 5 0x42969254429692544296))).map Grid.toRows)
private def box36647_6_gram248_run8 : Option (Grid 11) := box36647_6_gram248_run8Rows.map Grid.ofRows
private theorem box36647_6_gram248_run8_eq : (box36647_6_gram248_run0.bind (run row36647Orientation.signs 5 0x42969254429692544296)) = box36647_6_gram248_run8 := by decide +kernel

private theorem box36647_6_gram248_run : box36647_6_gram240_right.bind (run row36647Orientation.signs 13 0x429692544296925442969254429692a161949154956442514051) = box36647_6_gram248_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x429692544296925442969254429692a161949154956442514051 box36647_6_gram248_run0_eq (box36647_6_gram248_run8_eq)

private def box36647_6_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram248_run8 0 0 5 6 (159067640473903) false).map Grid.toRows)
private def box36647_6_gram248_left : Option (Grid 11) := box36647_6_gram248_leftRows.map Grid.ofRows
private theorem box36647_6_gram248_left_eq : splitChild? row36647Orientation.signs box36647_6_gram248_run8 0 0 5 6 (159067640473903) false = box36647_6_gram248_left := by decide +kernel

private def box36647_6_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram248_run8 0 0 5 6 (159067640473903) true).map Grid.toRows)
private def box36647_6_gram248_right : Option (Grid 11) := box36647_6_gram248_rightRows.map Grid.ofRows
private theorem box36647_6_gram248_right_eq : splitChild? row36647Orientation.signs box36647_6_gram248_run8 0 0 5 6 (159067640473903) true = box36647_6_gram248_right := by decide +kernel

private def box36647_6_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram248_left.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a96142969854925491542154956292a1a96185a981a94296985492549154956292a1a961915495626152925421549562425121a992549562a961425121a9925482546152a961425185a621a6a26542656152))).map Grid.toRows)
private def box36647_6_gram249_run0 : Option (Grid 11) := box36647_6_gram249_run0Rows.map Grid.ofRows
private theorem box36647_6_gram249_run0_eq : (box36647_6_gram248_left.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a96142969854925491542154956292a1a96185a981a94296985492549154956292a1a961915495626152925421549562425121a992549562a961425121a9925482546152a961425185a621a6a26542656152)) = box36647_6_gram249_run0 := by decide +kernel

private def box36647_6_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram249_run0.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a96142969854925491542154956292a1a96185a981a94296985492549154956292a1a961915495626152925421549562425121a992549562a961425121a992548254))).map Grid.toRows)
private def box36647_6_gram249_run8 : Option (Grid 11) := box36647_6_gram249_run8Rows.map Grid.ofRows
private theorem box36647_6_gram249_run8_eq : (box36647_6_gram249_run0.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a96142969854925491542154956292a1a96185a981a94296985492549154956292a1a961915495626152925421549562425121a992549562a961425121a992548254)) = box36647_6_gram249_run8 := by decide +kernel

private def box36647_6_gram249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram249_run8.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a96142969854925491542154956292a1a96185a981a94296985492549154956292a1a9619154956261529254215495624251))).map Grid.toRows)
private def box36647_6_gram249_run16 : Option (Grid 11) := box36647_6_gram249_run16Rows.map Grid.ofRows
private theorem box36647_6_gram249_run16_eq : (box36647_6_gram249_run8.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a96142969854925491542154956292a1a96185a981a94296985492549154956292a1a9619154956261529254215495624251)) = box36647_6_gram249_run16 := by decide +kernel

private def box36647_6_gram249_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram249_run16.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a96142969854925491542154956292a1a96185a981a94296985492549154956292a1))).map Grid.toRows)
private def box36647_6_gram249_run24 : Option (Grid 11) := box36647_6_gram249_run24Rows.map Grid.ofRows
private theorem box36647_6_gram249_run24_eq : (box36647_6_gram249_run16.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a96142969854925491542154956292a1a96185a981a94296985492549154956292a1)) = box36647_6_gram249_run24 := by decide +kernel

private def box36647_6_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram249_run24.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a96142969854925491542154956292a1a961))).map Grid.toRows)
private def box36647_6_gram249_run32 : Option (Grid 11) := box36647_6_gram249_run32Rows.map Grid.ofRows
private theorem box36647_6_gram249_run32_eq : (box36647_6_gram249_run24.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a96142969854925491542154956292a1a961)) = box36647_6_gram249_run32 := by decide +kernel

private def box36647_6_gram249_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram249_run32.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a961))).map Grid.toRows)
private def box36647_6_gram249_run40 : Option (Grid 11) := box36647_6_gram249_run40Rows.map Grid.ofRows
private theorem box36647_6_gram249_run40_eq : (box36647_6_gram249_run32.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a961)) = box36647_6_gram249_run40 := by decide +kernel

private def box36647_6_gram249_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram249_run40.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a9))).map Grid.toRows)
private def box36647_6_gram249_run48 : Option (Grid 11) := box36647_6_gram249_run48Rows.map Grid.ofRows
private theorem box36647_6_gram249_run48_eq : (box36647_6_gram249_run40.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a9)) = box36647_6_gram249_run48 := by decide +kernel

private def box36647_6_gram249_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram249_run48.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a9429698549254915481542154))).map Grid.toRows)
private def box36647_6_gram249_run56 : Option (Grid 11) := box36647_6_gram249_run56Rows.map Grid.ofRows
private theorem box36647_6_gram249_run56_eq : (box36647_6_gram249_run48.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a9429698549254915481542154)) = box36647_6_gram249_run56 := by decide +kernel

private def box36647_6_gram249_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram249_run56.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021))).map Grid.toRows)
private def box36647_6_gram249_run64 : Option (Grid 11) := box36647_6_gram249_run64Rows.map Grid.ofRows
private theorem box36647_6_gram249_run64_eq : (box36647_6_gram249_run56.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021)) = box36647_6_gram249_run64 := by decide +kernel

private def box36647_6_gram249_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram249_run64.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a9429698549254))).map Grid.toRows)
private def box36647_6_gram249_run72 : Option (Grid 11) := box36647_6_gram249_run72Rows.map Grid.ofRows
private theorem box36647_6_gram249_run72_eq : (box36647_6_gram249_run64.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a9429698549254)) = box36647_6_gram249_run72 := by decide +kernel

private def box36647_6_gram249_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram249_run72.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a96140518041))).map Grid.toRows)
private def box36647_6_gram249_run80 : Option (Grid 11) := box36647_6_gram249_run80Rows.map Grid.ofRows
private theorem box36647_6_gram249_run80_eq : (box36647_6_gram249_run72.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a96140518041)) = box36647_6_gram249_run80 := by decide +kernel

private def box36647_6_gram249_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram249_run80.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a94296))).map Grid.toRows)
private def box36647_6_gram249_run88 : Option (Grid 11) := box36647_6_gram249_run88Rows.map Grid.ofRows
private theorem box36647_6_gram249_run88_eq : (box36647_6_gram249_run80.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152a961804181203120321085a982a94296)) = box36647_6_gram249_run88 := by decide +kernel

private def box36647_6_gram249_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram249_run88.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152))).map Grid.toRows)
private def box36647_6_gram249_run96 : Option (Grid 11) := box36647_6_gram249_run96Rows.map Grid.ofRows
private theorem box36647_6_gram249_run96_eq : (box36647_6_gram249_run88.bind (run row36647Orientation.signs 8 0x85a982a94296985492549154215495626152)) = box36647_6_gram249_run96 := by decide +kernel

private def box36647_6_gram249_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram249_run96.bind (run row36647Orientation.signs 1 0x85a9))).map Grid.toRows)
private def box36647_6_gram249_run104 : Option (Grid 11) := box36647_6_gram249_run104Rows.map Grid.ofRows
private theorem box36647_6_gram249_run104_eq : (box36647_6_gram249_run96.bind (run row36647Orientation.signs 1 0x85a9)) = box36647_6_gram249_run104 := by decide +kernel

private theorem box36647_6_gram249_run : box36647_6_gram248_left.bind (run row36647Orientation.signs 105 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a96142969854925491542154956292a1a96185a981a94296985492549154956292a1a961915495626152925421549562425121a992549562a961425121a9925482546152a961425185a621a6a26542656152) = box36647_6_gram249_run104 :=
  run_from_eq row36647Orientation.signs 8 97 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a96142969854925491542154956292a1a96185a981a94296985492549154956292a1a961915495626152925421549562425121a992549562a961425121a9925482546152a961425185a621a6a26542656152 box36647_6_gram249_run0_eq (run_from_eq row36647Orientation.signs 8 89 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a96142969854925491542154956292a1a96185a981a94296985492549154956292a1a961915495626152925421549562425121a992549562a961425121a992548254 box36647_6_gram249_run8_eq (run_from_eq row36647Orientation.signs 8 81 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a96142969854925491542154956292a1a96185a981a94296985492549154956292a1a9619154956261529254215495624251 box36647_6_gram249_run16_eq (run_from_eq row36647Orientation.signs 8 73 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a96142969854925491542154956292a1a96185a981a94296985492549154956292a1 box36647_6_gram249_run24_eq (run_from_eq row36647Orientation.signs 8 65 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a96142969854925491542154956292a1a961 box36647_6_gram249_run32_eq (run_from_eq row36647Orientation.signs 8 57 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a961 box36647_6_gram249_run40_eq (run_from_eq row36647Orientation.signs 8 49 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a9 box36647_6_gram249_run48_eq (run_from_eq row36647Orientation.signs 8 41 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a9429698549254915481542154 box36647_6_gram249_run56_eq (run_from_eq row36647Orientation.signs 8 33 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021 box36647_6_gram249_run64_eq (run_from_eq row36647Orientation.signs 8 25 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a9429698549254 box36647_6_gram249_run72_eq (run_from_eq row36647Orientation.signs 8 17 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a96140518041 box36647_6_gram249_run80_eq (run_from_eq row36647Orientation.signs 8 9 0x85a982a94296985492549154215495626152a961804181203120321085a982a94296 box36647_6_gram249_run88_eq (run_from_eq row36647Orientation.signs 8 1 0x85a982a94296985492549154215495626152 box36647_6_gram249_run96_eq (box36647_6_gram249_run104_eq)))))))))))))

private def box36647_6_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram249_run104 0 0 4 6 (-184507073086181) false).map Grid.toRows)
private def box36647_6_gram249_left : Option (Grid 11) := box36647_6_gram249_leftRows.map Grid.ofRows
private theorem box36647_6_gram249_left_eq : splitChild? row36647Orientation.signs box36647_6_gram249_run104 0 0 4 6 (-184507073086181) false = box36647_6_gram249_left := by decide +kernel

private def box36647_6_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram249_run104 0 0 4 6 (-184507073086181) true).map Grid.toRows)
private def box36647_6_gram249_right : Option (Grid 11) := box36647_6_gram249_rightRows.map Grid.ofRows
private theorem box36647_6_gram249_right_eq : splitChild? row36647Orientation.signs box36647_6_gram249_run104 0 0 4 6 (-184507073086181) true = box36647_6_gram249_right := by decide +kernel

private def box36647_6_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram249_left.bind (run row36647Orientation.signs 8 0x50a660a5a08350826052a34250424081804150418120821085a982a943a84296a465956498549254a392a48293829562a4524081a9618021812082103210))).map Grid.toRows)
private def box36647_6_gram250_run0 : Option (Grid 11) := box36647_6_gram250_run0Rows.map Grid.ofRows
private theorem box36647_6_gram250_run0_eq : (box36647_6_gram249_left.bind (run row36647Orientation.signs 8 0x50a660a5a08350826052a34250424081804150418120821085a982a943a84296a465956498549254a392a48293829562a4524081a9618021812082103210)) = box36647_6_gram250_run0 := by decide +kernel

private def box36647_6_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram250_run0.bind (run row36647Orientation.signs 8 0x50a660a5a08350826052a34250424081804150418120821085a982a943a84296a465956498549254a392a4829382))).map Grid.toRows)
private def box36647_6_gram250_run8 : Option (Grid 11) := box36647_6_gram250_run8Rows.map Grid.ofRows
private theorem box36647_6_gram250_run8_eq : (box36647_6_gram250_run0.bind (run row36647Orientation.signs 8 0x50a660a5a08350826052a34250424081804150418120821085a982a943a84296a465956498549254a392a4829382)) = box36647_6_gram250_run8 := by decide +kernel

private def box36647_6_gram250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram250_run8.bind (run row36647Orientation.signs 8 0x50a660a5a08350826052a34250424081804150418120821085a982a943a8))).map Grid.toRows)
private def box36647_6_gram250_run16 : Option (Grid 11) := box36647_6_gram250_run16Rows.map Grid.ofRows
private theorem box36647_6_gram250_run16_eq : (box36647_6_gram250_run8.bind (run row36647Orientation.signs 8 0x50a660a5a08350826052a34250424081804150418120821085a982a943a8)) = box36647_6_gram250_run16 := by decide +kernel

private def box36647_6_gram250_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram250_run16.bind (run row36647Orientation.signs 7 0x50a660a5a08350826052a3425042))).map Grid.toRows)
private def box36647_6_gram250_run24 : Option (Grid 11) := box36647_6_gram250_run24Rows.map Grid.ofRows
private theorem box36647_6_gram250_run24_eq : (box36647_6_gram250_run16.bind (run row36647Orientation.signs 7 0x50a660a5a08350826052a3425042)) = box36647_6_gram250_run24 := by decide +kernel

private theorem box36647_6_gram250_run : box36647_6_gram249_left.bind (run row36647Orientation.signs 31 0x50a660a5a08350826052a34250424081804150418120821085a982a943a84296a465956498549254a392a48293829562a4524081a9618021812082103210) = box36647_6_gram250_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x50a660a5a08350826052a34250424081804150418120821085a982a943a84296a465956498549254a392a48293829562a4524081a9618021812082103210 box36647_6_gram250_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x50a660a5a08350826052a34250424081804150418120821085a982a943a84296a465956498549254a392a4829382 box36647_6_gram250_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x50a660a5a08350826052a34250424081804150418120821085a982a943a8 box36647_6_gram250_run16_eq (box36647_6_gram250_run24_eq)))

def box36647_6_gram250 : Tree 11 := .close 31 0x50a660a5a08350826052a34250424081804150418120821085a982a943a84296a465956498549254a392a48293829562a4524081a9618021812082103210
private theorem box36647_6_gram250_checked : box36647_6_gram250.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram249_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram250_run (by decide +kernel)

private def box36647_6_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram249_right.bind (run row36647Orientation.signs 8 0xa083a052a342504240815041328032408120821082a943a8a46542659854a392a4829382a4524081a9618021812082103210))).map Grid.toRows)
private def box36647_6_gram251_run0 : Option (Grid 11) := box36647_6_gram251_run0Rows.map Grid.ofRows
private theorem box36647_6_gram251_run0_eq : (box36647_6_gram249_right.bind (run row36647Orientation.signs 8 0xa083a052a342504240815041328032408120821082a943a8a46542659854a392a4829382a4524081a9618021812082103210)) = box36647_6_gram251_run0 := by decide +kernel

private def box36647_6_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram251_run0.bind (run row36647Orientation.signs 8 0xa083a052a342504240815041328032408120821082a943a8a46542659854a392a482))).map Grid.toRows)
private def box36647_6_gram251_run8 : Option (Grid 11) := box36647_6_gram251_run8Rows.map Grid.ofRows
private theorem box36647_6_gram251_run8_eq : (box36647_6_gram251_run0.bind (run row36647Orientation.signs 8 0xa083a052a342504240815041328032408120821082a943a8a46542659854a392a482)) = box36647_6_gram251_run8 := by decide +kernel

private def box36647_6_gram251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram251_run8.bind (run row36647Orientation.signs 8 0xa083a052a342504240815041328032408120))).map Grid.toRows)
private def box36647_6_gram251_run16 : Option (Grid 11) := box36647_6_gram251_run16Rows.map Grid.ofRows
private theorem box36647_6_gram251_run16_eq : (box36647_6_gram251_run8.bind (run row36647Orientation.signs 8 0xa083a052a342504240815041328032408120)) = box36647_6_gram251_run16 := by decide +kernel

private def box36647_6_gram251_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram251_run16.bind (run row36647Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36647_6_gram251_run24 : Option (Grid 11) := box36647_6_gram251_run24Rows.map Grid.ofRows
private theorem box36647_6_gram251_run24_eq : (box36647_6_gram251_run16.bind (run row36647Orientation.signs 1 0xa083)) = box36647_6_gram251_run24 := by decide +kernel

private theorem box36647_6_gram251_run : box36647_6_gram249_right.bind (run row36647Orientation.signs 25 0xa083a052a342504240815041328032408120821082a943a8a46542659854a392a4829382a4524081a9618021812082103210) = box36647_6_gram251_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0xa083a052a342504240815041328032408120821082a943a8a46542659854a392a4829382a4524081a9618021812082103210 box36647_6_gram251_run0_eq (run_from_eq row36647Orientation.signs 8 9 0xa083a052a342504240815041328032408120821082a943a8a46542659854a392a482 box36647_6_gram251_run8_eq (run_from_eq row36647Orientation.signs 8 1 0xa083a052a342504240815041328032408120 box36647_6_gram251_run16_eq (box36647_6_gram251_run24_eq)))

def box36647_6_gram251 : Tree 11 := .close 25 0xa083a052a342504240815041328032408120821082a943a8a46542659854a392a4829382a4524081a9618021812082103210
private theorem box36647_6_gram251_checked : box36647_6_gram251.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram249_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram251_run (by decide +kernel)

def box36647_6_gram249 : Tree 11 := .split 105 0x85a982a94296985492549154215495626152a961804181203120321085a982a9429698549254915421549562a9614051804150218120312085a982a94296985492549154215495626152a961405180415021321085a94296985492549154815421549562615292a1a96140515021312085a942969254915421549562615292a1a96142969854925491542154956292a1a96185a981a94296985492549154956292a1a961915495626152925421549562425121a992549562a961425121a9925482546152a961425185a621a6a26542656152 4 6 (-184507073086181) box36647_6_gram250 box36647_6_gram251
private theorem box36647_6_gram249_checked : box36647_6_gram249.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram248_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram249_run box36647_6_gram249_left_eq box36647_6_gram249_right_eq box36647_6_gram250_checked box36647_6_gram251_checked

private def box36647_6_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram248_right.bind (run row36647Orientation.signs 8 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041502185a94296619498549254915481542154956261529542a961425185a981a921a942966194985492549154956292a1a96185a64296927676a5619492549154a75261524251429621a5a26595649254))).map Grid.toRows)
private def box36647_6_gram252_run0 : Option (Grid 11) := box36647_6_gram252_run0Rows.map Grid.ofRows
private theorem box36647_6_gram252_run0_eq : (box36647_6_gram248_right.bind (run row36647Orientation.signs 8 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041502185a94296619498549254915481542154956261529542a961425185a981a921a942966194985492549154956292a1a96185a64296927676a5619492549154a75261524251429621a5a26595649254)) = box36647_6_gram252_run0 := by decide +kernel

private def box36647_6_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram252_run0.bind (run row36647Orientation.signs 8 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041502185a94296619498549254915481542154956261529542a961425185a981a921a942966194985492549154956292a1a96185a64296927676a5619492549154))).map Grid.toRows)
private def box36647_6_gram252_run8 : Option (Grid 11) := box36647_6_gram252_run8Rows.map Grid.ofRows
private theorem box36647_6_gram252_run8_eq : (box36647_6_gram252_run0.bind (run row36647Orientation.signs 8 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041502185a94296619498549254915481542154956261529542a961425185a981a921a942966194985492549154956292a1a96185a64296927676a5619492549154)) = box36647_6_gram252_run8 := by decide +kernel

private def box36647_6_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram252_run8.bind (run row36647Orientation.signs 8 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041502185a94296619498549254915481542154956261529542a961425185a981a921a942966194985492549154956292a1))).map Grid.toRows)
private def box36647_6_gram252_run16 : Option (Grid 11) := box36647_6_gram252_run16Rows.map Grid.ofRows
private theorem box36647_6_gram252_run16_eq : (box36647_6_gram252_run8.bind (run row36647Orientation.signs 8 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041502185a94296619498549254915481542154956261529542a961425185a981a921a942966194985492549154956292a1)) = box36647_6_gram252_run16 := by decide +kernel

private def box36647_6_gram252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram252_run16.bind (run row36647Orientation.signs 8 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041502185a94296619498549254915481542154956261529542a961425185a981a9))).map Grid.toRows)
private def box36647_6_gram252_run24 : Option (Grid 11) := box36647_6_gram252_run24Rows.map Grid.ofRows
private theorem box36647_6_gram252_run24_eq : (box36647_6_gram252_run16.bind (run row36647Orientation.signs 8 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041502185a94296619498549254915481542154956261529542a961425185a981a9)) = box36647_6_gram252_run24 := by decide +kernel

private def box36647_6_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram252_run24.bind (run row36647Orientation.signs 8 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041502185a9429661949854925491548154))).map Grid.toRows)
private def box36647_6_gram252_run32 : Option (Grid 11) := box36647_6_gram252_run32Rows.map Grid.ofRows
private theorem box36647_6_gram252_run32_eq : (box36647_6_gram252_run24.bind (run row36647Orientation.signs 8 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041502185a9429661949854925491548154)) = box36647_6_gram252_run32 := by decide +kernel

private def box36647_6_gram252_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram252_run32.bind (run row36647Orientation.signs 8 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041))).map Grid.toRows)
private def box36647_6_gram252_run40 : Option (Grid 11) := box36647_6_gram252_run40Rows.map Grid.ofRows
private theorem box36647_6_gram252_run40_eq : (box36647_6_gram252_run32.bind (run row36647Orientation.signs 8 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041)) = box36647_6_gram252_run40 := by decide +kernel

private def box36647_6_gram252_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram252_run40.bind (run row36647Orientation.signs 8 0x821082a998548054956250424081a961405150218120821085a982a94296985492549154))).map Grid.toRows)
private def box36647_6_gram252_run48 : Option (Grid 11) := box36647_6_gram252_run48Rows.map Grid.ofRows
private theorem box36647_6_gram252_run48_eq : (box36647_6_gram252_run40.bind (run row36647Orientation.signs 8 0x821082a998548054956250424081a961405150218120821085a982a94296985492549154)) = box36647_6_gram252_run48 := by decide +kernel

private def box36647_6_gram252_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram252_run48.bind (run row36647Orientation.signs 8 0x821082a998548054956250424081a96140515021))).map Grid.toRows)
private def box36647_6_gram252_run56 : Option (Grid 11) := box36647_6_gram252_run56Rows.map Grid.ofRows
private theorem box36647_6_gram252_run56_eq : (box36647_6_gram252_run48.bind (run row36647Orientation.signs 8 0x821082a998548054956250424081a96140515021)) = box36647_6_gram252_run56 := by decide +kernel

private def box36647_6_gram252_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram252_run56.bind (run row36647Orientation.signs 2 0x821082a9))).map Grid.toRows)
private def box36647_6_gram252_run64 : Option (Grid 11) := box36647_6_gram252_run64Rows.map Grid.ofRows
private theorem box36647_6_gram252_run64_eq : (box36647_6_gram252_run56.bind (run row36647Orientation.signs 2 0x821082a9)) = box36647_6_gram252_run64 := by decide +kernel

private theorem box36647_6_gram252_run : box36647_6_gram248_right.bind (run row36647Orientation.signs 66 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041502185a94296619498549254915481542154956261529542a961425185a981a921a942966194985492549154956292a1a96185a64296927676a5619492549154a75261524251429621a5a26595649254) = box36647_6_gram252_run64 :=
  run_from_eq row36647Orientation.signs 8 58 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041502185a94296619498549254915481542154956261529542a961425185a981a921a942966194985492549154956292a1a96185a64296927676a5619492549154a75261524251429621a5a26595649254 box36647_6_gram252_run0_eq (run_from_eq row36647Orientation.signs 8 50 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041502185a94296619498549254915481542154956261529542a961425185a981a921a942966194985492549154956292a1a96185a64296927676a5619492549154 box36647_6_gram252_run8_eq (run_from_eq row36647Orientation.signs 8 42 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041502185a94296619498549254915481542154956261529542a961425185a981a921a942966194985492549154956292a1 box36647_6_gram252_run16_eq (run_from_eq row36647Orientation.signs 8 34 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041502185a94296619498549254915481542154956261529542a961425185a981a9 box36647_6_gram252_run24_eq (run_from_eq row36647Orientation.signs 8 26 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041502185a9429661949854925491548154 box36647_6_gram252_run32_eq (run_from_eq row36647Orientation.signs 8 18 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041 box36647_6_gram252_run40_eq (run_from_eq row36647Orientation.signs 8 10 0x821082a998548054956250424081a961405150218120821085a982a94296985492549154 box36647_6_gram252_run48_eq (run_from_eq row36647Orientation.signs 8 2 0x821082a998548054956250424081a96140515021 box36647_6_gram252_run56_eq (box36647_6_gram252_run64_eq))))))))

def box36647_6_gram252 : Tree 11 := .close 66 0x821082a998548054956250424081a961405150218120821085a982a9429698549254915421548054956261529542a96140518041502185a94296619498549254915481542154956261529542a961425185a981a921a942966194985492549154956292a1a96185a64296927676a5619492549154a75261524251429621a5a26595649254
private theorem box36647_6_gram252_checked : box36647_6_gram252.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram248_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram252_run (by decide +kernel)

def box36647_6_gram248 : Tree 11 := .split 13 0x429692544296925442969254429692a161949154956442514051 5 6 (159067640473903) box36647_6_gram249 box36647_6_gram252
private theorem box36647_6_gram248_checked : box36647_6_gram248.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram240_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram248_run box36647_6_gram248_left_eq box36647_6_gram248_right_eq box36647_6_gram249_checked box36647_6_gram252_checked

def box36647_6_gram240 : Tree 11 := .split 5 0xa96482a6a49686949864 4 5 (31870477412518) box36647_6_gram241 box36647_6_gram248
private theorem box36647_6_gram240_checked : box36647_6_gram240.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram239_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram240_run box36647_6_gram240_left_eq box36647_6_gram240_right_eq box36647_6_gram241_checked box36647_6_gram248_checked

private def box36647_6_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram239_right.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_6_gram253_run0 : Option (Grid 11) := box36647_6_gram253_run0Rows.map Grid.ofRows
private theorem box36647_6_gram253_run0_eq : (box36647_6_gram239_right.bind (run row36647Orientation.signs 1 0xa964)) = box36647_6_gram253_run0 := by decide +kernel

private theorem box36647_6_gram253_run : box36647_6_gram239_right.bind (run row36647Orientation.signs 1 0xa964) = box36647_6_gram253_run0 :=
  box36647_6_gram253_run0_eq

private def box36647_6_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram253_run0 0 0 4 5 (31870477412518) false).map Grid.toRows)
private def box36647_6_gram253_left : Option (Grid 11) := box36647_6_gram253_leftRows.map Grid.ofRows
private theorem box36647_6_gram253_left_eq : splitChild? row36647Orientation.signs box36647_6_gram253_run0 0 0 4 5 (31870477412518) false = box36647_6_gram253_left := by decide +kernel

private def box36647_6_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram253_run0 0 0 4 5 (31870477412518) true).map Grid.toRows)
private def box36647_6_gram253_right : Option (Grid 11) := box36647_6_gram253_rightRows.map Grid.ofRows
private theorem box36647_6_gram253_right_eq : splitChild? row36647Orientation.signs box36647_6_gram253_run0 0 0 4 5 (31870477412518) true = box36647_6_gram253_right := by decide +kernel

private def box36647_6_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram253_left.bind (run row36647Orientation.signs 8 0x52646452425121a6426561949154615242a6a4659564a451))).map Grid.toRows)
private def box36647_6_gram254_run0 : Option (Grid 11) := box36647_6_gram254_run0Rows.map Grid.ofRows
private theorem box36647_6_gram254_run0_eq : (box36647_6_gram253_left.bind (run row36647Orientation.signs 8 0x52646452425121a6426561949154615242a6a4659564a451)) = box36647_6_gram254_run0 := by decide +kernel

private def box36647_6_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram254_run0.bind (run row36647Orientation.signs 4 0x52646452425121a6))).map Grid.toRows)
private def box36647_6_gram254_run8 : Option (Grid 11) := box36647_6_gram254_run8Rows.map Grid.ofRows
private theorem box36647_6_gram254_run8_eq : (box36647_6_gram254_run0.bind (run row36647Orientation.signs 4 0x52646452425121a6)) = box36647_6_gram254_run8 := by decide +kernel

private theorem box36647_6_gram254_run : box36647_6_gram253_left.bind (run row36647Orientation.signs 12 0x52646452425121a6426561949154615242a6a4659564a451) = box36647_6_gram254_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x52646452425121a6426561949154615242a6a4659564a451 box36647_6_gram254_run0_eq (box36647_6_gram254_run8_eq)

def box36647_6_gram254 : Tree 11 := .close 12 0x52646452425121a6426561949154615242a6a4659564a451
private theorem box36647_6_gram254_checked : box36647_6_gram254.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram253_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram254_run (by decide +kernel)

private def box36647_6_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram253_right.bind (run row36647Orientation.signs 8 0x5264645242514265429692a1a961615221a66194915461529564))).map Grid.toRows)
private def box36647_6_gram255_run0 : Option (Grid 11) := box36647_6_gram255_run0Rows.map Grid.ofRows
private theorem box36647_6_gram255_run0_eq : (box36647_6_gram253_right.bind (run row36647Orientation.signs 8 0x5264645242514265429692a1a961615221a66194915461529564)) = box36647_6_gram255_run0 := by decide +kernel

private def box36647_6_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram255_run0.bind (run row36647Orientation.signs 5 0x52646452425142654296))).map Grid.toRows)
private def box36647_6_gram255_run8 : Option (Grid 11) := box36647_6_gram255_run8Rows.map Grid.ofRows
private theorem box36647_6_gram255_run8_eq : (box36647_6_gram255_run0.bind (run row36647Orientation.signs 5 0x52646452425142654296)) = box36647_6_gram255_run8 := by decide +kernel

private theorem box36647_6_gram255_run : box36647_6_gram253_right.bind (run row36647Orientation.signs 13 0x5264645242514265429692a1a961615221a66194915461529564) = box36647_6_gram255_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x5264645242514265429692a1a961615221a66194915461529564 box36647_6_gram255_run0_eq (box36647_6_gram255_run8_eq)

def box36647_6_gram255 : Tree 11 := .close 13 0x5264645242514265429692a1a961615221a66194915461529564
private theorem box36647_6_gram255_checked : box36647_6_gram255.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram253_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram255_run (by decide +kernel)

def box36647_6_gram253 : Tree 11 := .split 1 0xa964 4 5 (31870477412518) box36647_6_gram254 box36647_6_gram255
private theorem box36647_6_gram253_checked : box36647_6_gram253.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram239_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram253_run box36647_6_gram253_left_eq box36647_6_gram253_right_eq box36647_6_gram254_checked box36647_6_gram255_checked

def box36647_6_gram239 : Tree 11 := .split 0 0x0 4 6 (-171787356780043) box36647_6_gram240 box36647_6_gram253
theorem box36647_6_gram239_checked : box36647_6_gram239.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram217_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram239_run box36647_6_gram239_left_eq box36647_6_gram239_right_eq box36647_6_gram240_checked box36647_6_gram253_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
