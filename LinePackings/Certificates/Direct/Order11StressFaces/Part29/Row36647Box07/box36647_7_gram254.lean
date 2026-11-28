module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_7_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram253_left.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
private def box36647_7_gram254_run0 : Option (Grid 11) := box36647_7_gram254_run0Rows.map Grid.ofRows
private theorem box36647_7_gram254_run0_eq : (box36647_7_gram253_left.bind (run row36647Orientation.signs 1 0xa451)) = box36647_7_gram254_run0 := by decide +kernel

private theorem box36647_7_gram254_run : box36647_7_gram253_left.bind (run row36647Orientation.signs 1 0xa451) = box36647_7_gram254_run0 :=
  box36647_7_gram254_run0_eq

private def box36647_7_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram254_run0 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram254_left : Option (Grid 11) := box36647_7_gram254_leftRows.map Grid.ofRows
private theorem box36647_7_gram254_left_eq : splitChild? row36647Orientation.signs box36647_7_gram254_run0 0 0 4 6 (-172313925735363) false = box36647_7_gram254_left := by decide +kernel

private def box36647_7_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram254_run0 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram254_right : Option (Grid 11) := box36647_7_gram254_rightRows.map Grid.ofRows
private theorem box36647_7_gram254_right_eq : splitChild? row36647Orientation.signs box36647_7_gram254_run0 0 0 4 6 (-172313925735363) true = box36647_7_gram254_right := by decide +kernel

private def box36647_7_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram254_left.bind (run row36647Orientation.signs 2 0x82a68694))).map Grid.toRows)
private def box36647_7_gram255_run0 : Option (Grid 11) := box36647_7_gram255_run0Rows.map Grid.ofRows
private theorem box36647_7_gram255_run0_eq : (box36647_7_gram254_left.bind (run row36647Orientation.signs 2 0x82a68694)) = box36647_7_gram255_run0 := by decide +kernel

private theorem box36647_7_gram255_run : box36647_7_gram254_left.bind (run row36647Orientation.signs 2 0x82a68694) = box36647_7_gram255_run0 :=
  box36647_7_gram255_run0_eq

private def box36647_7_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram255_run0 0 0 5 6 (159642561373885) false).map Grid.toRows)
private def box36647_7_gram255_left : Option (Grid 11) := box36647_7_gram255_leftRows.map Grid.ofRows
private theorem box36647_7_gram255_left_eq : splitChild? row36647Orientation.signs box36647_7_gram255_run0 0 0 5 6 (159642561373885) false = box36647_7_gram255_left := by decide +kernel

private def box36647_7_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram255_run0 0 0 5 6 (159642561373885) true).map Grid.toRows)
private def box36647_7_gram255_right : Option (Grid 11) := box36647_7_gram255_rightRows.map Grid.ofRows
private theorem box36647_7_gram255_right_eq : splitChild? row36647Orientation.signs box36647_7_gram255_run0 0 0 5 6 (159642561373885) true = box36647_7_gram255_right := by decide +kernel

private def box36647_7_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram255_left.bind (run row36647Orientation.signs 3 0x42a5a465a265))).map Grid.toRows)
private def box36647_7_gram256_run0 : Option (Grid 11) := box36647_7_gram256_run0Rows.map Grid.ofRows
private theorem box36647_7_gram256_run0_eq : (box36647_7_gram255_left.bind (run row36647Orientation.signs 3 0x42a5a465a265)) = box36647_7_gram256_run0 := by decide +kernel

private theorem box36647_7_gram256_run : box36647_7_gram255_left.bind (run row36647Orientation.signs 3 0x42a5a465a265) = box36647_7_gram256_run0 :=
  box36647_7_gram256_run0_eq

private def box36647_7_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram256_run0 0 0 4 5 (7586189036170) false).map Grid.toRows)
private def box36647_7_gram256_left : Option (Grid 11) := box36647_7_gram256_leftRows.map Grid.ofRows
private theorem box36647_7_gram256_left_eq : splitChild? row36647Orientation.signs box36647_7_gram256_run0 0 0 4 5 (7586189036170) false = box36647_7_gram256_left := by decide +kernel

private def box36647_7_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram256_run0 0 0 4 5 (7586189036170) true).map Grid.toRows)
private def box36647_7_gram256_right : Option (Grid 11) := box36647_7_gram256_rightRows.map Grid.ofRows
private theorem box36647_7_gram256_right_eq : splitChild? row36647Orientation.signs box36647_7_gram256_run0 0 0 4 5 (7586189036170) true = box36647_7_gram256_right := by decide +kernel

private def box36647_7_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram256_left.bind (run row36647Orientation.signs 8 0x6085806586a45084805485a2a48250628652605240528542821085a6508680658654825481548542821085a680658654815485a686a421545062a465426560525041))).map Grid.toRows)
private def box36647_7_gram257_run0 : Option (Grid 11) := box36647_7_gram257_run0Rows.map Grid.ofRows
private theorem box36647_7_gram257_run0_eq : (box36647_7_gram256_left.bind (run row36647Orientation.signs 8 0x6085806586a45084805485a2a48250628652605240528542821085a6508680658654825481548542821085a680658654815485a686a421545062a465426560525041)) = box36647_7_gram257_run0 := by decide +kernel

private def box36647_7_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram257_run0.bind (run row36647Orientation.signs 8 0x6085806586a45084805485a2a48250628652605240528542821085a6508680658654825481548542821085a6806586548154))).map Grid.toRows)
private def box36647_7_gram257_run8 : Option (Grid 11) := box36647_7_gram257_run8Rows.map Grid.ofRows
private theorem box36647_7_gram257_run8_eq : (box36647_7_gram257_run0.bind (run row36647Orientation.signs 8 0x6085806586a45084805485a2a48250628652605240528542821085a6508680658654825481548542821085a6806586548154)) = box36647_7_gram257_run8 := by decide +kernel

private def box36647_7_gram257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram257_run8.bind (run row36647Orientation.signs 8 0x6085806586a45084805485a2a48250628652605240528542821085a6508680658654))).map Grid.toRows)
private def box36647_7_gram257_run16 : Option (Grid 11) := box36647_7_gram257_run16Rows.map Grid.ofRows
private theorem box36647_7_gram257_run16_eq : (box36647_7_gram257_run8.bind (run row36647Orientation.signs 8 0x6085806586a45084805485a2a48250628652605240528542821085a6508680658654)) = box36647_7_gram257_run16 := by decide +kernel

private def box36647_7_gram257_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram257_run16.bind (run row36647Orientation.signs 8 0x6085806586a45084805485a2a48250628652))).map Grid.toRows)
private def box36647_7_gram257_run24 : Option (Grid 11) := box36647_7_gram257_run24Rows.map Grid.ofRows
private theorem box36647_7_gram257_run24_eq : (box36647_7_gram257_run16.bind (run row36647Orientation.signs 8 0x6085806586a45084805485a2a48250628652)) = box36647_7_gram257_run24 := by decide +kernel

private def box36647_7_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram257_run24.bind (run row36647Orientation.signs 1 0x6085))).map Grid.toRows)
private def box36647_7_gram257_run32 : Option (Grid 11) := box36647_7_gram257_run32Rows.map Grid.ofRows
private theorem box36647_7_gram257_run32_eq : (box36647_7_gram257_run24.bind (run row36647Orientation.signs 1 0x6085)) = box36647_7_gram257_run32 := by decide +kernel

private theorem box36647_7_gram257_run : box36647_7_gram256_left.bind (run row36647Orientation.signs 33 0x6085806586a45084805485a2a48250628652605240528542821085a6508680658654825481548542821085a680658654815485a686a421545062a465426560525041) = box36647_7_gram257_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x6085806586a45084805485a2a48250628652605240528542821085a6508680658654825481548542821085a680658654815485a686a421545062a465426560525041 box36647_7_gram257_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x6085806586a45084805485a2a48250628652605240528542821085a6508680658654825481548542821085a6806586548154 box36647_7_gram257_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x6085806586a45084805485a2a48250628652605240528542821085a6508680658654 box36647_7_gram257_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x6085806586a45084805485a2a48250628652 box36647_7_gram257_run24_eq (box36647_7_gram257_run32_eq))))

def box36647_7_gram257 : Tree 11 := .close 33 0x6085806586a45084805485a2a48250628652605240528542821085a6508680658654825481548542821085a680658654815485a686a421545062a465426560525041
private theorem box36647_7_gram257_checked : box36647_7_gram257.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram256_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram257_run (by decide +kernel)

private def box36647_7_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram256_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686a4915460524051a46542659564506260525041))).map Grid.toRows)
private def box36647_7_gram258_run0 : Option (Grid 11) := box36647_7_gram258_run0Rows.map Grid.ofRows
private theorem box36647_7_gram258_run0_eq : (box36647_7_gram256_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686a4915460524051a46542659564506260525041)) = box36647_7_gram258_run0 := by decide +kernel

private def box36647_7_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram258_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686a49154))).map Grid.toRows)
private def box36647_7_gram258_run8 : Option (Grid 11) := box36647_7_gram258_run8Rows.map Grid.ofRows
private theorem box36647_7_gram258_run8_eq : (box36647_7_gram258_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686a49154)) = box36647_7_gram258_run8 := by decide +kernel

private def box36647_7_gram258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram258_run8.bind (run row36647Orientation.signs 3 0x85a6865485a6))).map Grid.toRows)
private def box36647_7_gram258_run16 : Option (Grid 11) := box36647_7_gram258_run16Rows.map Grid.ofRows
private theorem box36647_7_gram258_run16_eq : (box36647_7_gram258_run8.bind (run row36647Orientation.signs 3 0x85a6865485a6)) = box36647_7_gram258_run16 := by decide +kernel

private theorem box36647_7_gram258_run : box36647_7_gram256_right.bind (run row36647Orientation.signs 19 0x85a6865485a6865485a6865485a6865485a686a4915460524051a46542659564506260525041) = box36647_7_gram258_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x85a6865485a6865485a6865485a6865485a686a4915460524051a46542659564506260525041 box36647_7_gram258_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x85a6865485a6865485a6865485a6865485a686a49154 box36647_7_gram258_run8_eq (box36647_7_gram258_run16_eq))

private def box36647_7_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram258_run16 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram258_left : Option (Grid 11) := box36647_7_gram258_leftRows.map Grid.ofRows
private theorem box36647_7_gram258_left_eq : splitChild? row36647Orientation.signs box36647_7_gram258_run16 0 0 4 6 (-184985290096839) false = box36647_7_gram258_left := by decide +kernel

private def box36647_7_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram258_run16 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram258_right : Option (Grid 11) := box36647_7_gram258_rightRows.map Grid.ofRows
private theorem box36647_7_gram258_right_eq : splitChild? row36647Orientation.signs box36647_7_gram258_run16 0 0 4 6 (-184985290096839) true = box36647_7_gram258_right := by decide +kernel

private def box36647_7_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram258_left.bind (run row36647Orientation.signs 8 0x5084504240818120821082a985a681a6a986216561949854865491548054425185a621a680658694619495648654))).map Grid.toRows)
private def box36647_7_gram259_run0 : Option (Grid 11) := box36647_7_gram259_run0Rows.map Grid.ofRows
private theorem box36647_7_gram259_run0_eq : (box36647_7_gram258_left.bind (run row36647Orientation.signs 8 0x5084504240818120821082a985a681a6a986216561949854865491548054425185a621a680658694619495648654)) = box36647_7_gram259_run0 := by decide +kernel

private def box36647_7_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram259_run0.bind (run row36647Orientation.signs 8 0x5084504240818120821082a985a681a6a986216561949854865491548054))).map Grid.toRows)
private def box36647_7_gram259_run8 : Option (Grid 11) := box36647_7_gram259_run8Rows.map Grid.ofRows
private theorem box36647_7_gram259_run8_eq : (box36647_7_gram259_run0.bind (run row36647Orientation.signs 8 0x5084504240818120821082a985a681a6a986216561949854865491548054)) = box36647_7_gram259_run8 := by decide +kernel

private def box36647_7_gram259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram259_run8.bind (run row36647Orientation.signs 7 0x5084504240818120821082a985a6))).map Grid.toRows)
private def box36647_7_gram259_run16 : Option (Grid 11) := box36647_7_gram259_run16Rows.map Grid.ofRows
private theorem box36647_7_gram259_run16_eq : (box36647_7_gram259_run8.bind (run row36647Orientation.signs 7 0x5084504240818120821082a985a6)) = box36647_7_gram259_run16 := by decide +kernel

private theorem box36647_7_gram259_run : box36647_7_gram258_left.bind (run row36647Orientation.signs 23 0x5084504240818120821082a985a681a6a986216561949854865491548054425185a621a680658694619495648654) = box36647_7_gram259_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x5084504240818120821082a985a681a6a986216561949854865491548054425185a621a680658694619495648654 box36647_7_gram259_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x5084504240818120821082a985a681a6a986216561949854865491548054 box36647_7_gram259_run8_eq (box36647_7_gram259_run16_eq))

def box36647_7_gram259 : Tree 11 := .close 23 0x5084504240818120821082a985a681a6a986216561949854865491548054425185a621a680658694619495648654
private theorem box36647_7_gram259_checked : box36647_7_gram259.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram258_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram259_run (by decide +kernel)

private def box36647_7_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram258_right.bind (run row36647Orientation.signs 8 0x1052504240818120821081a6806582546052506185a66194865491546152425185a621a64265619495648654))).map Grid.toRows)
private def box36647_7_gram260_run0 : Option (Grid 11) := box36647_7_gram260_run0Rows.map Grid.ofRows
private theorem box36647_7_gram260_run0_eq : (box36647_7_gram258_right.bind (run row36647Orientation.signs 8 0x1052504240818120821081a6806582546052506185a66194865491546152425185a621a64265619495648654)) = box36647_7_gram260_run0 := by decide +kernel

private def box36647_7_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram260_run0.bind (run row36647Orientation.signs 8 0x1052504240818120821081a6806582546052506185a6619486549154))).map Grid.toRows)
private def box36647_7_gram260_run8 : Option (Grid 11) := box36647_7_gram260_run8Rows.map Grid.ofRows
private theorem box36647_7_gram260_run8_eq : (box36647_7_gram260_run0.bind (run row36647Orientation.signs 8 0x1052504240818120821081a6806582546052506185a6619486549154)) = box36647_7_gram260_run8 := by decide +kernel

private def box36647_7_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram260_run8.bind (run row36647Orientation.signs 6 0x1052504240818120821081a6))).map Grid.toRows)
private def box36647_7_gram260_run16 : Option (Grid 11) := box36647_7_gram260_run16Rows.map Grid.ofRows
private theorem box36647_7_gram260_run16_eq : (box36647_7_gram260_run8.bind (run row36647Orientation.signs 6 0x1052504240818120821081a6)) = box36647_7_gram260_run16 := by decide +kernel

private theorem box36647_7_gram260_run : box36647_7_gram258_right.bind (run row36647Orientation.signs 22 0x1052504240818120821081a6806582546052506185a66194865491546152425185a621a64265619495648654) = box36647_7_gram260_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x1052504240818120821081a6806582546052506185a66194865491546152425185a621a64265619495648654 box36647_7_gram260_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x1052504240818120821081a6806582546052506185a6619486549154 box36647_7_gram260_run8_eq (box36647_7_gram260_run16_eq))

def box36647_7_gram260 : Tree 11 := .close 22 0x1052504240818120821081a6806582546052506185a66194865491546152425185a621a64265619495648654
private theorem box36647_7_gram260_checked : box36647_7_gram260.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram258_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram260_run (by decide +kernel)

def box36647_7_gram258 : Tree 11 := .split 19 0x85a6865485a6865485a6865485a6865485a686a4915460524051a46542659564506260525041 4 6 (-184985290096839) box36647_7_gram259 box36647_7_gram260
private theorem box36647_7_gram258_checked : box36647_7_gram258.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram256_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram258_run box36647_7_gram258_left_eq box36647_7_gram258_right_eq box36647_7_gram259_checked box36647_7_gram260_checked

def box36647_7_gram256 : Tree 11 := .split 3 0x42a5a465a265 4 5 (7586189036170) box36647_7_gram257 box36647_7_gram258
private theorem box36647_7_gram256_checked : box36647_7_gram256.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram255_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram256_run box36647_7_gram256_left_eq box36647_7_gram256_right_eq box36647_7_gram257_checked box36647_7_gram258_checked

private def box36647_7_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram255_right.bind (run row36647Orientation.signs 3 0x42a621a5a265))).map Grid.toRows)
private def box36647_7_gram261_run0 : Option (Grid 11) := box36647_7_gram261_run0Rows.map Grid.ofRows
private theorem box36647_7_gram261_run0_eq : (box36647_7_gram255_right.bind (run row36647Orientation.signs 3 0x42a621a5a265)) = box36647_7_gram261_run0 := by decide +kernel

private theorem box36647_7_gram261_run : box36647_7_gram255_right.bind (run row36647Orientation.signs 3 0x42a621a5a265) = box36647_7_gram261_run0 :=
  box36647_7_gram261_run0_eq

private def box36647_7_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram261_run0 0 0 4 5 (7586189036170) false).map Grid.toRows)
private def box36647_7_gram261_left : Option (Grid 11) := box36647_7_gram261_leftRows.map Grid.ofRows
private theorem box36647_7_gram261_left_eq : splitChild? row36647Orientation.signs box36647_7_gram261_run0 0 0 4 5 (7586189036170) false = box36647_7_gram261_left := by decide +kernel

private def box36647_7_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram261_run0 0 0 4 5 (7586189036170) true).map Grid.toRows)
private def box36647_7_gram261_right : Option (Grid 11) := box36647_7_gram261_rightRows.map Grid.ofRows
private theorem box36647_7_gram261_right_eq : splitChild? row36647Orientation.signs box36647_7_gram261_run0 0 0 4 5 (7586189036170) true = box36647_7_gram261_right := by decide +kernel

private def box36647_7_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram261_left.bind (run row36647Orientation.signs 8 0xa482821042a8429642858254815492a885a692a6a98686a598548542821085a6865481548054405185a6865485a68065865485a686a4a46542659564506260525041))).map Grid.toRows)
private def box36647_7_gram262_run0 : Option (Grid 11) := box36647_7_gram262_run0Rows.map Grid.ofRows
private theorem box36647_7_gram262_run0_eq : (box36647_7_gram261_left.bind (run row36647Orientation.signs 8 0xa482821042a8429642858254815492a885a692a6a98686a598548542821085a6865481548054405185a6865485a68065865485a686a4a46542659564506260525041)) = box36647_7_gram262_run0 := by decide +kernel

private def box36647_7_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram262_run0.bind (run row36647Orientation.signs 8 0xa482821042a8429642858254815492a885a692a6a98686a598548542821085a6865481548054405185a6865485a680658654))).map Grid.toRows)
private def box36647_7_gram262_run8 : Option (Grid 11) := box36647_7_gram262_run8Rows.map Grid.ofRows
private theorem box36647_7_gram262_run8_eq : (box36647_7_gram262_run0.bind (run row36647Orientation.signs 8 0xa482821042a8429642858254815492a885a692a6a98686a598548542821085a6865481548054405185a6865485a680658654)) = box36647_7_gram262_run8 := by decide +kernel

private def box36647_7_gram262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram262_run8.bind (run row36647Orientation.signs 8 0xa482821042a8429642858254815492a885a692a6a98686a598548542821085a68654))).map Grid.toRows)
private def box36647_7_gram262_run16 : Option (Grid 11) := box36647_7_gram262_run16Rows.map Grid.ofRows
private theorem box36647_7_gram262_run16_eq : (box36647_7_gram262_run8.bind (run row36647Orientation.signs 8 0xa482821042a8429642858254815492a885a692a6a98686a598548542821085a68654)) = box36647_7_gram262_run16 := by decide +kernel

private def box36647_7_gram262_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram262_run16.bind (run row36647Orientation.signs 8 0xa482821042a8429642858254815492a885a6))).map Grid.toRows)
private def box36647_7_gram262_run24 : Option (Grid 11) := box36647_7_gram262_run24Rows.map Grid.ofRows
private theorem box36647_7_gram262_run24_eq : (box36647_7_gram262_run16.bind (run row36647Orientation.signs 8 0xa482821042a8429642858254815492a885a6)) = box36647_7_gram262_run24 := by decide +kernel

private def box36647_7_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram262_run24.bind (run row36647Orientation.signs 1 0xa482))).map Grid.toRows)
private def box36647_7_gram262_run32 : Option (Grid 11) := box36647_7_gram262_run32Rows.map Grid.ofRows
private theorem box36647_7_gram262_run32_eq : (box36647_7_gram262_run24.bind (run row36647Orientation.signs 1 0xa482)) = box36647_7_gram262_run32 := by decide +kernel

private theorem box36647_7_gram262_run : box36647_7_gram261_left.bind (run row36647Orientation.signs 33 0xa482821042a8429642858254815492a885a692a6a98686a598548542821085a6865481548054405185a6865485a68065865485a686a4a46542659564506260525041) = box36647_7_gram262_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0xa482821042a8429642858254815492a885a692a6a98686a598548542821085a6865481548054405185a6865485a68065865485a686a4a46542659564506260525041 box36647_7_gram262_run0_eq (run_from_eq row36647Orientation.signs 8 17 0xa482821042a8429642858254815492a885a692a6a98686a598548542821085a6865481548054405185a6865485a680658654 box36647_7_gram262_run8_eq (run_from_eq row36647Orientation.signs 8 9 0xa482821042a8429642858254815492a885a692a6a98686a598548542821085a68654 box36647_7_gram262_run16_eq (run_from_eq row36647Orientation.signs 8 1 0xa482821042a8429642858254815492a885a6 box36647_7_gram262_run24_eq (box36647_7_gram262_run32_eq))))

def box36647_7_gram262 : Tree 11 := .close 33 0xa482821042a8429642858254815492a885a692a6a98686a598548542821085a6865481548054405185a6865485a68065865485a686a4a46542659564506260525041
private theorem box36647_7_gram262_checked : box36647_7_gram262.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram261_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram262_run (by decide +kernel)

private def box36647_7_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram261_right.bind (run row36647Orientation.signs 7 0x405186a55062605285a686a585a6))).map Grid.toRows)
private def box36647_7_gram263_run0 : Option (Grid 11) := box36647_7_gram263_run0Rows.map Grid.ofRows
private theorem box36647_7_gram263_run0_eq : (box36647_7_gram261_right.bind (run row36647Orientation.signs 7 0x405186a55062605285a686a585a6)) = box36647_7_gram263_run0 := by decide +kernel

private theorem box36647_7_gram263_run : box36647_7_gram261_right.bind (run row36647Orientation.signs 7 0x405186a55062605285a686a585a6) = box36647_7_gram263_run0 :=
  box36647_7_gram263_run0_eq

private def box36647_7_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram263_run0 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram263_left : Option (Grid 11) := box36647_7_gram263_leftRows.map Grid.ofRows
private theorem box36647_7_gram263_left_eq : splitChild? row36647Orientation.signs box36647_7_gram263_run0 0 0 4 6 (-184985290096839) false = box36647_7_gram263_left := by decide +kernel

private def box36647_7_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram263_run0 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram263_right : Option (Grid 11) := box36647_7_gram263_rightRows.map Grid.ofRows
private theorem box36647_7_gram263_right_eq : splitChild? row36647Orientation.signs box36647_7_gram263_run0 0 0 4 6 (-184985290096839) true = box36647_7_gram263_right := by decide +kernel

private def box36647_7_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram263_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6405186545062605285a6867250618041823082a981a686a56194a9649854915485a6a465869495646154))).map Grid.toRows)
private def box36647_7_gram264_run0 : Option (Grid 11) := box36647_7_gram264_run0Rows.map Grid.ofRows
private theorem box36647_7_gram264_run0_eq : (box36647_7_gram263_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6405186545062605285a6867250618041823082a981a686a56194a9649854915485a6a465869495646154)) = box36647_7_gram264_run0 := by decide +kernel

private def box36647_7_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram264_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6405186545062605285a6867250618041823082a981a686a56194))).map Grid.toRows)
private def box36647_7_gram264_run8 : Option (Grid 11) := box36647_7_gram264_run8Rows.map Grid.ofRows
private theorem box36647_7_gram264_run8_eq : (box36647_7_gram264_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6405186545062605285a6867250618041823082a981a686a56194)) = box36647_7_gram264_run8 := by decide +kernel

private def box36647_7_gram264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram264_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6405186545062605285a6))).map Grid.toRows)
private def box36647_7_gram264_run16 : Option (Grid 11) := box36647_7_gram264_run16Rows.map Grid.ofRows
private theorem box36647_7_gram264_run16_eq : (box36647_7_gram264_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6405186545062605285a6)) = box36647_7_gram264_run16 := by decide +kernel

private def box36647_7_gram264_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram264_run16.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654))).map Grid.toRows)
private def box36647_7_gram264_run24 : Option (Grid 11) := box36647_7_gram264_run24Rows.map Grid.ofRows
private theorem box36647_7_gram264_run24_eq : (box36647_7_gram264_run16.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654)) = box36647_7_gram264_run24 := by decide +kernel

private theorem box36647_7_gram264_run : box36647_7_gram263_left.bind (run row36647Orientation.signs 30 0x85a6865485a6865485a6865485a6865485a6405186545062605285a6867250618041823082a981a686a56194a9649854915485a6a465869495646154) = box36647_7_gram264_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x85a6865485a6865485a6865485a6865485a6405186545062605285a6867250618041823082a981a686a56194a9649854915485a6a465869495646154 box36647_7_gram264_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x85a6865485a6865485a6865485a6865485a6405186545062605285a6867250618041823082a981a686a56194 box36647_7_gram264_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x85a6865485a6865485a6865485a6865485a6405186545062605285a6 box36647_7_gram264_run16_eq (box36647_7_gram264_run24_eq)))

private def box36647_7_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram264_run24 0 0 5 6 (165978243554623) false).map Grid.toRows)
private def box36647_7_gram264_left : Option (Grid 11) := box36647_7_gram264_leftRows.map Grid.ofRows
private theorem box36647_7_gram264_left_eq : splitChild? row36647Orientation.signs box36647_7_gram264_run24 0 0 5 6 (165978243554623) false = box36647_7_gram264_left := by decide +kernel

private def box36647_7_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram264_run24 0 0 5 6 (165978243554623) true).map Grid.toRows)
private def box36647_7_gram264_right : Option (Grid 11) := box36647_7_gram264_rightRows.map Grid.ofRows
private theorem box36647_7_gram264_right_eq : splitChild? row36647Orientation.signs box36647_7_gram264_run24 0 0 5 6 (165978243554623) true = box36647_7_gram264_right := by decide +kernel

private def box36647_7_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram264_left.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a9a986a26542652165985486548054506260525061))).map Grid.toRows)
private def box36647_7_gram265_run0 : Option (Grid 11) := box36647_7_gram265_run0Rows.map Grid.ofRows
private theorem box36647_7_gram265_run0_eq : (box36647_7_gram264_left.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a9a986a26542652165985486548054506260525061)) = box36647_7_gram265_run0 := by decide +kernel

private def box36647_7_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram265_run0.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a9a986a265))).map Grid.toRows)
private def box36647_7_gram265_run8 : Option (Grid 11) := box36647_7_gram265_run8Rows.map Grid.ofRows
private theorem box36647_7_gram265_run8_eq : (box36647_7_gram265_run0.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a9a986a265)) = box36647_7_gram265_run8 := by decide +kernel

private def box36647_7_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram265_run8.bind (run row36647Orientation.signs 2 0x80545042))).map Grid.toRows)
private def box36647_7_gram265_run16 : Option (Grid 11) := box36647_7_gram265_run16Rows.map Grid.ofRows
private theorem box36647_7_gram265_run16_eq : (box36647_7_gram265_run8.bind (run row36647Orientation.signs 2 0x80545042)) = box36647_7_gram265_run16 := by decide +kernel

private theorem box36647_7_gram265_run : box36647_7_gram264_left.bind (run row36647Orientation.signs 18 0x805450424081405185418120821082a9a986a26542652165985486548054506260525061) = box36647_7_gram265_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x805450424081405185418120821082a9a986a26542652165985486548054506260525061 box36647_7_gram265_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x805450424081405185418120821082a9a986a265 box36647_7_gram265_run8_eq (box36647_7_gram265_run16_eq))

def box36647_7_gram265 : Tree 11 := .close 18 0x805450424081405185418120821082a9a986a26542652165985486548054506260525061
private theorem box36647_7_gram265_checked : box36647_7_gram265.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram264_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram265_run (by decide +kernel)

private def box36647_7_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram264_right.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a921a69276a265426598548054506276526052))).map Grid.toRows)
private def box36647_7_gram266_run0 : Option (Grid 11) := box36647_7_gram266_run0Rows.map Grid.ofRows
private theorem box36647_7_gram266_run0_eq : (box36647_7_gram264_right.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a921a69276a265426598548054506276526052)) = box36647_7_gram266_run0 := by decide +kernel

private def box36647_7_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram266_run0.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a921a6))).map Grid.toRows)
private def box36647_7_gram266_run8 : Option (Grid 11) := box36647_7_gram266_run8Rows.map Grid.ofRows
private theorem box36647_7_gram266_run8_eq : (box36647_7_gram266_run0.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a921a6)) = box36647_7_gram266_run8 := by decide +kernel

private def box36647_7_gram266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram266_run8.bind (run row36647Orientation.signs 1 0x8054))).map Grid.toRows)
private def box36647_7_gram266_run16 : Option (Grid 11) := box36647_7_gram266_run16Rows.map Grid.ofRows
private theorem box36647_7_gram266_run16_eq : (box36647_7_gram266_run8.bind (run row36647Orientation.signs 1 0x8054)) = box36647_7_gram266_run16 := by decide +kernel

private theorem box36647_7_gram266_run : box36647_7_gram264_right.bind (run row36647Orientation.signs 17 0x805450424081405185418120821082a921a69276a265426598548054506276526052) = box36647_7_gram266_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x805450424081405185418120821082a921a69276a265426598548054506276526052 box36647_7_gram266_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x805450424081405185418120821082a921a6 box36647_7_gram266_run8_eq (box36647_7_gram266_run16_eq))

def box36647_7_gram266 : Tree 11 := .close 17 0x805450424081405185418120821082a921a69276a265426598548054506276526052
private theorem box36647_7_gram266_checked : box36647_7_gram266.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram264_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram266_run (by decide +kernel)

def box36647_7_gram264 : Tree 11 := .split 30 0x85a6865485a6865485a6865485a6865485a6405186545062605285a6867250618041823082a981a686a56194a9649854915485a6a465869495646154 5 6 (165978243554623) box36647_7_gram265 box36647_7_gram266
private theorem box36647_7_gram264_checked : box36647_7_gram264.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram263_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram264_run box36647_7_gram264_left_eq box36647_7_gram264_right_eq box36647_7_gram265_checked box36647_7_gram266_checked

private def box36647_7_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram263_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654405185a6865485a68654506285a6865485a6806586546052506185a66152216586a46194a96491544251a4659564))).map Grid.toRows)
private def box36647_7_gram267_run0 : Option (Grid 11) := box36647_7_gram267_run0Rows.map Grid.ofRows
private theorem box36647_7_gram267_run0_eq : (box36647_7_gram263_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654405185a6865485a68654506285a6865485a6806586546052506185a66152216586a46194a96491544251a4659564)) = box36647_7_gram267_run0 := by decide +kernel

private def box36647_7_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram267_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654405185a6865485a68654506285a6865485a6806586546052506185a66152))).map Grid.toRows)
private def box36647_7_gram267_run8 : Option (Grid 11) := box36647_7_gram267_run8Rows.map Grid.ofRows
private theorem box36647_7_gram267_run8_eq : (box36647_7_gram267_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654405185a6865485a68654506285a6865485a6806586546052506185a66152)) = box36647_7_gram267_run8 := by decide +kernel

private def box36647_7_gram267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram267_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654405185a6865485a68654506285a6))).map Grid.toRows)
private def box36647_7_gram267_run16 : Option (Grid 11) := box36647_7_gram267_run16Rows.map Grid.ofRows
private theorem box36647_7_gram267_run16_eq : (box36647_7_gram267_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654405185a6865485a68654506285a6)) = box36647_7_gram267_run16 := by decide +kernel

private def box36647_7_gram267_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram267_run16.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_7_gram267_run24 : Option (Grid 11) := box36647_7_gram267_run24Rows.map Grid.ofRows
private theorem box36647_7_gram267_run24_eq : (box36647_7_gram267_run16.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6)) = box36647_7_gram267_run24 := by decide +kernel

private def box36647_7_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram267_run24.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_7_gram267_run32 : Option (Grid 11) := box36647_7_gram267_run32Rows.map Grid.ofRows
private theorem box36647_7_gram267_run32_eq : (box36647_7_gram267_run24.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_7_gram267_run32 := by decide +kernel

private theorem box36647_7_gram267_run : box36647_7_gram263_right.bind (run row36647Orientation.signs 33 0x85a6865485a6865485a6865485a6865485a68654405185a6865485a68654506285a6865485a6806586546052506185a66152216586a46194a96491544251a4659564) = box36647_7_gram267_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x85a6865485a6865485a6865485a6865485a68654405185a6865485a68654506285a6865485a6806586546052506185a66152216586a46194a96491544251a4659564 box36647_7_gram267_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x85a6865485a6865485a6865485a6865485a68654405185a6865485a68654506285a6865485a6806586546052506185a66152 box36647_7_gram267_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x85a6865485a6865485a6865485a6865485a68654405185a6865485a68654506285a6 box36647_7_gram267_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x85a6865485a6865485a6865485a6865485a6 box36647_7_gram267_run24_eq (box36647_7_gram267_run32_eq))))

private def box36647_7_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram267_run32 0 0 5 6 (165978243554623) false).map Grid.toRows)
private def box36647_7_gram267_left : Option (Grid 11) := box36647_7_gram267_leftRows.map Grid.ofRows
private theorem box36647_7_gram267_left_eq : splitChild? row36647Orientation.signs box36647_7_gram267_run32 0 0 5 6 (165978243554623) false = box36647_7_gram267_left := by decide +kernel

private def box36647_7_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram267_run32 0 0 5 6 (165978243554623) true).map Grid.toRows)
private def box36647_7_gram267_right : Option (Grid 11) := box36647_7_gram267_rightRows.map Grid.ofRows
private theorem box36647_7_gram267_right_eq : splitChild? row36647Orientation.signs box36647_7_gram267_run32 0 0 5 6 (165978243554623) true = box36647_7_gram267_right := by decide +kernel

private def box36647_7_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram267_left.bind (run row36647Orientation.signs 8 0x105440525042408150618120821082a9a9868195a265426580659564985486545062615260525061))).map Grid.toRows)
private def box36647_7_gram268_run0 : Option (Grid 11) := box36647_7_gram268_run0Rows.map Grid.ofRows
private theorem box36647_7_gram268_run0_eq : (box36647_7_gram267_left.bind (run row36647Orientation.signs 8 0x105440525042408150618120821082a9a9868195a265426580659564985486545062615260525061)) = box36647_7_gram268_run0 := by decide +kernel

private def box36647_7_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram268_run0.bind (run row36647Orientation.signs 8 0x105440525042408150618120821082a9a9868195a2654265))).map Grid.toRows)
private def box36647_7_gram268_run8 : Option (Grid 11) := box36647_7_gram268_run8Rows.map Grid.ofRows
private theorem box36647_7_gram268_run8_eq : (box36647_7_gram268_run0.bind (run row36647Orientation.signs 8 0x105440525042408150618120821082a9a9868195a2654265)) = box36647_7_gram268_run8 := by decide +kernel

private def box36647_7_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram268_run8.bind (run row36647Orientation.signs 4 0x1054405250424081))).map Grid.toRows)
private def box36647_7_gram268_run16 : Option (Grid 11) := box36647_7_gram268_run16Rows.map Grid.ofRows
private theorem box36647_7_gram268_run16_eq : (box36647_7_gram268_run8.bind (run row36647Orientation.signs 4 0x1054405250424081)) = box36647_7_gram268_run16 := by decide +kernel

private theorem box36647_7_gram268_run : box36647_7_gram267_left.bind (run row36647Orientation.signs 20 0x105440525042408150618120821082a9a9868195a265426580659564985486545062615260525061) = box36647_7_gram268_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x105440525042408150618120821082a9a9868195a265426580659564985486545062615260525061 box36647_7_gram268_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x105440525042408150618120821082a9a9868195a2654265 box36647_7_gram268_run8_eq (box36647_7_gram268_run16_eq))

def box36647_7_gram268 : Tree 11 := .close 20 0x105440525042408150618120821082a9a9868195a265426580659564985486545062615260525061
private theorem box36647_7_gram268_checked : box36647_7_gram268.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram267_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram268_run (by decide +kernel)

private def box36647_7_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram267_right.bind (run row36647Orientation.signs 8 0x1054504240818120821082a981a6a265426598548054506260525061))).map Grid.toRows)
private def box36647_7_gram269_run0 : Option (Grid 11) := box36647_7_gram269_run0Rows.map Grid.ofRows
private theorem box36647_7_gram269_run0_eq : (box36647_7_gram267_right.bind (run row36647Orientation.signs 8 0x1054504240818120821082a981a6a265426598548054506260525061)) = box36647_7_gram269_run0 := by decide +kernel

private def box36647_7_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram269_run0.bind (run row36647Orientation.signs 6 0x1054504240818120821082a9))).map Grid.toRows)
private def box36647_7_gram269_run8 : Option (Grid 11) := box36647_7_gram269_run8Rows.map Grid.ofRows
private theorem box36647_7_gram269_run8_eq : (box36647_7_gram269_run0.bind (run row36647Orientation.signs 6 0x1054504240818120821082a9)) = box36647_7_gram269_run8 := by decide +kernel

private theorem box36647_7_gram269_run : box36647_7_gram267_right.bind (run row36647Orientation.signs 14 0x1054504240818120821082a981a6a265426598548054506260525061) = box36647_7_gram269_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x1054504240818120821082a981a6a265426598548054506260525061 box36647_7_gram269_run0_eq (box36647_7_gram269_run8_eq)

def box36647_7_gram269 : Tree 11 := .close 14 0x1054504240818120821082a981a6a265426598548054506260525061
private theorem box36647_7_gram269_checked : box36647_7_gram269.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram267_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram269_run (by decide +kernel)

def box36647_7_gram267 : Tree 11 := .split 33 0x85a6865485a6865485a6865485a6865485a68654405185a6865485a68654506285a6865485a6806586546052506185a66152216586a46194a96491544251a4659564 5 6 (165978243554623) box36647_7_gram268 box36647_7_gram269
private theorem box36647_7_gram267_checked : box36647_7_gram267.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram263_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram267_run box36647_7_gram267_left_eq box36647_7_gram267_right_eq box36647_7_gram268_checked box36647_7_gram269_checked

def box36647_7_gram263 : Tree 11 := .split 7 0x405186a55062605285a686a585a6 4 6 (-184985290096839) box36647_7_gram264 box36647_7_gram267
private theorem box36647_7_gram263_checked : box36647_7_gram263.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram261_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram263_run box36647_7_gram263_left_eq box36647_7_gram263_right_eq box36647_7_gram264_checked box36647_7_gram267_checked

def box36647_7_gram261 : Tree 11 := .split 3 0x42a621a5a265 4 5 (7586189036170) box36647_7_gram262 box36647_7_gram263
private theorem box36647_7_gram261_checked : box36647_7_gram261.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram255_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram261_run box36647_7_gram261_left_eq box36647_7_gram261_right_eq box36647_7_gram262_checked box36647_7_gram263_checked

def box36647_7_gram255 : Tree 11 := .split 2 0x82a68694 5 6 (159642561373885) box36647_7_gram256 box36647_7_gram261
private theorem box36647_7_gram255_checked : box36647_7_gram255.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram254_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram255_run box36647_7_gram255_left_eq box36647_7_gram255_right_eq box36647_7_gram256_checked box36647_7_gram261_checked

private def box36647_7_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram254_right.bind (run row36647Orientation.signs 4 0x82a643a84296a465))).map Grid.toRows)
private def box36647_7_gram270_run0 : Option (Grid 11) := box36647_7_gram270_run0Rows.map Grid.ofRows
private theorem box36647_7_gram270_run0_eq : (box36647_7_gram254_right.bind (run row36647Orientation.signs 4 0x82a643a84296a465)) = box36647_7_gram270_run0 := by decide +kernel

private theorem box36647_7_gram270_run : box36647_7_gram254_right.bind (run row36647Orientation.signs 4 0x82a643a84296a465) = box36647_7_gram270_run0 :=
  box36647_7_gram270_run0_eq

private def box36647_7_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram270_run0 0 0 4 6 (-159642561373887) false).map Grid.toRows)
private def box36647_7_gram270_left : Option (Grid 11) := box36647_7_gram270_leftRows.map Grid.ofRows
private theorem box36647_7_gram270_left_eq : splitChild? row36647Orientation.signs box36647_7_gram270_run0 0 0 4 6 (-159642561373887) false = box36647_7_gram270_left := by decide +kernel

private def box36647_7_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram270_run0 0 0 4 6 (-159642561373887) true).map Grid.toRows)
private def box36647_7_gram270_right : Option (Grid 11) := box36647_7_gram270_rightRows.map Grid.ofRows
private theorem box36647_7_gram270_right_eq : splitChild? row36647Orientation.signs box36647_7_gram270_run0 0 0 4 6 (-159642561373887) true = box36647_7_gram270_right := by decide +kernel

private def box36647_7_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram270_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_7_gram271_run0 : Option (Grid 11) := box36647_7_gram271_run0Rows.map Grid.ofRows
private theorem box36647_7_gram271_run0_eq : (box36647_7_gram270_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_7_gram271_run0 := by decide +kernel

private theorem box36647_7_gram271_run : box36647_7_gram270_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_7_gram271_run0 :=
  box36647_7_gram271_run0_eq

private def box36647_7_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram271_run0 0 0 5 6 (159642561373885) false).map Grid.toRows)
private def box36647_7_gram271_left : Option (Grid 11) := box36647_7_gram271_leftRows.map Grid.ofRows
private theorem box36647_7_gram271_left_eq : splitChild? row36647Orientation.signs box36647_7_gram271_run0 0 0 5 6 (159642561373885) false = box36647_7_gram271_left := by decide +kernel

private def box36647_7_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram271_run0 0 0 5 6 (159642561373885) true).map Grid.toRows)
private def box36647_7_gram271_right : Option (Grid 11) := box36647_7_gram271_rightRows.map Grid.ofRows
private theorem box36647_7_gram271_right_eq : splitChild? row36647Orientation.signs box36647_7_gram271_run0 0 0 5 6 (159642561373885) true = box36647_7_gram271_right := by decide +kernel

private def box36647_7_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram271_left.bind (run row36647Orientation.signs 8 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654506260528542821085a650868065865460528542821085a681a680658654506260525061405185a6819491648654615285a692a682a6216586a46194a984a96492549154615221a5a465a26542659564))).map Grid.toRows)
private def box36647_7_gram272_run0 : Option (Grid 11) := box36647_7_gram272_run0Rows.map Grid.ofRows
private theorem box36647_7_gram272_run0_eq : (box36647_7_gram271_left.bind (run row36647Orientation.signs 8 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654506260528542821085a650868065865460528542821085a681a680658654506260525061405185a6819491648654615285a692a682a6216586a46194a984a96492549154615221a5a465a26542659564)) = box36647_7_gram272_run0 := by decide +kernel

private def box36647_7_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram272_run0.bind (run row36647Orientation.signs 8 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654506260528542821085a650868065865460528542821085a681a680658654506260525061405185a6819491648654615285a692a682a6216586a46194a984a964))).map Grid.toRows)
private def box36647_7_gram272_run8 : Option (Grid 11) := box36647_7_gram272_run8Rows.map Grid.ofRows
private theorem box36647_7_gram272_run8_eq : (box36647_7_gram272_run0.bind (run row36647Orientation.signs 8 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654506260528542821085a650868065865460528542821085a681a680658654506260525061405185a6819491648654615285a692a682a6216586a46194a984a964)) = box36647_7_gram272_run8 := by decide +kernel

private def box36647_7_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram272_run8.bind (run row36647Orientation.signs 8 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654506260528542821085a650868065865460528542821085a681a680658654506260525061405185a68194916486546152))).map Grid.toRows)
private def box36647_7_gram272_run16 : Option (Grid 11) := box36647_7_gram272_run16Rows.map Grid.ofRows
private theorem box36647_7_gram272_run16_eq : (box36647_7_gram272_run8.bind (run row36647Orientation.signs 8 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654506260528542821085a650868065865460528542821085a681a680658654506260525061405185a68194916486546152)) = box36647_7_gram272_run16 := by decide +kernel

private def box36647_7_gram272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram272_run16.bind (run row36647Orientation.signs 8 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654506260528542821085a650868065865460528542821085a681a6806586545062))).map Grid.toRows)
private def box36647_7_gram272_run24 : Option (Grid 11) := box36647_7_gram272_run24Rows.map Grid.ofRows
private theorem box36647_7_gram272_run24_eq : (box36647_7_gram272_run16.bind (run row36647Orientation.signs 8 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654506260528542821085a650868065865460528542821085a681a6806586545062)) = box36647_7_gram272_run24 := by decide +kernel

private def box36647_7_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram272_run24.bind (run row36647Orientation.signs 8 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654506260528542821085a6508680658654))).map Grid.toRows)
private def box36647_7_gram272_run32 : Option (Grid 11) := box36647_7_gram272_run32Rows.map Grid.ofRows
private theorem box36647_7_gram272_run32_eq : (box36647_7_gram272_run24.bind (run row36647Orientation.signs 8 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654506260528542821085a6508680658654)) = box36647_7_gram272_run32 := by decide +kernel

private def box36647_7_gram272_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram272_run32.bind (run row36647Orientation.signs 8 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654))).map Grid.toRows)
private def box36647_7_gram272_run40 : Option (Grid 11) := box36647_7_gram272_run40Rows.map Grid.ofRows
private theorem box36647_7_gram272_run40_eq : (box36647_7_gram272_run32.bind (run row36647Orientation.signs 8 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654)) = box36647_7_gram272_run40 := by decide +kernel

private def box36647_7_gram272_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram272_run40.bind (run row36647Orientation.signs 8 0x40858065508480546052405285425042421042a84052))).map Grid.toRows)
private def box36647_7_gram272_run48 : Option (Grid 11) := box36647_7_gram272_run48Rows.map Grid.ofRows
private theorem box36647_7_gram272_run48_eq : (box36647_7_gram272_run40.bind (run row36647Orientation.signs 8 0x40858065508480546052405285425042421042a84052)) = box36647_7_gram272_run48 := by decide +kernel

private def box36647_7_gram272_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram272_run48.bind (run row36647Orientation.signs 3 0x408580655084))).map Grid.toRows)
private def box36647_7_gram272_run56 : Option (Grid 11) := box36647_7_gram272_run56Rows.map Grid.ofRows
private theorem box36647_7_gram272_run56_eq : (box36647_7_gram272_run48.bind (run row36647Orientation.signs 3 0x408580655084)) = box36647_7_gram272_run56 := by decide +kernel

private theorem box36647_7_gram272_run : box36647_7_gram271_left.bind (run row36647Orientation.signs 59 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654506260528542821085a650868065865460528542821085a681a680658654506260525061405185a6819491648654615285a692a682a6216586a46194a984a96492549154615221a5a465a26542659564) = box36647_7_gram272_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654506260528542821085a650868065865460528542821085a681a680658654506260525061405185a6819491648654615285a692a682a6216586a46194a984a96492549154615221a5a465a26542659564 box36647_7_gram272_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654506260528542821085a650868065865460528542821085a681a680658654506260525061405185a6819491648654615285a692a682a6216586a46194a984a964 box36647_7_gram272_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654506260528542821085a650868065865460528542821085a681a680658654506260525061405185a68194916486546152 box36647_7_gram272_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654506260528542821085a650868065865460528542821085a681a6806586545062 box36647_7_gram272_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654506260528542821085a6508680658654 box36647_7_gram272_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654 box36647_7_gram272_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x40858065508480546052405285425042421042a84052 box36647_7_gram272_run48_eq (box36647_7_gram272_run56_eq)))))))

def box36647_7_gram272 : Tree 11 := .close 59 0x40858065508480546052405285425042421042a84052821082a985a681a65086806598548654506260528542821085a650868065865460528542821085a681a680658654506260525061405185a6819491648654615285a692a682a6216586a46194a984a96492549154615221a5a465a26542659564
private theorem box36647_7_gram272_checked : box36647_7_gram272.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram271_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram272_run (by decide +kernel)

private def box36647_7_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram271_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686a4a96421a5a465a26542659564))).map Grid.toRows)
private def box36647_7_gram273_run0 : Option (Grid 11) := box36647_7_gram273_run0Rows.map Grid.ofRows
private theorem box36647_7_gram273_run0_eq : (box36647_7_gram271_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686a4a96421a5a465a26542659564)) = box36647_7_gram273_run0 := by decide +kernel

private def box36647_7_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram273_run0.bind (run row36647Orientation.signs 4 0x85a6865485a68654))).map Grid.toRows)
private def box36647_7_gram273_run8 : Option (Grid 11) := box36647_7_gram273_run8Rows.map Grid.ofRows
private theorem box36647_7_gram273_run8_eq : (box36647_7_gram273_run0.bind (run row36647Orientation.signs 4 0x85a6865485a68654)) = box36647_7_gram273_run8 := by decide +kernel

private theorem box36647_7_gram273_run : box36647_7_gram271_right.bind (run row36647Orientation.signs 12 0x85a6865485a6865485a686a4a96421a5a465a26542659564) = box36647_7_gram273_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x85a6865485a6865485a686a4a96421a5a465a26542659564 box36647_7_gram273_run0_eq (box36647_7_gram273_run8_eq)

private def box36647_7_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram273_run8 0 0 4 5 (7586189036170) false).map Grid.toRows)
private def box36647_7_gram273_left : Option (Grid 11) := box36647_7_gram273_leftRows.map Grid.ofRows
private theorem box36647_7_gram273_left_eq : splitChild? row36647Orientation.signs box36647_7_gram273_run8 0 0 4 5 (7586189036170) false = box36647_7_gram273_left := by decide +kernel

private def box36647_7_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram273_run8 0 0 4 5 (7586189036170) true).map Grid.toRows)
private def box36647_7_gram273_right : Option (Grid 11) := box36647_7_gram273_rightRows.map Grid.ofRows
private theorem box36647_7_gram273_right_eq : splitChild? row36647Orientation.signs box36647_7_gram273_run8 0 0 4 5 (7586189036170) true = box36647_7_gram273_right := by decide +kernel

private def box36647_7_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram273_left.bind (run row36647Orientation.signs 8 0x21a02140421042a840a8a09882a686a5a084a96498542154905480545062605240528542a06190418210421082a985a6a4654265806585948194619495649854865491548154615421545062a05260524052425140515041))).map Grid.toRows)
private def box36647_7_gram274_run0 : Option (Grid 11) := box36647_7_gram274_run0Rows.map Grid.ofRows
private theorem box36647_7_gram274_run0_eq : (box36647_7_gram273_left.bind (run row36647Orientation.signs 8 0x21a02140421042a840a8a09882a686a5a084a96498542154905480545062605240528542a06190418210421082a985a6a4654265806585948194619495649854865491548154615421545062a05260524052425140515041)) = box36647_7_gram274_run0 := by decide +kernel

private def box36647_7_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram274_run0.bind (run row36647Orientation.signs 8 0x21a02140421042a840a8a09882a686a5a084a96498542154905480545062605240528542a06190418210421082a985a6a46542658065859481946194956498548654915481546154))).map Grid.toRows)
private def box36647_7_gram274_run8 : Option (Grid 11) := box36647_7_gram274_run8Rows.map Grid.ofRows
private theorem box36647_7_gram274_run8_eq : (box36647_7_gram274_run0.bind (run row36647Orientation.signs 8 0x21a02140421042a840a8a09882a686a5a084a96498542154905480545062605240528542a06190418210421082a985a6a46542658065859481946194956498548654915481546154)) = box36647_7_gram274_run8 := by decide +kernel

private def box36647_7_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram274_run8.bind (run row36647Orientation.signs 8 0x21a02140421042a840a8a09882a686a5a084a96498542154905480545062605240528542a06190418210421082a985a6a465426580658594))).map Grid.toRows)
private def box36647_7_gram274_run16 : Option (Grid 11) := box36647_7_gram274_run16Rows.map Grid.ofRows
private theorem box36647_7_gram274_run16_eq : (box36647_7_gram274_run8.bind (run row36647Orientation.signs 8 0x21a02140421042a840a8a09882a686a5a084a96498542154905480545062605240528542a06190418210421082a985a6a465426580658594)) = box36647_7_gram274_run16 := by decide +kernel

private def box36647_7_gram274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram274_run16.bind (run row36647Orientation.signs 8 0x21a02140421042a840a8a09882a686a5a084a96498542154905480545062605240528542a0619041))).map Grid.toRows)
private def box36647_7_gram274_run24 : Option (Grid 11) := box36647_7_gram274_run24Rows.map Grid.ofRows
private theorem box36647_7_gram274_run24_eq : (box36647_7_gram274_run16.bind (run row36647Orientation.signs 8 0x21a02140421042a840a8a09882a686a5a084a96498542154905480545062605240528542a0619041)) = box36647_7_gram274_run24 := by decide +kernel

private def box36647_7_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram274_run24.bind (run row36647Orientation.signs 8 0x21a02140421042a840a8a09882a686a5a084a96498542154))).map Grid.toRows)
private def box36647_7_gram274_run32 : Option (Grid 11) := box36647_7_gram274_run32Rows.map Grid.ofRows
private theorem box36647_7_gram274_run32_eq : (box36647_7_gram274_run24.bind (run row36647Orientation.signs 8 0x21a02140421042a840a8a09882a686a5a084a96498542154)) = box36647_7_gram274_run32 := by decide +kernel

private def box36647_7_gram274_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram274_run32.bind (run row36647Orientation.signs 4 0x21a02140421042a8))).map Grid.toRows)
private def box36647_7_gram274_run40 : Option (Grid 11) := box36647_7_gram274_run40Rows.map Grid.ofRows
private theorem box36647_7_gram274_run40_eq : (box36647_7_gram274_run32.bind (run row36647Orientation.signs 4 0x21a02140421042a8)) = box36647_7_gram274_run40 := by decide +kernel

private theorem box36647_7_gram274_run : box36647_7_gram273_left.bind (run row36647Orientation.signs 44 0x21a02140421042a840a8a09882a686a5a084a96498542154905480545062605240528542a06190418210421082a985a6a4654265806585948194619495649854865491548154615421545062a05260524052425140515041) = box36647_7_gram274_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x21a02140421042a840a8a09882a686a5a084a96498542154905480545062605240528542a06190418210421082a985a6a4654265806585948194619495649854865491548154615421545062a05260524052425140515041 box36647_7_gram274_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x21a02140421042a840a8a09882a686a5a084a96498542154905480545062605240528542a06190418210421082a985a6a46542658065859481946194956498548654915481546154 box36647_7_gram274_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x21a02140421042a840a8a09882a686a5a084a96498542154905480545062605240528542a06190418210421082a985a6a465426580658594 box36647_7_gram274_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x21a02140421042a840a8a09882a686a5a084a96498542154905480545062605240528542a0619041 box36647_7_gram274_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x21a02140421042a840a8a09882a686a5a084a96498542154 box36647_7_gram274_run32_eq (box36647_7_gram274_run40_eq)))))

def box36647_7_gram274 : Tree 11 := .close 44 0x21a02140421042a840a8a09882a686a5a084a96498542154905480545062605240528542a06190418210421082a985a6a4654265806585948194619495649854865491548154615421545062a05260524052425140515041
private theorem box36647_7_gram274_checked : box36647_7_gram274.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram273_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram274_run (by decide +kernel)

private def box36647_7_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram273_right.bind (run row36647Orientation.signs 8 0x81408120821082a940a880544051a021502181a985a6806586a4a96498542154a4654265216561949154a062605242515041))).map Grid.toRows)
private def box36647_7_gram275_run0 : Option (Grid 11) := box36647_7_gram275_run0Rows.map Grid.ofRows
private theorem box36647_7_gram275_run0_eq : (box36647_7_gram273_right.bind (run row36647Orientation.signs 8 0x81408120821082a940a880544051a021502181a985a6806586a4a96498542154a4654265216561949154a062605242515041)) = box36647_7_gram275_run0 := by decide +kernel

private def box36647_7_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram275_run0.bind (run row36647Orientation.signs 8 0x81408120821082a940a880544051a021502181a985a6806586a4a96498542154a465))).map Grid.toRows)
private def box36647_7_gram275_run8 : Option (Grid 11) := box36647_7_gram275_run8Rows.map Grid.ofRows
private theorem box36647_7_gram275_run8_eq : (box36647_7_gram275_run0.bind (run row36647Orientation.signs 8 0x81408120821082a940a880544051a021502181a985a6806586a4a96498542154a465)) = box36647_7_gram275_run8 := by decide +kernel

private def box36647_7_gram275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram275_run8.bind (run row36647Orientation.signs 8 0x81408120821082a940a880544051a0215021))).map Grid.toRows)
private def box36647_7_gram275_run16 : Option (Grid 11) := box36647_7_gram275_run16Rows.map Grid.ofRows
private theorem box36647_7_gram275_run16_eq : (box36647_7_gram275_run8.bind (run row36647Orientation.signs 8 0x81408120821082a940a880544051a0215021)) = box36647_7_gram275_run16 := by decide +kernel

private def box36647_7_gram275_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram275_run16.bind (run row36647Orientation.signs 1 0x8140))).map Grid.toRows)
private def box36647_7_gram275_run24 : Option (Grid 11) := box36647_7_gram275_run24Rows.map Grid.ofRows
private theorem box36647_7_gram275_run24_eq : (box36647_7_gram275_run16.bind (run row36647Orientation.signs 1 0x8140)) = box36647_7_gram275_run24 := by decide +kernel

private theorem box36647_7_gram275_run : box36647_7_gram273_right.bind (run row36647Orientation.signs 25 0x81408120821082a940a880544051a021502181a985a6806586a4a96498542154a4654265216561949154a062605242515041) = box36647_7_gram275_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x81408120821082a940a880544051a021502181a985a6806586a4a96498542154a4654265216561949154a062605242515041 box36647_7_gram275_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x81408120821082a940a880544051a021502181a985a6806586a4a96498542154a465 box36647_7_gram275_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x81408120821082a940a880544051a0215021 box36647_7_gram275_run16_eq (box36647_7_gram275_run24_eq)))

def box36647_7_gram275 : Tree 11 := .close 25 0x81408120821082a940a880544051a021502181a985a6806586a4a96498542154a4654265216561949154a062605242515041
private theorem box36647_7_gram275_checked : box36647_7_gram275.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram273_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram275_run (by decide +kernel)

def box36647_7_gram273 : Tree 11 := .split 12 0x85a6865485a6865485a686a4a96421a5a465a26542659564 4 5 (7586189036170) box36647_7_gram274 box36647_7_gram275
private theorem box36647_7_gram273_checked : box36647_7_gram273.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram271_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram273_run box36647_7_gram273_left_eq box36647_7_gram273_right_eq box36647_7_gram274_checked box36647_7_gram275_checked

def box36647_7_gram271 : Tree 11 := .split 1 0x8694 5 6 (159642561373885) box36647_7_gram272 box36647_7_gram273
private theorem box36647_7_gram271_checked : box36647_7_gram271.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram270_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram271_run box36647_7_gram271_left_eq box36647_7_gram271_right_eq box36647_7_gram272_checked box36647_7_gram273_checked

private def box36647_7_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram270_right.bind (run row36647Orientation.signs 6 0x21a661526194915498649564))).map Grid.toRows)
private def box36647_7_gram276_run0 : Option (Grid 11) := box36647_7_gram276_run0Rows.map Grid.ofRows
private theorem box36647_7_gram276_run0_eq : (box36647_7_gram270_right.bind (run row36647Orientation.signs 6 0x21a661526194915498649564)) = box36647_7_gram276_run0 := by decide +kernel

private theorem box36647_7_gram276_run : box36647_7_gram270_right.bind (run row36647Orientation.signs 6 0x21a661526194915498649564) = box36647_7_gram276_run0 :=
  box36647_7_gram276_run0_eq

private def box36647_7_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram276_run0 0 0 5 6 (159642561373885) false).map Grid.toRows)
private def box36647_7_gram276_left : Option (Grid 11) := box36647_7_gram276_leftRows.map Grid.ofRows
private theorem box36647_7_gram276_left_eq : splitChild? row36647Orientation.signs box36647_7_gram276_run0 0 0 5 6 (159642561373885) false = box36647_7_gram276_left := by decide +kernel

private def box36647_7_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram276_run0 0 0 5 6 (159642561373885) true).map Grid.toRows)
private def box36647_7_gram276_right : Option (Grid 11) := box36647_7_gram276_rightRows.map Grid.ofRows
private theorem box36647_7_gram276_right_eq : splitChild? row36647Orientation.signs box36647_7_gram276_run0 0 0 5 6 (159642561373885) true = box36647_7_gram276_right := by decide +kernel

private def box36647_7_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram276_left.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a940a8a065406592546052504232a1a06180613160421032106384986481646372506260524052506140513120321086a48194a964916450626152605250613120a465a26542652165619495649164a0626152))).map Grid.toRows)
private def box36647_7_gram277_run0 : Option (Grid 11) := box36647_7_gram277_run0Rows.map Grid.ofRows
private theorem box36647_7_gram277_run0_eq : (box36647_7_gram276_left.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a940a8a065406592546052504232a1a06180613160421032106384986481646372506260524052506140513120321086a48194a964916450626152605250613120a465a26542652165619495649164a0626152)) = box36647_7_gram277_run0 := by decide +kernel

private def box36647_7_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram277_run0.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a940a8a065406592546052504232a1a06180613160421032106384986481646372506260524052506140513120321086a48194a964916450626152605250613120a465))).map Grid.toRows)
private def box36647_7_gram277_run8 : Option (Grid 11) := box36647_7_gram277_run8Rows.map Grid.ofRows
private theorem box36647_7_gram277_run8_eq : (box36647_7_gram277_run0.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a940a8a065406592546052504232a1a06180613160421032106384986481646372506260524052506140513120321086a48194a964916450626152605250613120a465)) = box36647_7_gram277_run8 := by decide +kernel

private def box36647_7_gram277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram277_run8.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a940a8a065406592546052504232a1a06180613160421032106384986481646372506260524052506140513120321086a48194))).map Grid.toRows)
private def box36647_7_gram277_run16 : Option (Grid 11) := box36647_7_gram277_run16Rows.map Grid.ofRows
private theorem box36647_7_gram277_run16_eq : (box36647_7_gram277_run8.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a940a8a065406592546052504232a1a06180613160421032106384986481646372506260524052506140513120321086a48194)) = box36647_7_gram277_run16 := by decide +kernel

private def box36647_7_gram277_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram277_run16.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a940a8a065406592546052504232a1a061806131604210321063849864816463725062))).map Grid.toRows)
private def box36647_7_gram277_run24 : Option (Grid 11) := box36647_7_gram277_run24Rows.map Grid.ofRows
private theorem box36647_7_gram277_run24_eq : (box36647_7_gram277_run16.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a940a8a065406592546052504232a1a061806131604210321063849864816463725062)) = box36647_7_gram277_run24 := by decide +kernel

private def box36647_7_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram277_run24.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a940a8a065406592546052504232a1a0618061))).map Grid.toRows)
private def box36647_7_gram277_run32 : Option (Grid 11) := box36647_7_gram277_run32Rows.map Grid.ofRows
private theorem box36647_7_gram277_run32_eq : (box36647_7_gram277_run24.bind (run row36647Orientation.signs 8 0x84a2a4828230421082a940a8a065406592546052504232a1a0618061)) = box36647_7_gram277_run32 := by decide +kernel

private def box36647_7_gram277_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram277_run32.bind (run row36647Orientation.signs 6 0x84a2a4828230421082a940a8))).map Grid.toRows)
private def box36647_7_gram277_run40 : Option (Grid 11) := box36647_7_gram277_run40Rows.map Grid.ofRows
private theorem box36647_7_gram277_run40_eq : (box36647_7_gram277_run32.bind (run row36647Orientation.signs 6 0x84a2a4828230421082a940a8)) = box36647_7_gram277_run40 := by decide +kernel

private theorem box36647_7_gram277_run : box36647_7_gram276_left.bind (run row36647Orientation.signs 46 0x84a2a4828230421082a940a8a065406592546052504232a1a06180613160421032106384986481646372506260524052506140513120321086a48194a964916450626152605250613120a465a26542652165619495649164a0626152) = box36647_7_gram277_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x84a2a4828230421082a940a8a065406592546052504232a1a06180613160421032106384986481646372506260524052506140513120321086a48194a964916450626152605250613120a465a26542652165619495649164a0626152 box36647_7_gram277_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x84a2a4828230421082a940a8a065406592546052504232a1a06180613160421032106384986481646372506260524052506140513120321086a48194a964916450626152605250613120a465 box36647_7_gram277_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x84a2a4828230421082a940a8a065406592546052504232a1a06180613160421032106384986481646372506260524052506140513120321086a48194 box36647_7_gram277_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x84a2a4828230421082a940a8a065406592546052504232a1a061806131604210321063849864816463725062 box36647_7_gram277_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x84a2a4828230421082a940a8a065406592546052504232a1a0618061 box36647_7_gram277_run32_eq (box36647_7_gram277_run40_eq)))))

def box36647_7_gram277 : Tree 11 := .close 46 0x84a2a4828230421082a940a8a065406592546052504232a1a06180613160421032106384986481646372506260524052506140513120321086a48194a964916450626152605250613120a465a26542652165619495649164a0626152
private theorem box36647_7_gram277_checked : box36647_7_gram277.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram276_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram277_run (by decide +kernel)

private def box36647_7_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram276_right.bind (run row36647Orientation.signs 5 0x85a686a4a964a4654265))).map Grid.toRows)
private def box36647_7_gram278_run0 : Option (Grid 11) := box36647_7_gram278_run0Rows.map Grid.ofRows
private theorem box36647_7_gram278_run0_eq : (box36647_7_gram276_right.bind (run row36647Orientation.signs 5 0x85a686a4a964a4654265)) = box36647_7_gram278_run0 := by decide +kernel

private theorem box36647_7_gram278_run : box36647_7_gram276_right.bind (run row36647Orientation.signs 5 0x85a686a4a964a4654265) = box36647_7_gram278_run0 :=
  box36647_7_gram278_run0_eq

private def box36647_7_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram278_run0 0 0 4 5 (7586189036170) false).map Grid.toRows)
private def box36647_7_gram278_left : Option (Grid 11) := box36647_7_gram278_leftRows.map Grid.ofRows
private theorem box36647_7_gram278_left_eq : splitChild? row36647Orientation.signs box36647_7_gram278_run0 0 0 4 5 (7586189036170) false = box36647_7_gram278_left := by decide +kernel

private def box36647_7_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram278_run0 0 0 4 5 (7586189036170) true).map Grid.toRows)
private def box36647_7_gram278_right : Option (Grid 11) := box36647_7_gram278_rightRows.map Grid.ofRows
private theorem box36647_7_gram278_right_eq : splitChild? row36647Orientation.signs box36647_7_gram278_run0 0 0 4 5 (7586189036170) true = box36647_7_gram278_right := by decide +kernel

private def box36647_7_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram278_left.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084985490548054605240525042421085a9426580659564985460524052425140515041))).map Grid.toRows)
private def box36647_7_gram279_run0 : Option (Grid 11) := box36647_7_gram279_run0Rows.map Grid.ofRows
private theorem box36647_7_gram279_run0_eq : (box36647_7_gram278_left.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084985490548054605240525042421085a9426580659564985460524052425140515041)) = box36647_7_gram279_run0 := by decide +kernel

private def box36647_7_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram279_run0.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084985490548054605240525042421085a94265))).map Grid.toRows)
private def box36647_7_gram279_run8 : Option (Grid 11) := box36647_7_gram279_run8Rows.map Grid.ofRows
private theorem box36647_7_gram279_run8_eq : (box36647_7_gram279_run0.bind (run row36647Orientation.signs 8 0xa0989085a065a0845084985490548054605240525042421085a94265)) = box36647_7_gram279_run8 := by decide +kernel

private def box36647_7_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram279_run8.bind (run row36647Orientation.signs 6 0xa0989085a065a08450849854))).map Grid.toRows)
private def box36647_7_gram279_run16 : Option (Grid 11) := box36647_7_gram279_run16Rows.map Grid.ofRows
private theorem box36647_7_gram279_run16_eq : (box36647_7_gram279_run8.bind (run row36647Orientation.signs 6 0xa0989085a065a08450849854)) = box36647_7_gram279_run16 := by decide +kernel

private theorem box36647_7_gram279_run : box36647_7_gram278_left.bind (run row36647Orientation.signs 22 0xa0989085a065a0845084985490548054605240525042421085a9426580659564985460524052425140515041) = box36647_7_gram279_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0xa0989085a065a0845084985490548054605240525042421085a9426580659564985460524052425140515041 box36647_7_gram279_run0_eq (run_from_eq row36647Orientation.signs 8 6 0xa0989085a065a0845084985490548054605240525042421085a94265 box36647_7_gram279_run8_eq (box36647_7_gram279_run16_eq))

def box36647_7_gram279 : Tree 11 := .close 22 0xa0989085a065a0845084985490548054605240525042421085a9426580659564985460524052425140515041
private theorem box36647_7_gram279_checked : box36647_7_gram279.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram278_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram279_run (by decide +kernel)

private def box36647_7_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram278_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_7_gram280_run0 : Option (Grid 11) := box36647_7_gram280_run0Rows.map Grid.ofRows
private theorem box36647_7_gram280_run0_eq : (box36647_7_gram278_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_7_gram280_run0 := by decide +kernel

private theorem box36647_7_gram280_run : box36647_7_gram278_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_7_gram280_run0 :=
  box36647_7_gram280_run0_eq

def box36647_7_gram280 : Tree 11 := .close 2 0x65424251
private theorem box36647_7_gram280_checked : box36647_7_gram280.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram278_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram280_run (by decide +kernel)

def box36647_7_gram278 : Tree 11 := .split 5 0x85a686a4a964a4654265 4 5 (7586189036170) box36647_7_gram279 box36647_7_gram280
private theorem box36647_7_gram278_checked : box36647_7_gram278.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram276_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram278_run box36647_7_gram278_left_eq box36647_7_gram278_right_eq box36647_7_gram279_checked box36647_7_gram280_checked

def box36647_7_gram276 : Tree 11 := .split 6 0x21a661526194915498649564 5 6 (159642561373885) box36647_7_gram277 box36647_7_gram278
private theorem box36647_7_gram276_checked : box36647_7_gram276.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram270_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram276_run box36647_7_gram276_left_eq box36647_7_gram276_right_eq box36647_7_gram277_checked box36647_7_gram278_checked

def box36647_7_gram270 : Tree 11 := .split 4 0x82a643a84296a465 4 6 (-159642561373887) box36647_7_gram271 box36647_7_gram276
private theorem box36647_7_gram270_checked : box36647_7_gram270.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram254_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram270_run box36647_7_gram270_left_eq box36647_7_gram270_right_eq box36647_7_gram271_checked box36647_7_gram276_checked

def box36647_7_gram254 : Tree 11 := .split 1 0xa451 4 6 (-172313925735363) box36647_7_gram255 box36647_7_gram270
theorem box36647_7_gram254_checked : box36647_7_gram254.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram253_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram254_run box36647_7_gram254_left_eq box36647_7_gram254_right_eq box36647_7_gram255_checked box36647_7_gram270_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
