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
private theorem box36647_7_gram281_run : box36647_7_gram253_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram253_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram253_right

private def box36647_7_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram253_right 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram281_left : Option (Grid 11) := box36647_7_gram281_leftRows.map Grid.ofRows
private theorem box36647_7_gram281_left_eq : splitChild? row36647Orientation.signs box36647_7_gram253_right 0 0 4 6 (-172313925735363) false = box36647_7_gram281_left := by decide +kernel

private def box36647_7_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram253_right 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram281_right : Option (Grid 11) := box36647_7_gram281_rightRows.map Grid.ofRows
private theorem box36647_7_gram281_right_eq : splitChild? row36647Orientation.signs box36647_7_gram253_right 0 0 4 6 (-172313925735363) true = box36647_7_gram281_right := by decide +kernel

private def box36647_7_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram281_left.bind (run row36647Orientation.signs 5 0xa96482a6a49686949864))).map Grid.toRows)
private def box36647_7_gram282_run0 : Option (Grid 11) := box36647_7_gram282_run0Rows.map Grid.ofRows
private theorem box36647_7_gram282_run0_eq : (box36647_7_gram281_left.bind (run row36647Orientation.signs 5 0xa96482a6a49686949864)) = box36647_7_gram282_run0 := by decide +kernel

private theorem box36647_7_gram282_run : box36647_7_gram281_left.bind (run row36647Orientation.signs 5 0xa96482a6a49686949864) = box36647_7_gram282_run0 :=
  box36647_7_gram282_run0_eq

private def box36647_7_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram282_run0 0 0 4 5 (32928917759122) false).map Grid.toRows)
private def box36647_7_gram282_left : Option (Grid 11) := box36647_7_gram282_leftRows.map Grid.ofRows
private theorem box36647_7_gram282_left_eq : splitChild? row36647Orientation.signs box36647_7_gram282_run0 0 0 4 5 (32928917759122) false = box36647_7_gram282_left := by decide +kernel

private def box36647_7_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram282_run0 0 0 4 5 (32928917759122) true).map Grid.toRows)
private def box36647_7_gram282_right : Option (Grid 11) := box36647_7_gram282_rightRows.map Grid.ofRows
private theorem box36647_7_gram282_right_eq : splitChild? row36647Orientation.signs box36647_7_gram282_run0 0 0 4 5 (32928917759122) true = box36647_7_gram282_right := by decide +kernel

private def box36647_7_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram282_left.bind (run row36647Orientation.signs 4 0x6194915495644051))).map Grid.toRows)
private def box36647_7_gram283_run0 : Option (Grid 11) := box36647_7_gram283_run0Rows.map Grid.ofRows
private theorem box36647_7_gram283_run0_eq : (box36647_7_gram282_left.bind (run row36647Orientation.signs 4 0x6194915495644051)) = box36647_7_gram283_run0 := by decide +kernel

private theorem box36647_7_gram283_run : box36647_7_gram282_left.bind (run row36647Orientation.signs 4 0x6194915495644051) = box36647_7_gram283_run0 :=
  box36647_7_gram283_run0_eq

private def box36647_7_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram283_run0 0 0 5 6 (159642561373885) false).map Grid.toRows)
private def box36647_7_gram283_left : Option (Grid 11) := box36647_7_gram283_leftRows.map Grid.ofRows
private theorem box36647_7_gram283_left_eq : splitChild? row36647Orientation.signs box36647_7_gram283_run0 0 0 5 6 (159642561373885) false = box36647_7_gram283_left := by decide +kernel

private def box36647_7_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram283_run0 0 0 5 6 (159642561373885) true).map Grid.toRows)
private def box36647_7_gram283_right : Option (Grid 11) := box36647_7_gram283_rightRows.map Grid.ofRows
private theorem box36647_7_gram283_right_eq : splitChild? row36647Orientation.signs box36647_7_gram283_run0 0 0 5 6 (159642561373885) true = box36647_7_gram283_right := by decide +kernel

private def box36647_7_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram283_left.bind (run row36647Orientation.signs 6 0x4265615221a642a5a465a265))).map Grid.toRows)
private def box36647_7_gram284_run0 : Option (Grid 11) := box36647_7_gram284_run0Rows.map Grid.ofRows
private theorem box36647_7_gram284_run0_eq : (box36647_7_gram283_left.bind (run row36647Orientation.signs 6 0x4265615221a642a5a465a265)) = box36647_7_gram284_run0 := by decide +kernel

private theorem box36647_7_gram284_run : box36647_7_gram283_left.bind (run row36647Orientation.signs 6 0x4265615221a642a5a465a265) = box36647_7_gram284_run0 :=
  box36647_7_gram284_run0_eq

private def box36647_7_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram284_run0 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram284_left : Option (Grid 11) := box36647_7_gram284_leftRows.map Grid.ofRows
private theorem box36647_7_gram284_left_eq : splitChild? row36647Orientation.signs box36647_7_gram284_run0 0 0 4 6 (-184985290096839) false = box36647_7_gram284_left := by decide +kernel

private def box36647_7_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram284_run0 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram284_right : Option (Grid 11) := box36647_7_gram284_rightRows.map Grid.ofRows
private theorem box36647_7_gram284_right_eq : splitChild? row36647Orientation.signs box36647_7_gram284_run0 0 0 4 6 (-184985290096839) true = box36647_7_gram284_right := by decide +kernel

private def box36647_7_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram284_left.bind (run row36647Orientation.signs 8 0x541040a8a498a065a08450848054a052605250424081812082a985a6985486548041812082a985a69854865480548672a961506180418230321082a981a985a686726152a96140515021312082a9985421546152a961425185a6216561949154a46586949564))).map Grid.toRows)
private def box36647_7_gram285_run0 : Option (Grid 11) := box36647_7_gram285_run0Rows.map Grid.ofRows
private theorem box36647_7_gram285_run0_eq : (box36647_7_gram284_left.bind (run row36647Orientation.signs 8 0x541040a8a498a065a08450848054a052605250424081812082a985a6985486548041812082a985a69854865480548672a961506180418230321082a981a985a686726152a96140515021312082a9985421546152a961425185a6216561949154a46586949564)) = box36647_7_gram285_run0 := by decide +kernel

private def box36647_7_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram285_run0.bind (run row36647Orientation.signs 8 0x541040a8a498a065a08450848054a052605250424081812082a985a6985486548041812082a985a69854865480548672a961506180418230321082a981a985a686726152a96140515021312082a9985421546152a961))).map Grid.toRows)
private def box36647_7_gram285_run8 : Option (Grid 11) := box36647_7_gram285_run8Rows.map Grid.ofRows
private theorem box36647_7_gram285_run8_eq : (box36647_7_gram285_run0.bind (run row36647Orientation.signs 8 0x541040a8a498a065a08450848054a052605250424081812082a985a6985486548041812082a985a69854865480548672a961506180418230321082a981a985a686726152a96140515021312082a9985421546152a961)) = box36647_7_gram285_run8 := by decide +kernel

private def box36647_7_gram285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram285_run8.bind (run row36647Orientation.signs 8 0x541040a8a498a065a08450848054a052605250424081812082a985a6985486548041812082a985a69854865480548672a961506180418230321082a981a985a686726152a961))).map Grid.toRows)
private def box36647_7_gram285_run16 : Option (Grid 11) := box36647_7_gram285_run16Rows.map Grid.ofRows
private theorem box36647_7_gram285_run16_eq : (box36647_7_gram285_run8.bind (run row36647Orientation.signs 8 0x541040a8a498a065a08450848054a052605250424081812082a985a6985486548041812082a985a69854865480548672a961506180418230321082a981a985a686726152a961)) = box36647_7_gram285_run16 := by decide +kernel

private def box36647_7_gram285_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram285_run16.bind (run row36647Orientation.signs 8 0x541040a8a498a065a08450848054a052605250424081812082a985a6985486548041812082a985a69854865480548672a96150618041))).map Grid.toRows)
private def box36647_7_gram285_run24 : Option (Grid 11) := box36647_7_gram285_run24Rows.map Grid.ofRows
private theorem box36647_7_gram285_run24_eq : (box36647_7_gram285_run16.bind (run row36647Orientation.signs 8 0x541040a8a498a065a08450848054a052605250424081812082a985a6985486548041812082a985a69854865480548672a96150618041)) = box36647_7_gram285_run24 := by decide +kernel

private def box36647_7_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram285_run24.bind (run row36647Orientation.signs 8 0x541040a8a498a065a08450848054a052605250424081812082a985a6985486548041812082a9))).map Grid.toRows)
private def box36647_7_gram285_run32 : Option (Grid 11) := box36647_7_gram285_run32Rows.map Grid.ofRows
private theorem box36647_7_gram285_run32_eq : (box36647_7_gram285_run24.bind (run row36647Orientation.signs 8 0x541040a8a498a065a08450848054a052605250424081812082a985a6985486548041812082a9)) = box36647_7_gram285_run32 := by decide +kernel

private def box36647_7_gram285_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram285_run32.bind (run row36647Orientation.signs 8 0x541040a8a498a065a08450848054a052605250424081))).map Grid.toRows)
private def box36647_7_gram285_run40 : Option (Grid 11) := box36647_7_gram285_run40Rows.map Grid.ofRows
private theorem box36647_7_gram285_run40_eq : (box36647_7_gram285_run32.bind (run row36647Orientation.signs 8 0x541040a8a498a065a08450848054a052605250424081)) = box36647_7_gram285_run40 := by decide +kernel

private def box36647_7_gram285_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram285_run40.bind (run row36647Orientation.signs 3 0x541040a8a498))).map Grid.toRows)
private def box36647_7_gram285_run48 : Option (Grid 11) := box36647_7_gram285_run48Rows.map Grid.ofRows
private theorem box36647_7_gram285_run48_eq : (box36647_7_gram285_run40.bind (run row36647Orientation.signs 3 0x541040a8a498)) = box36647_7_gram285_run48 := by decide +kernel

private theorem box36647_7_gram285_run : box36647_7_gram284_left.bind (run row36647Orientation.signs 51 0x541040a8a498a065a08450848054a052605250424081812082a985a6985486548041812082a985a69854865480548672a961506180418230321082a981a985a686726152a96140515021312082a9985421546152a961425185a6216561949154a46586949564) = box36647_7_gram285_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x541040a8a498a065a08450848054a052605250424081812082a985a6985486548041812082a985a69854865480548672a961506180418230321082a981a985a686726152a96140515021312082a9985421546152a961425185a6216561949154a46586949564 box36647_7_gram285_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x541040a8a498a065a08450848054a052605250424081812082a985a6985486548041812082a985a69854865480548672a961506180418230321082a981a985a686726152a96140515021312082a9985421546152a961 box36647_7_gram285_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x541040a8a498a065a08450848054a052605250424081812082a985a6985486548041812082a985a69854865480548672a961506180418230321082a981a985a686726152a961 box36647_7_gram285_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x541040a8a498a065a08450848054a052605250424081812082a985a6985486548041812082a985a69854865480548672a96150618041 box36647_7_gram285_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x541040a8a498a065a08450848054a052605250424081812082a985a6985486548041812082a9 box36647_7_gram285_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x541040a8a498a065a08450848054a052605250424081 box36647_7_gram285_run40_eq (box36647_7_gram285_run48_eq))))))

def box36647_7_gram285 : Tree 11 := .close 51 0x541040a8a498a065a08450848054a052605250424081812082a985a6985486548041812082a985a69854865480548672a961506180418230321082a981a985a686726152a96140515021312082a9985421546152a961425185a6216561949154a46586949564
private theorem box36647_7_gram285_checked : box36647_7_gram285.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram284_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram285_run (by decide +kernel)

private def box36647_7_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram284_right.bind (run row36647Orientation.signs 8 0x50a660a5a08460525042408150618021812082a981a6806598548654615461526052a96150614051502185a6a16586a46194825491542154a45261524251a4654265216561949564))).map Grid.toRows)
private def box36647_7_gram286_run0 : Option (Grid 11) := box36647_7_gram286_run0Rows.map Grid.ofRows
private theorem box36647_7_gram286_run0_eq : (box36647_7_gram284_right.bind (run row36647Orientation.signs 8 0x50a660a5a08460525042408150618021812082a981a6806598548654615461526052a96150614051502185a6a16586a46194825491542154a45261524251a4654265216561949564)) = box36647_7_gram286_run0 := by decide +kernel

private def box36647_7_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram286_run0.bind (run row36647Orientation.signs 8 0x50a660a5a08460525042408150618021812082a981a6806598548654615461526052a96150614051502185a6a16586a46194825491542154))).map Grid.toRows)
private def box36647_7_gram286_run8 : Option (Grid 11) := box36647_7_gram286_run8Rows.map Grid.ofRows
private theorem box36647_7_gram286_run8_eq : (box36647_7_gram286_run0.bind (run row36647Orientation.signs 8 0x50a660a5a08460525042408150618021812082a981a6806598548654615461526052a96150614051502185a6a16586a46194825491542154)) = box36647_7_gram286_run8 := by decide +kernel

private def box36647_7_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram286_run8.bind (run row36647Orientation.signs 8 0x50a660a5a08460525042408150618021812082a981a6806598548654615461526052a96150614051))).map Grid.toRows)
private def box36647_7_gram286_run16 : Option (Grid 11) := box36647_7_gram286_run16Rows.map Grid.ofRows
private theorem box36647_7_gram286_run16_eq : (box36647_7_gram286_run8.bind (run row36647Orientation.signs 8 0x50a660a5a08460525042408150618021812082a981a6806598548654615461526052a96150614051)) = box36647_7_gram286_run16 := by decide +kernel

private def box36647_7_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram286_run16.bind (run row36647Orientation.signs 8 0x50a660a5a08460525042408150618021812082a981a68065))).map Grid.toRows)
private def box36647_7_gram286_run24 : Option (Grid 11) := box36647_7_gram286_run24Rows.map Grid.ofRows
private theorem box36647_7_gram286_run24_eq : (box36647_7_gram286_run16.bind (run row36647Orientation.signs 8 0x50a660a5a08460525042408150618021812082a981a68065)) = box36647_7_gram286_run24 := by decide +kernel

private def box36647_7_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram286_run24.bind (run row36647Orientation.signs 4 0x50a660a5a0846052))).map Grid.toRows)
private def box36647_7_gram286_run32 : Option (Grid 11) := box36647_7_gram286_run32Rows.map Grid.ofRows
private theorem box36647_7_gram286_run32_eq : (box36647_7_gram286_run24.bind (run row36647Orientation.signs 4 0x50a660a5a0846052)) = box36647_7_gram286_run32 := by decide +kernel

private theorem box36647_7_gram286_run : box36647_7_gram284_right.bind (run row36647Orientation.signs 36 0x50a660a5a08460525042408150618021812082a981a6806598548654615461526052a96150614051502185a6a16586a46194825491542154a45261524251a4654265216561949564) = box36647_7_gram286_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x50a660a5a08460525042408150618021812082a981a6806598548654615461526052a96150614051502185a6a16586a46194825491542154a45261524251a4654265216561949564 box36647_7_gram286_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x50a660a5a08460525042408150618021812082a981a6806598548654615461526052a96150614051502185a6a16586a46194825491542154 box36647_7_gram286_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x50a660a5a08460525042408150618021812082a981a6806598548654615461526052a96150614051 box36647_7_gram286_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x50a660a5a08460525042408150618021812082a981a68065 box36647_7_gram286_run24_eq (box36647_7_gram286_run32_eq))))

def box36647_7_gram286 : Tree 11 := .close 36 0x50a660a5a08460525042408150618021812082a981a6806598548654615461526052a96150614051502185a6a16586a46194825491542154a45261524251a4654265216561949564
private theorem box36647_7_gram286_checked : box36647_7_gram286.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram284_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram286_run (by decide +kernel)

def box36647_7_gram284 : Tree 11 := .split 6 0x4265615221a642a5a465a265 4 6 (-184985290096839) box36647_7_gram285 box36647_7_gram286
private theorem box36647_7_gram284_checked : box36647_7_gram284.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram283_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram284_run box36647_7_gram284_left_eq box36647_7_gram284_right_eq box36647_7_gram285_checked box36647_7_gram286_checked

private def box36647_7_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram283_right.bind (run row36647Orientation.signs 6 0x42969154425192a6a2659564))).map Grid.toRows)
private def box36647_7_gram287_run0 : Option (Grid 11) := box36647_7_gram287_run0Rows.map Grid.ofRows
private theorem box36647_7_gram287_run0_eq : (box36647_7_gram283_right.bind (run row36647Orientation.signs 6 0x42969154425192a6a2659564)) = box36647_7_gram287_run0 := by decide +kernel

private theorem box36647_7_gram287_run : box36647_7_gram283_right.bind (run row36647Orientation.signs 6 0x42969154425192a6a2659564) = box36647_7_gram287_run0 :=
  box36647_7_gram287_run0_eq

private def box36647_7_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram287_run0 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram287_left : Option (Grid 11) := box36647_7_gram287_leftRows.map Grid.ofRows
private theorem box36647_7_gram287_left_eq : splitChild? row36647Orientation.signs box36647_7_gram287_run0 0 0 4 6 (-184985290096839) false = box36647_7_gram287_left := by decide +kernel

private def box36647_7_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram287_run0 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram287_right : Option (Grid 11) := box36647_7_gram287_rightRows.map Grid.ofRows
private theorem box36647_7_gram287_right_eq : splitChild? row36647Orientation.signs box36647_7_gram287_run0 0 0 4 6 (-184985290096839) true = box36647_7_gram287_right := by decide +kernel

private def box36647_7_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram287_left.bind (run row36647Orientation.signs 8 0x821082a98054a98250424081405150218120821082a998548154215480544051804185a981a921a942969854925450626052a9615061425185a621a6429661949254915495646154))).map Grid.toRows)
private def box36647_7_gram288_run0 : Option (Grid 11) := box36647_7_gram288_run0Rows.map Grid.ofRows
private theorem box36647_7_gram288_run0_eq : (box36647_7_gram287_left.bind (run row36647Orientation.signs 8 0x821082a98054a98250424081405150218120821082a998548154215480544051804185a981a921a942969854925450626052a9615061425185a621a6429661949254915495646154)) = box36647_7_gram288_run0 := by decide +kernel

private def box36647_7_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram288_run0.bind (run row36647Orientation.signs 8 0x821082a98054a98250424081405150218120821082a998548154215480544051804185a981a921a942969854925450626052a96150614251))).map Grid.toRows)
private def box36647_7_gram288_run8 : Option (Grid 11) := box36647_7_gram288_run8Rows.map Grid.ofRows
private theorem box36647_7_gram288_run8_eq : (box36647_7_gram288_run0.bind (run row36647Orientation.signs 8 0x821082a98054a98250424081405150218120821082a998548154215480544051804185a981a921a942969854925450626052a96150614251)) = box36647_7_gram288_run8 := by decide +kernel

private def box36647_7_gram288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram288_run8.bind (run row36647Orientation.signs 8 0x821082a98054a98250424081405150218120821082a998548154215480544051804185a981a921a9))).map Grid.toRows)
private def box36647_7_gram288_run16 : Option (Grid 11) := box36647_7_gram288_run16Rows.map Grid.ofRows
private theorem box36647_7_gram288_run16_eq : (box36647_7_gram288_run8.bind (run row36647Orientation.signs 8 0x821082a98054a98250424081405150218120821082a998548154215480544051804185a981a921a9)) = box36647_7_gram288_run16 := by decide +kernel

private def box36647_7_gram288_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram288_run16.bind (run row36647Orientation.signs 8 0x821082a98054a98250424081405150218120821082a99854))).map Grid.toRows)
private def box36647_7_gram288_run24 : Option (Grid 11) := box36647_7_gram288_run24Rows.map Grid.ofRows
private theorem box36647_7_gram288_run24_eq : (box36647_7_gram288_run16.bind (run row36647Orientation.signs 8 0x821082a98054a98250424081405150218120821082a99854)) = box36647_7_gram288_run24 := by decide +kernel

private def box36647_7_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram288_run24.bind (run row36647Orientation.signs 4 0x821082a98054a982))).map Grid.toRows)
private def box36647_7_gram288_run32 : Option (Grid 11) := box36647_7_gram288_run32Rows.map Grid.ofRows
private theorem box36647_7_gram288_run32_eq : (box36647_7_gram288_run24.bind (run row36647Orientation.signs 4 0x821082a98054a982)) = box36647_7_gram288_run32 := by decide +kernel

private theorem box36647_7_gram288_run : box36647_7_gram287_left.bind (run row36647Orientation.signs 36 0x821082a98054a98250424081405150218120821082a998548154215480544051804185a981a921a942969854925450626052a9615061425185a621a6429661949254915495646154) = box36647_7_gram288_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x821082a98054a98250424081405150218120821082a998548154215480544051804185a981a921a942969854925450626052a9615061425185a621a6429661949254915495646154 box36647_7_gram288_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x821082a98054a98250424081405150218120821082a998548154215480544051804185a981a921a942969854925450626052a96150614251 box36647_7_gram288_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x821082a98054a98250424081405150218120821082a998548154215480544051804185a981a921a9 box36647_7_gram288_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x821082a98054a98250424081405150218120821082a99854 box36647_7_gram288_run24_eq (box36647_7_gram288_run32_eq))))

def box36647_7_gram288 : Tree 11 := .close 36 0x821082a98054a98250424081405150218120821082a998548154215480544051804185a981a921a942969854925450626052a9615061425185a621a6429661949254915495646154
private theorem box36647_7_gram288_checked : box36647_7_gram288.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram287_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram288_run (by decide +kernel)

private def box36647_7_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram287_right.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a998548054a96140518041502185a981a921546152a9614296216561949854925491546152425185a621a6426561949564))).map Grid.toRows)
private def box36647_7_gram289_run0 : Option (Grid 11) := box36647_7_gram289_run0Rows.map Grid.ofRows
private theorem box36647_7_gram289_run0_eq : (box36647_7_gram287_right.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a998548054a96140518041502185a981a921546152a9614296216561949854925491546152425185a621a6426561949564)) = box36647_7_gram289_run0 := by decide +kernel

private def box36647_7_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram289_run0.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a998548054a96140518041502185a981a921546152a96142962165619498549254))).map Grid.toRows)
private def box36647_7_gram289_run8 : Option (Grid 11) := box36647_7_gram289_run8Rows.map Grid.ofRows
private theorem box36647_7_gram289_run8_eq : (box36647_7_gram289_run0.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a998548054a96140518041502185a981a921546152a96142962165619498549254)) = box36647_7_gram289_run8 := by decide +kernel

private def box36647_7_gram289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram289_run8.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a998548054a96140518041502185a981a9))).map Grid.toRows)
private def box36647_7_gram289_run16 : Option (Grid 11) := box36647_7_gram289_run16Rows.map Grid.ofRows
private theorem box36647_7_gram289_run16_eq : (box36647_7_gram289_run8.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a998548054a96140518041502185a981a9)) = box36647_7_gram289_run16 := by decide +kernel

private def box36647_7_gram289_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram289_run16.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a9))).map Grid.toRows)
private def box36647_7_gram289_run24 : Option (Grid 11) := box36647_7_gram289_run24Rows.map Grid.ofRows
private theorem box36647_7_gram289_run24_eq : (box36647_7_gram289_run16.bind (run row36647Orientation.signs 8 0x105440825042408180418120821082a9)) = box36647_7_gram289_run24 := by decide +kernel

private theorem box36647_7_gram289_run : box36647_7_gram287_right.bind (run row36647Orientation.signs 32 0x105440825042408180418120821082a998548054a96140518041502185a981a921546152a9614296216561949854925491546152425185a621a6426561949564) = box36647_7_gram289_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x105440825042408180418120821082a998548054a96140518041502185a981a921546152a9614296216561949854925491546152425185a621a6426561949564 box36647_7_gram289_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x105440825042408180418120821082a998548054a96140518041502185a981a921546152a96142962165619498549254 box36647_7_gram289_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x105440825042408180418120821082a998548054a96140518041502185a981a9 box36647_7_gram289_run16_eq (box36647_7_gram289_run24_eq)))

def box36647_7_gram289 : Tree 11 := .close 32 0x105440825042408180418120821082a998548054a96140518041502185a981a921546152a9614296216561949854925491546152425185a621a6426561949564
private theorem box36647_7_gram289_checked : box36647_7_gram289.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram287_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram289_run (by decide +kernel)

def box36647_7_gram287 : Tree 11 := .split 6 0x42969154425192a6a2659564 4 6 (-184985290096839) box36647_7_gram288 box36647_7_gram289
private theorem box36647_7_gram287_checked : box36647_7_gram287.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram283_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram287_run box36647_7_gram287_left_eq box36647_7_gram287_right_eq box36647_7_gram288_checked box36647_7_gram289_checked

def box36647_7_gram283 : Tree 11 := .split 4 0x6194915495644051 5 6 (159642561373885) box36647_7_gram284 box36647_7_gram287
private theorem box36647_7_gram283_checked : box36647_7_gram283.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram282_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram283_run box36647_7_gram283_left_eq box36647_7_gram283_right_eq box36647_7_gram284_checked box36647_7_gram287_checked

private def box36647_7_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram282_right.bind (run row36647Orientation.signs 8 0x925442969254429692544296925442969254429692544296925442969254429692a16194915495644251))).map Grid.toRows)
private def box36647_7_gram290_run0 : Option (Grid 11) := box36647_7_gram290_run0Rows.map Grid.ofRows
private theorem box36647_7_gram290_run0_eq : (box36647_7_gram282_right.bind (run row36647Orientation.signs 8 0x925442969254429692544296925442969254429692544296925442969254429692a16194915495644251)) = box36647_7_gram290_run0 := by decide +kernel

private def box36647_7_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram290_run0.bind (run row36647Orientation.signs 8 0x9254429692544296925442969254429692544296925442969254))).map Grid.toRows)
private def box36647_7_gram290_run8 : Option (Grid 11) := box36647_7_gram290_run8Rows.map Grid.ofRows
private theorem box36647_7_gram290_run8_eq : (box36647_7_gram290_run0.bind (run row36647Orientation.signs 8 0x9254429692544296925442969254429692544296925442969254)) = box36647_7_gram290_run8 := by decide +kernel

private def box36647_7_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram290_run8.bind (run row36647Orientation.signs 5 0x92544296925442969254))).map Grid.toRows)
private def box36647_7_gram290_run16 : Option (Grid 11) := box36647_7_gram290_run16Rows.map Grid.ofRows
private theorem box36647_7_gram290_run16_eq : (box36647_7_gram290_run8.bind (run row36647Orientation.signs 5 0x92544296925442969254)) = box36647_7_gram290_run16 := by decide +kernel

private theorem box36647_7_gram290_run : box36647_7_gram282_right.bind (run row36647Orientation.signs 21 0x925442969254429692544296925442969254429692544296925442969254429692a16194915495644251) = box36647_7_gram290_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x925442969254429692544296925442969254429692544296925442969254429692a16194915495644251 box36647_7_gram290_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x9254429692544296925442969254429692544296925442969254 box36647_7_gram290_run8_eq (box36647_7_gram290_run16_eq))

private def box36647_7_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram290_run16 0 0 5 6 (159642561373885) false).map Grid.toRows)
private def box36647_7_gram290_left : Option (Grid 11) := box36647_7_gram290_leftRows.map Grid.ofRows
private theorem box36647_7_gram290_left_eq : splitChild? row36647Orientation.signs box36647_7_gram290_run16 0 0 5 6 (159642561373885) false = box36647_7_gram290_left := by decide +kernel

private def box36647_7_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram290_run16 0 0 5 6 (159642561373885) true).map Grid.toRows)
private def box36647_7_gram290_right : Option (Grid 11) := box36647_7_gram290_rightRows.map Grid.ofRows
private theorem box36647_7_gram290_right_eq : splitChild? row36647Orientation.signs box36647_7_gram290_run16 0 0 5 6 (159642561373885) true = box36647_7_gram290_right := by decide +kernel

private def box36647_7_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram290_left.bind (run row36647Orientation.signs 8 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a961429691549562615292a191542154956292a1a9613120429691549562615292a181a9985491542154956292a1a96142969154956292a1a96191549562615292542154425121a9a9616152a05285a621a6a2654265))).map Grid.toRows)
private def box36647_7_gram291_run0 : Option (Grid 11) := box36647_7_gram291_run0Rows.map Grid.ofRows
private theorem box36647_7_gram291_run0_eq : (box36647_7_gram290_left.bind (run row36647Orientation.signs 8 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a961429691549562615292a191542154956292a1a9613120429691549562615292a181a9985491542154956292a1a96142969154956292a1a96191549562615292542154425121a9a9616152a05285a621a6a2654265)) = box36647_7_gram291_run0 := by decide +kernel

private def box36647_7_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram291_run0.bind (run row36647Orientation.signs 8 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a961429691549562615292a191542154956292a1a9613120429691549562615292a181a9985491542154956292a1a96142969154956292a1a961915495626152925421544251))).map Grid.toRows)
private def box36647_7_gram291_run8 : Option (Grid 11) := box36647_7_gram291_run8Rows.map Grid.ofRows
private theorem box36647_7_gram291_run8_eq : (box36647_7_gram291_run0.bind (run row36647Orientation.signs 8 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a961429691549562615292a191542154956292a1a9613120429691549562615292a181a9985491542154956292a1a96142969154956292a1a961915495626152925421544251)) = box36647_7_gram291_run8 := by decide +kernel

private def box36647_7_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram291_run8.bind (run row36647Orientation.signs 8 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a961429691549562615292a191542154956292a1a9613120429691549562615292a181a9985491542154956292a1a961429691549562))).map Grid.toRows)
private def box36647_7_gram291_run16 : Option (Grid 11) := box36647_7_gram291_run16Rows.map Grid.ofRows
private theorem box36647_7_gram291_run16_eq : (box36647_7_gram291_run8.bind (run row36647Orientation.signs 8 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a961429691549562615292a191542154956292a1a9613120429691549562615292a181a9985491542154956292a1a961429691549562)) = box36647_7_gram291_run16 := by decide +kernel

private def box36647_7_gram291_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram291_run16.bind (run row36647Orientation.signs 8 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a961429691549562615292a191542154956292a1a9613120429691549562615292a181a99854))).map Grid.toRows)
private def box36647_7_gram291_run24 : Option (Grid 11) := box36647_7_gram291_run24Rows.map Grid.ofRows
private theorem box36647_7_gram291_run24_eq : (box36647_7_gram291_run16.bind (run row36647Orientation.signs 8 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a961429691549562615292a191542154956292a1a9613120429691549562615292a181a99854)) = box36647_7_gram291_run24 := by decide +kernel

private def box36647_7_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram291_run24.bind (run row36647Orientation.signs 8 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a961429691549562615292a191542154956292a1a961))).map Grid.toRows)
private def box36647_7_gram291_run32 : Option (Grid 11) := box36647_7_gram291_run32Rows.map Grid.ofRows
private theorem box36647_7_gram291_run32_eq : (box36647_7_gram291_run24.bind (run row36647Orientation.signs 8 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a961429691549562615292a191542154956292a1a961)) = box36647_7_gram291_run32 := by decide +kernel

private def box36647_7_gram291_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram291_run32.bind (run row36647Orientation.signs 8 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a96142969154))).map Grid.toRows)
private def box36647_7_gram291_run40 : Option (Grid 11) := box36647_7_gram291_run40Rows.map Grid.ofRows
private theorem box36647_7_gram291_run40_eq : (box36647_7_gram291_run32.bind (run row36647Orientation.signs 8 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a96142969154)) = box36647_7_gram291_run40 := by decide +kernel

private def box36647_7_gram291_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram291_run40.bind (run row36647Orientation.signs 8 0x85a9429698549254915421549562615292a1a9613120321085a94296))).map Grid.toRows)
private def box36647_7_gram291_run48 : Option (Grid 11) := box36647_7_gram291_run48Rows.map Grid.ofRows
private theorem box36647_7_gram291_run48_eq : (box36647_7_gram291_run40.bind (run row36647Orientation.signs 8 0x85a9429698549254915421549562615292a1a9613120321085a94296)) = box36647_7_gram291_run48 := by decide +kernel

private def box36647_7_gram291_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram291_run48.bind (run row36647Orientation.signs 6 0x85a942969854925491542154))).map Grid.toRows)
private def box36647_7_gram291_run56 : Option (Grid 11) := box36647_7_gram291_run56Rows.map Grid.ofRows
private theorem box36647_7_gram291_run56_eq : (box36647_7_gram291_run48.bind (run row36647Orientation.signs 6 0x85a942969854925491542154)) = box36647_7_gram291_run56 := by decide +kernel

private theorem box36647_7_gram291_run : box36647_7_gram290_left.bind (run row36647Orientation.signs 62 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a961429691549562615292a191542154956292a1a9613120429691549562615292a181a9985491542154956292a1a96142969154956292a1a96191549562615292542154425121a9a9616152a05285a621a6a2654265) = box36647_7_gram291_run56 :=
  run_from_eq row36647Orientation.signs 8 54 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a961429691549562615292a191542154956292a1a9613120429691549562615292a181a9985491542154956292a1a96142969154956292a1a96191549562615292542154425121a9a9616152a05285a621a6a2654265 box36647_7_gram291_run0_eq (run_from_eq row36647Orientation.signs 8 46 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a961429691549562615292a191542154956292a1a9613120429691549562615292a181a9985491542154956292a1a96142969154956292a1a961915495626152925421544251 box36647_7_gram291_run8_eq (run_from_eq row36647Orientation.signs 8 38 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a961429691549562615292a191542154956292a1a9613120429691549562615292a181a9985491542154956292a1a961429691549562 box36647_7_gram291_run16_eq (run_from_eq row36647Orientation.signs 8 30 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a961429691549562615292a191542154956292a1a9613120429691549562615292a181a99854 box36647_7_gram291_run24_eq (run_from_eq row36647Orientation.signs 8 22 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a961429691549562615292a191542154956292a1a961 box36647_7_gram291_run32_eq (run_from_eq row36647Orientation.signs 8 14 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a96142969154 box36647_7_gram291_run40_eq (run_from_eq row36647Orientation.signs 8 6 0x85a9429698549254915421549562615292a1a9613120321085a94296 box36647_7_gram291_run48_eq (box36647_7_gram291_run56_eq)))))))

private def box36647_7_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram291_run56 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram291_left : Option (Grid 11) := box36647_7_gram291_leftRows.map Grid.ofRows
private theorem box36647_7_gram291_left_eq : splitChild? row36647Orientation.signs box36647_7_gram291_run56 0 0 4 6 (-184985290096839) false = box36647_7_gram291_left := by decide +kernel

private def box36647_7_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram291_run56 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram291_right : Option (Grid 11) := box36647_7_gram291_rightRows.map Grid.ofRows
private theorem box36647_7_gram291_right_eq : splitChild? row36647Orientation.signs box36647_7_gram291_run56 0 0 4 6 (-184985290096839) true = box36647_7_gram291_right := by decide +kernel

private def box36647_7_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram291_left.bind (run row36647Orientation.signs 8 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a8429698549254815421548054a3929382a45250424081a96140515021821085a982a94296985492549154815421546152a9618041321085a94296a4659564985492549154815421549562a452615292a1a9614051502131203210))).map Grid.toRows)
private def box36647_7_gram292_run0 : Option (Grid 11) := box36647_7_gram292_run0Rows.map Grid.ofRows
private theorem box36647_7_gram292_run0_eq : (box36647_7_gram291_left.bind (run row36647Orientation.signs 8 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a8429698549254815421548054a3929382a45250424081a96140515021821085a982a94296985492549154815421546152a9618041321085a94296a4659564985492549154815421549562a452615292a1a9614051502131203210)) = box36647_7_gram292_run0 := by decide +kernel

private def box36647_7_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram292_run0.bind (run row36647Orientation.signs 8 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a8429698549254815421548054a3929382a45250424081a96140515021821085a982a94296985492549154815421546152a9618041321085a94296a4659564985492549154815421549562))).map Grid.toRows)
private def box36647_7_gram292_run8 : Option (Grid 11) := box36647_7_gram292_run8Rows.map Grid.ofRows
private theorem box36647_7_gram292_run8_eq : (box36647_7_gram292_run0.bind (run row36647Orientation.signs 8 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a8429698549254815421548054a3929382a45250424081a96140515021821085a982a94296985492549154815421546152a9618041321085a94296a4659564985492549154815421549562)) = box36647_7_gram292_run8 := by decide +kernel

private def box36647_7_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram292_run8.bind (run row36647Orientation.signs 8 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a8429698549254815421548054a3929382a45250424081a96140515021821085a982a94296985492549154815421546152a9618041321085a94296))).map Grid.toRows)
private def box36647_7_gram292_run16 : Option (Grid 11) := box36647_7_gram292_run16Rows.map Grid.ofRows
private theorem box36647_7_gram292_run16_eq : (box36647_7_gram292_run8.bind (run row36647Orientation.signs 8 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a8429698549254815421548054a3929382a45250424081a96140515021821085a982a94296985492549154815421546152a9618041321085a94296)) = box36647_7_gram292_run16 := by decide +kernel

private def box36647_7_gram292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram292_run16.bind (run row36647Orientation.signs 8 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a8429698549254815421548054a3929382a45250424081a96140515021821085a982a94296985492549154))).map Grid.toRows)
private def box36647_7_gram292_run24 : Option (Grid 11) := box36647_7_gram292_run24Rows.map Grid.ofRows
private theorem box36647_7_gram292_run24_eq : (box36647_7_gram292_run16.bind (run row36647Orientation.signs 8 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a8429698549254815421548054a3929382a45250424081a96140515021821085a982a94296985492549154)) = box36647_7_gram292_run24 := by decide +kernel

private def box36647_7_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram292_run24.bind (run row36647Orientation.signs 8 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a8429698549254815421548054a3929382a45250424081a9614051))).map Grid.toRows)
private def box36647_7_gram292_run32 : Option (Grid 11) := box36647_7_gram292_run32Rows.map Grid.ofRows
private theorem box36647_7_gram292_run32_eq : (box36647_7_gram292_run24.bind (run row36647Orientation.signs 8 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a8429698549254815421548054a3929382a45250424081a9614051)) = box36647_7_gram292_run32 := by decide +kernel

private def box36647_7_gram292_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram292_run32.bind (run row36647Orientation.signs 8 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a842969854925481542154))).map Grid.toRows)
private def box36647_7_gram292_run40 : Option (Grid 11) := box36647_7_gram292_run40Rows.map Grid.ofRows
private theorem box36647_7_gram292_run40_eq : (box36647_7_gram292_run32.bind (run row36647Orientation.signs 8 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a842969854925481542154)) = box36647_7_gram292_run40 := by decide +kernel

private def box36647_7_gram292_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram292_run40.bind (run row36647Orientation.signs 8 0x20a660a5a0655084a08350826052a342804250424081405150418021502181208210))).map Grid.toRows)
private def box36647_7_gram292_run48 : Option (Grid 11) := box36647_7_gram292_run48Rows.map Grid.ofRows
private theorem box36647_7_gram292_run48_eq : (box36647_7_gram292_run40.bind (run row36647Orientation.signs 8 0x20a660a5a0655084a08350826052a342804250424081405150418021502181208210)) = box36647_7_gram292_run48 := by decide +kernel

private def box36647_7_gram292_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram292_run48.bind (run row36647Orientation.signs 8 0x20a660a5a0655084a08350826052a3428042))).map Grid.toRows)
private def box36647_7_gram292_run56 : Option (Grid 11) := box36647_7_gram292_run56Rows.map Grid.ofRows
private theorem box36647_7_gram292_run56_eq : (box36647_7_gram292_run48.bind (run row36647Orientation.signs 8 0x20a660a5a0655084a08350826052a3428042)) = box36647_7_gram292_run56 := by decide +kernel

private def box36647_7_gram292_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram292_run56.bind (run row36647Orientation.signs 1 0x20a6))).map Grid.toRows)
private def box36647_7_gram292_run64 : Option (Grid 11) := box36647_7_gram292_run64Rows.map Grid.ofRows
private theorem box36647_7_gram292_run64_eq : (box36647_7_gram292_run56.bind (run row36647Orientation.signs 1 0x20a6)) = box36647_7_gram292_run64 := by decide +kernel

private theorem box36647_7_gram292_run : box36647_7_gram291_left.bind (run row36647Orientation.signs 65 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a8429698549254815421548054a3929382a45250424081a96140515021821085a982a94296985492549154815421546152a9618041321085a94296a4659564985492549154815421549562a452615292a1a9614051502131203210) = box36647_7_gram292_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a8429698549254815421548054a3929382a45250424081a96140515021821085a982a94296985492549154815421546152a9618041321085a94296a4659564985492549154815421549562a452615292a1a9614051502131203210 box36647_7_gram292_run0_eq (run_from_eq row36647Orientation.signs 8 49 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a8429698549254815421548054a3929382a45250424081a96140515021821085a982a94296985492549154815421546152a9618041321085a94296a4659564985492549154815421549562 box36647_7_gram292_run8_eq (run_from_eq row36647Orientation.signs 8 41 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a8429698549254815421548054a3929382a45250424081a96140515021821085a982a94296985492549154815421546152a9618041321085a94296 box36647_7_gram292_run16_eq (run_from_eq row36647Orientation.signs 8 33 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a8429698549254815421548054a3929382a45250424081a96140515021821085a982a94296985492549154 box36647_7_gram292_run24_eq (run_from_eq row36647Orientation.signs 8 25 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a8429698549254815421548054a3929382a45250424081a9614051 box36647_7_gram292_run32_eq (run_from_eq row36647Orientation.signs 8 17 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a842969854925481542154 box36647_7_gram292_run40_eq (run_from_eq row36647Orientation.signs 8 9 0x20a660a5a0655084a08350826052a342804250424081405150418021502181208210 box36647_7_gram292_run48_eq (run_from_eq row36647Orientation.signs 8 1 0x20a660a5a0655084a08350826052a3428042 box36647_7_gram292_run56_eq (box36647_7_gram292_run64_eq))))))))

def box36647_7_gram292 : Tree 11 := .close 65 0x20a660a5a0655084a08350826052a34280425042408140515041802150218120821085a982a943a8429698549254815421548054a3929382a45250424081a96140515021821085a982a94296985492549154815421546152a9618041321085a94296a4659564985492549154815421549562a452615292a1a9614051502131203210
private theorem box36647_7_gram292_checked : box36647_7_gram292.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram291_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram292_run (by decide +kernel)

private def box36647_7_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram291_right.bind (run row36647Orientation.signs 8 0x542040a8a065a08450848054a45260524081506140518041502185a961949854915481542154a961405185a9a465426561949564a961))).map Grid.toRows)
private def box36647_7_gram293_run0 : Option (Grid 11) := box36647_7_gram293_run0Rows.map Grid.ofRows
private theorem box36647_7_gram293_run0_eq : (box36647_7_gram291_right.bind (run row36647Orientation.signs 8 0x542040a8a065a08450848054a45260524081506140518041502185a961949854915481542154a961405185a9a465426561949564a961)) = box36647_7_gram293_run0 := by decide +kernel

private def box36647_7_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram293_run0.bind (run row36647Orientation.signs 8 0x542040a8a065a08450848054a45260524081506140518041502185a961949854915481542154))).map Grid.toRows)
private def box36647_7_gram293_run8 : Option (Grid 11) := box36647_7_gram293_run8Rows.map Grid.ofRows
private theorem box36647_7_gram293_run8_eq : (box36647_7_gram293_run0.bind (run row36647Orientation.signs 8 0x542040a8a065a08450848054a45260524081506140518041502185a961949854915481542154)) = box36647_7_gram293_run8 := by decide +kernel

private def box36647_7_gram293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram293_run8.bind (run row36647Orientation.signs 8 0x542040a8a065a08450848054a4526052408150614051))).map Grid.toRows)
private def box36647_7_gram293_run16 : Option (Grid 11) := box36647_7_gram293_run16Rows.map Grid.ofRows
private theorem box36647_7_gram293_run16_eq : (box36647_7_gram293_run8.bind (run row36647Orientation.signs 8 0x542040a8a065a08450848054a4526052408150614051)) = box36647_7_gram293_run16 := by decide +kernel

private def box36647_7_gram293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram293_run16.bind (run row36647Orientation.signs 3 0x542040a8a065))).map Grid.toRows)
private def box36647_7_gram293_run24 : Option (Grid 11) := box36647_7_gram293_run24Rows.map Grid.ofRows
private theorem box36647_7_gram293_run24_eq : (box36647_7_gram293_run16.bind (run row36647Orientation.signs 3 0x542040a8a065)) = box36647_7_gram293_run24 := by decide +kernel

private theorem box36647_7_gram293_run : box36647_7_gram291_right.bind (run row36647Orientation.signs 27 0x542040a8a065a08450848054a45260524081506140518041502185a961949854915481542154a961405185a9a465426561949564a961) = box36647_7_gram293_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x542040a8a065a08450848054a45260524081506140518041502185a961949854915481542154a961405185a9a465426561949564a961 box36647_7_gram293_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x542040a8a065a08450848054a45260524081506140518041502185a961949854915481542154 box36647_7_gram293_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x542040a8a065a08450848054a4526052408150614051 box36647_7_gram293_run16_eq (box36647_7_gram293_run24_eq)))

def box36647_7_gram293 : Tree 11 := .close 27 0x542040a8a065a08450848054a45260524081506140518041502185a961949854915481542154a961405185a9a465426561949564a961
private theorem box36647_7_gram293_checked : box36647_7_gram293.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram291_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram293_run (by decide +kernel)

def box36647_7_gram291 : Tree 11 := .split 62 0x85a9429698549254915421549562615292a1a9613120321085a94296925491542154956292a1a961429691549562615292a191542154956292a1a9613120429691549562615292a181a9985491542154956292a1a96142969154956292a1a96191549562615292542154425121a9a9616152a05285a621a6a2654265 4 6 (-184985290096839) box36647_7_gram292 box36647_7_gram293
private theorem box36647_7_gram291_checked : box36647_7_gram291.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram290_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram291_run box36647_7_gram291_left_eq box36647_7_gram291_right_eq box36647_7_gram292_checked box36647_7_gram293_checked

private def box36647_7_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram290_right.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a942969854925491548154215495626152a96142514051312085a981a9429698549254915421549562615292a1a961425121a985a64296927676a5619492549154a7526152a961425121a5a26561949564915461549562))).map Grid.toRows)
private def box36647_7_gram294_run0 : Option (Grid 11) := box36647_7_gram294_run0Rows.map Grid.ofRows
private theorem box36647_7_gram294_run0_eq : (box36647_7_gram290_right.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a942969854925491548154215495626152a96142514051312085a981a9429698549254915421549562615292a1a961425121a985a64296927676a5619492549154a7526152a961425121a5a26561949564915461549562)) = box36647_7_gram294_run0 := by decide +kernel

private def box36647_7_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram294_run0.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a942969854925491548154215495626152a96142514051312085a981a9429698549254915421549562615292a1a961425121a985a64296927676a5619492549154a7526152a961))).map Grid.toRows)
private def box36647_7_gram294_run8 : Option (Grid 11) := box36647_7_gram294_run8Rows.map Grid.ofRows
private theorem box36647_7_gram294_run8_eq : (box36647_7_gram294_run0.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a942969854925491548154215495626152a96142514051312085a981a9429698549254915421549562615292a1a961425121a985a64296927676a5619492549154a7526152a961)) = box36647_7_gram294_run8 := by decide +kernel

private def box36647_7_gram294_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram294_run8.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a942969854925491548154215495626152a96142514051312085a981a9429698549254915421549562615292a1a961425121a985a64296))).map Grid.toRows)
private def box36647_7_gram294_run16 : Option (Grid 11) := box36647_7_gram294_run16Rows.map Grid.ofRows
private theorem box36647_7_gram294_run16_eq : (box36647_7_gram294_run8.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a942969854925491548154215495626152a96142514051312085a981a9429698549254915421549562615292a1a961425121a985a64296)) = box36647_7_gram294_run16 := by decide +kernel

private def box36647_7_gram294_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram294_run16.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a942969854925491548154215495626152a96142514051312085a981a942969854925491542154))).map Grid.toRows)
private def box36647_7_gram294_run24 : Option (Grid 11) := box36647_7_gram294_run24Rows.map Grid.ofRows
private theorem box36647_7_gram294_run24_eq : (box36647_7_gram294_run16.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a942969854925491548154215495626152a96142514051312085a981a942969854925491542154)) = box36647_7_gram294_run24 := by decide +kernel

private def box36647_7_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram294_run24.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a942969854925491548154215495626152a96142514051))).map Grid.toRows)
private def box36647_7_gram294_run32 : Option (Grid 11) := box36647_7_gram294_run32Rows.map Grid.ofRows
private theorem box36647_7_gram294_run32_eq : (box36647_7_gram294_run24.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a942969854925491548154215495626152a96142514051)) = box36647_7_gram294_run32 := by decide +kernel

private def box36647_7_gram294_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram294_run32.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a9429698549254))).map Grid.toRows)
private def box36647_7_gram294_run40 : Option (Grid 11) := box36647_7_gram294_run40Rows.map Grid.ofRows
private theorem box36647_7_gram294_run40_eq : (box36647_7_gram294_run32.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a9429698549254)) = box36647_7_gram294_run40 := by decide +kernel

private def box36647_7_gram294_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram294_run40.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051))).map Grid.toRows)
private def box36647_7_gram294_run48 : Option (Grid 11) := box36647_7_gram294_run48Rows.map Grid.ofRows
private theorem box36647_7_gram294_run48_eq : (box36647_7_gram294_run40.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051)) = box36647_7_gram294_run48 := by decide +kernel

private def box36647_7_gram294_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram294_run48.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a842969854925481542154))).map Grid.toRows)
private def box36647_7_gram294_run56 : Option (Grid 11) := box36647_7_gram294_run56Rows.map Grid.ofRows
private theorem box36647_7_gram294_run56_eq : (box36647_7_gram294_run48.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a842969854925481542154)) = box36647_7_gram294_run56 := by decide +kernel

private def box36647_7_gram294_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram294_run56.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a342504240815061405180215021812082103210))).map Grid.toRows)
private def box36647_7_gram294_run64 : Option (Grid 11) := box36647_7_gram294_run64Rows.map Grid.ofRows
private theorem box36647_7_gram294_run64_eq : (box36647_7_gram294_run56.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a342504240815061405180215021812082103210)) = box36647_7_gram294_run64 := by decide +kernel

private def box36647_7_gram294_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram294_run64.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a3425042))).map Grid.toRows)
private def box36647_7_gram294_run72 : Option (Grid 11) := box36647_7_gram294_run72Rows.map Grid.ofRows
private theorem box36647_7_gram294_run72_eq : (box36647_7_gram294_run64.bind (run row36647Orientation.signs 8 0x50a660a55084a08350826052a3425042)) = box36647_7_gram294_run72 := by decide +kernel

private theorem box36647_7_gram294_run : box36647_7_gram290_right.bind (run row36647Orientation.signs 80 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a942969854925491548154215495626152a96142514051312085a981a9429698549254915421549562615292a1a961425121a985a64296927676a5619492549154a7526152a961425121a5a26561949564915461549562) = box36647_7_gram294_run72 :=
  run_from_eq row36647Orientation.signs 8 72 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a942969854925491548154215495626152a96142514051312085a981a9429698549254915421549562615292a1a961425121a985a64296927676a5619492549154a7526152a961425121a5a26561949564915461549562 box36647_7_gram294_run0_eq (run_from_eq row36647Orientation.signs 8 64 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a942969854925491548154215495626152a96142514051312085a981a9429698549254915421549562615292a1a961425121a985a64296927676a5619492549154a7526152a961 box36647_7_gram294_run8_eq (run_from_eq row36647Orientation.signs 8 56 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a942969854925491548154215495626152a96142514051312085a981a9429698549254915421549562615292a1a961425121a985a64296 box36647_7_gram294_run16_eq (run_from_eq row36647Orientation.signs 8 48 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a942969854925491548154215495626152a96142514051312085a981a942969854925491542154 box36647_7_gram294_run24_eq (run_from_eq row36647Orientation.signs 8 40 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a942969854925491548154215495626152a96142514051 box36647_7_gram294_run32_eq (run_from_eq row36647Orientation.signs 8 32 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a9429698549254 box36647_7_gram294_run40_eq (run_from_eq row36647Orientation.signs 8 24 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051 box36647_7_gram294_run48_eq (run_from_eq row36647Orientation.signs 8 16 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a842969854925481542154 box36647_7_gram294_run56_eq (run_from_eq row36647Orientation.signs 8 8 0x50a660a55084a08350826052a342504240815061405180215021812082103210 box36647_7_gram294_run64_eq (box36647_7_gram294_run72_eq)))))))))

def box36647_7_gram294 : Tree 11 := .close 80 0x50a660a55084a08350826052a34250424081506140518021502181208210321085a982a943a8429698549254815421548054a39293729562a4526152a9614051804150213120321085a942969854925491548154215495626152a96142514051312085a981a9429698549254915421549562615292a1a961425121a985a64296927676a5619492549154a7526152a961425121a5a26561949564915461549562
private theorem box36647_7_gram294_checked : box36647_7_gram294.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram290_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram294_run (by decide +kernel)

def box36647_7_gram290 : Tree 11 := .split 21 0x925442969254429692544296925442969254429692544296925442969254429692a16194915495644251 5 6 (159642561373885) box36647_7_gram291 box36647_7_gram294
private theorem box36647_7_gram290_checked : box36647_7_gram290.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram282_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram290_run box36647_7_gram290_left_eq box36647_7_gram290_right_eq box36647_7_gram291_checked box36647_7_gram294_checked

def box36647_7_gram282 : Tree 11 := .split 5 0xa96482a6a49686949864 4 5 (32928917759122) box36647_7_gram283 box36647_7_gram290
private theorem box36647_7_gram282_checked : box36647_7_gram282.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram281_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram282_run box36647_7_gram282_left_eq box36647_7_gram282_right_eq box36647_7_gram283_checked box36647_7_gram290_checked

private def box36647_7_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram281_right.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_7_gram295_run0 : Option (Grid 11) := box36647_7_gram295_run0Rows.map Grid.ofRows
private theorem box36647_7_gram295_run0_eq : (box36647_7_gram281_right.bind (run row36647Orientation.signs 1 0xa964)) = box36647_7_gram295_run0 := by decide +kernel

private theorem box36647_7_gram295_run : box36647_7_gram281_right.bind (run row36647Orientation.signs 1 0xa964) = box36647_7_gram295_run0 :=
  box36647_7_gram295_run0_eq

private def box36647_7_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram295_run0 0 0 4 5 (32928917759122) false).map Grid.toRows)
private def box36647_7_gram295_left : Option (Grid 11) := box36647_7_gram295_leftRows.map Grid.ofRows
private theorem box36647_7_gram295_left_eq : splitChild? row36647Orientation.signs box36647_7_gram295_run0 0 0 4 5 (32928917759122) false = box36647_7_gram295_left := by decide +kernel

private def box36647_7_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram295_run0 0 0 4 5 (32928917759122) true).map Grid.toRows)
private def box36647_7_gram295_right : Option (Grid 11) := box36647_7_gram295_rightRows.map Grid.ofRows
private theorem box36647_7_gram295_right_eq : splitChild? row36647Orientation.signs box36647_7_gram295_run0 0 0 4 5 (32928917759122) true = box36647_7_gram295_right := by decide +kernel

private def box36647_7_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram295_left.bind (run row36647Orientation.signs 8 0x52646542425121949254915495646452425121a6426561949154615242a6a4659564a451))).map Grid.toRows)
private def box36647_7_gram296_run0 : Option (Grid 11) := box36647_7_gram296_run0Rows.map Grid.ofRows
private theorem box36647_7_gram296_run0_eq : (box36647_7_gram295_left.bind (run row36647Orientation.signs 8 0x52646542425121949254915495646452425121a6426561949154615242a6a4659564a451)) = box36647_7_gram296_run0 := by decide +kernel

private def box36647_7_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram296_run0.bind (run row36647Orientation.signs 8 0x52646542425121949254915495646452425121a6))).map Grid.toRows)
private def box36647_7_gram296_run8 : Option (Grid 11) := box36647_7_gram296_run8Rows.map Grid.ofRows
private theorem box36647_7_gram296_run8_eq : (box36647_7_gram296_run0.bind (run row36647Orientation.signs 8 0x52646542425121949254915495646452425121a6)) = box36647_7_gram296_run8 := by decide +kernel

private def box36647_7_gram296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram296_run8.bind (run row36647Orientation.signs 2 0x52646542))).map Grid.toRows)
private def box36647_7_gram296_run16 : Option (Grid 11) := box36647_7_gram296_run16Rows.map Grid.ofRows
private theorem box36647_7_gram296_run16_eq : (box36647_7_gram296_run8.bind (run row36647Orientation.signs 2 0x52646542)) = box36647_7_gram296_run16 := by decide +kernel

private theorem box36647_7_gram296_run : box36647_7_gram295_left.bind (run row36647Orientation.signs 18 0x52646542425121949254915495646452425121a6426561949154615242a6a4659564a451) = box36647_7_gram296_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x52646542425121949254915495646452425121a6426561949154615242a6a4659564a451 box36647_7_gram296_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x52646542425121949254915495646452425121a6 box36647_7_gram296_run8_eq (box36647_7_gram296_run16_eq))

def box36647_7_gram296 : Tree 11 := .close 18 0x52646542425121949254915495646452425121a6426561949154615242a6a4659564a451
private theorem box36647_7_gram296_checked : box36647_7_gram296.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram295_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram296_run (by decide +kernel)

private def box36647_7_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram295_right.bind (run row36647Orientation.signs 8 0x52646452425121a9a265915495626542425121a9426592544251429692a1a961615221a6615221a66194915461529564))).map Grid.toRows)
private def box36647_7_gram297_run0 : Option (Grid 11) := box36647_7_gram297_run0Rows.map Grid.ofRows
private theorem box36647_7_gram297_run0_eq : (box36647_7_gram295_right.bind (run row36647Orientation.signs 8 0x52646452425121a9a265915495626542425121a9426592544251429692a1a961615221a6615221a66194915461529564)) = box36647_7_gram297_run0 := by decide +kernel

private def box36647_7_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram297_run0.bind (run row36647Orientation.signs 8 0x52646452425121a9a265915495626542425121a9426592544251429692a1a961))).map Grid.toRows)
private def box36647_7_gram297_run8 : Option (Grid 11) := box36647_7_gram297_run8Rows.map Grid.ofRows
private theorem box36647_7_gram297_run8_eq : (box36647_7_gram297_run0.bind (run row36647Orientation.signs 8 0x52646452425121a9a265915495626542425121a9426592544251429692a1a961)) = box36647_7_gram297_run8 := by decide +kernel

private def box36647_7_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram297_run8.bind (run row36647Orientation.signs 8 0x52646452425121a9a265915495626542))).map Grid.toRows)
private def box36647_7_gram297_run16 : Option (Grid 11) := box36647_7_gram297_run16Rows.map Grid.ofRows
private theorem box36647_7_gram297_run16_eq : (box36647_7_gram297_run8.bind (run row36647Orientation.signs 8 0x52646452425121a9a265915495626542)) = box36647_7_gram297_run16 := by decide +kernel

private theorem box36647_7_gram297_run : box36647_7_gram295_right.bind (run row36647Orientation.signs 24 0x52646452425121a9a265915495626542425121a9426592544251429692a1a961615221a6615221a66194915461529564) = box36647_7_gram297_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x52646452425121a9a265915495626542425121a9426592544251429692a1a961615221a6615221a66194915461529564 box36647_7_gram297_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x52646452425121a9a265915495626542425121a9426592544251429692a1a961 box36647_7_gram297_run8_eq (box36647_7_gram297_run16_eq))

def box36647_7_gram297 : Tree 11 := .close 24 0x52646452425121a9a265915495626542425121a9426592544251429692a1a961615221a6615221a66194915461529564
private theorem box36647_7_gram297_checked : box36647_7_gram297.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram295_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram297_run (by decide +kernel)

def box36647_7_gram295 : Tree 11 := .split 1 0xa964 4 5 (32928917759122) box36647_7_gram296 box36647_7_gram297
private theorem box36647_7_gram295_checked : box36647_7_gram295.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram281_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram295_run box36647_7_gram295_left_eq box36647_7_gram295_right_eq box36647_7_gram296_checked box36647_7_gram297_checked

def box36647_7_gram281 : Tree 11 := .split 0 0x0 4 6 (-172313925735363) box36647_7_gram282 box36647_7_gram295
theorem box36647_7_gram281_checked : box36647_7_gram281.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram253_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram281_run box36647_7_gram281_left_eq box36647_7_gram281_right_eq box36647_7_gram282_checked box36647_7_gram295_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
