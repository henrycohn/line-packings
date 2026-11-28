module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

/-! # Gram checks for row 36647 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_4_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram314_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_4_gram315_run0 : Option (Grid 11) := box36647_4_gram315_run0Rows.map Grid.ofRows
private theorem box36647_4_gram315_run0_eq : (box36647_4_gram314_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_4_gram315_run0 := by decide +kernel

private theorem box36647_4_gram315_run : box36647_4_gram314_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_4_gram315_run0 :=
  box36647_4_gram315_run0_eq

private def box36647_4_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram315_run0 0 0 4 6 (-145103347932144) false).map Grid.toRows)
private def box36647_4_gram315_left : Option (Grid 11) := box36647_4_gram315_leftRows.map Grid.ofRows
private theorem box36647_4_gram315_left_eq : splitChild? row36647Orientation.signs box36647_4_gram315_run0 0 0 4 6 (-145103347932144) false = box36647_4_gram315_left := by decide +kernel

private def box36647_4_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram315_run0 0 0 4 6 (-145103347932144) true).map Grid.toRows)
private def box36647_4_gram315_right : Option (Grid 11) := box36647_4_gram315_rightRows.map Grid.ofRows
private theorem box36647_4_gram315_right_eq : splitChild? row36647Orientation.signs box36647_4_gram315_run0 0 0 4 6 (-145103347932144) true = box36647_4_gram315_right := by decide +kernel

private def box36647_4_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram315_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
private def box36647_4_gram316_run0 : Option (Grid 11) := box36647_4_gram316_run0Rows.map Grid.ofRows
private theorem box36647_4_gram316_run0_eq : (box36647_4_gram315_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_4_gram316_run0 := by decide +kernel

private theorem box36647_4_gram316_run : box36647_4_gram315_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_4_gram316_run0 :=
  box36647_4_gram316_run0_eq

private def box36647_4_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram316_run0 0 0 5 6 (42575925275774) false).map Grid.toRows)
private def box36647_4_gram316_left : Option (Grid 11) := box36647_4_gram316_leftRows.map Grid.ofRows
private theorem box36647_4_gram316_left_eq : splitChild? row36647Orientation.signs box36647_4_gram316_run0 0 0 5 6 (42575925275774) false = box36647_4_gram316_left := by decide +kernel

private def box36647_4_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram316_run0 0 0 5 6 (42575925275774) true).map Grid.toRows)
private def box36647_4_gram316_right : Option (Grid 11) := box36647_4_gram316_rightRows.map Grid.ofRows
private theorem box36647_4_gram316_right_eq : splitChild? row36647Orientation.signs box36647_4_gram316_run0 0 0 5 6 (42575925275774) true = box36647_4_gram316_right := by decide +kernel

private def box36647_4_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram316_left.bind (run row36647Orientation.signs 5 0x65a2a26565a261a5a265))).map Grid.toRows)
private def box36647_4_gram317_run0 : Option (Grid 11) := box36647_4_gram317_run0Rows.map Grid.ofRows
private theorem box36647_4_gram317_run0_eq : (box36647_4_gram316_left.bind (run row36647Orientation.signs 5 0x65a2a26565a261a5a265)) = box36647_4_gram317_run0 := by decide +kernel

private theorem box36647_4_gram317_run : box36647_4_gram316_left.bind (run row36647Orientation.signs 5 0x65a2a26565a261a5a265) = box36647_4_gram317_run0 :=
  box36647_4_gram317_run0_eq

private def box36647_4_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram317_run0 0 0 4 5 (119471492268051) false).map Grid.toRows)
private def box36647_4_gram317_left : Option (Grid 11) := box36647_4_gram317_leftRows.map Grid.ofRows
private theorem box36647_4_gram317_left_eq : splitChild? row36647Orientation.signs box36647_4_gram317_run0 0 0 4 5 (119471492268051) false = box36647_4_gram317_left := by decide +kernel

private def box36647_4_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram317_run0 0 0 4 5 (119471492268051) true).map Grid.toRows)
private def box36647_4_gram317_right : Option (Grid 11) := box36647_4_gram317_rightRows.map Grid.ofRows
private theorem box36647_4_gram317_right_eq : splitChild? row36647Orientation.signs box36647_4_gram317_run0 0 0 4 5 (119471492268051) true = box36647_4_gram317_right := by decide +kernel

private def box36647_4_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram317_left.bind (run row36647Orientation.signs 2 0x61949154))).map Grid.toRows)
private def box36647_4_gram318_run0 : Option (Grid 11) := box36647_4_gram318_run0Rows.map Grid.ofRows
private theorem box36647_4_gram318_run0_eq : (box36647_4_gram317_left.bind (run row36647Orientation.signs 2 0x61949154)) = box36647_4_gram318_run0 := by decide +kernel

private theorem box36647_4_gram318_run : box36647_4_gram317_left.bind (run row36647Orientation.signs 2 0x61949154) = box36647_4_gram318_run0 :=
  box36647_4_gram318_run0_eq

private def box36647_4_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram318_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram318_left : Option (Grid 11) := box36647_4_gram318_leftRows.map Grid.ofRows
private theorem box36647_4_gram318_left_eq : splitChild? row36647Orientation.signs box36647_4_gram318_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram318_left := by decide +kernel

private def box36647_4_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram318_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram318_right : Option (Grid 11) := box36647_4_gram318_rightRows.map Grid.ofRows
private theorem box36647_4_gram318_right_eq : splitChild? row36647Orientation.signs box36647_4_gram318_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram318_right := by decide +kernel

private def box36647_4_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram318_left.bind (run row36647Orientation.signs 8 0x814081a980a940a88073a0626052984287427042a961905160514051502182a992a62165615474925042a961425192a621a6a46542656194a9649864915482a642a6a4967495a46586949564))).map Grid.toRows)
private def box36647_4_gram319_run0 : Option (Grid 11) := box36647_4_gram319_run0Rows.map Grid.ofRows
private theorem box36647_4_gram319_run0_eq : (box36647_4_gram318_left.bind (run row36647Orientation.signs 8 0x814081a980a940a88073a0626052984287427042a961905160514051502182a992a62165615474925042a961425192a621a6a46542656194a9649864915482a642a6a4967495a46586949564)) = box36647_4_gram319_run0 := by decide +kernel

private def box36647_4_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram319_run0.bind (run row36647Orientation.signs 8 0x814081a980a940a88073a0626052984287427042a961905160514051502182a992a62165615474925042a961425192a621a6a46542656194a9649864))).map Grid.toRows)
private def box36647_4_gram319_run8 : Option (Grid 11) := box36647_4_gram319_run8Rows.map Grid.ofRows
private theorem box36647_4_gram319_run8_eq : (box36647_4_gram319_run0.bind (run row36647Orientation.signs 8 0x814081a980a940a88073a0626052984287427042a961905160514051502182a992a62165615474925042a961425192a621a6a46542656194a9649864)) = box36647_4_gram319_run8 := by decide +kernel

private def box36647_4_gram319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram319_run8.bind (run row36647Orientation.signs 8 0x814081a980a940a88073a0626052984287427042a961905160514051502182a992a62165615474925042a961))).map Grid.toRows)
private def box36647_4_gram319_run16 : Option (Grid 11) := box36647_4_gram319_run16Rows.map Grid.ofRows
private theorem box36647_4_gram319_run16_eq : (box36647_4_gram319_run8.bind (run row36647Orientation.signs 8 0x814081a980a940a88073a0626052984287427042a961905160514051502182a992a62165615474925042a961)) = box36647_4_gram319_run16 := by decide +kernel

private def box36647_4_gram319_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram319_run16.bind (run row36647Orientation.signs 8 0x814081a980a940a88073a0626052984287427042a961905160514051))).map Grid.toRows)
private def box36647_4_gram319_run24 : Option (Grid 11) := box36647_4_gram319_run24Rows.map Grid.ofRows
private theorem box36647_4_gram319_run24_eq : (box36647_4_gram319_run16.bind (run row36647Orientation.signs 8 0x814081a980a940a88073a0626052984287427042a961905160514051)) = box36647_4_gram319_run24 := by decide +kernel

private def box36647_4_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram319_run24.bind (run row36647Orientation.signs 6 0x814081a980a940a88073a062))).map Grid.toRows)
private def box36647_4_gram319_run32 : Option (Grid 11) := box36647_4_gram319_run32Rows.map Grid.ofRows
private theorem box36647_4_gram319_run32_eq : (box36647_4_gram319_run24.bind (run row36647Orientation.signs 6 0x814081a980a940a88073a062)) = box36647_4_gram319_run32 := by decide +kernel

private theorem box36647_4_gram319_run : box36647_4_gram318_left.bind (run row36647Orientation.signs 38 0x814081a980a940a88073a0626052984287427042a961905160514051502182a992a62165615474925042a961425192a621a6a46542656194a9649864915482a642a6a4967495a46586949564) = box36647_4_gram319_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x814081a980a940a88073a0626052984287427042a961905160514051502182a992a62165615474925042a961425192a621a6a46542656194a9649864915482a642a6a4967495a46586949564 box36647_4_gram319_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x814081a980a940a88073a0626052984287427042a961905160514051502182a992a62165615474925042a961425192a621a6a46542656194a9649864 box36647_4_gram319_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x814081a980a940a88073a0626052984287427042a961905160514051502182a992a62165615474925042a961 box36647_4_gram319_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x814081a980a940a88073a0626052984287427042a961905160514051 box36647_4_gram319_run24_eq (box36647_4_gram319_run32_eq))))

def box36647_4_gram319 : Tree 11 := .close 38 0x814081a980a940a88073a0626052984287427042a961905160514051502182a992a62165615474925042a961425192a621a6a46542656194a9649864915482a642a6a4967495a46586949564
private theorem box36647_4_gram319_checked : box36647_4_gram319.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram318_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram319_run (by decide +kernel)

private def box36647_4_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram318_right.bind (run row36647Orientation.signs 8 0x65425461425142a621a6a46561949164))).map Grid.toRows)
private def box36647_4_gram320_run0 : Option (Grid 11) := box36647_4_gram320_run0Rows.map Grid.ofRows
private theorem box36647_4_gram320_run0_eq : (box36647_4_gram318_right.bind (run row36647Orientation.signs 8 0x65425461425142a621a6a46561949164)) = box36647_4_gram320_run0 := by decide +kernel

private theorem box36647_4_gram320_run : box36647_4_gram318_right.bind (run row36647Orientation.signs 8 0x65425461425142a621a6a46561949164) = box36647_4_gram320_run0 :=
  box36647_4_gram320_run0_eq

def box36647_4_gram320 : Tree 11 := .close 8 0x65425461425142a621a6a46561949164
private theorem box36647_4_gram320_checked : box36647_4_gram320.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram318_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram320_run (by decide +kernel)

def box36647_4_gram318 : Tree 11 := .split 2 0x61949154 4 6 (-170735203596236) box36647_4_gram319 box36647_4_gram320
private theorem box36647_4_gram318_checked : box36647_4_gram318.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram317_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram318_run box36647_4_gram318_left_eq box36647_4_gram318_right_eq box36647_4_gram319_checked box36647_4_gram320_checked

private def box36647_4_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram317_right.bind (run row36647Orientation.signs 3 0x619491544051))).map Grid.toRows)
private def box36647_4_gram321_run0 : Option (Grid 11) := box36647_4_gram321_run0Rows.map Grid.ofRows
private theorem box36647_4_gram321_run0_eq : (box36647_4_gram317_right.bind (run row36647Orientation.signs 3 0x619491544051)) = box36647_4_gram321_run0 := by decide +kernel

private theorem box36647_4_gram321_run : box36647_4_gram317_right.bind (run row36647Orientation.signs 3 0x619491544051) = box36647_4_gram321_run0 :=
  box36647_4_gram321_run0_eq

private def box36647_4_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram321_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram321_left : Option (Grid 11) := box36647_4_gram321_leftRows.map Grid.ofRows
private theorem box36647_4_gram321_left_eq : splitChild? row36647Orientation.signs box36647_4_gram321_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram321_left := by decide +kernel

private def box36647_4_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram321_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram321_right : Option (Grid 11) := box36647_4_gram321_rightRows.map Grid.ofRows
private theorem box36647_4_gram321_right_eq : splitChild? row36647Orientation.signs box36647_4_gram321_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram321_right := by decide +kernel

private def box36647_4_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram321_left.bind (run row36647Orientation.signs 8 0x807387428042704240a182a980a9a46542657492a06260529842a96164514251502182a992a621656154a961904121a6618481a991a4a964986482a642a6a496a4658694))).map Grid.toRows)
private def box36647_4_gram322_run0 : Option (Grid 11) := box36647_4_gram322_run0Rows.map Grid.ofRows
private theorem box36647_4_gram322_run0_eq : (box36647_4_gram321_left.bind (run row36647Orientation.signs 8 0x807387428042704240a182a980a9a46542657492a06260529842a96164514251502182a992a621656154a961904121a6618481a991a4a964986482a642a6a496a4658694)) = box36647_4_gram322_run0 := by decide +kernel

private def box36647_4_gram322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram322_run0.bind (run row36647Orientation.signs 8 0x807387428042704240a182a980a9a46542657492a06260529842a96164514251502182a992a621656154a961904121a6618481a9))).map Grid.toRows)
private def box36647_4_gram322_run8 : Option (Grid 11) := box36647_4_gram322_run8Rows.map Grid.ofRows
private theorem box36647_4_gram322_run8_eq : (box36647_4_gram322_run0.bind (run row36647Orientation.signs 8 0x807387428042704240a182a980a9a46542657492a06260529842a96164514251502182a992a621656154a961904121a6618481a9)) = box36647_4_gram322_run8 := by decide +kernel

private def box36647_4_gram322_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram322_run8.bind (run row36647Orientation.signs 8 0x807387428042704240a182a980a9a46542657492a06260529842a96164514251502182a9))).map Grid.toRows)
private def box36647_4_gram322_run16 : Option (Grid 11) := box36647_4_gram322_run16Rows.map Grid.ofRows
private theorem box36647_4_gram322_run16_eq : (box36647_4_gram322_run8.bind (run row36647Orientation.signs 8 0x807387428042704240a182a980a9a46542657492a06260529842a96164514251502182a9)) = box36647_4_gram322_run16 := by decide +kernel

private def box36647_4_gram322_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram322_run16.bind (run row36647Orientation.signs 8 0x807387428042704240a182a980a9a46542657492))).map Grid.toRows)
private def box36647_4_gram322_run24 : Option (Grid 11) := box36647_4_gram322_run24Rows.map Grid.ofRows
private theorem box36647_4_gram322_run24_eq : (box36647_4_gram322_run16.bind (run row36647Orientation.signs 8 0x807387428042704240a182a980a9a46542657492)) = box36647_4_gram322_run24 := by decide +kernel

private def box36647_4_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram322_run24.bind (run row36647Orientation.signs 2 0x80738742))).map Grid.toRows)
private def box36647_4_gram322_run32 : Option (Grid 11) := box36647_4_gram322_run32Rows.map Grid.ofRows
private theorem box36647_4_gram322_run32_eq : (box36647_4_gram322_run24.bind (run row36647Orientation.signs 2 0x80738742)) = box36647_4_gram322_run32 := by decide +kernel

private theorem box36647_4_gram322_run : box36647_4_gram321_left.bind (run row36647Orientation.signs 34 0x807387428042704240a182a980a9a46542657492a06260529842a96164514251502182a992a621656154a961904121a6618481a991a4a964986482a642a6a496a4658694) = box36647_4_gram322_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x807387428042704240a182a980a9a46542657492a06260529842a96164514251502182a992a621656154a961904121a6618481a991a4a964986482a642a6a496a4658694 box36647_4_gram322_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x807387428042704240a182a980a9a46542657492a06260529842a96164514251502182a992a621656154a961904121a6618481a9 box36647_4_gram322_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x807387428042704240a182a980a9a46542657492a06260529842a96164514251502182a9 box36647_4_gram322_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x807387428042704240a182a980a9a46542657492 box36647_4_gram322_run24_eq (box36647_4_gram322_run32_eq))))

def box36647_4_gram322 : Tree 11 := .close 34 0x807387428042704240a182a980a9a46542657492a06260529842a96164514251502182a992a621656154a961904121a6618481a991a4a964986482a642a6a496a4658694
private theorem box36647_4_gram322_checked : box36647_4_gram322.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram321_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram322_run (by decide +kernel)

private def box36647_4_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram321_right.bind (run row36647Orientation.signs 7 0xa642425142a621a6a46561949164))).map Grid.toRows)
private def box36647_4_gram323_run0 : Option (Grid 11) := box36647_4_gram323_run0Rows.map Grid.ofRows
private theorem box36647_4_gram323_run0_eq : (box36647_4_gram321_right.bind (run row36647Orientation.signs 7 0xa642425142a621a6a46561949164)) = box36647_4_gram323_run0 := by decide +kernel

private theorem box36647_4_gram323_run : box36647_4_gram321_right.bind (run row36647Orientation.signs 7 0xa642425142a621a6a46561949164) = box36647_4_gram323_run0 :=
  box36647_4_gram323_run0_eq

def box36647_4_gram323 : Tree 11 := .close 7 0xa642425142a621a6a46561949164
private theorem box36647_4_gram323_checked : box36647_4_gram323.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram321_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram323_run (by decide +kernel)

def box36647_4_gram321 : Tree 11 := .split 3 0x619491544051 4 6 (-170735203596236) box36647_4_gram322 box36647_4_gram323
private theorem box36647_4_gram321_checked : box36647_4_gram321.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram317_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram321_run box36647_4_gram321_left_eq box36647_4_gram321_right_eq box36647_4_gram322_checked box36647_4_gram323_checked

def box36647_4_gram317 : Tree 11 := .split 5 0x65a2a26565a261a5a265 4 5 (119471492268051) box36647_4_gram318 box36647_4_gram321
private theorem box36647_4_gram317_checked : box36647_4_gram317.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram316_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram317_run box36647_4_gram317_left_eq box36647_4_gram317_right_eq box36647_4_gram318_checked box36647_4_gram321_checked

private theorem box36647_4_gram324_run : box36647_4_gram316_right.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram316_right :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram316_right

private def box36647_4_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram316_right 0 0 5 6 (68207780939866) false).map Grid.toRows)
private def box36647_4_gram324_left : Option (Grid 11) := box36647_4_gram324_leftRows.map Grid.ofRows
private theorem box36647_4_gram324_left_eq : splitChild? row36647Orientation.signs box36647_4_gram316_right 0 0 5 6 (68207780939866) false = box36647_4_gram324_left := by decide +kernel

private def box36647_4_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram316_right 0 0 5 6 (68207780939866) true).map Grid.toRows)
private def box36647_4_gram324_right : Option (Grid 11) := box36647_4_gram324_rightRows.map Grid.ofRows
private theorem box36647_4_gram324_right_eq : splitChild? row36647Orientation.signs box36647_4_gram316_right 0 0 5 6 (68207780939866) true = box36647_4_gram324_right := by decide +kernel

private def box36647_4_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram324_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_4_gram325_run0 : Option (Grid 11) := box36647_4_gram325_run0Rows.map Grid.ofRows
private theorem box36647_4_gram325_run0_eq : (box36647_4_gram324_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_4_gram325_run0 := by decide +kernel

private theorem box36647_4_gram325_run : box36647_4_gram324_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_4_gram325_run0 :=
  box36647_4_gram325_run0_eq

private def box36647_4_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram325_run0 0 0 4 5 (119471492268051) false).map Grid.toRows)
private def box36647_4_gram325_left : Option (Grid 11) := box36647_4_gram325_leftRows.map Grid.ofRows
private theorem box36647_4_gram325_left_eq : splitChild? row36647Orientation.signs box36647_4_gram325_run0 0 0 4 5 (119471492268051) false = box36647_4_gram325_left := by decide +kernel

private def box36647_4_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram325_run0 0 0 4 5 (119471492268051) true).map Grid.toRows)
private def box36647_4_gram325_right : Option (Grid 11) := box36647_4_gram325_rightRows.map Grid.ofRows
private theorem box36647_4_gram325_right_eq : splitChild? row36647Orientation.signs box36647_4_gram325_run0 0 0 4 5 (119471492268051) true = box36647_4_gram325_right := by decide +kernel

private theorem box36647_4_gram326_run : box36647_4_gram325_left.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram325_left :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram325_left

private def box36647_4_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram325_left 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram326_left : Option (Grid 11) := box36647_4_gram326_leftRows.map Grid.ofRows
private theorem box36647_4_gram326_left_eq : splitChild? row36647Orientation.signs box36647_4_gram325_left 0 0 4 6 (-170735203596236) false = box36647_4_gram326_left := by decide +kernel

private def box36647_4_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram325_left 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram326_right : Option (Grid 11) := box36647_4_gram326_rightRows.map Grid.ofRows
private theorem box36647_4_gram326_right_eq : splitChild? row36647Orientation.signs box36647_4_gram325_left 0 0 4 6 (-170735203596236) true = box36647_4_gram326_right := by decide +kernel

private def box36647_4_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram326_left.bind (run row36647Orientation.signs 8 0x215421a642656152425142a621a6a46561949154a4969564))).map Grid.toRows)
private def box36647_4_gram327_run0 : Option (Grid 11) := box36647_4_gram327_run0Rows.map Grid.ofRows
private theorem box36647_4_gram327_run0_eq : (box36647_4_gram326_left.bind (run row36647Orientation.signs 8 0x215421a642656152425142a621a6a46561949154a4969564)) = box36647_4_gram327_run0 := by decide +kernel

private def box36647_4_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram327_run0.bind (run row36647Orientation.signs 4 0x215421a642656152))).map Grid.toRows)
private def box36647_4_gram327_run8 : Option (Grid 11) := box36647_4_gram327_run8Rows.map Grid.ofRows
private theorem box36647_4_gram327_run8_eq : (box36647_4_gram327_run0.bind (run row36647Orientation.signs 4 0x215421a642656152)) = box36647_4_gram327_run8 := by decide +kernel

private theorem box36647_4_gram327_run : box36647_4_gram326_left.bind (run row36647Orientation.signs 12 0x215421a642656152425142a621a6a46561949154a4969564) = box36647_4_gram327_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x215421a642656152425142a621a6a46561949154a4969564 box36647_4_gram327_run0_eq (box36647_4_gram327_run8_eq)

private def box36647_4_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram327_run8 0 0 4 5 (106655564436005) false).map Grid.toRows)
private def box36647_4_gram327_left : Option (Grid 11) := box36647_4_gram327_leftRows.map Grid.ofRows
private theorem box36647_4_gram327_left_eq : splitChild? row36647Orientation.signs box36647_4_gram327_run8 0 0 4 5 (106655564436005) false = box36647_4_gram327_left := by decide +kernel

private def box36647_4_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram327_run8 0 0 4 5 (106655564436005) true).map Grid.toRows)
private def box36647_4_gram327_right : Option (Grid 11) := box36647_4_gram327_rightRows.map Grid.ofRows
private theorem box36647_4_gram327_right_eq : splitChild? row36647Orientation.signs box36647_4_gram327_run8 0 0 4 5 (106655564436005) true = box36647_4_gram327_right := by decide +kernel

private def box36647_4_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram327_left.bind (run row36647Orientation.signs 8 0x6542645142514265546265426451426561546152654242654251))).map Grid.toRows)
private def box36647_4_gram328_run0 : Option (Grid 11) := box36647_4_gram328_run0Rows.map Grid.ofRows
private theorem box36647_4_gram328_run0_eq : (box36647_4_gram327_left.bind (run row36647Orientation.signs 8 0x6542645142514265546265426451426561546152654242654251)) = box36647_4_gram328_run0 := by decide +kernel

private def box36647_4_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram328_run0.bind (run row36647Orientation.signs 5 0x65426451425142655462))).map Grid.toRows)
private def box36647_4_gram328_run8 : Option (Grid 11) := box36647_4_gram328_run8Rows.map Grid.ofRows
private theorem box36647_4_gram328_run8_eq : (box36647_4_gram328_run0.bind (run row36647Orientation.signs 5 0x65426451425142655462)) = box36647_4_gram328_run8 := by decide +kernel

private theorem box36647_4_gram328_run : box36647_4_gram327_left.bind (run row36647Orientation.signs 13 0x6542645142514265546265426451426561546152654242654251) = box36647_4_gram328_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x6542645142514265546265426451426561546152654242654251 box36647_4_gram328_run0_eq (box36647_4_gram328_run8_eq)

def box36647_4_gram328 : Tree 11 := .close 13 0x6542645142514265546265426451426561546152654242654251
private theorem box36647_4_gram328_checked : box36647_4_gram328.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram327_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram328_run (by decide +kernel)

private def box36647_4_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram327_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_4_gram329_run0 : Option (Grid 11) := box36647_4_gram329_run0Rows.map Grid.ofRows
private theorem box36647_4_gram329_run0_eq : (box36647_4_gram327_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_4_gram329_run0 := by decide +kernel

private theorem box36647_4_gram329_run : box36647_4_gram327_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_4_gram329_run0 :=
  box36647_4_gram329_run0_eq

private def box36647_4_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram329_run0 0 0 5 6 (55391853107820) false).map Grid.toRows)
private def box36647_4_gram329_left : Option (Grid 11) := box36647_4_gram329_leftRows.map Grid.ofRows
private theorem box36647_4_gram329_left_eq : splitChild? row36647Orientation.signs box36647_4_gram329_run0 0 0 5 6 (55391853107820) false = box36647_4_gram329_left := by decide +kernel

private def box36647_4_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram329_run0 0 0 5 6 (55391853107820) true).map Grid.toRows)
private def box36647_4_gram329_right : Option (Grid 11) := box36647_4_gram329_rightRows.map Grid.ofRows
private theorem box36647_4_gram329_right_eq : splitChild? row36647Orientation.signs box36647_4_gram329_run0 0 0 5 6 (55391853107820) true = box36647_4_gram329_right := by decide +kernel

private def box36647_4_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram329_left.bind (run row36647Orientation.signs 6 0x546265426451426561546152))).map Grid.toRows)
private def box36647_4_gram330_run0 : Option (Grid 11) := box36647_4_gram330_run0Rows.map Grid.ofRows
private theorem box36647_4_gram330_run0_eq : (box36647_4_gram329_left.bind (run row36647Orientation.signs 6 0x546265426451426561546152)) = box36647_4_gram330_run0 := by decide +kernel

private theorem box36647_4_gram330_run : box36647_4_gram329_left.bind (run row36647Orientation.signs 6 0x546265426451426561546152) = box36647_4_gram330_run0 :=
  box36647_4_gram330_run0_eq

def box36647_4_gram330 : Tree 11 := .close 6 0x546265426451426561546152
private theorem box36647_4_gram330_checked : box36647_4_gram330.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram329_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram330_run (by decide +kernel)

private def box36647_4_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram329_right.bind (run row36647Orientation.signs 8 0x51646154615265426451426561546152))).map Grid.toRows)
private def box36647_4_gram331_run0 : Option (Grid 11) := box36647_4_gram331_run0Rows.map Grid.ofRows
private theorem box36647_4_gram331_run0_eq : (box36647_4_gram329_right.bind (run row36647Orientation.signs 8 0x51646154615265426451426561546152)) = box36647_4_gram331_run0 := by decide +kernel

private theorem box36647_4_gram331_run : box36647_4_gram329_right.bind (run row36647Orientation.signs 8 0x51646154615265426451426561546152) = box36647_4_gram331_run0 :=
  box36647_4_gram331_run0_eq

def box36647_4_gram331 : Tree 11 := .close 8 0x51646154615265426451426561546152
private theorem box36647_4_gram331_checked : box36647_4_gram331.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram329_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram331_run (by decide +kernel)

def box36647_4_gram329 : Tree 11 := .split 1 0x4251 5 6 (55391853107820) box36647_4_gram330 box36647_4_gram331
private theorem box36647_4_gram329_checked : box36647_4_gram329.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram327_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram329_run box36647_4_gram329_left_eq box36647_4_gram329_right_eq box36647_4_gram330_checked box36647_4_gram331_checked

def box36647_4_gram327 : Tree 11 := .split 12 0x215421a642656152425142a621a6a46561949154a4969564 4 5 (106655564436005) box36647_4_gram328 box36647_4_gram329
private theorem box36647_4_gram327_checked : box36647_4_gram327.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram326_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram327_run box36647_4_gram327_left_eq box36647_4_gram327_right_eq box36647_4_gram328_checked box36647_4_gram329_checked

private def box36647_4_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram326_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564))).map Grid.toRows)
private def box36647_4_gram332_run0 : Option (Grid 11) := box36647_4_gram332_run0Rows.map Grid.ofRows
private theorem box36647_4_gram332_run0_eq : (box36647_4_gram326_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564)) = box36647_4_gram332_run0 := by decide +kernel

private theorem box36647_4_gram332_run : box36647_4_gram326_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564) = box36647_4_gram332_run0 :=
  box36647_4_gram332_run0_eq

def box36647_4_gram332 : Tree 11 := .close 8 0x6542425121a642656194915442a69564
private theorem box36647_4_gram332_checked : box36647_4_gram332.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram326_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram332_run (by decide +kernel)

def box36647_4_gram326 : Tree 11 := .split 0 0x0 4 6 (-170735203596236) box36647_4_gram327 box36647_4_gram332
private theorem box36647_4_gram326_checked : box36647_4_gram326.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram325_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram326_run box36647_4_gram326_left_eq box36647_4_gram326_right_eq box36647_4_gram327_checked box36647_4_gram332_checked

private def box36647_4_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram325_right.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_4_gram333_run0 : Option (Grid 11) := box36647_4_gram333_run0Rows.map Grid.ofRows
private theorem box36647_4_gram333_run0_eq : (box36647_4_gram325_right.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_4_gram333_run0 := by decide +kernel

private theorem box36647_4_gram333_run : box36647_4_gram325_right.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_4_gram333_run0 :=
  box36647_4_gram333_run0_eq

private def box36647_4_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram333_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram333_left : Option (Grid 11) := box36647_4_gram333_leftRows.map Grid.ofRows
private theorem box36647_4_gram333_left_eq : splitChild? row36647Orientation.signs box36647_4_gram333_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram333_left := by decide +kernel

private def box36647_4_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram333_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram333_right : Option (Grid 11) := box36647_4_gram333_rightRows.map Grid.ofRows
private theorem box36647_4_gram333_right_eq : splitChild? row36647Orientation.signs box36647_4_gram333_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram333_right := by decide +kernel

private def box36647_4_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram333_left.bind (run row36647Orientation.signs 8 0x81a96152a96121a6618481a9a961615221a66184615281a921a992a6a9649864a4968694))).map Grid.toRows)
private def box36647_4_gram334_run0 : Option (Grid 11) := box36647_4_gram334_run0Rows.map Grid.ofRows
private theorem box36647_4_gram334_run0_eq : (box36647_4_gram333_left.bind (run row36647Orientation.signs 8 0x81a96152a96121a6618481a9a961615221a66184615281a921a992a6a9649864a4968694)) = box36647_4_gram334_run0 := by decide +kernel

private def box36647_4_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram334_run0.bind (run row36647Orientation.signs 8 0x81a96152a96121a6618481a9a961615221a66184))).map Grid.toRows)
private def box36647_4_gram334_run8 : Option (Grid 11) := box36647_4_gram334_run8Rows.map Grid.ofRows
private theorem box36647_4_gram334_run8_eq : (box36647_4_gram334_run0.bind (run row36647Orientation.signs 8 0x81a96152a96121a6618481a9a961615221a66184)) = box36647_4_gram334_run8 := by decide +kernel

private def box36647_4_gram334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram334_run8.bind (run row36647Orientation.signs 2 0x81a96152))).map Grid.toRows)
private def box36647_4_gram334_run16 : Option (Grid 11) := box36647_4_gram334_run16Rows.map Grid.ofRows
private theorem box36647_4_gram334_run16_eq : (box36647_4_gram334_run8.bind (run row36647Orientation.signs 2 0x81a96152)) = box36647_4_gram334_run16 := by decide +kernel

private theorem box36647_4_gram334_run : box36647_4_gram333_left.bind (run row36647Orientation.signs 18 0x81a96152a96121a6618481a9a961615221a66184615281a921a992a6a9649864a4968694) = box36647_4_gram334_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x81a96152a96121a6618481a9a961615221a66184615281a921a992a6a9649864a4968694 box36647_4_gram334_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x81a96152a96121a6618481a9a961615221a66184 box36647_4_gram334_run8_eq (box36647_4_gram334_run16_eq))

private def box36647_4_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram334_run16 0 0 4 5 (132287420100097) false).map Grid.toRows)
private def box36647_4_gram334_left : Option (Grid 11) := box36647_4_gram334_leftRows.map Grid.ofRows
private theorem box36647_4_gram334_left_eq : splitChild? row36647Orientation.signs box36647_4_gram334_run16 0 0 4 5 (132287420100097) false = box36647_4_gram334_left := by decide +kernel

private def box36647_4_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram334_run16 0 0 4 5 (132287420100097) true).map Grid.toRows)
private def box36647_4_gram334_right : Option (Grid 11) := box36647_4_gram334_rightRows.map Grid.ofRows
private theorem box36647_4_gram334_right_eq : splitChild? row36647Orientation.signs box36647_4_gram334_run16 0 0 4 5 (132287420100097) true = box36647_4_gram334_right := by decide +kernel

private def box36647_4_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram334_left.bind (run row36647Orientation.signs 4 0x42a6825442518541))).map Grid.toRows)
private def box36647_4_gram335_run0 : Option (Grid 11) := box36647_4_gram335_run0Rows.map Grid.ofRows
private theorem box36647_4_gram335_run0_eq : (box36647_4_gram334_left.bind (run row36647Orientation.signs 4 0x42a6825442518541)) = box36647_4_gram335_run0 := by decide +kernel

private theorem box36647_4_gram335_run : box36647_4_gram334_left.bind (run row36647Orientation.signs 4 0x42a6825442518541) = box36647_4_gram335_run0 :=
  box36647_4_gram335_run0_eq

private def box36647_4_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram335_run0 0 0 4 6 (-183551131428282) false).map Grid.toRows)
private def box36647_4_gram335_left : Option (Grid 11) := box36647_4_gram335_leftRows.map Grid.ofRows
private theorem box36647_4_gram335_left_eq : splitChild? row36647Orientation.signs box36647_4_gram335_run0 0 0 4 6 (-183551131428282) false = box36647_4_gram335_left := by decide +kernel

private def box36647_4_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram335_run0 0 0 4 6 (-183551131428282) true).map Grid.toRows)
private def box36647_4_gram335_right : Option (Grid 11) := box36647_4_gram335_rightRows.map Grid.ofRows
private theorem box36647_4_gram335_right_eq : splitChild? row36647Orientation.signs box36647_4_gram335_run0 0 0 4 6 (-183551131428282) true = box36647_4_gram335_right := by decide +kernel

private def box36647_4_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram335_left.bind (run row36647Orientation.signs 8 0xa961915450424051502142a6a4962165956486546154))).map Grid.toRows)
private def box36647_4_gram336_run0 : Option (Grid 11) := box36647_4_gram336_run0Rows.map Grid.ofRows
private theorem box36647_4_gram336_run0_eq : (box36647_4_gram335_left.bind (run row36647Orientation.signs 8 0xa961915450424051502142a6a4962165956486546154)) = box36647_4_gram336_run0 := by decide +kernel

private def box36647_4_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram336_run0.bind (run row36647Orientation.signs 3 0xa96191545042))).map Grid.toRows)
private def box36647_4_gram336_run8 : Option (Grid 11) := box36647_4_gram336_run8Rows.map Grid.ofRows
private theorem box36647_4_gram336_run8_eq : (box36647_4_gram336_run0.bind (run row36647Orientation.signs 3 0xa96191545042)) = box36647_4_gram336_run8 := by decide +kernel

private theorem box36647_4_gram336_run : box36647_4_gram335_left.bind (run row36647Orientation.signs 11 0xa961915450424051502142a6a4962165956486546154) = box36647_4_gram336_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa961915450424051502142a6a4962165956486546154 box36647_4_gram336_run0_eq (box36647_4_gram336_run8_eq)

private def box36647_4_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram336_run8 0 0 5 6 (55391853107820) false).map Grid.toRows)
private def box36647_4_gram336_left : Option (Grid 11) := box36647_4_gram336_leftRows.map Grid.ofRows
private theorem box36647_4_gram336_left_eq : splitChild? row36647Orientation.signs box36647_4_gram336_run8 0 0 5 6 (55391853107820) false = box36647_4_gram336_left := by decide +kernel

private def box36647_4_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram336_run8 0 0 5 6 (55391853107820) true).map Grid.toRows)
private def box36647_4_gram336_right : Option (Grid 11) := box36647_4_gram336_rightRows.map Grid.ofRows
private theorem box36647_4_gram336_right_eq : splitChild? row36647Orientation.signs box36647_4_gram336_run8 0 0 5 6 (55391853107820) true = box36647_4_gram336_right := by decide +kernel

private def box36647_4_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram336_left.bind (run row36647Orientation.signs 8 0x207470838792749298428042405182a992a6a26542659864))).map Grid.toRows)
private def box36647_4_gram337_run0 : Option (Grid 11) := box36647_4_gram337_run0Rows.map Grid.ofRows
private theorem box36647_4_gram337_run0_eq : (box36647_4_gram336_left.bind (run row36647Orientation.signs 8 0x207470838792749298428042405182a992a6a26542659864)) = box36647_4_gram337_run0 := by decide +kernel

private def box36647_4_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram337_run0.bind (run row36647Orientation.signs 4 0x2074708387927492))).map Grid.toRows)
private def box36647_4_gram337_run8 : Option (Grid 11) := box36647_4_gram337_run8Rows.map Grid.ofRows
private theorem box36647_4_gram337_run8_eq : (box36647_4_gram337_run0.bind (run row36647Orientation.signs 4 0x2074708387927492)) = box36647_4_gram337_run8 := by decide +kernel

private theorem box36647_4_gram337_run : box36647_4_gram336_left.bind (run row36647Orientation.signs 12 0x207470838792749298428042405182a992a6a26542659864) = box36647_4_gram337_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x207470838792749298428042405182a992a6a26542659864 box36647_4_gram337_run0_eq (box36647_4_gram337_run8_eq)

def box36647_4_gram337 : Tree 11 := .close 12 0x207470838792749298428042405182a992a6a26542659864
private theorem box36647_4_gram337_checked : box36647_4_gram337.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram336_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram337_run (by decide +kernel)

private def box36647_4_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram336_right.bind (run row36647Orientation.signs 8 0x60757065708387926052984280425042769140518041502182a981a992a67195a26542652165986495649164865461546152))).map Grid.toRows)
private def box36647_4_gram338_run0 : Option (Grid 11) := box36647_4_gram338_run0Rows.map Grid.ofRows
private theorem box36647_4_gram338_run0_eq : (box36647_4_gram336_right.bind (run row36647Orientation.signs 8 0x60757065708387926052984280425042769140518041502182a981a992a67195a26542652165986495649164865461546152)) = box36647_4_gram338_run0 := by decide +kernel

private def box36647_4_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram338_run0.bind (run row36647Orientation.signs 8 0x60757065708387926052984280425042769140518041502182a981a992a67195a265))).map Grid.toRows)
private def box36647_4_gram338_run8 : Option (Grid 11) := box36647_4_gram338_run8Rows.map Grid.ofRows
private theorem box36647_4_gram338_run8_eq : (box36647_4_gram338_run0.bind (run row36647Orientation.signs 8 0x60757065708387926052984280425042769140518041502182a981a992a67195a265)) = box36647_4_gram338_run8 := by decide +kernel

private def box36647_4_gram338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram338_run8.bind (run row36647Orientation.signs 8 0x607570657083879260529842804250427691))).map Grid.toRows)
private def box36647_4_gram338_run16 : Option (Grid 11) := box36647_4_gram338_run16Rows.map Grid.ofRows
private theorem box36647_4_gram338_run16_eq : (box36647_4_gram338_run8.bind (run row36647Orientation.signs 8 0x607570657083879260529842804250427691)) = box36647_4_gram338_run16 := by decide +kernel

private def box36647_4_gram338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram338_run16.bind (run row36647Orientation.signs 1 0x6075))).map Grid.toRows)
private def box36647_4_gram338_run24 : Option (Grid 11) := box36647_4_gram338_run24Rows.map Grid.ofRows
private theorem box36647_4_gram338_run24_eq : (box36647_4_gram338_run16.bind (run row36647Orientation.signs 1 0x6075)) = box36647_4_gram338_run24 := by decide +kernel

private theorem box36647_4_gram338_run : box36647_4_gram336_right.bind (run row36647Orientation.signs 25 0x60757065708387926052984280425042769140518041502182a981a992a67195a26542652165986495649164865461546152) = box36647_4_gram338_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x60757065708387926052984280425042769140518041502182a981a992a67195a26542652165986495649164865461546152 box36647_4_gram338_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x60757065708387926052984280425042769140518041502182a981a992a67195a265 box36647_4_gram338_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x607570657083879260529842804250427691 box36647_4_gram338_run16_eq (box36647_4_gram338_run24_eq)))

def box36647_4_gram338 : Tree 11 := .close 25 0x60757065708387926052984280425042769140518041502182a981a992a67195a26542652165986495649164865461546152
private theorem box36647_4_gram338_checked : box36647_4_gram338.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram336_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram338_run (by decide +kernel)

def box36647_4_gram336 : Tree 11 := .split 11 0xa961915450424051502142a6a4962165956486546154 5 6 (55391853107820) box36647_4_gram337 box36647_4_gram338
private theorem box36647_4_gram336_checked : box36647_4_gram336.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram335_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram336_run box36647_4_gram336_left_eq box36647_4_gram336_right_eq box36647_4_gram337_checked box36647_4_gram338_checked

private def box36647_4_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram335_right.bind (run row36647Orientation.signs 2 0x65424265))).map Grid.toRows)
private def box36647_4_gram339_run0 : Option (Grid 11) := box36647_4_gram339_run0Rows.map Grid.ofRows
private theorem box36647_4_gram339_run0_eq : (box36647_4_gram335_right.bind (run row36647Orientation.signs 2 0x65424265)) = box36647_4_gram339_run0 := by decide +kernel

private theorem box36647_4_gram339_run : box36647_4_gram335_right.bind (run row36647Orientation.signs 2 0x65424265) = box36647_4_gram339_run0 :=
  box36647_4_gram339_run0_eq

def box36647_4_gram339 : Tree 11 := .close 2 0x65424265
private theorem box36647_4_gram339_checked : box36647_4_gram339.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram335_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram339_run (by decide +kernel)

def box36647_4_gram335 : Tree 11 := .split 4 0x42a6825442518541 4 6 (-183551131428282) box36647_4_gram336 box36647_4_gram339
private theorem box36647_4_gram335_checked : box36647_4_gram335.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram334_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram335_run box36647_4_gram335_left_eq box36647_4_gram335_right_eq box36647_4_gram336_checked box36647_4_gram339_checked

private def box36647_4_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram334_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a992a674925042a96192a642a67496915495a17691a9619154715495a6749682547691425182a62165769461849864865491547154a052a45174515041))).map Grid.toRows)
private def box36647_4_gram340_run0 : Option (Grid 11) := box36647_4_gram340_run0Rows.map Grid.ofRows
private theorem box36647_4_gram340_run0_eq : (box36647_4_gram334_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a992a674925042a96192a642a67496915495a17691a9619154715495a6749682547691425182a62165769461849864865491547154a052a45174515041)) = box36647_4_gram340_run0 := by decide +kernel

private def box36647_4_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram340_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a992a674925042a96192a642a67496915495a17691a9619154715495a6749682547691425182a6216576946184))).map Grid.toRows)
private def box36647_4_gram340_run8 : Option (Grid 11) := box36647_4_gram340_run8Rows.map Grid.ofRows
private theorem box36647_4_gram340_run8_eq : (box36647_4_gram340_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a992a674925042a96192a642a67496915495a17691a9619154715495a6749682547691425182a6216576946184)) = box36647_4_gram340_run8 := by decide +kernel

private def box36647_4_gram340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram340_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a992a674925042a96192a642a67496915495a17691a9619154715495a6))).map Grid.toRows)
private def box36647_4_gram340_run16 : Option (Grid 11) := box36647_4_gram340_run16Rows.map Grid.ofRows
private theorem box36647_4_gram340_run16_eq : (box36647_4_gram340_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a992a674925042a96192a642a67496915495a17691a9619154715495a6)) = box36647_4_gram340_run16 := by decide +kernel

private def box36647_4_gram340_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram340_run16.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a992a674925042a96192a642a6))).map Grid.toRows)
private def box36647_4_gram340_run24 : Option (Grid 11) := box36647_4_gram340_run24Rows.map Grid.ofRows
private theorem box36647_4_gram340_run24_eq : (box36647_4_gram340_run16.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042405182a992a674925042a96192a642a6)) = box36647_4_gram340_run24 := by decide +kernel

private def box36647_4_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram340_run24.bind (run row36647Orientation.signs 6 0x40a8a08480738742a0427042))).map Grid.toRows)
private def box36647_4_gram340_run32 : Option (Grid 11) := box36647_4_gram340_run32Rows.map Grid.ofRows
private theorem box36647_4_gram340_run32_eq : (box36647_4_gram340_run24.bind (run row36647Orientation.signs 6 0x40a8a08480738742a0427042)) = box36647_4_gram340_run32 := by decide +kernel

private theorem box36647_4_gram340_run : box36647_4_gram334_right.bind (run row36647Orientation.signs 38 0x40a8a08480738742a0427042405182a992a674925042a96192a642a67496915495a17691a9619154715495a6749682547691425182a62165769461849864865491547154a052a45174515041) = box36647_4_gram340_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x40a8a08480738742a0427042405182a992a674925042a96192a642a67496915495a17691a9619154715495a6749682547691425182a62165769461849864865491547154a052a45174515041 box36647_4_gram340_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x40a8a08480738742a0427042405182a992a674925042a96192a642a67496915495a17691a9619154715495a6749682547691425182a6216576946184 box36647_4_gram340_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x40a8a08480738742a0427042405182a992a674925042a96192a642a67496915495a17691a9619154715495a6 box36647_4_gram340_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x40a8a08480738742a0427042405182a992a674925042a96192a642a6 box36647_4_gram340_run24_eq (box36647_4_gram340_run32_eq))))

def box36647_4_gram340 : Tree 11 := .close 38 0x40a8a08480738742a0427042405182a992a674925042a96192a642a67496915495a17691a9619154715495a6749682547691425182a62165769461849864865491547154a052a45174515041
private theorem box36647_4_gram340_checked : box36647_4_gram340.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram334_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram340_run (by decide +kernel)

def box36647_4_gram334 : Tree 11 := .split 18 0x81a96152a96121a6618481a9a961615221a66184615281a921a992a6a9649864a4968694 4 5 (132287420100097) box36647_4_gram335 box36647_4_gram340
private theorem box36647_4_gram334_checked : box36647_4_gram334.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram333_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram334_run box36647_4_gram334_left_eq box36647_4_gram334_right_eq box36647_4_gram335_checked box36647_4_gram340_checked

private def box36647_4_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram333_right.bind (run row36647Orientation.signs 8 0x546264526542425121a66184615281a921a64265a964615242a6a46561949864))).map Grid.toRows)
private def box36647_4_gram341_run0 : Option (Grid 11) := box36647_4_gram341_run0Rows.map Grid.ofRows
private theorem box36647_4_gram341_run0_eq : (box36647_4_gram333_right.bind (run row36647Orientation.signs 8 0x546264526542425121a66184615281a921a64265a964615242a6a46561949864)) = box36647_4_gram341_run0 := by decide +kernel

private def box36647_4_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram341_run0.bind (run row36647Orientation.signs 8 0x546264526542425121a66184615281a9))).map Grid.toRows)
private def box36647_4_gram341_run8 : Option (Grid 11) := box36647_4_gram341_run8Rows.map Grid.ofRows
private theorem box36647_4_gram341_run8_eq : (box36647_4_gram341_run0.bind (run row36647Orientation.signs 8 0x546264526542425121a66184615281a9)) = box36647_4_gram341_run8 := by decide +kernel

private theorem box36647_4_gram341_run : box36647_4_gram333_right.bind (run row36647Orientation.signs 16 0x546264526542425121a66184615281a921a64265a964615242a6a46561949864) = box36647_4_gram341_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x546264526542425121a66184615281a921a64265a964615242a6a46561949864 box36647_4_gram341_run0_eq (box36647_4_gram341_run8_eq)

def box36647_4_gram341 : Tree 11 := .close 16 0x546264526542425121a66184615281a921a64265a964615242a6a46561949864
private theorem box36647_4_gram341_checked : box36647_4_gram341.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram333_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram341_run (by decide +kernel)

def box36647_4_gram333 : Tree 11 := .split 2 0x9154a451 4 6 (-170735203596236) box36647_4_gram334 box36647_4_gram341
private theorem box36647_4_gram333_checked : box36647_4_gram333.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram325_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram333_run box36647_4_gram333_left_eq box36647_4_gram333_right_eq box36647_4_gram334_checked box36647_4_gram341_checked

def box36647_4_gram325 : Tree 11 := .split 1 0xa265 4 5 (119471492268051) box36647_4_gram326 box36647_4_gram333
private theorem box36647_4_gram325_checked : box36647_4_gram325.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram324_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram325_run box36647_4_gram325_left_eq box36647_4_gram325_right_eq box36647_4_gram326_checked box36647_4_gram333_checked

private def box36647_4_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram324_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_4_gram342_run0 : Option (Grid 11) := box36647_4_gram342_run0Rows.map Grid.ofRows
private theorem box36647_4_gram342_run0_eq : (box36647_4_gram324_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_4_gram342_run0 := by decide +kernel

private theorem box36647_4_gram342_run : box36647_4_gram324_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_4_gram342_run0 :=
  box36647_4_gram342_run0_eq

private def box36647_4_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram342_run0 0 0 4 5 (119471492268051) false).map Grid.toRows)
private def box36647_4_gram342_left : Option (Grid 11) := box36647_4_gram342_leftRows.map Grid.ofRows
private theorem box36647_4_gram342_left_eq : splitChild? row36647Orientation.signs box36647_4_gram342_run0 0 0 4 5 (119471492268051) false = box36647_4_gram342_left := by decide +kernel

private def box36647_4_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram342_run0 0 0 4 5 (119471492268051) true).map Grid.toRows)
private def box36647_4_gram342_right : Option (Grid 11) := box36647_4_gram342_rightRows.map Grid.ofRows
private theorem box36647_4_gram342_right_eq : splitChild? row36647Orientation.signs box36647_4_gram342_run0 0 0 4 5 (119471492268051) true = box36647_4_gram342_right := by decide +kernel

private def box36647_4_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram342_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_4_gram343_run0 : Option (Grid 11) := box36647_4_gram343_run0Rows.map Grid.ofRows
private theorem box36647_4_gram343_run0_eq : (box36647_4_gram342_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_4_gram343_run0 := by decide +kernel

private theorem box36647_4_gram343_run : box36647_4_gram342_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_4_gram343_run0 :=
  box36647_4_gram343_run0_eq

private def box36647_4_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram343_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram343_left : Option (Grid 11) := box36647_4_gram343_leftRows.map Grid.ofRows
private theorem box36647_4_gram343_left_eq : splitChild? row36647Orientation.signs box36647_4_gram343_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram343_left := by decide +kernel

private def box36647_4_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram343_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram343_right : Option (Grid 11) := box36647_4_gram343_rightRows.map Grid.ofRows
private theorem box36647_4_gram343_right_eq : splitChild? row36647Orientation.signs box36647_4_gram343_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram343_right := by decide +kernel

private def box36647_4_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram343_left.bind (run row36647Orientation.signs 3 0x9864a4968694))).map Grid.toRows)
private def box36647_4_gram344_run0 : Option (Grid 11) := box36647_4_gram344_run0Rows.map Grid.ofRows
private theorem box36647_4_gram344_run0_eq : (box36647_4_gram343_left.bind (run row36647Orientation.signs 3 0x9864a4968694)) = box36647_4_gram344_run0 := by decide +kernel

private theorem box36647_4_gram344_run : box36647_4_gram343_left.bind (run row36647Orientation.signs 3 0x9864a4968694) = box36647_4_gram344_run0 :=
  box36647_4_gram344_run0_eq

private def box36647_4_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram344_run0 0 0 5 6 (81023708771912) false).map Grid.toRows)
private def box36647_4_gram344_left : Option (Grid 11) := box36647_4_gram344_leftRows.map Grid.ofRows
private theorem box36647_4_gram344_left_eq : splitChild? row36647Orientation.signs box36647_4_gram344_run0 0 0 5 6 (81023708771912) false = box36647_4_gram344_left := by decide +kernel

private def box36647_4_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram344_run0 0 0 5 6 (81023708771912) true).map Grid.toRows)
private def box36647_4_gram344_right : Option (Grid 11) := box36647_4_gram344_rightRows.map Grid.ofRows
private theorem box36647_4_gram344_right_eq : splitChild? row36647Orientation.signs box36647_4_gram344_run0 0 0 5 6 (81023708771912) true = box36647_4_gram344_right := by decide +kernel

private def box36647_4_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram344_left.bind (run row36647Orientation.signs 8 0x61522154425121a66184615281a921a9a96482a642a6a465a265))).map Grid.toRows)
private def box36647_4_gram345_run0 : Option (Grid 11) := box36647_4_gram345_run0Rows.map Grid.ofRows
private theorem box36647_4_gram345_run0_eq : (box36647_4_gram344_left.bind (run row36647Orientation.signs 8 0x61522154425121a66184615281a921a9a96482a642a6a465a265)) = box36647_4_gram345_run0 := by decide +kernel

private def box36647_4_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram345_run0.bind (run row36647Orientation.signs 5 0x61522154425121a66184))).map Grid.toRows)
private def box36647_4_gram345_run8 : Option (Grid 11) := box36647_4_gram345_run8Rows.map Grid.ofRows
private theorem box36647_4_gram345_run8_eq : (box36647_4_gram345_run0.bind (run row36647Orientation.signs 5 0x61522154425121a66184)) = box36647_4_gram345_run8 := by decide +kernel

private theorem box36647_4_gram345_run : box36647_4_gram344_left.bind (run row36647Orientation.signs 13 0x61522154425121a66184615281a921a9a96482a642a6a465a265) = box36647_4_gram345_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x61522154425121a66184615281a921a9a96482a642a6a465a265 box36647_4_gram345_run0_eq (box36647_4_gram345_run8_eq)

private def box36647_4_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram345_run8 0 0 4 5 (106655564436005) false).map Grid.toRows)
private def box36647_4_gram345_left : Option (Grid 11) := box36647_4_gram345_leftRows.map Grid.ofRows
private theorem box36647_4_gram345_left_eq : splitChild? row36647Orientation.signs box36647_4_gram345_run8 0 0 4 5 (106655564436005) false = box36647_4_gram345_left := by decide +kernel

private def box36647_4_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram345_run8 0 0 4 5 (106655564436005) true).map Grid.toRows)
private def box36647_4_gram345_right : Option (Grid 11) := box36647_4_gram345_rightRows.map Grid.ofRows
private theorem box36647_4_gram345_right_eq : splitChild? row36647Orientation.signs box36647_4_gram345_run8 0 0 4 5 (106655564436005) true = box36647_4_gram345_right := by decide +kernel

private def box36647_4_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram345_left.bind (run row36647Orientation.signs 4 0x6542426565424251))).map Grid.toRows)
private def box36647_4_gram346_run0 : Option (Grid 11) := box36647_4_gram346_run0Rows.map Grid.ofRows
private theorem box36647_4_gram346_run0_eq : (box36647_4_gram345_left.bind (run row36647Orientation.signs 4 0x6542426565424251)) = box36647_4_gram346_run0 := by decide +kernel

private theorem box36647_4_gram346_run : box36647_4_gram345_left.bind (run row36647Orientation.signs 4 0x6542426565424251) = box36647_4_gram346_run0 :=
  box36647_4_gram346_run0_eq

def box36647_4_gram346 : Tree 11 := .close 4 0x6542426565424251
private theorem box36647_4_gram346_checked : box36647_4_gram346.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram345_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram346_run (by decide +kernel)

private def box36647_4_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram345_right.bind (run row36647Orientation.signs 8 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a672a5a465216595646154a792a4629842504293a1a96164514051502192a6a165216592a482a48254915461549562a4526152a74285413120321081a9a465426592a491a495642154a452a96142513120))).map Grid.toRows)
private def box36647_4_gram347_run0 : Option (Grid 11) := box36647_4_gram347_run0Rows.map Grid.ofRows
private theorem box36647_4_gram347_run0_eq : (box36647_4_gram345_right.bind (run row36647Orientation.signs 8 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a672a5a465216595646154a792a4629842504293a1a96164514051502192a6a165216592a482a48254915461549562a4526152a74285413120321081a9a465426592a491a495642154a452a96142513120)) = box36647_4_gram347_run0 := by decide +kernel

private def box36647_4_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram347_run0.bind (run row36647Orientation.signs 8 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a672a5a465216595646154a792a4629842504293a1a96164514051502192a6a165216592a482a48254915461549562a4526152a74285413120321081a9a4654265))).map Grid.toRows)
private def box36647_4_gram347_run8 : Option (Grid 11) := box36647_4_gram347_run8Rows.map Grid.ofRows
private theorem box36647_4_gram347_run8_eq : (box36647_4_gram347_run0.bind (run row36647Orientation.signs 8 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a672a5a465216595646154a792a4629842504293a1a96164514051502192a6a165216592a482a48254915461549562a4526152a74285413120321081a9a4654265)) = box36647_4_gram347_run8 := by decide +kernel

private def box36647_4_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram347_run8.bind (run row36647Orientation.signs 8 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a672a5a465216595646154a792a4629842504293a1a96164514051502192a6a165216592a482a48254915461549562a452))).map Grid.toRows)
private def box36647_4_gram347_run16 : Option (Grid 11) := box36647_4_gram347_run16Rows.map Grid.ofRows
private theorem box36647_4_gram347_run16_eq : (box36647_4_gram347_run8.bind (run row36647Orientation.signs 8 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a672a5a465216595646154a792a4629842504293a1a96164514051502192a6a165216592a482a48254915461549562a452)) = box36647_4_gram347_run16 := by decide +kernel

private def box36647_4_gram347_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram347_run16.bind (run row36647Orientation.signs 8 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a672a5a465216595646154a792a4629842504293a1a96164514051502192a6a165))).map Grid.toRows)
private def box36647_4_gram347_run24 : Option (Grid 11) := box36647_4_gram347_run24Rows.map Grid.ofRows
private theorem box36647_4_gram347_run24_eq : (box36647_4_gram347_run16.bind (run row36647Orientation.signs 8 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a672a5a465216595646154a792a4629842504293a1a96164514051502192a6a165)) = box36647_4_gram347_run24 := by decide +kernel

private def box36647_4_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram347_run24.bind (run row36647Orientation.signs 8 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a672a5a465216595646154a792a4629842))).map Grid.toRows)
private def box36647_4_gram347_run32 : Option (Grid 11) := box36647_4_gram347_run32Rows.map Grid.ofRows
private theorem box36647_4_gram347_run32_eq : (box36647_4_gram347_run24.bind (run row36647Orientation.signs 8 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a672a5a465216595646154a792a4629842)) = box36647_4_gram347_run32 := by decide +kernel

private def box36647_4_gram347_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram347_run32.bind (run row36647Orientation.signs 8 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a6))).map Grid.toRows)
private def box36647_4_gram347_run40 : Option (Grid 11) := box36647_4_gram347_run40Rows.map Grid.ofRows
private theorem box36647_4_gram347_run40_eq : (box36647_4_gram347_run32.bind (run row36647Orientation.signs 8 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a6)) = box36647_4_gram347_run40 := by decide +kernel

private def box36647_4_gram347_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram347_run40.bind (run row36647Orientation.signs 8 0x40757083508380738792749274529842804270424051))).map Grid.toRows)
private def box36647_4_gram347_run48 : Option (Grid 11) := box36647_4_gram347_run48Rows.map Grid.ofRows
private theorem box36647_4_gram347_run48_eq : (box36647_4_gram347_run40.bind (run row36647Orientation.signs 8 0x40757083508380738792749274529842804270424051)) = box36647_4_gram347_run48 := by decide +kernel

private def box36647_4_gram347_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram347_run48.bind (run row36647Orientation.signs 3 0x407570835083))).map Grid.toRows)
private def box36647_4_gram347_run56 : Option (Grid 11) := box36647_4_gram347_run56Rows.map Grid.ofRows
private theorem box36647_4_gram347_run56_eq : (box36647_4_gram347_run48.bind (run row36647Orientation.signs 3 0x407570835083)) = box36647_4_gram347_run56 := by decide +kernel

private theorem box36647_4_gram347_run : box36647_4_gram345_right.bind (run row36647Orientation.signs 59 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a672a5a465216595646154a792a4629842504293a1a96164514051502192a6a165216592a482a48254915461549562a4526152a74285413120321081a9a465426592a491a495642154a452a96142513120) = box36647_4_gram347_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a672a5a465216595646154a792a4629842504293a1a96164514051502192a6a165216592a482a48254915461549562a4526152a74285413120321081a9a465426592a491a495642154a452a96142513120 box36647_4_gram347_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a672a5a465216595646154a792a4629842504293a1a96164514051502192a6a165216592a482a48254915461549562a4526152a74285413120321081a9a4654265 box36647_4_gram347_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a672a5a465216595646154a792a4629842504293a1a96164514051502192a6a165216592a482a48254915461549562a452 box36647_4_gram347_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a672a5a465216595646154a792a4629842504293a1a96164514051502192a6a165 box36647_4_gram347_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a672a5a465216595646154a792a4629842 box36647_4_gram347_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a6 box36647_4_gram347_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x40757083508380738792749274529842804270424051 box36647_4_gram347_run48_eq (box36647_4_gram347_run56_eq)))))))

def box36647_4_gram347 : Tree 11 := .close 59 0x4075708350838073879274927452984280427042405185418041502182a981a9539792a642a672a5a465216595646154a792a4629842504293a1a96164514051502192a6a165216592a482a48254915461549562a4526152a74285413120321081a9a465426592a491a495642154a452a96142513120
private theorem box36647_4_gram347_checked : box36647_4_gram347.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram345_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram347_run (by decide +kernel)

def box36647_4_gram345 : Tree 11 := .split 13 0x61522154425121a66184615281a921a9a96482a642a6a465a265 4 5 (106655564436005) box36647_4_gram346 box36647_4_gram347
private theorem box36647_4_gram345_checked : box36647_4_gram345.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram344_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram345_run box36647_4_gram345_left_eq box36647_4_gram345_right_eq box36647_4_gram346_checked box36647_4_gram347_checked

private def box36647_4_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram344_right.bind (run row36647Orientation.signs 4 0x92a642a6a2659564))).map Grid.toRows)
private def box36647_4_gram348_run0 : Option (Grid 11) := box36647_4_gram348_run0Rows.map Grid.ofRows
private theorem box36647_4_gram348_run0_eq : (box36647_4_gram344_right.bind (run row36647Orientation.signs 4 0x92a642a6a2659564)) = box36647_4_gram348_run0 := by decide +kernel

private theorem box36647_4_gram348_run : box36647_4_gram344_right.bind (run row36647Orientation.signs 4 0x92a642a6a2659564) = box36647_4_gram348_run0 :=
  box36647_4_gram348_run0_eq

private def box36647_4_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram348_run0 0 0 4 5 (106655564436005) false).map Grid.toRows)
private def box36647_4_gram348_left : Option (Grid 11) := box36647_4_gram348_leftRows.map Grid.ofRows
private theorem box36647_4_gram348_left_eq : splitChild? row36647Orientation.signs box36647_4_gram348_run0 0 0 4 5 (106655564436005) false = box36647_4_gram348_left := by decide +kernel

private def box36647_4_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram348_run0 0 0 4 5 (106655564436005) true).map Grid.toRows)
private def box36647_4_gram348_right : Option (Grid 11) := box36647_4_gram348_rightRows.map Grid.ofRows
private theorem box36647_4_gram348_right_eq : splitChild? row36647Orientation.signs box36647_4_gram348_run0 0 0 4 5 (106655564436005) true = box36647_4_gram348_right := by decide +kernel

private def box36647_4_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram348_left.bind (run row36647Orientation.signs 8 0x6075708380736052874280427042769140518041502182a621a686a572a574957195a16586a49564916482546154956264526152a74240518541502142a692a491a481a42154a462a452425181a921a66194a964915442a6a4659564))).map Grid.toRows)
private def box36647_4_gram349_run0 : Option (Grid 11) := box36647_4_gram349_run0Rows.map Grid.ofRows
private theorem box36647_4_gram349_run0_eq : (box36647_4_gram348_left.bind (run row36647Orientation.signs 8 0x6075708380736052874280427042769140518041502182a621a686a572a574957195a16586a49564916482546154956264526152a74240518541502142a692a491a481a42154a462a452425181a921a66194a964915442a6a4659564)) = box36647_4_gram349_run0 := by decide +kernel

private def box36647_4_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram349_run0.bind (run row36647Orientation.signs 8 0x6075708380736052874280427042769140518041502182a621a686a572a574957195a16586a49564916482546154956264526152a74240518541502142a692a491a481a42154a462a4524251))).map Grid.toRows)
private def box36647_4_gram349_run8 : Option (Grid 11) := box36647_4_gram349_run8Rows.map Grid.ofRows
private theorem box36647_4_gram349_run8_eq : (box36647_4_gram349_run0.bind (run row36647Orientation.signs 8 0x6075708380736052874280427042769140518041502182a621a686a572a574957195a16586a49564916482546154956264526152a74240518541502142a692a491a481a42154a462a4524251)) = box36647_4_gram349_run8 := by decide +kernel

private def box36647_4_gram349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram349_run8.bind (run row36647Orientation.signs 8 0x6075708380736052874280427042769140518041502182a621a686a572a574957195a16586a49564916482546154956264526152a742405185415021))).map Grid.toRows)
private def box36647_4_gram349_run16 : Option (Grid 11) := box36647_4_gram349_run16Rows.map Grid.ofRows
private theorem box36647_4_gram349_run16_eq : (box36647_4_gram349_run8.bind (run row36647Orientation.signs 8 0x6075708380736052874280427042769140518041502182a621a686a572a574957195a16586a49564916482546154956264526152a742405185415021)) = box36647_4_gram349_run16 := by decide +kernel

private def box36647_4_gram349_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram349_run16.bind (run row36647Orientation.signs 8 0x6075708380736052874280427042769140518041502182a621a686a572a574957195a16586a4956491648254))).map Grid.toRows)
private def box36647_4_gram349_run24 : Option (Grid 11) := box36647_4_gram349_run24Rows.map Grid.ofRows
private theorem box36647_4_gram349_run24_eq : (box36647_4_gram349_run16.bind (run row36647Orientation.signs 8 0x6075708380736052874280427042769140518041502182a621a686a572a574957195a16586a4956491648254)) = box36647_4_gram349_run24 := by decide +kernel

private def box36647_4_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram349_run24.bind (run row36647Orientation.signs 8 0x6075708380736052874280427042769140518041502182a621a686a5))).map Grid.toRows)
private def box36647_4_gram349_run32 : Option (Grid 11) := box36647_4_gram349_run32Rows.map Grid.ofRows
private theorem box36647_4_gram349_run32_eq : (box36647_4_gram349_run24.bind (run row36647Orientation.signs 8 0x6075708380736052874280427042769140518041502182a621a686a5)) = box36647_4_gram349_run32 := by decide +kernel

private def box36647_4_gram349_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram349_run32.bind (run row36647Orientation.signs 6 0x607570838073605287428042))).map Grid.toRows)
private def box36647_4_gram349_run40 : Option (Grid 11) := box36647_4_gram349_run40Rows.map Grid.ofRows
private theorem box36647_4_gram349_run40_eq : (box36647_4_gram349_run32.bind (run row36647Orientation.signs 6 0x607570838073605287428042)) = box36647_4_gram349_run40 := by decide +kernel

private theorem box36647_4_gram349_run : box36647_4_gram348_left.bind (run row36647Orientation.signs 46 0x6075708380736052874280427042769140518041502182a621a686a572a574957195a16586a49564916482546154956264526152a74240518541502142a692a491a481a42154a462a452425181a921a66194a964915442a6a4659564) = box36647_4_gram349_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x6075708380736052874280427042769140518041502182a621a686a572a574957195a16586a49564916482546154956264526152a74240518541502142a692a491a481a42154a462a452425181a921a66194a964915442a6a4659564 box36647_4_gram349_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x6075708380736052874280427042769140518041502182a621a686a572a574957195a16586a49564916482546154956264526152a74240518541502142a692a491a481a42154a462a4524251 box36647_4_gram349_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x6075708380736052874280427042769140518041502182a621a686a572a574957195a16586a49564916482546154956264526152a742405185415021 box36647_4_gram349_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x6075708380736052874280427042769140518041502182a621a686a572a574957195a16586a4956491648254 box36647_4_gram349_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x6075708380736052874280427042769140518041502182a621a686a5 box36647_4_gram349_run32_eq (box36647_4_gram349_run40_eq)))))

def box36647_4_gram349 : Tree 11 := .close 46 0x6075708380736052874280427042769140518041502182a621a686a572a574957195a16586a49564916482546154956264526152a74240518541502142a692a491a481a42154a462a452425181a921a66194a964915442a6a4659564
private theorem box36647_4_gram349_checked : box36647_4_gram349.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram348_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram349_run (by decide +kernel)

private def box36647_4_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram348_right.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a4769461849154815471549562a45298428542956174518541321081a982a6429686a5716592a46184916486548254a4526152854242518541312081a9a96491542154a452425121a982a64265a9649864956486549154a451))).map Grid.toRows)
private def box36647_4_gram350_run0 : Option (Grid 11) := box36647_4_gram350_run0Rows.map Grid.ofRows
private theorem box36647_4_gram350_run0_eq : (box36647_4_gram348_right.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a4769461849154815471549562a45298428542956174518541321081a982a6429686a5716592a46184916486548254a4526152854242518541312081a9a96491542154a452425121a982a64265a9649864956486549154a451)) = box36647_4_gram350_run0 := by decide +kernel

private def box36647_4_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram350_run0.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a4769461849154815471549562a45298428542956174518541321081a982a6429686a5716592a46184916486548254a4526152854242518541312081a9a96491542154a452425121a9))).map Grid.toRows)
private def box36647_4_gram350_run8 : Option (Grid 11) := box36647_4_gram350_run8Rows.map Grid.ofRows
private theorem box36647_4_gram350_run8_eq : (box36647_4_gram350_run0.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a4769461849154815471549562a45298428542956174518541321081a982a6429686a5716592a46184916486548254a4526152854242518541312081a9a96491542154a452425121a9)) = box36647_4_gram350_run8 := by decide +kernel

private def box36647_4_gram350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram350_run8.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a4769461849154815471549562a45298428542956174518541321081a982a6429686a5716592a46184916486548254a4526152854242518541))).map Grid.toRows)
private def box36647_4_gram350_run16 : Option (Grid 11) := box36647_4_gram350_run16Rows.map Grid.ofRows
private theorem box36647_4_gram350_run16_eq : (box36647_4_gram350_run8.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a4769461849154815471549562a45298428542956174518541321081a982a6429686a5716592a46184916486548254a4526152854242518541)) = box36647_4_gram350_run16 := by decide +kernel

private def box36647_4_gram350_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram350_run16.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a4769461849154815471549562a45298428542956174518541321081a982a6429686a5716592a46184))).map Grid.toRows)
private def box36647_4_gram350_run24 : Option (Grid 11) := box36647_4_gram350_run24Rows.map Grid.ofRows
private theorem box36647_4_gram350_run24_eq : (box36647_4_gram350_run16.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a4769461849154815471549562a45298428542956174518541321081a982a6429686a5716592a46184)) = box36647_4_gram350_run24 := by decide +kernel

private def box36647_4_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram350_run24.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a4769461849154815471549562a45298428542956174518541))).map Grid.toRows)
private def box36647_4_gram350_run32 : Option (Grid 11) := box36647_4_gram350_run32Rows.map Grid.ofRows
private theorem box36647_4_gram350_run32_eq : (box36647_4_gram350_run24.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a4769461849154815471549562a45298428542956174518541)) = box36647_4_gram350_run32 := by decide +kernel

private def box36647_4_gram350_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram350_run32.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a47694618491548154))).map Grid.toRows)
private def box36647_4_gram350_run40 : Option (Grid 11) := box36647_4_gram350_run40Rows.map Grid.ofRows
private theorem box36647_4_gram350_run40_eq : (box36647_4_gram350_run32.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a47694618491548154)) = box36647_4_gram350_run40 := by decide +kernel

private def box36647_4_gram350_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram350_run40.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561))).map Grid.toRows)
private def box36647_4_gram350_run48 : Option (Grid 11) := box36647_4_gram350_run48Rows.map Grid.ofRows
private theorem box36647_4_gram350_run48_eq : (box36647_4_gram350_run40.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561)) = box36647_4_gram350_run48 := by decide +kernel

private def box36647_4_gram350_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram350_run48.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5))).map Grid.toRows)
private def box36647_4_gram350_run56 : Option (Grid 11) := box36647_4_gram350_run56Rows.map Grid.ofRows
private theorem box36647_4_gram350_run56_eq : (box36647_4_gram350_run48.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5)) = box36647_4_gram350_run56 := by decide +kernel

private def box36647_4_gram350_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram350_run56.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a961))).map Grid.toRows)
private def box36647_4_gram350_run64 : Option (Grid 11) := box36647_4_gram350_run64Rows.map Grid.ofRows
private theorem box36647_4_gram350_run64_eq : (box36647_4_gram350_run56.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a961)) = box36647_4_gram350_run64 := by decide +kernel

private def box36647_4_gram350_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram350_run64.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a7652165))).map Grid.toRows)
private def box36647_4_gram350_run72 : Option (Grid 11) := box36647_4_gram350_run72Rows.map Grid.ofRows
private theorem box36647_4_gram350_run72_eq : (box36647_4_gram350_run64.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a7652165)) = box36647_4_gram350_run72 := by decide +kernel

private def box36647_4_gram350_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram350_run72.bind (run row36647Orientation.signs 1 0x3120))).map Grid.toRows)
private def box36647_4_gram350_run80 : Option (Grid 11) := box36647_4_gram350_run80Rows.map Grid.ofRows
private theorem box36647_4_gram350_run80_eq : (box36647_4_gram350_run72.bind (run row36647Orientation.signs 1 0x3120)) = box36647_4_gram350_run80 := by decide +kernel

private theorem box36647_4_gram350_run : box36647_4_gram348_right.bind (run row36647Orientation.signs 81 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a4769461849154815471549562a45298428542956174518541321081a982a6429686a5716592a46184916486548254a4526152854242518541312081a9a96491542154a452425121a982a64265a9649864956486549154a451) = box36647_4_gram350_run80 :=
  run_from_eq row36647Orientation.signs 8 73 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a4769461849154815471549562a45298428542956174518541321081a982a6429686a5716592a46184916486548254a4526152854242518541312081a9a96491542154a452425121a982a64265a9649864956486549154a451 box36647_4_gram350_run0_eq (run_from_eq row36647Orientation.signs 8 65 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a4769461849154815471549562a45298428542956174518541321081a982a6429686a5716592a46184916486548254a4526152854242518541312081a9a96491542154a452425121a9 box36647_4_gram350_run8_eq (run_from_eq row36647Orientation.signs 8 57 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a4769461849154815471549562a45298428542956174518541321081a982a6429686a5716592a46184916486548254a4526152854242518541 box36647_4_gram350_run16_eq (run_from_eq row36647Orientation.signs 8 49 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a4769461849154815471549562a45298428542956174518541321081a982a6429686a5716592a46184 box36647_4_gram350_run24_eq (run_from_eq row36647Orientation.signs 8 41 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a4769461849154815471549562a45298428542956174518541 box36647_4_gram350_run32_eq (run_from_eq row36647Orientation.signs 8 33 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a47694618491548154 box36647_4_gram350_run40_eq (run_from_eq row36647Orientation.signs 8 25 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561 box36647_4_gram350_run48_eq (run_from_eq row36647Orientation.signs 8 17 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5 box36647_4_gram350_run56_eq (run_from_eq row36647Orientation.signs 8 9 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a961 box36647_4_gram350_run64_eq (run_from_eq row36647Orientation.signs 8 1 0x3120321032973197927676a572a5a7652165 box36647_4_gram350_run72_eq (box36647_4_gram350_run80_eq))))))))))

def box36647_4_gram350 : Tree 11 := .close 81 0x3120321032973197927676a572a5a76521657694915471546154749293a192a1a96195613120321074964296927676a572a5a16561849154a79186917691a9619561312086a5a16592a4769461849154815471549562a45298428542956174518541321081a982a6429686a5716592a46184916486548254a4526152854242518541312081a9a96491542154a452425121a982a64265a9649864956486549154a451
private theorem box36647_4_gram350_checked : box36647_4_gram350.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram348_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram350_run (by decide +kernel)

def box36647_4_gram348 : Tree 11 := .split 4 0x92a642a6a2659564 4 5 (106655564436005) box36647_4_gram349 box36647_4_gram350
private theorem box36647_4_gram348_checked : box36647_4_gram348.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram344_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram348_run box36647_4_gram348_left_eq box36647_4_gram348_right_eq box36647_4_gram349_checked box36647_4_gram350_checked

def box36647_4_gram344 : Tree 11 := .split 3 0x9864a4968694 5 6 (81023708771912) box36647_4_gram345 box36647_4_gram348
private theorem box36647_4_gram344_checked : box36647_4_gram344.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram343_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram344_run box36647_4_gram344_left_eq box36647_4_gram344_right_eq box36647_4_gram345_checked box36647_4_gram348_checked

private def box36647_4_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram343_right.bind (run row36647Orientation.signs 8 0x6542425142a621a66194915461529564))).map Grid.toRows)
private def box36647_4_gram351_run0 : Option (Grid 11) := box36647_4_gram351_run0Rows.map Grid.ofRows
private theorem box36647_4_gram351_run0_eq : (box36647_4_gram343_right.bind (run row36647Orientation.signs 8 0x6542425142a621a66194915461529564)) = box36647_4_gram351_run0 := by decide +kernel

private theorem box36647_4_gram351_run : box36647_4_gram343_right.bind (run row36647Orientation.signs 8 0x6542425142a621a66194915461529564) = box36647_4_gram351_run0 :=
  box36647_4_gram351_run0_eq

def box36647_4_gram351 : Tree 11 := .close 8 0x6542425142a621a66194915461529564
private theorem box36647_4_gram351_checked : box36647_4_gram351.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram343_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram351_run (by decide +kernel)

def box36647_4_gram343 : Tree 11 := .split 1 0x9154 4 6 (-170735203596236) box36647_4_gram344 box36647_4_gram351
private theorem box36647_4_gram343_checked : box36647_4_gram343.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram342_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram343_run box36647_4_gram343_left_eq box36647_4_gram343_right_eq box36647_4_gram344_checked box36647_4_gram351_checked

private def box36647_4_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram342_right.bind (run row36647Orientation.signs 6 0x6152217591547154a4517451))).map Grid.toRows)
private def box36647_4_gram352_run0 : Option (Grid 11) := box36647_4_gram352_run0Rows.map Grid.ofRows
private theorem box36647_4_gram352_run0_eq : (box36647_4_gram342_right.bind (run row36647Orientation.signs 6 0x6152217591547154a4517451)) = box36647_4_gram352_run0 := by decide +kernel

private theorem box36647_4_gram352_run : box36647_4_gram342_right.bind (run row36647Orientation.signs 6 0x6152217591547154a4517451) = box36647_4_gram352_run0 :=
  box36647_4_gram352_run0_eq

private def box36647_4_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram352_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram352_left : Option (Grid 11) := box36647_4_gram352_leftRows.map Grid.ofRows
private theorem box36647_4_gram352_left_eq : splitChild? row36647Orientation.signs box36647_4_gram352_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram352_left := by decide +kernel

private def box36647_4_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram352_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram352_right : Option (Grid 11) := box36647_4_gram352_rightRows.map Grid.ofRows
private theorem box36647_4_gram352_right_eq : splitChild? row36647Orientation.signs box36647_4_gram352_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram352_right := by decide +kernel

private def box36647_4_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram352_left.bind (run row36647Orientation.signs 8 0x915495a6a961956131202165618481a96152a96121a66184615281a921a9a9649154a49692767694986495648654))).map Grid.toRows)
private def box36647_4_gram353_run0 : Option (Grid 11) := box36647_4_gram353_run0Rows.map Grid.ofRows
private theorem box36647_4_gram353_run0_eq : (box36647_4_gram352_left.bind (run row36647Orientation.signs 8 0x915495a6a961956131202165618481a96152a96121a66184615281a921a9a9649154a49692767694986495648654)) = box36647_4_gram353_run0 := by decide +kernel

private def box36647_4_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram353_run0.bind (run row36647Orientation.signs 8 0x915495a6a961956131202165618481a96152a96121a66184615281a921a9))).map Grid.toRows)
private def box36647_4_gram353_run8 : Option (Grid 11) := box36647_4_gram353_run8Rows.map Grid.ofRows
private theorem box36647_4_gram353_run8_eq : (box36647_4_gram353_run0.bind (run row36647Orientation.signs 8 0x915495a6a961956131202165618481a96152a96121a66184615281a921a9)) = box36647_4_gram353_run8 := by decide +kernel

private def box36647_4_gram353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram353_run8.bind (run row36647Orientation.signs 7 0x915495a6a9619561312021656184))).map Grid.toRows)
private def box36647_4_gram353_run16 : Option (Grid 11) := box36647_4_gram353_run16Rows.map Grid.ofRows
private theorem box36647_4_gram353_run16_eq : (box36647_4_gram353_run8.bind (run row36647Orientation.signs 7 0x915495a6a9619561312021656184)) = box36647_4_gram353_run16 := by decide +kernel

private theorem box36647_4_gram353_run : box36647_4_gram352_left.bind (run row36647Orientation.signs 23 0x915495a6a961956131202165618481a96152a96121a66184615281a921a9a9649154a49692767694986495648654) = box36647_4_gram353_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x915495a6a961956131202165618481a96152a96121a66184615281a921a9a9649154a49692767694986495648654 box36647_4_gram353_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x915495a6a961956131202165618481a96152a96121a66184615281a921a9 box36647_4_gram353_run8_eq (box36647_4_gram353_run16_eq))

private def box36647_4_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram353_run16 0 0 5 6 (81023708771912) false).map Grid.toRows)
private def box36647_4_gram353_left : Option (Grid 11) := box36647_4_gram353_leftRows.map Grid.ofRows
private theorem box36647_4_gram353_left_eq : splitChild? row36647Orientation.signs box36647_4_gram353_run16 0 0 5 6 (81023708771912) false = box36647_4_gram353_left := by decide +kernel

private def box36647_4_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram353_run16 0 0 5 6 (81023708771912) true).map Grid.toRows)
private def box36647_4_gram353_right : Option (Grid 11) := box36647_4_gram353_rightRows.map Grid.ofRows
private theorem box36647_4_gram353_right_eq : splitChild? row36647Orientation.signs box36647_4_gram353_run16 0 0 5 6 (81023708771912) true = box36647_4_gram353_right := by decide +kernel

private def box36647_4_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram353_left.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6749672a5a1656184986491645042a79186917691a961425131203210a165216576946184986491547154a45286919561745142513120321081a995a642a6a465a26571652165916491546152a9619561))).map Grid.toRows)
private def box36647_4_gram354_run0 : Option (Grid 11) := box36647_4_gram354_run0Rows.map Grid.ofRows
private theorem box36647_4_gram354_run0_eq : (box36647_4_gram353_left.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6749672a5a1656184986491645042a79186917691a961425131203210a165216576946184986491547154a45286919561745142513120321081a995a642a6a465a26571652165916491546152a9619561)) = box36647_4_gram354_run0 := by decide +kernel

private def box36647_4_gram354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram354_run0.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6749672a5a1656184986491645042a79186917691a961425131203210a165216576946184986491547154a45286919561745142513120321081a995a642a6a465))).map Grid.toRows)
private def box36647_4_gram354_run8 : Option (Grid 11) := box36647_4_gram354_run8Rows.map Grid.ofRows
private theorem box36647_4_gram354_run8_eq : (box36647_4_gram354_run0.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6749672a5a1656184986491645042a79186917691a961425131203210a165216576946184986491547154a45286919561745142513120321081a995a642a6a465)) = box36647_4_gram354_run8 := by decide +kernel

private def box36647_4_gram354_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram354_run8.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6749672a5a1656184986491645042a79186917691a961425131203210a165216576946184986491547154a45286919561))).map Grid.toRows)
private def box36647_4_gram354_run16 : Option (Grid 11) := box36647_4_gram354_run16Rows.map Grid.ofRows
private theorem box36647_4_gram354_run16_eq : (box36647_4_gram354_run8.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6749672a5a1656184986491645042a79186917691a961425131203210a165216576946184986491547154a45286919561)) = box36647_4_gram354_run16 := by decide +kernel

private def box36647_4_gram354_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram354_run16.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6749672a5a1656184986491645042a79186917691a961425131203210a1652165))).map Grid.toRows)
private def box36647_4_gram354_run24 : Option (Grid 11) := box36647_4_gram354_run24Rows.map Grid.ofRows
private theorem box36647_4_gram354_run24_eq : (box36647_4_gram354_run16.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6749672a5a1656184986491645042a79186917691a961425131203210a1652165)) = box36647_4_gram354_run24 := by decide +kernel

private def box36647_4_gram354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram354_run24.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6749672a5a1656184986491645042a791))).map Grid.toRows)
private def box36647_4_gram354_run32 : Option (Grid 11) := box36647_4_gram354_run32Rows.map Grid.ofRows
private theorem box36647_4_gram354_run32_eq : (box36647_4_gram354_run24.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6749672a5a1656184986491645042a791)) = box36647_4_gram354_run32 := by decide +kernel

private def box36647_4_gram354_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram354_run32.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6))).map Grid.toRows)
private def box36647_4_gram354_run40 : Option (Grid 11) := box36647_4_gram354_run40Rows.map Grid.ofRows
private theorem box36647_4_gram354_run40_eq : (box36647_4_gram354_run32.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6)) = box36647_4_gram354_run40 := by decide +kernel

private def box36647_4_gram354_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram354_run40.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154))).map Grid.toRows)
private def box36647_4_gram354_run48 : Option (Grid 11) := box36647_4_gram354_run48Rows.map Grid.ofRows
private theorem box36647_4_gram354_run48_eq : (box36647_4_gram354_run40.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154)) = box36647_4_gram354_run48 := by decide +kernel

private def box36647_4_gram354_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram354_run48.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a961))).map Grid.toRows)
private def box36647_4_gram354_run56 : Option (Grid 11) := box36647_4_gram354_run56Rows.map Grid.ofRows
private theorem box36647_4_gram354_run56_eq : (box36647_4_gram354_run48.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a961)) = box36647_4_gram354_run56 := by decide +kernel

private def box36647_4_gram354_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram354_run56.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5))).map Grid.toRows)
private def box36647_4_gram354_run64 : Option (Grid 11) := box36647_4_gram354_run64Rows.map Grid.ofRows
private theorem box36647_4_gram354_run64_eq : (box36647_4_gram354_run56.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5)) = box36647_4_gram354_run64 := by decide +kernel

private def box36647_4_gram354_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram354_run64.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691))).map Grid.toRows)
private def box36647_4_gram354_run72 : Option (Grid 11) := box36647_4_gram354_run72Rows.map Grid.ofRows
private theorem box36647_4_gram354_run72_eq : (box36647_4_gram354_run64.bind (run row36647Orientation.signs 8 0x726442737243749274824382437287327691)) = box36647_4_gram354_run72 := by decide +kernel

private def box36647_4_gram354_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram354_run72.bind (run row36647Orientation.signs 1 0x7264))).map Grid.toRows)
private def box36647_4_gram354_run80 : Option (Grid 11) := box36647_4_gram354_run80Rows.map Grid.ofRows
private theorem box36647_4_gram354_run80_eq : (box36647_4_gram354_run72.bind (run row36647Orientation.signs 1 0x7264)) = box36647_4_gram354_run80 := by decide +kernel

private theorem box36647_4_gram354_run : box36647_4_gram353_left.bind (run row36647Orientation.signs 81 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6749672a5a1656184986491645042a79186917691a961425131203210a165216576946184986491547154a45286919561745142513120321081a995a642a6a465a26571652165916491546152a9619561) = box36647_4_gram354_run80 :=
  run_from_eq row36647Orientation.signs 8 73 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6749672a5a1656184986491645042a79186917691a961425131203210a165216576946184986491547154a45286919561745142513120321081a995a642a6a465a26571652165916491546152a9619561 box36647_4_gram354_run0_eq (run_from_eq row36647Orientation.signs 8 65 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6749672a5a1656184986491645042a79186917691a961425131203210a165216576946184986491547154a45286919561745142513120321081a995a642a6a465 box36647_4_gram354_run8_eq (run_from_eq row36647Orientation.signs 8 57 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6749672a5a1656184986491645042a79186917691a961425131203210a165216576946184986491547154a45286919561 box36647_4_gram354_run16_eq (run_from_eq row36647Orientation.signs 8 49 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6749672a5a1656184986491645042a79186917691a961425131203210a1652165 box36647_4_gram354_run24_eq (run_from_eq row36647Orientation.signs 8 41 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6749672a5a1656184986491645042a791 box36647_4_gram354_run32_eq (run_from_eq row36647Orientation.signs 8 33 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6 box36647_4_gram354_run40_eq (run_from_eq row36647Orientation.signs 8 25 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154 box36647_4_gram354_run48_eq (run_from_eq row36647Orientation.signs 8 17 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a961 box36647_4_gram354_run56_eq (run_from_eq row36647Orientation.signs 8 9 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5 box36647_4_gram354_run64_eq (run_from_eq row36647Orientation.signs 8 1 0x726442737243749274824382437287327691 box36647_4_gram354_run72_eq (box36647_4_gram354_run80_eq))))))))))

def box36647_4_gram354 : Tree 11 := .close 81 0x726442737243749274824382437287327691324043a892a682a642a6749676a572a5a7657165a452a79186917691a391a96142514051312032102165825491547154937295613120321081a995a692a642a6749672a5a1656184986491645042a79186917691a961425131203210a165216576946184986491547154a45286919561745142513120321081a995a642a6a465a26571652165916491546152a9619561
private theorem box36647_4_gram354_checked : box36647_4_gram354.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram353_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram354_run (by decide +kernel)

private def box36647_4_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram353_right.bind (run row36647Orientation.signs 8 0x817471547492748287323240321081a943a874964296927676a572a5a765a34292a1a79176914051312032104296927692a4769482549154715443729562a452504292a1a9619561745142513120321082a642a6a265a16571652165618491648654915461529561))).map Grid.toRows)
private def box36647_4_gram355_run0 : Option (Grid 11) := box36647_4_gram355_run0Rows.map Grid.ofRows
private theorem box36647_4_gram355_run0_eq : (box36647_4_gram353_right.bind (run row36647Orientation.signs 8 0x817471547492748287323240321081a943a874964296927676a572a5a765a34292a1a79176914051312032104296927692a4769482549154715443729562a452504292a1a9619561745142513120321082a642a6a265a16571652165618491648654915461529561)) = box36647_4_gram355_run0 := by decide +kernel

private def box36647_4_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram355_run0.bind (run row36647Orientation.signs 8 0x817471547492748287323240321081a943a874964296927676a572a5a765a34292a1a79176914051312032104296927692a4769482549154715443729562a452504292a1a9619561745142513120321082a642a6a265a165))).map Grid.toRows)
private def box36647_4_gram355_run8 : Option (Grid 11) := box36647_4_gram355_run8Rows.map Grid.ofRows
private theorem box36647_4_gram355_run8_eq : (box36647_4_gram355_run0.bind (run row36647Orientation.signs 8 0x817471547492748287323240321081a943a874964296927676a572a5a765a34292a1a79176914051312032104296927692a4769482549154715443729562a452504292a1a9619561745142513120321082a642a6a265a165)) = box36647_4_gram355_run8 := by decide +kernel

private def box36647_4_gram355_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram355_run8.bind (run row36647Orientation.signs 8 0x817471547492748287323240321081a943a874964296927676a572a5a765a34292a1a79176914051312032104296927692a4769482549154715443729562a452504292a1a9619561))).map Grid.toRows)
private def box36647_4_gram355_run16 : Option (Grid 11) := box36647_4_gram355_run16Rows.map Grid.ofRows
private theorem box36647_4_gram355_run16_eq : (box36647_4_gram355_run8.bind (run row36647Orientation.signs 8 0x817471547492748287323240321081a943a874964296927676a572a5a765a34292a1a79176914051312032104296927692a4769482549154715443729562a452504292a1a9619561)) = box36647_4_gram355_run16 := by decide +kernel

private def box36647_4_gram355_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram355_run16.bind (run row36647Orientation.signs 8 0x817471547492748287323240321081a943a874964296927676a572a5a765a34292a1a79176914051312032104296927692a4769482549154))).map Grid.toRows)
private def box36647_4_gram355_run24 : Option (Grid 11) := box36647_4_gram355_run24Rows.map Grid.ofRows
private theorem box36647_4_gram355_run24_eq : (box36647_4_gram355_run16.bind (run row36647Orientation.signs 8 0x817471547492748287323240321081a943a874964296927676a572a5a765a34292a1a79176914051312032104296927692a4769482549154)) = box36647_4_gram355_run24 := by decide +kernel

private def box36647_4_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram355_run24.bind (run row36647Orientation.signs 8 0x817471547492748287323240321081a943a874964296927676a572a5a765a34292a1a79176914051))).map Grid.toRows)
private def box36647_4_gram355_run32 : Option (Grid 11) := box36647_4_gram355_run32Rows.map Grid.ofRows
private theorem box36647_4_gram355_run32_eq : (box36647_4_gram355_run24.bind (run row36647Orientation.signs 8 0x817471547492748287323240321081a943a874964296927676a572a5a765a34292a1a79176914051)) = box36647_4_gram355_run32 := by decide +kernel

private def box36647_4_gram355_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram355_run32.bind (run row36647Orientation.signs 8 0x817471547492748287323240321081a943a8749642969276))).map Grid.toRows)
private def box36647_4_gram355_run40 : Option (Grid 11) := box36647_4_gram355_run40Rows.map Grid.ofRows
private theorem box36647_4_gram355_run40_eq : (box36647_4_gram355_run32.bind (run row36647Orientation.signs 8 0x817471547492748287323240321081a943a8749642969276)) = box36647_4_gram355_run40 := by decide +kernel

private def box36647_4_gram355_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram355_run40.bind (run row36647Orientation.signs 4 0x8174715474927482))).map Grid.toRows)
private def box36647_4_gram355_run48 : Option (Grid 11) := box36647_4_gram355_run48Rows.map Grid.ofRows
private theorem box36647_4_gram355_run48_eq : (box36647_4_gram355_run40.bind (run row36647Orientation.signs 4 0x8174715474927482)) = box36647_4_gram355_run48 := by decide +kernel

private theorem box36647_4_gram355_run : box36647_4_gram353_right.bind (run row36647Orientation.signs 52 0x817471547492748287323240321081a943a874964296927676a572a5a765a34292a1a79176914051312032104296927692a4769482549154715443729562a452504292a1a9619561745142513120321082a642a6a265a16571652165618491648654915461529561) = box36647_4_gram355_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x817471547492748287323240321081a943a874964296927676a572a5a765a34292a1a79176914051312032104296927692a4769482549154715443729562a452504292a1a9619561745142513120321082a642a6a265a16571652165618491648654915461529561 box36647_4_gram355_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x817471547492748287323240321081a943a874964296927676a572a5a765a34292a1a79176914051312032104296927692a4769482549154715443729562a452504292a1a9619561745142513120321082a642a6a265a165 box36647_4_gram355_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x817471547492748287323240321081a943a874964296927676a572a5a765a34292a1a79176914051312032104296927692a4769482549154715443729562a452504292a1a9619561 box36647_4_gram355_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x817471547492748287323240321081a943a874964296927676a572a5a765a34292a1a79176914051312032104296927692a4769482549154 box36647_4_gram355_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x817471547492748287323240321081a943a874964296927676a572a5a765a34292a1a79176914051 box36647_4_gram355_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x817471547492748287323240321081a943a8749642969276 box36647_4_gram355_run40_eq (box36647_4_gram355_run48_eq))))))

def box36647_4_gram355 : Tree 11 := .close 52 0x817471547492748287323240321081a943a874964296927676a572a5a765a34292a1a79176914051312032104296927692a4769482549154715443729562a452504292a1a9619561745142513120321082a642a6a265a16571652165618491648654915461529561
private theorem box36647_4_gram355_checked : box36647_4_gram355.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram353_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram355_run (by decide +kernel)

def box36647_4_gram353 : Tree 11 := .split 23 0x915495a6a961956131202165618481a96152a96121a66184615281a921a9a9649154a49692767694986495648654 5 6 (81023708771912) box36647_4_gram354 box36647_4_gram355
private theorem box36647_4_gram353_checked : box36647_4_gram353.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram352_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram353_run box36647_4_gram353_left_eq box36647_4_gram353_right_eq box36647_4_gram354_checked box36647_4_gram355_checked

private def box36647_4_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram352_right.bind (run row36647Orientation.signs 8 0x4296927676a59264a74265424251429692a42154a462a452a961425121a66194a9649164615242a621a66194))).map Grid.toRows)
private def box36647_4_gram356_run0 : Option (Grid 11) := box36647_4_gram356_run0Rows.map Grid.ofRows
private theorem box36647_4_gram356_run0_eq : (box36647_4_gram352_right.bind (run row36647Orientation.signs 8 0x4296927676a59264a74265424251429692a42154a462a452a961425121a66194a9649164615242a621a66194)) = box36647_4_gram356_run0 := by decide +kernel

private def box36647_4_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram356_run0.bind (run row36647Orientation.signs 8 0x4296927676a59264a74265424251429692a42154a462a452a9614251))).map Grid.toRows)
private def box36647_4_gram356_run8 : Option (Grid 11) := box36647_4_gram356_run8Rows.map Grid.ofRows
private theorem box36647_4_gram356_run8_eq : (box36647_4_gram356_run0.bind (run row36647Orientation.signs 8 0x4296927676a59264a74265424251429692a42154a462a452a9614251)) = box36647_4_gram356_run8 := by decide +kernel

private def box36647_4_gram356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram356_run8.bind (run row36647Orientation.signs 6 0x4296927676a59264a7426542))).map Grid.toRows)
private def box36647_4_gram356_run16 : Option (Grid 11) := box36647_4_gram356_run16Rows.map Grid.ofRows
private theorem box36647_4_gram356_run16_eq : (box36647_4_gram356_run8.bind (run row36647Orientation.signs 6 0x4296927676a59264a7426542)) = box36647_4_gram356_run16 := by decide +kernel

private theorem box36647_4_gram356_run : box36647_4_gram352_right.bind (run row36647Orientation.signs 22 0x4296927676a59264a74265424251429692a42154a462a452a961425121a66194a9649164615242a621a66194) = box36647_4_gram356_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x4296927676a59264a74265424251429692a42154a462a452a961425121a66194a9649164615242a621a66194 box36647_4_gram356_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x4296927676a59264a74265424251429692a42154a462a452a9614251 box36647_4_gram356_run8_eq (box36647_4_gram356_run16_eq))

def box36647_4_gram356 : Tree 11 := .close 22 0x4296927676a59264a74265424251429692a42154a462a452a961425121a66194a9649164615242a621a66194
private theorem box36647_4_gram356_checked : box36647_4_gram356.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram352_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram356_run (by decide +kernel)

def box36647_4_gram352 : Tree 11 := .split 6 0x6152217591547154a4517451 4 6 (-170735203596236) box36647_4_gram353 box36647_4_gram356
private theorem box36647_4_gram352_checked : box36647_4_gram352.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram342_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram352_run box36647_4_gram352_left_eq box36647_4_gram352_right_eq box36647_4_gram353_checked box36647_4_gram356_checked

def box36647_4_gram342 : Tree 11 := .split 1 0xa265 4 5 (119471492268051) box36647_4_gram343 box36647_4_gram352
private theorem box36647_4_gram342_checked : box36647_4_gram342.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram324_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram342_run box36647_4_gram342_left_eq box36647_4_gram342_right_eq box36647_4_gram343_checked box36647_4_gram352_checked

def box36647_4_gram324 : Tree 11 := .split 0 0x0 5 6 (68207780939866) box36647_4_gram325 box36647_4_gram342
private theorem box36647_4_gram324_checked : box36647_4_gram324.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram316_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram324_run box36647_4_gram324_left_eq box36647_4_gram324_right_eq box36647_4_gram325_checked box36647_4_gram342_checked

def box36647_4_gram316 : Tree 11 := .split 2 0xa4968694 5 6 (42575925275774) box36647_4_gram317 box36647_4_gram324
private theorem box36647_4_gram316_checked : box36647_4_gram316.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram315_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram316_run box36647_4_gram316_left_eq box36647_4_gram316_right_eq box36647_4_gram317_checked box36647_4_gram324_checked

private def box36647_4_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram315_right.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_4_gram357_run0 : Option (Grid 11) := box36647_4_gram357_run0Rows.map Grid.ofRows
private theorem box36647_4_gram357_run0_eq : (box36647_4_gram315_right.bind (run row36647Orientation.signs 1 0x6194)) = box36647_4_gram357_run0 := by decide +kernel

private theorem box36647_4_gram357_run : box36647_4_gram315_right.bind (run row36647Orientation.signs 1 0x6194) = box36647_4_gram357_run0 :=
  box36647_4_gram357_run0_eq

private def box36647_4_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram357_run0 0 0 5 6 (42575925275774) false).map Grid.toRows)
private def box36647_4_gram357_left : Option (Grid 11) := box36647_4_gram357_leftRows.map Grid.ofRows
private theorem box36647_4_gram357_left_eq : splitChild? row36647Orientation.signs box36647_4_gram357_run0 0 0 5 6 (42575925275774) false = box36647_4_gram357_left := by decide +kernel

private def box36647_4_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram357_run0 0 0 5 6 (42575925275774) true).map Grid.toRows)
private def box36647_4_gram357_right : Option (Grid 11) := box36647_4_gram357_rightRows.map Grid.ofRows
private theorem box36647_4_gram357_right_eq : splitChild? row36647Orientation.signs box36647_4_gram357_run0 0 0 5 6 (42575925275774) true = box36647_4_gram357_right := by decide +kernel

private def box36647_4_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram357_left.bind (run row36647Orientation.signs 6 0x6194915461545461654161a5))).map Grid.toRows)
private def box36647_4_gram358_run0 : Option (Grid 11) := box36647_4_gram358_run0Rows.map Grid.ofRows
private theorem box36647_4_gram358_run0_eq : (box36647_4_gram357_left.bind (run row36647Orientation.signs 6 0x6194915461545461654161a5)) = box36647_4_gram358_run0 := by decide +kernel

private theorem box36647_4_gram358_run : box36647_4_gram357_left.bind (run row36647Orientation.signs 6 0x6194915461545461654161a5) = box36647_4_gram358_run0 :=
  box36647_4_gram358_run0_eq

def box36647_4_gram358 : Tree 11 := .close 6 0x6194915461545461654161a5
private theorem box36647_4_gram358_checked : box36647_4_gram358.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram357_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram358_run (by decide +kernel)

private def box36647_4_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram357_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_4_gram359_run0 : Option (Grid 11) := box36647_4_gram359_run0Rows.map Grid.ofRows
private theorem box36647_4_gram359_run0_eq : (box36647_4_gram357_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_4_gram359_run0 := by decide +kernel

private theorem box36647_4_gram359_run : box36647_4_gram357_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_4_gram359_run0 :=
  box36647_4_gram359_run0_eq

private def box36647_4_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram359_run0 0 0 4 6 (-119471492268052) false).map Grid.toRows)
private def box36647_4_gram359_left : Option (Grid 11) := box36647_4_gram359_leftRows.map Grid.ofRows
private theorem box36647_4_gram359_left_eq : splitChild? row36647Orientation.signs box36647_4_gram359_run0 0 0 4 6 (-119471492268052) false = box36647_4_gram359_left := by decide +kernel

private def box36647_4_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram359_run0 0 0 4 6 (-119471492268052) true).map Grid.toRows)
private def box36647_4_gram359_right : Option (Grid 11) := box36647_4_gram359_rightRows.map Grid.ofRows
private theorem box36647_4_gram359_right_eq : splitChild? row36647Orientation.signs box36647_4_gram359_run0 0 0 4 6 (-119471492268052) true = box36647_4_gram359_right := by decide +kernel

private def box36647_4_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram359_left.bind (run row36647Orientation.signs 2 0x42a66194))).map Grid.toRows)
private def box36647_4_gram360_run0 : Option (Grid 11) := box36647_4_gram360_run0Rows.map Grid.ofRows
private theorem box36647_4_gram360_run0_eq : (box36647_4_gram359_left.bind (run row36647Orientation.signs 2 0x42a66194)) = box36647_4_gram360_run0 := by decide +kernel

private theorem box36647_4_gram360_run : box36647_4_gram359_left.bind (run row36647Orientation.signs 2 0x42a66194) = box36647_4_gram360_run0 :=
  box36647_4_gram360_run0_eq

private def box36647_4_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram360_run0 0 0 5 6 (68207780939866) false).map Grid.toRows)
private def box36647_4_gram360_left : Option (Grid 11) := box36647_4_gram360_leftRows.map Grid.ofRows
private theorem box36647_4_gram360_left_eq : splitChild? row36647Orientation.signs box36647_4_gram360_run0 0 0 5 6 (68207780939866) false = box36647_4_gram360_left := by decide +kernel

private def box36647_4_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram360_run0 0 0 5 6 (68207780939866) true).map Grid.toRows)
private def box36647_4_gram360_right : Option (Grid 11) := box36647_4_gram360_rightRows.map Grid.ofRows
private theorem box36647_4_gram360_right_eq : splitChild? row36647Orientation.signs box36647_4_gram360_run0 0 0 5 6 (68207780939866) true = box36647_4_gram360_right := by decide +kernel

private def box36647_4_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram360_left.bind (run row36647Orientation.signs 4 0x21a661a5a2654265))).map Grid.toRows)
private def box36647_4_gram361_run0 : Option (Grid 11) := box36647_4_gram361_run0Rows.map Grid.ofRows
private theorem box36647_4_gram361_run0_eq : (box36647_4_gram360_left.bind (run row36647Orientation.signs 4 0x21a661a5a2654265)) = box36647_4_gram361_run0 := by decide +kernel

private theorem box36647_4_gram361_run : box36647_4_gram360_left.bind (run row36647Orientation.signs 4 0x21a661a5a2654265) = box36647_4_gram361_run0 :=
  box36647_4_gram361_run0_eq

private def box36647_4_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram361_run0 0 0 4 5 (119471492268051) false).map Grid.toRows)
private def box36647_4_gram361_left : Option (Grid 11) := box36647_4_gram361_leftRows.map Grid.ofRows
private theorem box36647_4_gram361_left_eq : splitChild? row36647Orientation.signs box36647_4_gram361_run0 0 0 4 5 (119471492268051) false = box36647_4_gram361_left := by decide +kernel

private def box36647_4_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram361_run0 0 0 4 5 (119471492268051) true).map Grid.toRows)
private def box36647_4_gram361_right : Option (Grid 11) := box36647_4_gram361_rightRows.map Grid.ofRows
private theorem box36647_4_gram361_right_eq : splitChild? row36647Orientation.signs box36647_4_gram361_run0 0 0 4 5 (119471492268051) true = box36647_4_gram361_right := by decide +kernel

private def box36647_4_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram361_left.bind (run row36647Orientation.signs 2 0x54624251))).map Grid.toRows)
private def box36647_4_gram362_run0 : Option (Grid 11) := box36647_4_gram362_run0Rows.map Grid.ofRows
private theorem box36647_4_gram362_run0_eq : (box36647_4_gram361_left.bind (run row36647Orientation.signs 2 0x54624251)) = box36647_4_gram362_run0 := by decide +kernel

private theorem box36647_4_gram362_run : box36647_4_gram361_left.bind (run row36647Orientation.signs 2 0x54624251) = box36647_4_gram362_run0 :=
  box36647_4_gram362_run0_eq

def box36647_4_gram362 : Tree 11 := .close 2 0x54624251
private theorem box36647_4_gram362_checked : box36647_4_gram362.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram361_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram362_run (by decide +kernel)

private def box36647_4_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram361_right.bind (run row36647Orientation.signs 5 0x425121a6426561949154))).map Grid.toRows)
private def box36647_4_gram363_run0 : Option (Grid 11) := box36647_4_gram363_run0Rows.map Grid.ofRows
private theorem box36647_4_gram363_run0_eq : (box36647_4_gram361_right.bind (run row36647Orientation.signs 5 0x425121a6426561949154)) = box36647_4_gram363_run0 := by decide +kernel

private theorem box36647_4_gram363_run : box36647_4_gram361_right.bind (run row36647Orientation.signs 5 0x425121a6426561949154) = box36647_4_gram363_run0 :=
  box36647_4_gram363_run0_eq

def box36647_4_gram363 : Tree 11 := .close 5 0x425121a6426561949154
private theorem box36647_4_gram363_checked : box36647_4_gram363.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram361_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram363_run (by decide +kernel)

def box36647_4_gram361 : Tree 11 := .split 4 0x21a661a5a2654265 4 5 (119471492268051) box36647_4_gram362 box36647_4_gram363
private theorem box36647_4_gram361_checked : box36647_4_gram361.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram360_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram361_run box36647_4_gram361_left_eq box36647_4_gram361_right_eq box36647_4_gram362_checked box36647_4_gram363_checked

private def box36647_4_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram360_right.bind (run row36647Orientation.signs 8 0x425142a621a6a465619491545462425142a621a6a2656152))).map Grid.toRows)
private def box36647_4_gram364_run0 : Option (Grid 11) := box36647_4_gram364_run0Rows.map Grid.ofRows
private theorem box36647_4_gram364_run0_eq : (box36647_4_gram360_right.bind (run row36647Orientation.signs 8 0x425142a621a6a465619491545462425142a621a6a2656152)) = box36647_4_gram364_run0 := by decide +kernel

private def box36647_4_gram364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram364_run0.bind (run row36647Orientation.signs 4 0x425142a621a6a465))).map Grid.toRows)
private def box36647_4_gram364_run8 : Option (Grid 11) := box36647_4_gram364_run8Rows.map Grid.ofRows
private theorem box36647_4_gram364_run8_eq : (box36647_4_gram364_run0.bind (run row36647Orientation.signs 4 0x425142a621a6a465)) = box36647_4_gram364_run8 := by decide +kernel

private theorem box36647_4_gram364_run : box36647_4_gram360_right.bind (run row36647Orientation.signs 12 0x425142a621a6a465619491545462425142a621a6a2656152) = box36647_4_gram364_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x425142a621a6a465619491545462425142a621a6a2656152 box36647_4_gram364_run0_eq (box36647_4_gram364_run8_eq)

def box36647_4_gram364 : Tree 11 := .close 12 0x425142a621a6a465619491545462425142a621a6a2656152
private theorem box36647_4_gram364_checked : box36647_4_gram364.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram360_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram364_run (by decide +kernel)

def box36647_4_gram360 : Tree 11 := .split 2 0x42a66194 5 6 (68207780939866) box36647_4_gram361 box36647_4_gram364
private theorem box36647_4_gram360_checked : box36647_4_gram360.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram359_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram360_run box36647_4_gram360_left_eq box36647_4_gram360_right_eq box36647_4_gram361_checked box36647_4_gram364_checked

private def box36647_4_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram359_right.bind (run row36647Orientation.signs 7 0x54626542425142a621a661946152))).map Grid.toRows)
private def box36647_4_gram365_run0 : Option (Grid 11) := box36647_4_gram365_run0Rows.map Grid.ofRows
private theorem box36647_4_gram365_run0_eq : (box36647_4_gram359_right.bind (run row36647Orientation.signs 7 0x54626542425142a621a661946152)) = box36647_4_gram365_run0 := by decide +kernel

private theorem box36647_4_gram365_run : box36647_4_gram359_right.bind (run row36647Orientation.signs 7 0x54626542425142a621a661946152) = box36647_4_gram365_run0 :=
  box36647_4_gram365_run0_eq

def box36647_4_gram365 : Tree 11 := .close 7 0x54626542425142a621a661946152
private theorem box36647_4_gram365_checked : box36647_4_gram365.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram359_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram365_run (by decide +kernel)

def box36647_4_gram359 : Tree 11 := .split 1 0xa265 4 6 (-119471492268052) box36647_4_gram360 box36647_4_gram365
private theorem box36647_4_gram359_checked : box36647_4_gram359.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram357_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram359_run box36647_4_gram359_left_eq box36647_4_gram359_right_eq box36647_4_gram360_checked box36647_4_gram365_checked

def box36647_4_gram357 : Tree 11 := .split 1 0x6194 5 6 (42575925275774) box36647_4_gram358 box36647_4_gram359
private theorem box36647_4_gram357_checked : box36647_4_gram357.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram315_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram357_run box36647_4_gram357_left_eq box36647_4_gram357_right_eq box36647_4_gram358_checked box36647_4_gram359_checked

def box36647_4_gram315 : Tree 11 := .split 1 0x9154 4 6 (-145103347932144) box36647_4_gram316 box36647_4_gram357
theorem box36647_4_gram315_checked : box36647_4_gram315.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram314_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram315_run box36647_4_gram315_left_eq box36647_4_gram315_right_eq box36647_4_gram316_checked box36647_4_gram357_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
