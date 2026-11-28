module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_4_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram611_left.bind (run row17503Orientation.signs 2 0x91a884a5))).map Grid.toRows)
private def box17503_4_gram612_run0 : Option (Grid 11) := box17503_4_gram612_run0Rows.map Grid.ofRows
private theorem box17503_4_gram612_run0_eq : (box17503_4_gram611_left.bind (run row17503Orientation.signs 2 0x91a884a5)) = box17503_4_gram612_run0 := by decide +kernel

private theorem box17503_4_gram612_run : box17503_4_gram611_left.bind (run row17503Orientation.signs 2 0x91a884a5) = box17503_4_gram612_run0 :=
  box17503_4_gram612_run0_eq

private def box17503_4_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram612_run0 0 0 1 8 (132404939399268) false).map Grid.toRows)
private def box17503_4_gram612_left : Option (Grid 11) := box17503_4_gram612_leftRows.map Grid.ofRows
private theorem box17503_4_gram612_left_eq : splitChild? row17503Orientation.signs box17503_4_gram612_run0 0 0 1 8 (132404939399268) false = box17503_4_gram612_left := by decide +kernel

private def box17503_4_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram612_run0 0 0 1 8 (132404939399268) true).map Grid.toRows)
private def box17503_4_gram612_right : Option (Grid 11) := box17503_4_gram612_rightRows.map Grid.ofRows
private theorem box17503_4_gram612_right_eq : splitChild? row17503Orientation.signs box17503_4_gram612_run0 0 0 1 8 (132404939399268) true = box17503_4_gram612_right := by decide +kernel

private def box17503_4_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram612_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_4_gram613_run0 : Option (Grid 11) := box17503_4_gram613_run0Rows.map Grid.ofRows
private theorem box17503_4_gram613_run0_eq : (box17503_4_gram612_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_4_gram613_run0 := by decide +kernel

private theorem box17503_4_gram613_run : box17503_4_gram612_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_4_gram613_run0 :=
  box17503_4_gram613_run0_eq

private def box17503_4_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram613_run0 0 0 1 10 (170735203596235) false).map Grid.toRows)
private def box17503_4_gram613_left : Option (Grid 11) := box17503_4_gram613_leftRows.map Grid.ofRows
private theorem box17503_4_gram613_left_eq : splitChild? row17503Orientation.signs box17503_4_gram613_run0 0 0 1 10 (170735203596235) false = box17503_4_gram613_left := by decide +kernel

private def box17503_4_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram613_run0 0 0 1 10 (170735203596235) true).map Grid.toRows)
private def box17503_4_gram613_right : Option (Grid 11) := box17503_4_gram613_rightRows.map Grid.ofRows
private theorem box17503_4_gram613_right_eq : splitChild? row17503Orientation.signs box17503_4_gram613_run0 0 0 1 10 (170735203596235) true = box17503_4_gram613_right := by decide +kernel

private def box17503_4_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram613_left.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619464a991a49381a371a94191a4718387a184a1a941))).map Grid.toRows)
private def box17503_4_gram614_run0 : Option (Grid 11) := box17503_4_gram614_run0Rows.map Grid.ofRows
private theorem box17503_4_gram614_run0_eq : (box17503_4_gram613_left.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619464a991a49381a371a94191a4718387a184a1a941)) = box17503_4_gram614_run0 := by decide +kernel

private def box17503_4_gram614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram614_run0.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619464a991a4))).map Grid.toRows)
private def box17503_4_gram614_run8 : Option (Grid 11) := box17503_4_gram614_run8Rows.map Grid.ofRows
private theorem box17503_4_gram614_run8_eq : (box17503_4_gram614_run0.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619464a991a4)) = box17503_4_gram614_run8 := by decide +kernel

private def box17503_4_gram614_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram614_run8.bind (run row17503Orientation.signs 2 0x86716194))).map Grid.toRows)
private def box17503_4_gram614_run16 : Option (Grid 11) := box17503_4_gram614_run16Rows.map Grid.ofRows
private theorem box17503_4_gram614_run16_eq : (box17503_4_gram614_run8.bind (run row17503Orientation.signs 2 0x86716194)) = box17503_4_gram614_run16 := by decide +kernel

private theorem box17503_4_gram614_run : box17503_4_gram613_left.bind (run row17503Orientation.signs 18 0x8671619464808671619464808671619464a991a49381a371a94191a4718387a184a1a941) = box17503_4_gram614_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8671619464808671619464808671619464a991a49381a371a94191a4718387a184a1a941 box17503_4_gram614_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8671619464808671619464808671619464a991a4 box17503_4_gram614_run8_eq (box17503_4_gram614_run16_eq))

private def box17503_4_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram614_run16 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram614_left : Option (Grid 11) := box17503_4_gram614_leftRows.map Grid.ofRows
private theorem box17503_4_gram614_left_eq : splitChild? row17503Orientation.signs box17503_4_gram614_run16 0 0 8 10 (-170735203596236) false = box17503_4_gram614_left := by decide +kernel

private def box17503_4_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram614_run16 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram614_right : Option (Grid 11) := box17503_4_gram614_rightRows.map Grid.ofRows
private theorem box17503_4_gram614_right_eq : splitChild? row17503Orientation.signs box17503_4_gram614_run16 0 0 8 10 (-170735203596236) true = box17503_4_gram614_right := by decide +kernel

private def box17503_4_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram614_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_4_gram615_run0 : Option (Grid 11) := box17503_4_gram615_run0Rows.map Grid.ofRows
private theorem box17503_4_gram615_run0_eq : (box17503_4_gram614_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_4_gram615_run0 := by decide +kernel

private theorem box17503_4_gram615_run : box17503_4_gram614_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_4_gram615_run0 :=
  box17503_4_gram615_run0_eq

def box17503_4_gram615 : Tree 11 := .close 1 0x91a8
private theorem box17503_4_gram615_checked : box17503_4_gram615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram614_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram615_run (by decide +kernel)

private def box17503_4_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram614_right.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619464808671619454a1648053a8519882a5a385a28595a3867153a861946480867161946480))).map Grid.toRows)
private def box17503_4_gram616_run0 : Option (Grid 11) := box17503_4_gram616_run0Rows.map Grid.ofRows
private theorem box17503_4_gram616_run0_eq : (box17503_4_gram614_right.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619464808671619454a1648053a8519882a5a385a28595a3867153a861946480867161946480)) = box17503_4_gram616_run0 := by decide +kernel

private def box17503_4_gram616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram616_run0.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619464808671619454a1648053a8519882a5a385a285))).map Grid.toRows)
private def box17503_4_gram616_run8 : Option (Grid 11) := box17503_4_gram616_run8Rows.map Grid.ofRows
private theorem box17503_4_gram616_run8_eq : (box17503_4_gram616_run0.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619464808671619454a1648053a8519882a5a385a285)) = box17503_4_gram616_run8 := by decide +kernel

private def box17503_4_gram616_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram616_run8.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619464808671))).map Grid.toRows)
private def box17503_4_gram616_run16 : Option (Grid 11) := box17503_4_gram616_run16Rows.map Grid.ofRows
private theorem box17503_4_gram616_run16_eq : (box17503_4_gram616_run8.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619464808671)) = box17503_4_gram616_run16 := by decide +kernel

private def box17503_4_gram616_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram616_run16.bind (run row17503Orientation.signs 2 0x86716194))).map Grid.toRows)
private def box17503_4_gram616_run24 : Option (Grid 11) := box17503_4_gram616_run24Rows.map Grid.ofRows
private theorem box17503_4_gram616_run24_eq : (box17503_4_gram616_run16.bind (run row17503Orientation.signs 2 0x86716194)) = box17503_4_gram616_run24 := by decide +kernel

private theorem box17503_4_gram616_run : box17503_4_gram614_right.bind (run row17503Orientation.signs 26 0x8671619464808671619464808671619464808671619454a1648053a8519882a5a385a28595a3867153a861946480867161946480) = box17503_4_gram616_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8671619464808671619464808671619464808671619454a1648053a8519882a5a385a28595a3867153a861946480867161946480 box17503_4_gram616_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8671619464808671619464808671619464808671619454a1648053a8519882a5a385a285 box17503_4_gram616_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8671619464808671619464808671619464808671 box17503_4_gram616_run16_eq (box17503_4_gram616_run24_eq)))

private def box17503_4_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram616_run24 0 0 1 8 (114764494101598) false).map Grid.toRows)
private def box17503_4_gram616_left : Option (Grid 11) := box17503_4_gram616_leftRows.map Grid.ofRows
private theorem box17503_4_gram616_left_eq : splitChild? row17503Orientation.signs box17503_4_gram616_run24 0 0 1 8 (114764494101598) false = box17503_4_gram616_left := by decide +kernel

private def box17503_4_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram616_run24 0 0 1 8 (114764494101598) true).map Grid.toRows)
private def box17503_4_gram616_right : Option (Grid 11) := box17503_4_gram616_rightRows.map Grid.ofRows
private theorem box17503_4_gram616_right_eq : splitChild? row17503Orientation.signs box17503_4_gram616_run24 0 0 1 8 (114764494101598) true = box17503_4_gram616_right := by decide +kernel

private def box17503_4_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram616_left.bind (run row17503Orientation.signs 8 0x8291928182717261218082404296615292a14081425180312180))).map Grid.toRows)
private def box17503_4_gram617_run0 : Option (Grid 11) := box17503_4_gram617_run0Rows.map Grid.ofRows
private theorem box17503_4_gram617_run0_eq : (box17503_4_gram616_left.bind (run row17503Orientation.signs 8 0x8291928182717261218082404296615292a14081425180312180)) = box17503_4_gram617_run0 := by decide +kernel

private def box17503_4_gram617_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram617_run0.bind (run row17503Orientation.signs 5 0x82919281827172612180))).map Grid.toRows)
private def box17503_4_gram617_run8 : Option (Grid 11) := box17503_4_gram617_run8Rows.map Grid.ofRows
private theorem box17503_4_gram617_run8_eq : (box17503_4_gram617_run0.bind (run row17503Orientation.signs 5 0x82919281827172612180)) = box17503_4_gram617_run8 := by decide +kernel

private theorem box17503_4_gram617_run : box17503_4_gram616_left.bind (run row17503Orientation.signs 13 0x8291928182717261218082404296615292a14081425180312180) = box17503_4_gram617_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8291928182717261218082404296615292a14081425180312180 box17503_4_gram617_run0_eq (box17503_4_gram617_run8_eq)

def box17503_4_gram617 : Tree 11 := .close 13 0x8291928182717261218082404296615292a14081425180312180
private theorem box17503_4_gram617_checked : box17503_4_gram617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram616_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram617_run (by decide +kernel)

private def box17503_4_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram616_right.bind (run row17503Orientation.signs 8 0x6052608186716571652061a975a891a8519861946084508495a354a37183605287a184a150a18491a981a38193814381a081408180316480))).map Grid.toRows)
private def box17503_4_gram618_run0 : Option (Grid 11) := box17503_4_gram618_run0Rows.map Grid.ofRows
private theorem box17503_4_gram618_run0_eq : (box17503_4_gram616_right.bind (run row17503Orientation.signs 8 0x6052608186716571652061a975a891a8519861946084508495a354a37183605287a184a150a18491a981a38193814381a081408180316480)) = box17503_4_gram618_run0 := by decide +kernel

private def box17503_4_gram618_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram618_run0.bind (run row17503Orientation.signs 8 0x6052608186716571652061a975a891a8519861946084508495a354a37183605287a184a150a18491))).map Grid.toRows)
private def box17503_4_gram618_run8 : Option (Grid 11) := box17503_4_gram618_run8Rows.map Grid.ofRows
private theorem box17503_4_gram618_run8_eq : (box17503_4_gram618_run0.bind (run row17503Orientation.signs 8 0x6052608186716571652061a975a891a8519861946084508495a354a37183605287a184a150a18491)) = box17503_4_gram618_run8 := by decide +kernel

private def box17503_4_gram618_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram618_run8.bind (run row17503Orientation.signs 8 0x6052608186716571652061a975a891a85198619460845084))).map Grid.toRows)
private def box17503_4_gram618_run16 : Option (Grid 11) := box17503_4_gram618_run16Rows.map Grid.ofRows
private theorem box17503_4_gram618_run16_eq : (box17503_4_gram618_run8.bind (run row17503Orientation.signs 8 0x6052608186716571652061a975a891a85198619460845084)) = box17503_4_gram618_run16 := by decide +kernel

private def box17503_4_gram618_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram618_run16.bind (run row17503Orientation.signs 4 0x6052608186716571))).map Grid.toRows)
private def box17503_4_gram618_run24 : Option (Grid 11) := box17503_4_gram618_run24Rows.map Grid.ofRows
private theorem box17503_4_gram618_run24_eq : (box17503_4_gram618_run16.bind (run row17503Orientation.signs 4 0x6052608186716571)) = box17503_4_gram618_run24 := by decide +kernel

private theorem box17503_4_gram618_run : box17503_4_gram616_right.bind (run row17503Orientation.signs 28 0x6052608186716571652061a975a891a8519861946084508495a354a37183605287a184a150a18491a981a38193814381a081408180316480) = box17503_4_gram618_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x6052608186716571652061a975a891a8519861946084508495a354a37183605287a184a150a18491a981a38193814381a081408180316480 box17503_4_gram618_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x6052608186716571652061a975a891a8519861946084508495a354a37183605287a184a150a18491 box17503_4_gram618_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x6052608186716571652061a975a891a85198619460845084 box17503_4_gram618_run16_eq (box17503_4_gram618_run24_eq)))

def box17503_4_gram618 : Tree 11 := .close 28 0x6052608186716571652061a975a891a8519861946084508495a354a37183605287a184a150a18491a981a38193814381a081408180316480
private theorem box17503_4_gram618_checked : box17503_4_gram618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram616_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram618_run (by decide +kernel)

def box17503_4_gram616 : Tree 11 := .split 26 0x8671619464808671619464808671619464808671619454a1648053a8519882a5a385a28595a3867153a861946480867161946480 1 8 (114764494101598) box17503_4_gram617 box17503_4_gram618
private theorem box17503_4_gram616_checked : box17503_4_gram616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram614_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram616_run box17503_4_gram616_left_eq box17503_4_gram616_right_eq box17503_4_gram617_checked box17503_4_gram618_checked

def box17503_4_gram614 : Tree 11 := .split 18 0x8671619464808671619464808671619464a991a49381a371a94191a4718387a184a1a941 8 10 (-170735203596236) box17503_4_gram615 box17503_4_gram616
private theorem box17503_4_gram614_checked : box17503_4_gram614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram613_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram614_run box17503_4_gram614_left_eq box17503_4_gram614_right_eq box17503_4_gram615_checked box17503_4_gram616_checked

private def box17503_4_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram613_right.bind (run row17503Orientation.signs 3 0x91a891a4a981))).map Grid.toRows)
private def box17503_4_gram619_run0 : Option (Grid 11) := box17503_4_gram619_run0Rows.map Grid.ofRows
private theorem box17503_4_gram619_run0_eq : (box17503_4_gram613_right.bind (run row17503Orientation.signs 3 0x91a891a4a981)) = box17503_4_gram619_run0 := by decide +kernel

private theorem box17503_4_gram619_run : box17503_4_gram613_right.bind (run row17503Orientation.signs 3 0x91a891a4a981) = box17503_4_gram619_run0 :=
  box17503_4_gram619_run0_eq

def box17503_4_gram619 : Tree 11 := .close 3 0x91a891a4a981
private theorem box17503_4_gram619_checked : box17503_4_gram619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram613_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram619_run (by decide +kernel)

def box17503_4_gram613 : Tree 11 := .split 2 0x40818031 1 10 (170735203596235) box17503_4_gram614 box17503_4_gram619
private theorem box17503_4_gram613_checked : box17503_4_gram613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram612_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram613_run box17503_4_gram613_left_eq box17503_4_gram613_right_eq box17503_4_gram614_checked box17503_4_gram619_checked

private def box17503_4_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram612_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_4_gram620_run0 : Option (Grid 11) := box17503_4_gram620_run0Rows.map Grid.ofRows
private theorem box17503_4_gram620_run0_eq : (box17503_4_gram612_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_4_gram620_run0 := by decide +kernel

private theorem box17503_4_gram620_run : box17503_4_gram612_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_4_gram620_run0 :=
  box17503_4_gram620_run0_eq

def box17503_4_gram620 : Tree 11 := .close 1 0xa081
private theorem box17503_4_gram620_checked : box17503_4_gram620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram612_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram620_run (by decide +kernel)

def box17503_4_gram612 : Tree 11 := .split 2 0x91a884a5 1 8 (132404939399268) box17503_4_gram613 box17503_4_gram620
theorem box17503_4_gram612_checked : box17503_4_gram612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram611_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram612_run box17503_4_gram612_left_eq box17503_4_gram612_right_eq box17503_4_gram613_checked box17503_4_gram620_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
