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
private theorem box17503_13_gram2276_run : box17503_13_gram2275_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram2275_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram2275_left

private def box17503_13_gram2276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2275_left 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram2276_left : Option (Grid 11) := box17503_13_gram2276_leftRows.map Grid.ofRows
private theorem box17503_13_gram2276_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2275_left 0 0 1 10 (163102426405524) false = box17503_13_gram2276_left := by decide +kernel

private def box17503_13_gram2276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2275_left 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram2276_right : Option (Grid 11) := box17503_13_gram2276_rightRows.map Grid.ofRows
private theorem box17503_13_gram2276_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2275_left 0 0 1 10 (163102426405524) true = box17503_13_gram2276_right := by decide +kernel

private def box17503_13_gram2277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2276_left.bind (run row17503Orientation.signs 5 0x9031918484a19381a371))).map Grid.toRows)
private def box17503_13_gram2277_run0 : Option (Grid 11) := box17503_13_gram2277_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2277_run0_eq : (box17503_13_gram2276_left.bind (run row17503Orientation.signs 5 0x9031918484a19381a371)) = box17503_13_gram2277_run0 := by decide +kernel

private theorem box17503_13_gram2277_run : box17503_13_gram2276_left.bind (run row17503Orientation.signs 5 0x9031918484a19381a371) = box17503_13_gram2277_run0 :=
  box17503_13_gram2277_run0_eq

private def box17503_13_gram2277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2277_run0 0 0 8 10 (-14568752610478) false).map Grid.toRows)
private def box17503_13_gram2277_left : Option (Grid 11) := box17503_13_gram2277_leftRows.map Grid.ofRows
private theorem box17503_13_gram2277_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2277_run0 0 0 8 10 (-14568752610478) false = box17503_13_gram2277_left := by decide +kernel

private def box17503_13_gram2277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2277_run0 0 0 8 10 (-14568752610478) true).map Grid.toRows)
private def box17503_13_gram2277_right : Option (Grid 11) := box17503_13_gram2277_rightRows.map Grid.ofRows
private theorem box17503_13_gram2277_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2277_run0 0 0 8 10 (-14568752610478) true = box17503_13_gram2277_right := by decide +kernel

private def box17503_13_gram2278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2277_left.bind (run row17503Orientation.signs 2 0x51a495a8))).map Grid.toRows)
private def box17503_13_gram2278_run0 : Option (Grid 11) := box17503_13_gram2278_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2278_run0_eq : (box17503_13_gram2277_left.bind (run row17503Orientation.signs 2 0x51a495a8)) = box17503_13_gram2278_run0 := by decide +kernel

private theorem box17503_13_gram2278_run : box17503_13_gram2277_left.bind (run row17503Orientation.signs 2 0x51a495a8) = box17503_13_gram2278_run0 :=
  box17503_13_gram2278_run0_eq

private def box17503_13_gram2278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2278_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram2278_left : Option (Grid 11) := box17503_13_gram2278_leftRows.map Grid.ofRows
private theorem box17503_13_gram2278_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2278_run0 0 0 1 8 (164169362333132) false = box17503_13_gram2278_left := by decide +kernel

private def box17503_13_gram2278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2278_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram2278_right : Option (Grid 11) := box17503_13_gram2278_rightRows.map Grid.ofRows
private theorem box17503_13_gram2278_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2278_run0 0 0 1 8 (164169362333132) true = box17503_13_gram2278_right := by decide +kernel

private def box17503_13_gram2279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2278_left.bind (run row17503Orientation.signs 8 0xa94151a89184918384a19381a0818031))).map Grid.toRows)
private def box17503_13_gram2279_run0 : Option (Grid 11) := box17503_13_gram2279_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2279_run0_eq : (box17503_13_gram2278_left.bind (run row17503Orientation.signs 8 0xa94151a89184918384a19381a0818031)) = box17503_13_gram2279_run0 := by decide +kernel

private theorem box17503_13_gram2279_run : box17503_13_gram2278_left.bind (run row17503Orientation.signs 8 0xa94151a89184918384a19381a0818031) = box17503_13_gram2279_run0 :=
  box17503_13_gram2279_run0_eq

private def box17503_13_gram2279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2279_run0 0 0 1 10 (156913523330730) false).map Grid.toRows)
private def box17503_13_gram2279_left : Option (Grid 11) := box17503_13_gram2279_leftRows.map Grid.ofRows
private theorem box17503_13_gram2279_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2279_run0 0 0 1 10 (156913523330730) false = box17503_13_gram2279_left := by decide +kernel

private def box17503_13_gram2279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2279_run0 0 0 1 10 (156913523330730) true).map Grid.toRows)
private def box17503_13_gram2279_right : Option (Grid 11) := box17503_13_gram2279_rightRows.map Grid.ofRows
private theorem box17503_13_gram2279_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2279_run0 0 0 1 10 (156913523330730) true = box17503_13_gram2279_right := by decide +kernel

private def box17503_13_gram2280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2279_left.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a28582a0a28582a0a28582a032a8a28582a0a28582a0a28582a0a285928582a0a28582a0954354a14381a25193a853a851a884a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram2280_run0 : Option (Grid 11) := box17503_13_gram2280_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2280_run0_eq : (box17503_13_gram2279_left.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a28582a0a28582a0a28582a032a8a28582a0a28582a0a28582a0a285928582a0a28582a0954354a14381a25193a853a851a884a140a1a381a081)) = box17503_13_gram2280_run0 := by decide +kernel

private def box17503_13_gram2280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2280_run0.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a28582a0a28582a0a28582a032a8a28582a0a28582a0a28582a0a285928582a0a28582a0954354a14381))).map Grid.toRows)
private def box17503_13_gram2280_run8 : Option (Grid 11) := box17503_13_gram2280_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2280_run8_eq : (box17503_13_gram2280_run0.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a28582a0a28582a0a28582a032a8a28582a0a28582a0a28582a0a285928582a0a28582a0954354a14381)) = box17503_13_gram2280_run8 := by decide +kernel

private def box17503_13_gram2280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2280_run8.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a28582a0a28582a0a28582a032a8a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram2280_run16 : Option (Grid 11) := box17503_13_gram2280_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2280_run16_eq : (box17503_13_gram2280_run8.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a28582a0a28582a0a28582a032a8a28582a0a28582a0a28582a0)) = box17503_13_gram2280_run16 := by decide +kernel

private def box17503_13_gram2280_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2280_run16.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram2280_run24 : Option (Grid 11) := box17503_13_gram2280_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2280_run24_eq : (box17503_13_gram2280_run16.bind (run row17503Orientation.signs 8 0x4298a28582a042a0a28582a0a28582a0a285)) = box17503_13_gram2280_run24 := by decide +kernel

private def box17503_13_gram2280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2280_run24.bind (run row17503Orientation.signs 1 0x4298))).map Grid.toRows)
private def box17503_13_gram2280_run32 : Option (Grid 11) := box17503_13_gram2280_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2280_run32_eq : (box17503_13_gram2280_run24.bind (run row17503Orientation.signs 1 0x4298)) = box17503_13_gram2280_run32 := by decide +kernel

private theorem box17503_13_gram2280_run : box17503_13_gram2279_left.bind (run row17503Orientation.signs 33 0x4298a28582a042a0a28582a0a28582a0a28582a032a8a28582a0a28582a0a28582a0a285928582a0a28582a0954354a14381a25193a853a851a884a140a1a381a081) = box17503_13_gram2280_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x4298a28582a042a0a28582a0a28582a0a28582a032a8a28582a0a28582a0a28582a0a285928582a0a28582a0954354a14381a25193a853a851a884a140a1a381a081 box17503_13_gram2280_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x4298a28582a042a0a28582a0a28582a0a28582a032a8a28582a0a28582a0a28582a0a285928582a0a28582a0954354a14381 box17503_13_gram2280_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x4298a28582a042a0a28582a0a28582a0a28582a032a8a28582a0a28582a0a28582a0 box17503_13_gram2280_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x4298a28582a042a0a28582a0a28582a0a285 box17503_13_gram2280_run24_eq (box17503_13_gram2280_run32_eq))))

private def box17503_13_gram2280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2280_run32 0 0 8 10 (-20757655685272) false).map Grid.toRows)
private def box17503_13_gram2280_left : Option (Grid 11) := box17503_13_gram2280_leftRows.map Grid.ofRows
private theorem box17503_13_gram2280_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2280_run32 0 0 8 10 (-20757655685272) false = box17503_13_gram2280_left := by decide +kernel

private def box17503_13_gram2280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2280_run32 0 0 8 10 (-20757655685272) true).map Grid.toRows)
private def box17503_13_gram2280_right : Option (Grid 11) := box17503_13_gram2280_rightRows.map Grid.ofRows
private theorem box17503_13_gram2280_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2280_run32 0 0 8 10 (-20757655685272) true = box17503_13_gram2280_right := by decide +kernel

private def box17503_13_gram2281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2280_left.bind (run row17503Orientation.signs 8 0x4210409821a442939052438142a0324095a893a892a850a84298a285a94384a1))).map Grid.toRows)
private def box17503_13_gram2281_run0 : Option (Grid 11) := box17503_13_gram2281_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2281_run0_eq : (box17503_13_gram2280_left.bind (run row17503Orientation.signs 8 0x4210409821a442939052438142a0324095a893a892a850a84298a285a94384a1)) = box17503_13_gram2281_run0 := by decide +kernel

private def box17503_13_gram2281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2281_run0.bind (run row17503Orientation.signs 8 0x4210409821a442939052438142a03240))).map Grid.toRows)
private def box17503_13_gram2281_run8 : Option (Grid 11) := box17503_13_gram2281_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2281_run8_eq : (box17503_13_gram2281_run0.bind (run row17503Orientation.signs 8 0x4210409821a442939052438142a03240)) = box17503_13_gram2281_run8 := by decide +kernel

private theorem box17503_13_gram2281_run : box17503_13_gram2280_left.bind (run row17503Orientation.signs 16 0x4210409821a442939052438142a0324095a893a892a850a84298a285a94384a1) = box17503_13_gram2281_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x4210409821a442939052438142a0324095a893a892a850a84298a285a94384a1 box17503_13_gram2281_run0_eq (box17503_13_gram2281_run8_eq)

def box17503_13_gram2281 : Tree 11 := .close 16 0x4210409821a442939052438142a0324095a893a892a850a84298a285a94384a1
private theorem box17503_13_gram2281_checked : box17503_13_gram2281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2280_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2281_run (by decide +kernel)

private def box17503_13_gram2282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2280_right.bind (run row17503Orientation.signs 8 0x542121305120321021a4429354a142a03240213093a892a851a850a84298a285a94384a140a1a381a08182a03240))).map Grid.toRows)
private def box17503_13_gram2282_run0 : Option (Grid 11) := box17503_13_gram2282_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2282_run0_eq : (box17503_13_gram2280_right.bind (run row17503Orientation.signs 8 0x542121305120321021a4429354a142a03240213093a892a851a850a84298a285a94384a140a1a381a08182a03240)) = box17503_13_gram2282_run0 := by decide +kernel

private def box17503_13_gram2282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2282_run0.bind (run row17503Orientation.signs 8 0x542121305120321021a4429354a142a03240213093a892a851a850a84298))).map Grid.toRows)
private def box17503_13_gram2282_run8 : Option (Grid 11) := box17503_13_gram2282_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2282_run8_eq : (box17503_13_gram2282_run0.bind (run row17503Orientation.signs 8 0x542121305120321021a4429354a142a03240213093a892a851a850a84298)) = box17503_13_gram2282_run8 := by decide +kernel

private def box17503_13_gram2282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2282_run8.bind (run row17503Orientation.signs 7 0x542121305120321021a4429354a1))).map Grid.toRows)
private def box17503_13_gram2282_run16 : Option (Grid 11) := box17503_13_gram2282_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2282_run16_eq : (box17503_13_gram2282_run8.bind (run row17503Orientation.signs 7 0x542121305120321021a4429354a1)) = box17503_13_gram2282_run16 := by decide +kernel

private theorem box17503_13_gram2282_run : box17503_13_gram2280_right.bind (run row17503Orientation.signs 23 0x542121305120321021a4429354a142a03240213093a892a851a850a84298a285a94384a140a1a381a08182a03240) = box17503_13_gram2282_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x542121305120321021a4429354a142a03240213093a892a851a850a84298a285a94384a140a1a381a08182a03240 box17503_13_gram2282_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x542121305120321021a4429354a142a03240213093a892a851a850a84298 box17503_13_gram2282_run8_eq (box17503_13_gram2282_run16_eq))

def box17503_13_gram2282 : Tree 11 := .close 23 0x542121305120321021a4429354a142a03240213093a892a851a850a84298a285a94384a140a1a381a08182a03240
private theorem box17503_13_gram2282_checked : box17503_13_gram2282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2280_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2282_run (by decide +kernel)

def box17503_13_gram2280 : Tree 11 := .split 33 0x4298a28582a042a0a28582a0a28582a0a28582a032a8a28582a0a28582a0a28582a0a285928582a0a28582a0954354a14381a25193a853a851a884a140a1a381a081 8 10 (-20757655685272) box17503_13_gram2281 box17503_13_gram2282
private theorem box17503_13_gram2280_checked : box17503_13_gram2280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2279_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2280_run box17503_13_gram2280_left_eq box17503_13_gram2280_right_eq box17503_13_gram2281_checked box17503_13_gram2282_checked

private def box17503_13_gram2283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2279_right.bind (run row17503Orientation.signs 8 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285905282a0a98092a8a285905282a092a8a285954354a182a0a28551a482a0a285928582a0a28582a0a28582a093a890a850a8a943954354a143815081a25193a853a851a851a484a154a140a1a381a041))).map Grid.toRows)
private def box17503_13_gram2283_run0 : Option (Grid 11) := box17503_13_gram2283_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2283_run0_eq : (box17503_13_gram2279_right.bind (run row17503Orientation.signs 8 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285905282a0a98092a8a285905282a092a8a285954354a182a0a28551a482a0a285928582a0a28582a0a28582a093a890a850a8a943954354a143815081a25193a853a851a851a484a154a140a1a381a041)) = box17503_13_gram2283_run0 := by decide +kernel

private def box17503_13_gram2283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2283_run0.bind (run row17503Orientation.signs 8 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285905282a0a98092a8a285905282a092a8a285954354a182a0a28551a482a0a285928582a0a28582a0a28582a093a890a850a8a943954354a143815081a25193a8))).map Grid.toRows)
private def box17503_13_gram2283_run8 : Option (Grid 11) := box17503_13_gram2283_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2283_run8_eq : (box17503_13_gram2283_run0.bind (run row17503Orientation.signs 8 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285905282a0a98092a8a285905282a092a8a285954354a182a0a28551a482a0a285928582a0a28582a0a28582a093a890a850a8a943954354a143815081a25193a8)) = box17503_13_gram2283_run8 := by decide +kernel

private def box17503_13_gram2283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2283_run8.bind (run row17503Orientation.signs 8 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285905282a0a98092a8a285905282a092a8a285954354a182a0a28551a482a0a285928582a0a28582a0a28582a093a890a8))).map Grid.toRows)
private def box17503_13_gram2283_run16 : Option (Grid 11) := box17503_13_gram2283_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2283_run16_eq : (box17503_13_gram2283_run8.bind (run row17503Orientation.signs 8 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285905282a0a98092a8a285905282a092a8a285954354a182a0a28551a482a0a285928582a0a28582a0a28582a093a890a8)) = box17503_13_gram2283_run16 := by decide +kernel

private def box17503_13_gram2283_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2283_run16.bind (run row17503Orientation.signs 8 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285905282a0a98092a8a285905282a092a8a285954354a182a0a28551a482a0a285))).map Grid.toRows)
private def box17503_13_gram2283_run24 : Option (Grid 11) := box17503_13_gram2283_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2283_run24_eq : (box17503_13_gram2283_run16.bind (run row17503Orientation.signs 8 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285905282a0a98092a8a285905282a092a8a285954354a182a0a28551a482a0a285)) = box17503_13_gram2283_run24 := by decide +kernel

private def box17503_13_gram2283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2283_run24.bind (run row17503Orientation.signs 8 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285905282a0a98092a8a285905282a092a8))).map Grid.toRows)
private def box17503_13_gram2283_run32 : Option (Grid 11) := box17503_13_gram2283_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2283_run32_eq : (box17503_13_gram2283_run24.bind (run row17503Orientation.signs 8 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285905282a0a98092a8a285905282a092a8)) = box17503_13_gram2283_run32 := by decide +kernel

private def box17503_13_gram2283_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2283_run32.bind (run row17503Orientation.signs 8 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285))).map Grid.toRows)
private def box17503_13_gram2283_run40 : Option (Grid 11) := box17503_13_gram2283_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2283_run40_eq : (box17503_13_gram2283_run32.bind (run row17503Orientation.signs 8 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285)) = box17503_13_gram2283_run40 := by decide +kernel

private def box17503_13_gram2283_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2283_run40.bind (run row17503Orientation.signs 8 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a45092))).map Grid.toRows)
private def box17503_13_gram2283_run48 : Option (Grid 11) := box17503_13_gram2283_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2283_run48_eq : (box17503_13_gram2283_run40.bind (run row17503Orientation.signs 8 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a45092)) = box17503_13_gram2283_run48 := by decide +kernel

private def box17503_13_gram2283_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2283_run48.bind (run row17503Orientation.signs 8 0xa932a39132919381a941918021303210a28591a4219391839052))).map Grid.toRows)
private def box17503_13_gram2283_run56 : Option (Grid 11) := box17503_13_gram2283_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2283_run56_eq : (box17503_13_gram2283_run48.bind (run row17503Orientation.signs 8 0xa932a39132919381a941918021303210a28591a4219391839052)) = box17503_13_gram2283_run56 := by decide +kernel

private def box17503_13_gram2283_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2283_run56.bind (run row17503Orientation.signs 5 0xa932a39132919381a941))).map Grid.toRows)
private def box17503_13_gram2283_run64 : Option (Grid 11) := box17503_13_gram2283_run64Rows.map Grid.ofRows
private theorem box17503_13_gram2283_run64_eq : (box17503_13_gram2283_run56.bind (run row17503Orientation.signs 5 0xa932a39132919381a941)) = box17503_13_gram2283_run64 := by decide +kernel

private theorem box17503_13_gram2283_run : box17503_13_gram2279_right.bind (run row17503Orientation.signs 69 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285905282a0a98092a8a285905282a092a8a285954354a182a0a28551a482a0a285928582a0a28582a0a28582a093a890a850a8a943954354a143815081a25193a853a851a851a484a154a140a1a381a041) = box17503_13_gram2283_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285905282a0a98092a8a285905282a092a8a285954354a182a0a28551a482a0a285928582a0a28582a0a28582a093a890a850a8a943954354a143815081a25193a853a851a851a484a154a140a1a381a041 box17503_13_gram2283_run0_eq (run_from_eq row17503Orientation.signs 8 53 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285905282a0a98092a8a285905282a092a8a285954354a182a0a28551a482a0a285928582a0a28582a0a28582a093a890a850a8a943954354a143815081a25193a8 box17503_13_gram2283_run8_eq (run_from_eq row17503Orientation.signs 8 45 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285905282a0a98092a8a285905282a092a8a285954354a182a0a28551a482a0a285928582a0a28582a0a28582a093a890a8 box17503_13_gram2283_run16_eq (run_from_eq row17503Orientation.signs 8 37 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285905282a0a98092a8a285905282a092a8a285954354a182a0a28551a482a0a285 box17503_13_gram2283_run24_eq (run_from_eq row17503Orientation.signs 8 29 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285905282a0a98092a8a285905282a092a8 box17503_13_gram2283_run32_eq (run_from_eq row17503Orientation.signs 8 21 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285 box17503_13_gram2283_run40_eq (run_from_eq row17503Orientation.signs 8 13 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a45092 box17503_13_gram2283_run48_eq (run_from_eq row17503Orientation.signs 8 5 0xa932a39132919381a941918021303210a28591a4219391839052 box17503_13_gram2283_run56_eq (box17503_13_gram2283_run64_eq))))))))

def box17503_13_gram2283 : Tree 11 := .close 69 0xa932a39132919381a941918021303210a28591a4219391839052903182a0a9809580a940954091a450929052a980a940213095a892a832a8a285905282a0a98092a8a285905282a092a8a285954354a182a0a28551a482a0a285928582a0a28582a0a28582a093a890a850a8a943954354a143815081a25193a853a851a851a484a154a140a1a381a041
private theorem box17503_13_gram2283_checked : box17503_13_gram2283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2279_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2283_run (by decide +kernel)

def box17503_13_gram2279 : Tree 11 := .split 8 0xa94151a89184918384a19381a0818031 1 10 (156913523330730) box17503_13_gram2280 box17503_13_gram2283
private theorem box17503_13_gram2279_checked : box17503_13_gram2279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2278_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2279_run box17503_13_gram2279_left_eq box17503_13_gram2279_right_eq box17503_13_gram2280_checked box17503_13_gram2283_checked

private def box17503_13_gram2284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2278_right.bind (run row17503Orientation.signs 5 0xa9419183938150818031))).map Grid.toRows)
private def box17503_13_gram2284_run0 : Option (Grid 11) := box17503_13_gram2284_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2284_run0_eq : (box17503_13_gram2278_right.bind (run row17503Orientation.signs 5 0xa9419183938150818031)) = box17503_13_gram2284_run0 := by decide +kernel

private theorem box17503_13_gram2284_run : box17503_13_gram2278_right.bind (run row17503Orientation.signs 5 0xa9419183938150818031) = box17503_13_gram2284_run0 :=
  box17503_13_gram2284_run0_eq

private def box17503_13_gram2284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2284_run0 0 0 1 10 (156913523330730) false).map Grid.toRows)
private def box17503_13_gram2284_left : Option (Grid 11) := box17503_13_gram2284_leftRows.map Grid.ofRows
private theorem box17503_13_gram2284_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2284_run0 0 0 1 10 (156913523330730) false = box17503_13_gram2284_left := by decide +kernel

private def box17503_13_gram2284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2284_run0 0 0 1 10 (156913523330730) true).map Grid.toRows)
private def box17503_13_gram2284_right : Option (Grid 11) := box17503_13_gram2284_rightRows.map Grid.ofRows
private theorem box17503_13_gram2284_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2284_run0 0 0 1 10 (156913523330730) true = box17503_13_gram2284_right := by decide +kernel

private def box17503_13_gram2285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2284_left.bind (run row17503Orientation.signs 8 0x82a0a251213051a4325454a1425151a454a1438193a853a851a851a484a154a1a381a081))).map Grid.toRows)
private def box17503_13_gram2285_run0 : Option (Grid 11) := box17503_13_gram2285_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2285_run0_eq : (box17503_13_gram2284_left.bind (run row17503Orientation.signs 8 0x82a0a251213051a4325454a1425151a454a1438193a853a851a851a484a154a1a381a081)) = box17503_13_gram2285_run0 := by decide +kernel

private def box17503_13_gram2285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2285_run0.bind (run row17503Orientation.signs 8 0x82a0a251213051a4325454a1425151a454a14381))).map Grid.toRows)
private def box17503_13_gram2285_run8 : Option (Grid 11) := box17503_13_gram2285_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2285_run8_eq : (box17503_13_gram2285_run0.bind (run row17503Orientation.signs 8 0x82a0a251213051a4325454a1425151a454a14381)) = box17503_13_gram2285_run8 := by decide +kernel

private def box17503_13_gram2285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2285_run8.bind (run row17503Orientation.signs 2 0x82a0a251))).map Grid.toRows)
private def box17503_13_gram2285_run16 : Option (Grid 11) := box17503_13_gram2285_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2285_run16_eq : (box17503_13_gram2285_run8.bind (run row17503Orientation.signs 2 0x82a0a251)) = box17503_13_gram2285_run16 := by decide +kernel

private theorem box17503_13_gram2285_run : box17503_13_gram2284_left.bind (run row17503Orientation.signs 18 0x82a0a251213051a4325454a1425151a454a1438193a853a851a851a484a154a1a381a081) = box17503_13_gram2285_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x82a0a251213051a4325454a1425151a454a1438193a853a851a851a484a154a1a381a081 box17503_13_gram2285_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x82a0a251213051a4325454a1425151a454a14381 box17503_13_gram2285_run8_eq (box17503_13_gram2285_run16_eq))

private def box17503_13_gram2285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2285_run16 0 0 8 10 (-20757655685272) false).map Grid.toRows)
private def box17503_13_gram2285_left : Option (Grid 11) := box17503_13_gram2285_leftRows.map Grid.ofRows
private theorem box17503_13_gram2285_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2285_run16 0 0 8 10 (-20757655685272) false = box17503_13_gram2285_left := by decide +kernel

private def box17503_13_gram2285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2285_run16 0 0 8 10 (-20757655685272) true).map Grid.toRows)
private def box17503_13_gram2285_right : Option (Grid 11) := box17503_13_gram2285_rightRows.map Grid.ofRows
private theorem box17503_13_gram2285_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2285_run16 0 0 8 10 (-20757655685272) true = box17503_13_gram2285_right := by decide +kernel

private def box17503_13_gram2286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2285_left.bind (run row17503Orientation.signs 8 0x541050a8a098409851a45092905290a89285a943954354a1438182a095a893a853a851a850a8a285a94384a1a381a081))).map Grid.toRows)
private def box17503_13_gram2286_run0 : Option (Grid 11) := box17503_13_gram2286_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2286_run0_eq : (box17503_13_gram2285_left.bind (run row17503Orientation.signs 8 0x541050a8a098409851a45092905290a89285a943954354a1438182a095a893a853a851a850a8a285a94384a1a381a081)) = box17503_13_gram2286_run0 := by decide +kernel

private def box17503_13_gram2286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2286_run0.bind (run row17503Orientation.signs 8 0x541050a8a098409851a45092905290a89285a943954354a1438182a095a893a8))).map Grid.toRows)
private def box17503_13_gram2286_run8 : Option (Grid 11) := box17503_13_gram2286_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2286_run8_eq : (box17503_13_gram2286_run0.bind (run row17503Orientation.signs 8 0x541050a8a098409851a45092905290a89285a943954354a1438182a095a893a8)) = box17503_13_gram2286_run8 := by decide +kernel

private def box17503_13_gram2286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2286_run8.bind (run row17503Orientation.signs 8 0x541050a8a098409851a45092905290a8))).map Grid.toRows)
private def box17503_13_gram2286_run16 : Option (Grid 11) := box17503_13_gram2286_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2286_run16_eq : (box17503_13_gram2286_run8.bind (run row17503Orientation.signs 8 0x541050a8a098409851a45092905290a8)) = box17503_13_gram2286_run16 := by decide +kernel

private theorem box17503_13_gram2286_run : box17503_13_gram2285_left.bind (run row17503Orientation.signs 24 0x541050a8a098409851a45092905290a89285a943954354a1438182a095a893a853a851a850a8a285a94384a1a381a081) = box17503_13_gram2286_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x541050a8a098409851a45092905290a89285a943954354a1438182a095a893a853a851a850a8a285a94384a1a381a081 box17503_13_gram2286_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x541050a8a098409851a45092905290a89285a943954354a1438182a095a893a8 box17503_13_gram2286_run8_eq (box17503_13_gram2286_run16_eq))

def box17503_13_gram2286 : Tree 11 := .close 24 0x541050a8a098409851a45092905290a89285a943954354a1438182a095a893a853a851a850a8a285a94384a1a381a081
private theorem box17503_13_gram2286_checked : box17503_13_gram2286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2285_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2286_run (by decide +kernel)

private def box17503_13_gram2287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2285_right.bind (run row17503Orientation.signs 8 0x9052925195419031918095a890a891a49062a980a94060729052729692859183954354a1405182a0a251215097a895a893a853a851a890a870a850a8a28587a3a943a381a081))).map Grid.toRows)
private def box17503_13_gram2287_run0 : Option (Grid 11) := box17503_13_gram2287_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2287_run0_eq : (box17503_13_gram2285_right.bind (run row17503Orientation.signs 8 0x9052925195419031918095a890a891a49062a980a94060729052729692859183954354a1405182a0a251215097a895a893a853a851a890a870a850a8a28587a3a943a381a081)) = box17503_13_gram2287_run0 := by decide +kernel

private def box17503_13_gram2287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2287_run0.bind (run row17503Orientation.signs 8 0x9052925195419031918095a890a891a49062a980a94060729052729692859183954354a1405182a0a251215097a895a893a853a851a8))).map Grid.toRows)
private def box17503_13_gram2287_run8 : Option (Grid 11) := box17503_13_gram2287_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2287_run8_eq : (box17503_13_gram2287_run0.bind (run row17503Orientation.signs 8 0x9052925195419031918095a890a891a49062a980a94060729052729692859183954354a1405182a0a251215097a895a893a853a851a8)) = box17503_13_gram2287_run8 := by decide +kernel

private def box17503_13_gram2287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2287_run8.bind (run row17503Orientation.signs 8 0x9052925195419031918095a890a891a49062a980a94060729052729692859183954354a14051))).map Grid.toRows)
private def box17503_13_gram2287_run16 : Option (Grid 11) := box17503_13_gram2287_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2287_run16_eq : (box17503_13_gram2287_run8.bind (run row17503Orientation.signs 8 0x9052925195419031918095a890a891a49062a980a94060729052729692859183954354a14051)) = box17503_13_gram2287_run16 := by decide +kernel

private def box17503_13_gram2287_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2287_run16.bind (run row17503Orientation.signs 8 0x9052925195419031918095a890a891a49062a980a940))).map Grid.toRows)
private def box17503_13_gram2287_run24 : Option (Grid 11) := box17503_13_gram2287_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2287_run24_eq : (box17503_13_gram2287_run16.bind (run row17503Orientation.signs 8 0x9052925195419031918095a890a891a49062a980a940)) = box17503_13_gram2287_run24 := by decide +kernel

private def box17503_13_gram2287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2287_run24.bind (run row17503Orientation.signs 3 0x905292519541))).map Grid.toRows)
private def box17503_13_gram2287_run32 : Option (Grid 11) := box17503_13_gram2287_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2287_run32_eq : (box17503_13_gram2287_run24.bind (run row17503Orientation.signs 3 0x905292519541)) = box17503_13_gram2287_run32 := by decide +kernel

private theorem box17503_13_gram2287_run : box17503_13_gram2285_right.bind (run row17503Orientation.signs 35 0x9052925195419031918095a890a891a49062a980a94060729052729692859183954354a1405182a0a251215097a895a893a853a851a890a870a850a8a28587a3a943a381a081) = box17503_13_gram2287_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9052925195419031918095a890a891a49062a980a94060729052729692859183954354a1405182a0a251215097a895a893a853a851a890a870a850a8a28587a3a943a381a081 box17503_13_gram2287_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9052925195419031918095a890a891a49062a980a94060729052729692859183954354a1405182a0a251215097a895a893a853a851a8 box17503_13_gram2287_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9052925195419031918095a890a891a49062a980a94060729052729692859183954354a14051 box17503_13_gram2287_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9052925195419031918095a890a891a49062a980a940 box17503_13_gram2287_run24_eq (box17503_13_gram2287_run32_eq))))

def box17503_13_gram2287 : Tree 11 := .close 35 0x9052925195419031918095a890a891a49062a980a94060729052729692859183954354a1405182a0a251215097a895a893a853a851a890a870a850a8a28587a3a943a381a081
private theorem box17503_13_gram2287_checked : box17503_13_gram2287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2285_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2287_run (by decide +kernel)

def box17503_13_gram2285 : Tree 11 := .split 18 0x82a0a251213051a4325454a1425151a454a1438193a853a851a851a484a154a1a381a081 8 10 (-20757655685272) box17503_13_gram2286 box17503_13_gram2287
private theorem box17503_13_gram2285_checked : box17503_13_gram2285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2284_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2285_run box17503_13_gram2285_left_eq box17503_13_gram2285_right_eq box17503_13_gram2286_checked box17503_13_gram2287_checked

private def box17503_13_gram2288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2284_right.bind (run row17503Orientation.signs 8 0x82a0a25151a454a193a851a454a1438151a8a081))).map Grid.toRows)
private def box17503_13_gram2288_run0 : Option (Grid 11) := box17503_13_gram2288_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2288_run0_eq : (box17503_13_gram2284_right.bind (run row17503Orientation.signs 8 0x82a0a25151a454a193a851a454a1438151a8a081)) = box17503_13_gram2288_run0 := by decide +kernel

private def box17503_13_gram2288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2288_run0.bind (run row17503Orientation.signs 2 0x82a0a251))).map Grid.toRows)
private def box17503_13_gram2288_run8 : Option (Grid 11) := box17503_13_gram2288_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2288_run8_eq : (box17503_13_gram2288_run0.bind (run row17503Orientation.signs 2 0x82a0a251)) = box17503_13_gram2288_run8 := by decide +kernel

private theorem box17503_13_gram2288_run : box17503_13_gram2284_right.bind (run row17503Orientation.signs 10 0x82a0a25151a454a193a851a454a1438151a8a081) = box17503_13_gram2288_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x82a0a25151a454a193a851a454a1438151a8a081 box17503_13_gram2288_run0_eq (box17503_13_gram2288_run8_eq)

private def box17503_13_gram2288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2288_run8 0 0 8 10 (-20757655685272) false).map Grid.toRows)
private def box17503_13_gram2288_left : Option (Grid 11) := box17503_13_gram2288_leftRows.map Grid.ofRows
private theorem box17503_13_gram2288_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2288_run8 0 0 8 10 (-20757655685272) false = box17503_13_gram2288_left := by decide +kernel

private def box17503_13_gram2288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2288_run8 0 0 8 10 (-20757655685272) true).map Grid.toRows)
private def box17503_13_gram2288_right : Option (Grid 11) := box17503_13_gram2288_rightRows.map Grid.ofRows
private theorem box17503_13_gram2288_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2288_run8 0 0 8 10 (-20757655685272) true = box17503_13_gram2288_right := by decide +kernel

private def box17503_13_gram2289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2288_left.bind (run row17503Orientation.signs 8 0x905295a890a89285a943954354a1438182a093a853a851a850a8a285a94384a1a381a081))).map Grid.toRows)
private def box17503_13_gram2289_run0 : Option (Grid 11) := box17503_13_gram2289_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2289_run0_eq : (box17503_13_gram2288_left.bind (run row17503Orientation.signs 8 0x905295a890a89285a943954354a1438182a093a853a851a850a8a285a94384a1a381a081)) = box17503_13_gram2289_run0 := by decide +kernel

private def box17503_13_gram2289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2289_run0.bind (run row17503Orientation.signs 8 0x905295a890a89285a943954354a1438182a093a8))).map Grid.toRows)
private def box17503_13_gram2289_run8 : Option (Grid 11) := box17503_13_gram2289_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2289_run8_eq : (box17503_13_gram2289_run0.bind (run row17503Orientation.signs 8 0x905295a890a89285a943954354a1438182a093a8)) = box17503_13_gram2289_run8 := by decide +kernel

private def box17503_13_gram2289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2289_run8.bind (run row17503Orientation.signs 2 0x905295a8))).map Grid.toRows)
private def box17503_13_gram2289_run16 : Option (Grid 11) := box17503_13_gram2289_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2289_run16_eq : (box17503_13_gram2289_run8.bind (run row17503Orientation.signs 2 0x905295a8)) = box17503_13_gram2289_run16 := by decide +kernel

private theorem box17503_13_gram2289_run : box17503_13_gram2288_left.bind (run row17503Orientation.signs 18 0x905295a890a89285a943954354a1438182a093a853a851a850a8a285a94384a1a381a081) = box17503_13_gram2289_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x905295a890a89285a943954354a1438182a093a853a851a850a8a285a94384a1a381a081 box17503_13_gram2289_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x905295a890a89285a943954354a1438182a093a8 box17503_13_gram2289_run8_eq (box17503_13_gram2289_run16_eq))

def box17503_13_gram2289 : Tree 11 := .close 18 0x905295a890a89285a943954354a1438182a093a853a851a850a8a285a94384a1a381a081
private theorem box17503_13_gram2289_checked : box17503_13_gram2289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2288_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2289_run (by decide +kernel)

private def box17503_13_gram2290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2288_right.bind (run row17503Orientation.signs 8 0x849084104098905240519285954354a1438182a095a893a853a851a850a8a28584a1a381a081))).map Grid.toRows)
private def box17503_13_gram2290_run0 : Option (Grid 11) := box17503_13_gram2290_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2290_run0_eq : (box17503_13_gram2288_right.bind (run row17503Orientation.signs 8 0x849084104098905240519285954354a1438182a095a893a853a851a850a8a28584a1a381a081)) = box17503_13_gram2290_run0 := by decide +kernel

private def box17503_13_gram2290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2290_run0.bind (run row17503Orientation.signs 8 0x849084104098905240519285954354a1438182a095a8))).map Grid.toRows)
private def box17503_13_gram2290_run8 : Option (Grid 11) := box17503_13_gram2290_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2290_run8_eq : (box17503_13_gram2290_run0.bind (run row17503Orientation.signs 8 0x849084104098905240519285954354a1438182a095a8)) = box17503_13_gram2290_run8 := by decide +kernel

private def box17503_13_gram2290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2290_run8.bind (run row17503Orientation.signs 3 0x849084104098))).map Grid.toRows)
private def box17503_13_gram2290_run16 : Option (Grid 11) := box17503_13_gram2290_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2290_run16_eq : (box17503_13_gram2290_run8.bind (run row17503Orientation.signs 3 0x849084104098)) = box17503_13_gram2290_run16 := by decide +kernel

private theorem box17503_13_gram2290_run : box17503_13_gram2288_right.bind (run row17503Orientation.signs 19 0x849084104098905240519285954354a1438182a095a893a853a851a850a8a28584a1a381a081) = box17503_13_gram2290_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x849084104098905240519285954354a1438182a095a893a853a851a850a8a28584a1a381a081 box17503_13_gram2290_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x849084104098905240519285954354a1438182a095a8 box17503_13_gram2290_run8_eq (box17503_13_gram2290_run16_eq))

def box17503_13_gram2290 : Tree 11 := .close 19 0x849084104098905240519285954354a1438182a095a893a853a851a850a8a28584a1a381a081
private theorem box17503_13_gram2290_checked : box17503_13_gram2290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2288_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2290_run (by decide +kernel)

def box17503_13_gram2288 : Tree 11 := .split 10 0x82a0a25151a454a193a851a454a1438151a8a081 8 10 (-20757655685272) box17503_13_gram2289 box17503_13_gram2290
private theorem box17503_13_gram2288_checked : box17503_13_gram2288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2284_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2288_run box17503_13_gram2288_left_eq box17503_13_gram2288_right_eq box17503_13_gram2289_checked box17503_13_gram2290_checked

def box17503_13_gram2284 : Tree 11 := .split 5 0xa9419183938150818031 1 10 (156913523330730) box17503_13_gram2285 box17503_13_gram2288
private theorem box17503_13_gram2284_checked : box17503_13_gram2284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2278_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2284_run box17503_13_gram2284_left_eq box17503_13_gram2284_right_eq box17503_13_gram2285_checked box17503_13_gram2288_checked

def box17503_13_gram2278 : Tree 11 := .split 2 0x51a495a8 1 8 (164169362333132) box17503_13_gram2279 box17503_13_gram2284
private theorem box17503_13_gram2278_checked : box17503_13_gram2278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2277_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2278_run box17503_13_gram2278_left_eq box17503_13_gram2278_right_eq box17503_13_gram2279_checked box17503_13_gram2284_checked

private def box17503_13_gram2291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2277_right.bind (run row17503Orientation.signs 8 0x51a4918354a193a8a94151a4918354a1938153a851a8a285918484a1))).map Grid.toRows)
private def box17503_13_gram2291_run0 : Option (Grid 11) := box17503_13_gram2291_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2291_run0_eq : (box17503_13_gram2277_right.bind (run row17503Orientation.signs 8 0x51a4918354a193a8a94151a4918354a1938153a851a8a285918484a1)) = box17503_13_gram2291_run0 := by decide +kernel

private def box17503_13_gram2291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2291_run0.bind (run row17503Orientation.signs 6 0x51a4918354a193a8a94151a4))).map Grid.toRows)
private def box17503_13_gram2291_run8 : Option (Grid 11) := box17503_13_gram2291_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2291_run8_eq : (box17503_13_gram2291_run0.bind (run row17503Orientation.signs 6 0x51a4918354a193a8a94151a4)) = box17503_13_gram2291_run8 := by decide +kernel

private theorem box17503_13_gram2291_run : box17503_13_gram2277_right.bind (run row17503Orientation.signs 14 0x51a4918354a193a8a94151a4918354a1938153a851a8a285918484a1) = box17503_13_gram2291_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x51a4918354a193a8a94151a4918354a1938153a851a8a285918484a1 box17503_13_gram2291_run0_eq (box17503_13_gram2291_run8_eq)

private def box17503_13_gram2291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2291_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram2291_left : Option (Grid 11) := box17503_13_gram2291_leftRows.map Grid.ofRows
private theorem box17503_13_gram2291_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2291_run8 0 0 1 8 (164169362333132) false = box17503_13_gram2291_left := by decide +kernel

private def box17503_13_gram2291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2291_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram2291_right : Option (Grid 11) := box17503_13_gram2291_rightRows.map Grid.ofRows
private theorem box17503_13_gram2291_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2291_run8 0 0 1 8 (164169362333132) true = box17503_13_gram2291_right := by decide +kernel

private def box17503_13_gram2292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2291_left.bind (run row17503Orientation.signs 8 0x934242514321213032102154429392312130321021932130321021933240213042969231645032402130429632859183657142514051923182a064502130612093a851a491843254a94354a143816571a2514251405184a0213075a893a853a851a850a8325487a3a3814381a08140814251a9418031))).map Grid.toRows)
private def box17503_13_gram2292_run0 : Option (Grid 11) := box17503_13_gram2292_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2292_run0_eq : (box17503_13_gram2291_left.bind (run row17503Orientation.signs 8 0x934242514321213032102154429392312130321021932130321021933240213042969231645032402130429632859183657142514051923182a064502130612093a851a491843254a94354a143816571a2514251405184a0213075a893a853a851a850a8325487a3a3814381a08140814251a9418031)) = box17503_13_gram2292_run0 := by decide +kernel

private def box17503_13_gram2292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2292_run0.bind (run row17503Orientation.signs 8 0x934242514321213032102154429392312130321021932130321021933240213042969231645032402130429632859183657142514051923182a064502130612093a851a491843254a94354a143816571a2514251405184a0213075a893a853a851a850a83254))).map Grid.toRows)
private def box17503_13_gram2292_run8 : Option (Grid 11) := box17503_13_gram2292_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2292_run8_eq : (box17503_13_gram2292_run0.bind (run row17503Orientation.signs 8 0x934242514321213032102154429392312130321021932130321021933240213042969231645032402130429632859183657142514051923182a064502130612093a851a491843254a94354a143816571a2514251405184a0213075a893a853a851a850a83254)) = box17503_13_gram2292_run8 := by decide +kernel

private def box17503_13_gram2292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2292_run8.bind (run row17503Orientation.signs 8 0x934242514321213032102154429392312130321021932130321021933240213042969231645032402130429632859183657142514051923182a064502130612093a851a491843254a94354a143816571a25142514051))).map Grid.toRows)
private def box17503_13_gram2292_run16 : Option (Grid 11) := box17503_13_gram2292_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2292_run16_eq : (box17503_13_gram2292_run8.bind (run row17503Orientation.signs 8 0x934242514321213032102154429392312130321021932130321021933240213042969231645032402130429632859183657142514051923182a064502130612093a851a491843254a94354a143816571a25142514051)) = box17503_13_gram2292_run16 := by decide +kernel

private def box17503_13_gram2292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2292_run16.bind (run row17503Orientation.signs 8 0x934242514321213032102154429392312130321021932130321021933240213042969231645032402130429632859183657142514051923182a064502130612093a851a49184))).map Grid.toRows)
private def box17503_13_gram2292_run24 : Option (Grid 11) := box17503_13_gram2292_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2292_run24_eq : (box17503_13_gram2292_run16.bind (run row17503Orientation.signs 8 0x934242514321213032102154429392312130321021932130321021933240213042969231645032402130429632859183657142514051923182a064502130612093a851a49184)) = box17503_13_gram2292_run24 := by decide +kernel

private def box17503_13_gram2292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2292_run24.bind (run row17503Orientation.signs 8 0x934242514321213032102154429392312130321021932130321021933240213042969231645032402130429632859183657142514051))).map Grid.toRows)
private def box17503_13_gram2292_run32 : Option (Grid 11) := box17503_13_gram2292_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2292_run32_eq : (box17503_13_gram2292_run24.bind (run row17503Orientation.signs 8 0x934242514321213032102154429392312130321021932130321021933240213042969231645032402130429632859183657142514051)) = box17503_13_gram2292_run32 := by decide +kernel

private def box17503_13_gram2292_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2292_run32.bind (run row17503Orientation.signs 8 0x9342425143212130321021544293923121303210219321303210219332402130429692316450))).map Grid.toRows)
private def box17503_13_gram2292_run40 : Option (Grid 11) := box17503_13_gram2292_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2292_run40_eq : (box17503_13_gram2292_run32.bind (run row17503Orientation.signs 8 0x9342425143212130321021544293923121303210219321303210219332402130429692316450)) = box17503_13_gram2292_run40 := by decide +kernel

private def box17503_13_gram2292_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2292_run40.bind (run row17503Orientation.signs 8 0x93424251432121303210215442939231213032102193))).map Grid.toRows)
private def box17503_13_gram2292_run48 : Option (Grid 11) := box17503_13_gram2292_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2292_run48_eq : (box17503_13_gram2292_run40.bind (run row17503Orientation.signs 8 0x93424251432121303210215442939231213032102193)) = box17503_13_gram2292_run48 := by decide +kernel

private def box17503_13_gram2292_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2292_run48.bind (run row17503Orientation.signs 3 0x934242514321))).map Grid.toRows)
private def box17503_13_gram2292_run56 : Option (Grid 11) := box17503_13_gram2292_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2292_run56_eq : (box17503_13_gram2292_run48.bind (run row17503Orientation.signs 3 0x934242514321)) = box17503_13_gram2292_run56 := by decide +kernel

private theorem box17503_13_gram2292_run : box17503_13_gram2291_left.bind (run row17503Orientation.signs 59 0x934242514321213032102154429392312130321021932130321021933240213042969231645032402130429632859183657142514051923182a064502130612093a851a491843254a94354a143816571a2514251405184a0213075a893a853a851a850a8325487a3a3814381a08140814251a9418031) = box17503_13_gram2292_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x934242514321213032102154429392312130321021932130321021933240213042969231645032402130429632859183657142514051923182a064502130612093a851a491843254a94354a143816571a2514251405184a0213075a893a853a851a850a8325487a3a3814381a08140814251a9418031 box17503_13_gram2292_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x934242514321213032102154429392312130321021932130321021933240213042969231645032402130429632859183657142514051923182a064502130612093a851a491843254a94354a143816571a2514251405184a0213075a893a853a851a850a83254 box17503_13_gram2292_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x934242514321213032102154429392312130321021932130321021933240213042969231645032402130429632859183657142514051923182a064502130612093a851a491843254a94354a143816571a25142514051 box17503_13_gram2292_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x934242514321213032102154429392312130321021932130321021933240213042969231645032402130429632859183657142514051923182a064502130612093a851a49184 box17503_13_gram2292_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x934242514321213032102154429392312130321021932130321021933240213042969231645032402130429632859183657142514051 box17503_13_gram2292_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x9342425143212130321021544293923121303210219321303210219332402130429692316450 box17503_13_gram2292_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x93424251432121303210215442939231213032102193 box17503_13_gram2292_run48_eq (box17503_13_gram2292_run56_eq)))))))

def box17503_13_gram2292 : Tree 11 := .close 59 0x934242514321213032102154429392312130321021932130321021933240213042969231645032402130429632859183657142514051923182a064502130612093a851a491843254a94354a143816571a2514251405184a0213075a893a853a851a850a8325487a3a3814381a08140814251a9418031
private theorem box17503_13_gram2292_checked : box17503_13_gram2292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2291_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2292_run (by decide +kernel)

private def box17503_13_gram2293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2291_right.bind (run row17503Orientation.signs 8 0x934242512130321021544293924342513240213093a8429692434051a941645032404296918354a15081657142514051923164502130612093a851a432545081657142514051a94121303254918354a14381425175a893a853a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2293_run0 : Option (Grid 11) := box17503_13_gram2293_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2293_run0_eq : (box17503_13_gram2291_right.bind (run row17503Orientation.signs 8 0x934242512130321021544293924342513240213093a8429692434051a941645032404296918354a15081657142514051923164502130612093a851a432545081657142514051a94121303254918354a14381425175a893a853a851a850a8918487a384a1a381a0818031)) = box17503_13_gram2293_run0 := by decide +kernel

private def box17503_13_gram2293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2293_run0.bind (run row17503Orientation.signs 8 0x934242512130321021544293924342513240213093a8429692434051a941645032404296918354a15081657142514051923164502130612093a851a432545081657142514051a94121303254918354a14381425175a893a853a8))).map Grid.toRows)
private def box17503_13_gram2293_run8 : Option (Grid 11) := box17503_13_gram2293_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2293_run8_eq : (box17503_13_gram2293_run0.bind (run row17503Orientation.signs 8 0x934242512130321021544293924342513240213093a8429692434051a941645032404296918354a15081657142514051923164502130612093a851a432545081657142514051a94121303254918354a14381425175a893a853a8)) = box17503_13_gram2293_run8 := by decide +kernel

private def box17503_13_gram2293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2293_run8.bind (run row17503Orientation.signs 8 0x934242512130321021544293924342513240213093a8429692434051a941645032404296918354a15081657142514051923164502130612093a851a432545081657142514051a9412130))).map Grid.toRows)
private def box17503_13_gram2293_run16 : Option (Grid 11) := box17503_13_gram2293_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2293_run16_eq : (box17503_13_gram2293_run8.bind (run row17503Orientation.signs 8 0x934242512130321021544293924342513240213093a8429692434051a941645032404296918354a15081657142514051923164502130612093a851a432545081657142514051a9412130)) = box17503_13_gram2293_run16 := by decide +kernel

private def box17503_13_gram2293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2293_run16.bind (run row17503Orientation.signs 8 0x934242512130321021544293924342513240213093a8429692434051a941645032404296918354a15081657142514051923164502130612093a8))).map Grid.toRows)
private def box17503_13_gram2293_run24 : Option (Grid 11) := box17503_13_gram2293_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2293_run24_eq : (box17503_13_gram2293_run16.bind (run row17503Orientation.signs 8 0x934242512130321021544293924342513240213093a8429692434051a941645032404296918354a15081657142514051923164502130612093a8)) = box17503_13_gram2293_run24 := by decide +kernel

private def box17503_13_gram2293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2293_run24.bind (run row17503Orientation.signs 8 0x934242512130321021544293924342513240213093a8429692434051a941645032404296918354a15081))).map Grid.toRows)
private def box17503_13_gram2293_run32 : Option (Grid 11) := box17503_13_gram2293_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2293_run32_eq : (box17503_13_gram2293_run24.bind (run row17503Orientation.signs 8 0x934242512130321021544293924342513240213093a8429692434051a941645032404296918354a15081)) = box17503_13_gram2293_run32 := by decide +kernel

private def box17503_13_gram2293_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2293_run32.bind (run row17503Orientation.signs 8 0x934242512130321021544293924342513240213093a842969243))).map Grid.toRows)
private def box17503_13_gram2293_run40 : Option (Grid 11) := box17503_13_gram2293_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2293_run40_eq : (box17503_13_gram2293_run32.bind (run row17503Orientation.signs 8 0x934242512130321021544293924342513240213093a842969243)) = box17503_13_gram2293_run40 := by decide +kernel

private def box17503_13_gram2293_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2293_run40.bind (run row17503Orientation.signs 5 0x93424251213032102154))).map Grid.toRows)
private def box17503_13_gram2293_run48 : Option (Grid 11) := box17503_13_gram2293_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2293_run48_eq : (box17503_13_gram2293_run40.bind (run row17503Orientation.signs 5 0x93424251213032102154)) = box17503_13_gram2293_run48 := by decide +kernel

private theorem box17503_13_gram2293_run : box17503_13_gram2291_right.bind (run row17503Orientation.signs 53 0x934242512130321021544293924342513240213093a8429692434051a941645032404296918354a15081657142514051923164502130612093a851a432545081657142514051a94121303254918354a14381425175a893a853a851a850a8918487a384a1a381a0818031) = box17503_13_gram2293_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x934242512130321021544293924342513240213093a8429692434051a941645032404296918354a15081657142514051923164502130612093a851a432545081657142514051a94121303254918354a14381425175a893a853a851a850a8918487a384a1a381a0818031 box17503_13_gram2293_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x934242512130321021544293924342513240213093a8429692434051a941645032404296918354a15081657142514051923164502130612093a851a432545081657142514051a94121303254918354a14381425175a893a853a8 box17503_13_gram2293_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x934242512130321021544293924342513240213093a8429692434051a941645032404296918354a15081657142514051923164502130612093a851a432545081657142514051a9412130 box17503_13_gram2293_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x934242512130321021544293924342513240213093a8429692434051a941645032404296918354a15081657142514051923164502130612093a8 box17503_13_gram2293_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x934242512130321021544293924342513240213093a8429692434051a941645032404296918354a15081 box17503_13_gram2293_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x934242512130321021544293924342513240213093a842969243 box17503_13_gram2293_run40_eq (box17503_13_gram2293_run48_eq))))))

def box17503_13_gram2293 : Tree 11 := .close 53 0x934242512130321021544293924342513240213093a8429692434051a941645032404296918354a15081657142514051923164502130612093a851a432545081657142514051a94121303254918354a14381425175a893a853a851a850a8918487a384a1a381a0818031
private theorem box17503_13_gram2293_checked : box17503_13_gram2293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2291_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2293_run (by decide +kernel)

def box17503_13_gram2291 : Tree 11 := .split 14 0x51a4918354a193a8a94151a4918354a1938153a851a8a285918484a1 1 8 (164169362333132) box17503_13_gram2292 box17503_13_gram2293
private theorem box17503_13_gram2291_checked : box17503_13_gram2291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2277_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2291_run box17503_13_gram2291_left_eq box17503_13_gram2291_right_eq box17503_13_gram2292_checked box17503_13_gram2293_checked

def box17503_13_gram2277 : Tree 11 := .split 5 0x9031918484a19381a371 8 10 (-14568752610478) box17503_13_gram2278 box17503_13_gram2291
private theorem box17503_13_gram2277_checked : box17503_13_gram2277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2276_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2277_run box17503_13_gram2277_left_eq box17503_13_gram2277_right_eq box17503_13_gram2278_checked box17503_13_gram2291_checked

private def box17503_13_gram2294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2276_right.bind (run row17503Orientation.signs 4 0x904140a1a371a041))).map Grid.toRows)
private def box17503_13_gram2294_run0 : Option (Grid 11) := box17503_13_gram2294_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2294_run0_eq : (box17503_13_gram2276_right.bind (run row17503Orientation.signs 4 0x904140a1a371a041)) = box17503_13_gram2294_run0 := by decide +kernel

private theorem box17503_13_gram2294_run : box17503_13_gram2276_right.bind (run row17503Orientation.signs 4 0x904140a1a371a041) = box17503_13_gram2294_run0 :=
  box17503_13_gram2294_run0_eq

private def box17503_13_gram2294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2294_run0 0 0 8 10 (-14568752610478) false).map Grid.toRows)
private def box17503_13_gram2294_left : Option (Grid 11) := box17503_13_gram2294_leftRows.map Grid.ofRows
private theorem box17503_13_gram2294_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2294_run0 0 0 8 10 (-14568752610478) false = box17503_13_gram2294_left := by decide +kernel

private def box17503_13_gram2294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2294_run0 0 0 8 10 (-14568752610478) true).map Grid.toRows)
private def box17503_13_gram2294_right : Option (Grid 11) := box17503_13_gram2294_rightRows.map Grid.ofRows
private theorem box17503_13_gram2294_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2294_run0 0 0 8 10 (-14568752610478) true = box17503_13_gram2294_right := by decide +kernel

private def box17503_13_gram2295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2294_left.bind (run row17503Orientation.signs 5 0x51a454a151a495a8a285))).map Grid.toRows)
private def box17503_13_gram2295_run0 : Option (Grid 11) := box17503_13_gram2295_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2295_run0_eq : (box17503_13_gram2294_left.bind (run row17503Orientation.signs 5 0x51a454a151a495a8a285)) = box17503_13_gram2295_run0 := by decide +kernel

private theorem box17503_13_gram2295_run : box17503_13_gram2294_left.bind (run row17503Orientation.signs 5 0x51a454a151a495a8a285) = box17503_13_gram2295_run0 :=
  box17503_13_gram2295_run0_eq

private def box17503_13_gram2295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2295_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram2295_left : Option (Grid 11) := box17503_13_gram2295_leftRows.map Grid.ofRows
private theorem box17503_13_gram2295_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2295_run0 0 0 1 8 (164169362333132) false = box17503_13_gram2295_left := by decide +kernel

private def box17503_13_gram2295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2295_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram2295_right : Option (Grid 11) := box17503_13_gram2295_rightRows.map Grid.ofRows
private theorem box17503_13_gram2295_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2295_run0 0 0 1 8 (164169362333132) true = box17503_13_gram2295_right := by decide +kernel

private def box17503_13_gram2296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2295_left.bind (run row17503Orientation.signs 8 0xa98151a8918484a19381a08150818031))).map Grid.toRows)
private def box17503_13_gram2296_run0 : Option (Grid 11) := box17503_13_gram2296_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2296_run0_eq : (box17503_13_gram2295_left.bind (run row17503Orientation.signs 8 0xa98151a8918484a19381a08150818031)) = box17503_13_gram2296_run0 := by decide +kernel

private theorem box17503_13_gram2296_run : box17503_13_gram2295_left.bind (run row17503Orientation.signs 8 0xa98151a8918484a19381a08150818031) = box17503_13_gram2296_run0 :=
  box17503_13_gram2296_run0_eq

private def box17503_13_gram2296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2296_run0 0 0 1 10 (169291329480318) false).map Grid.toRows)
private def box17503_13_gram2296_left : Option (Grid 11) := box17503_13_gram2296_leftRows.map Grid.ofRows
private theorem box17503_13_gram2296_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2296_run0 0 0 1 10 (169291329480318) false = box17503_13_gram2296_left := by decide +kernel

private def box17503_13_gram2296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2296_run0 0 0 1 10 (169291329480318) true).map Grid.toRows)
private def box17503_13_gram2296_right : Option (Grid 11) := box17503_13_gram2296_rightRows.map Grid.ofRows
private theorem box17503_13_gram2296_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2296_run0 0 0 1 10 (169291329480318) true = box17503_13_gram2296_right := by decide +kernel

private def box17503_13_gram2297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2296_left.bind (run row17503Orientation.signs 8 0x905295a1a941903195809180913091a450929052a98092a8a2859543905254a182a092a8a28582a0a285928551a482a0a285954354a182a093a890a8a28551a4a94354a1438182a093a853a851a850a884a1a381a081a251))).map Grid.toRows)
private def box17503_13_gram2297_run0 : Option (Grid 11) := box17503_13_gram2297_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2297_run0_eq : (box17503_13_gram2296_left.bind (run row17503Orientation.signs 8 0x905295a1a941903195809180913091a450929052a98092a8a2859543905254a182a092a8a28582a0a285928551a482a0a285954354a182a093a890a8a28551a4a94354a1438182a093a853a851a850a884a1a381a081a251)) = box17503_13_gram2297_run0 := by decide +kernel

private def box17503_13_gram2297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2297_run0.bind (run row17503Orientation.signs 8 0x905295a1a941903195809180913091a450929052a98092a8a2859543905254a182a092a8a28582a0a285928551a482a0a285954354a182a093a890a8a28551a4a94354a1438182a0))).map Grid.toRows)
private def box17503_13_gram2297_run8 : Option (Grid 11) := box17503_13_gram2297_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2297_run8_eq : (box17503_13_gram2297_run0.bind (run row17503Orientation.signs 8 0x905295a1a941903195809180913091a450929052a98092a8a2859543905254a182a092a8a28582a0a285928551a482a0a285954354a182a093a890a8a28551a4a94354a1438182a0)) = box17503_13_gram2297_run8 := by decide +kernel

private def box17503_13_gram2297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2297_run8.bind (run row17503Orientation.signs 8 0x905295a1a941903195809180913091a450929052a98092a8a2859543905254a182a092a8a28582a0a285928551a482a0a285954354a182a0))).map Grid.toRows)
private def box17503_13_gram2297_run16 : Option (Grid 11) := box17503_13_gram2297_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2297_run16_eq : (box17503_13_gram2297_run8.bind (run row17503Orientation.signs 8 0x905295a1a941903195809180913091a450929052a98092a8a2859543905254a182a092a8a28582a0a285928551a482a0a285954354a182a0)) = box17503_13_gram2297_run16 := by decide +kernel

private def box17503_13_gram2297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2297_run16.bind (run row17503Orientation.signs 8 0x905295a1a941903195809180913091a450929052a98092a8a2859543905254a182a092a8a28582a0))).map Grid.toRows)
private def box17503_13_gram2297_run24 : Option (Grid 11) := box17503_13_gram2297_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2297_run24_eq : (box17503_13_gram2297_run16.bind (run row17503Orientation.signs 8 0x905295a1a941903195809180913091a450929052a98092a8a2859543905254a182a092a8a28582a0)) = box17503_13_gram2297_run24 := by decide +kernel

private def box17503_13_gram2297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2297_run24.bind (run row17503Orientation.signs 8 0x905295a1a941903195809180913091a450929052a98092a8))).map Grid.toRows)
private def box17503_13_gram2297_run32 : Option (Grid 11) := box17503_13_gram2297_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2297_run32_eq : (box17503_13_gram2297_run24.bind (run row17503Orientation.signs 8 0x905295a1a941903195809180913091a450929052a98092a8)) = box17503_13_gram2297_run32 := by decide +kernel

private def box17503_13_gram2297_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2297_run32.bind (run row17503Orientation.signs 4 0x905295a1a9419031))).map Grid.toRows)
private def box17503_13_gram2297_run40 : Option (Grid 11) := box17503_13_gram2297_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2297_run40_eq : (box17503_13_gram2297_run32.bind (run row17503Orientation.signs 4 0x905295a1a9419031)) = box17503_13_gram2297_run40 := by decide +kernel

private theorem box17503_13_gram2297_run : box17503_13_gram2296_left.bind (run row17503Orientation.signs 44 0x905295a1a941903195809180913091a450929052a98092a8a2859543905254a182a092a8a28582a0a285928551a482a0a285954354a182a093a890a8a28551a4a94354a1438182a093a853a851a850a884a1a381a081a251) = box17503_13_gram2297_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x905295a1a941903195809180913091a450929052a98092a8a2859543905254a182a092a8a28582a0a285928551a482a0a285954354a182a093a890a8a28551a4a94354a1438182a093a853a851a850a884a1a381a081a251 box17503_13_gram2297_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x905295a1a941903195809180913091a450929052a98092a8a2859543905254a182a092a8a28582a0a285928551a482a0a285954354a182a093a890a8a28551a4a94354a1438182a0 box17503_13_gram2297_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x905295a1a941903195809180913091a450929052a98092a8a2859543905254a182a092a8a28582a0a285928551a482a0a285954354a182a0 box17503_13_gram2297_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x905295a1a941903195809180913091a450929052a98092a8a2859543905254a182a092a8a28582a0 box17503_13_gram2297_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x905295a1a941903195809180913091a450929052a98092a8 box17503_13_gram2297_run32_eq (box17503_13_gram2297_run40_eq)))))

def box17503_13_gram2297 : Tree 11 := .close 44 0x905295a1a941903195809180913091a450929052a98092a8a2859543905254a182a092a8a28582a0a285928551a482a0a285954354a182a093a890a8a28551a4a94354a1438182a093a853a851a850a884a1a381a081a251
private theorem box17503_13_gram2297_checked : box17503_13_gram2297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2296_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2297_run (by decide +kernel)

private def box17503_13_gram2298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2296_right.bind (run row17503Orientation.signs 8 0x80944093905243814081954184909180913095a89285905282a0a980a28592859543905254a182a0a285928551a4954354a182a093a890a851a4a94354a14381a25193a853a851a850a851a4918484a154a140a1a381a041))).map Grid.toRows)
private def box17503_13_gram2298_run0 : Option (Grid 11) := box17503_13_gram2298_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2298_run0_eq : (box17503_13_gram2296_right.bind (run row17503Orientation.signs 8 0x80944093905243814081954184909180913095a89285905282a0a980a28592859543905254a182a0a285928551a4954354a182a093a890a851a4a94354a14381a25193a853a851a850a851a4918484a154a140a1a381a041)) = box17503_13_gram2298_run0 := by decide +kernel

private def box17503_13_gram2298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2298_run0.bind (run row17503Orientation.signs 8 0x80944093905243814081954184909180913095a89285905282a0a980a28592859543905254a182a0a285928551a4954354a182a093a890a851a4a94354a14381a25193a853a851a8))).map Grid.toRows)
private def box17503_13_gram2298_run8 : Option (Grid 11) := box17503_13_gram2298_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2298_run8_eq : (box17503_13_gram2298_run0.bind (run row17503Orientation.signs 8 0x80944093905243814081954184909180913095a89285905282a0a980a28592859543905254a182a0a285928551a4954354a182a093a890a851a4a94354a14381a25193a853a851a8)) = box17503_13_gram2298_run8 := by decide +kernel

private def box17503_13_gram2298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2298_run8.bind (run row17503Orientation.signs 8 0x80944093905243814081954184909180913095a89285905282a0a980a28592859543905254a182a0a285928551a4954354a182a093a890a8))).map Grid.toRows)
private def box17503_13_gram2298_run16 : Option (Grid 11) := box17503_13_gram2298_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2298_run16_eq : (box17503_13_gram2298_run8.bind (run row17503Orientation.signs 8 0x80944093905243814081954184909180913095a89285905282a0a980a28592859543905254a182a0a285928551a4954354a182a093a890a8)) = box17503_13_gram2298_run16 := by decide +kernel

private def box17503_13_gram2298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2298_run16.bind (run row17503Orientation.signs 8 0x80944093905243814081954184909180913095a89285905282a0a980a28592859543905254a182a0))).map Grid.toRows)
private def box17503_13_gram2298_run24 : Option (Grid 11) := box17503_13_gram2298_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2298_run24_eq : (box17503_13_gram2298_run16.bind (run row17503Orientation.signs 8 0x80944093905243814081954184909180913095a89285905282a0a980a28592859543905254a182a0)) = box17503_13_gram2298_run24 := by decide +kernel

private def box17503_13_gram2298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2298_run24.bind (run row17503Orientation.signs 8 0x80944093905243814081954184909180913095a892859052))).map Grid.toRows)
private def box17503_13_gram2298_run32 : Option (Grid 11) := box17503_13_gram2298_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2298_run32_eq : (box17503_13_gram2298_run24.bind (run row17503Orientation.signs 8 0x80944093905243814081954184909180913095a892859052)) = box17503_13_gram2298_run32 := by decide +kernel

private def box17503_13_gram2298_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2298_run32.bind (run row17503Orientation.signs 4 0x8094409390524381))).map Grid.toRows)
private def box17503_13_gram2298_run40 : Option (Grid 11) := box17503_13_gram2298_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2298_run40_eq : (box17503_13_gram2298_run32.bind (run row17503Orientation.signs 4 0x8094409390524381)) = box17503_13_gram2298_run40 := by decide +kernel

private theorem box17503_13_gram2298_run : box17503_13_gram2296_right.bind (run row17503Orientation.signs 44 0x80944093905243814081954184909180913095a89285905282a0a980a28592859543905254a182a0a285928551a4954354a182a093a890a851a4a94354a14381a25193a853a851a850a851a4918484a154a140a1a381a041) = box17503_13_gram2298_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x80944093905243814081954184909180913095a89285905282a0a980a28592859543905254a182a0a285928551a4954354a182a093a890a851a4a94354a14381a25193a853a851a850a851a4918484a154a140a1a381a041 box17503_13_gram2298_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x80944093905243814081954184909180913095a89285905282a0a980a28592859543905254a182a0a285928551a4954354a182a093a890a851a4a94354a14381a25193a853a851a8 box17503_13_gram2298_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x80944093905243814081954184909180913095a89285905282a0a980a28592859543905254a182a0a285928551a4954354a182a093a890a8 box17503_13_gram2298_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x80944093905243814081954184909180913095a89285905282a0a980a28592859543905254a182a0 box17503_13_gram2298_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x80944093905243814081954184909180913095a892859052 box17503_13_gram2298_run32_eq (box17503_13_gram2298_run40_eq)))))

def box17503_13_gram2298 : Tree 11 := .close 44 0x80944093905243814081954184909180913095a89285905282a0a980a28592859543905254a182a0a285928551a4954354a182a093a890a851a4a94354a14381a25193a853a851a850a851a4918484a154a140a1a381a041
private theorem box17503_13_gram2298_checked : box17503_13_gram2298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2296_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2298_run (by decide +kernel)

def box17503_13_gram2296 : Tree 11 := .split 8 0xa98151a8918484a19381a08150818031 1 10 (169291329480318) box17503_13_gram2297 box17503_13_gram2298
private theorem box17503_13_gram2296_checked : box17503_13_gram2296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2295_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2296_run box17503_13_gram2296_left_eq box17503_13_gram2296_right_eq box17503_13_gram2297_checked box17503_13_gram2298_checked

private def box17503_13_gram2299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2295_right.bind (run row17503Orientation.signs 8 0x508193a851a454a1a94151a89184918384a1a381938143818031))).map Grid.toRows)
private def box17503_13_gram2299_run0 : Option (Grid 11) := box17503_13_gram2299_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2299_run0_eq : (box17503_13_gram2295_right.bind (run row17503Orientation.signs 8 0x508193a851a454a1a94151a89184918384a1a381938143818031)) = box17503_13_gram2299_run0 := by decide +kernel

private def box17503_13_gram2299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2299_run0.bind (run row17503Orientation.signs 5 0x508193a851a454a1a941))).map Grid.toRows)
private def box17503_13_gram2299_run8 : Option (Grid 11) := box17503_13_gram2299_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2299_run8_eq : (box17503_13_gram2299_run0.bind (run row17503Orientation.signs 5 0x508193a851a454a1a941)) = box17503_13_gram2299_run8 := by decide +kernel

private theorem box17503_13_gram2299_run : box17503_13_gram2295_right.bind (run row17503Orientation.signs 13 0x508193a851a454a1a94151a89184918384a1a381938143818031) = box17503_13_gram2299_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x508193a851a454a1a94151a89184918384a1a381938143818031 box17503_13_gram2299_run0_eq (box17503_13_gram2299_run8_eq)

private def box17503_13_gram2299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2299_run8 0 0 1 10 (169291329480318) false).map Grid.toRows)
private def box17503_13_gram2299_left : Option (Grid 11) := box17503_13_gram2299_leftRows.map Grid.ofRows
private theorem box17503_13_gram2299_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2299_run8 0 0 1 10 (169291329480318) false = box17503_13_gram2299_left := by decide +kernel

private def box17503_13_gram2299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2299_run8 0 0 1 10 (169291329480318) true).map Grid.toRows)
private def box17503_13_gram2299_right : Option (Grid 11) := box17503_13_gram2299_rightRows.map Grid.ofRows
private theorem box17503_13_gram2299_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2299_run8 0 0 1 10 (169291329480318) true = box17503_13_gram2299_right := by decide +kernel

private def box17503_13_gram2300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2299_left.bind (run row17503Orientation.signs 8 0x905295415041918040989052928582a090a89183a943954354a143815081a251215093a853a851a850a851a49184a94384a154a1a381a081))).map Grid.toRows)
private def box17503_13_gram2300_run0 : Option (Grid 11) := box17503_13_gram2300_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2300_run0_eq : (box17503_13_gram2299_left.bind (run row17503Orientation.signs 8 0x905295415041918040989052928582a090a89183a943954354a143815081a251215093a853a851a850a851a49184a94384a154a1a381a081)) = box17503_13_gram2300_run0 := by decide +kernel

private def box17503_13_gram2300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2300_run0.bind (run row17503Orientation.signs 8 0x905295415041918040989052928582a090a89183a943954354a143815081a251215093a853a851a8))).map Grid.toRows)
private def box17503_13_gram2300_run8 : Option (Grid 11) := box17503_13_gram2300_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2300_run8_eq : (box17503_13_gram2300_run0.bind (run row17503Orientation.signs 8 0x905295415041918040989052928582a090a89183a943954354a143815081a251215093a853a851a8)) = box17503_13_gram2300_run8 := by decide +kernel

private def box17503_13_gram2300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2300_run8.bind (run row17503Orientation.signs 8 0x905295415041918040989052928582a090a89183a9439543))).map Grid.toRows)
private def box17503_13_gram2300_run16 : Option (Grid 11) := box17503_13_gram2300_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2300_run16_eq : (box17503_13_gram2300_run8.bind (run row17503Orientation.signs 8 0x905295415041918040989052928582a090a89183a9439543)) = box17503_13_gram2300_run16 := by decide +kernel

private def box17503_13_gram2300_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2300_run16.bind (run row17503Orientation.signs 4 0x9052954150419180))).map Grid.toRows)
private def box17503_13_gram2300_run24 : Option (Grid 11) := box17503_13_gram2300_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2300_run24_eq : (box17503_13_gram2300_run16.bind (run row17503Orientation.signs 4 0x9052954150419180)) = box17503_13_gram2300_run24 := by decide +kernel

private theorem box17503_13_gram2300_run : box17503_13_gram2299_left.bind (run row17503Orientation.signs 28 0x905295415041918040989052928582a090a89183a943954354a143815081a251215093a853a851a850a851a49184a94384a154a1a381a081) = box17503_13_gram2300_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x905295415041918040989052928582a090a89183a943954354a143815081a251215093a853a851a850a851a49184a94384a154a1a381a081 box17503_13_gram2300_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x905295415041918040989052928582a090a89183a943954354a143815081a251215093a853a851a8 box17503_13_gram2300_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x905295415041918040989052928582a090a89183a9439543 box17503_13_gram2300_run16_eq (box17503_13_gram2300_run24_eq)))

def box17503_13_gram2300 : Tree 11 := .close 28 0x905295415041918040989052928582a090a89183a943954354a143815081a251215093a853a851a850a851a49184a94384a154a1a381a081
private theorem box17503_13_gram2300_checked : box17503_13_gram2300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2299_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2300_run (by decide +kernel)

private def box17503_13_gram2301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2299_right.bind (run row17503Orientation.signs 8 0x80944093905292a150814351a2514051215093a891a890a851a4a943954354a143815081503193a853a851a851a4a94384a154a1a381))).map Grid.toRows)
private def box17503_13_gram2301_run0 : Option (Grid 11) := box17503_13_gram2301_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2301_run0_eq : (box17503_13_gram2299_right.bind (run row17503Orientation.signs 8 0x80944093905292a150814351a2514051215093a891a890a851a4a943954354a143815081503193a853a851a851a4a94384a154a1a381)) = box17503_13_gram2301_run0 := by decide +kernel

private def box17503_13_gram2301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2301_run0.bind (run row17503Orientation.signs 8 0x80944093905292a150814351a2514051215093a891a890a851a4a943954354a1438150815031))).map Grid.toRows)
private def box17503_13_gram2301_run8 : Option (Grid 11) := box17503_13_gram2301_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2301_run8_eq : (box17503_13_gram2301_run0.bind (run row17503Orientation.signs 8 0x80944093905292a150814351a2514051215093a891a890a851a4a943954354a1438150815031)) = box17503_13_gram2301_run8 := by decide +kernel

private def box17503_13_gram2301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2301_run8.bind (run row17503Orientation.signs 8 0x80944093905292a150814351a2514051215093a891a8))).map Grid.toRows)
private def box17503_13_gram2301_run16 : Option (Grid 11) := box17503_13_gram2301_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2301_run16_eq : (box17503_13_gram2301_run8.bind (run row17503Orientation.signs 8 0x80944093905292a150814351a2514051215093a891a8)) = box17503_13_gram2301_run16 := by decide +kernel

private def box17503_13_gram2301_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2301_run16.bind (run row17503Orientation.signs 3 0x809440939052))).map Grid.toRows)
private def box17503_13_gram2301_run24 : Option (Grid 11) := box17503_13_gram2301_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2301_run24_eq : (box17503_13_gram2301_run16.bind (run row17503Orientation.signs 3 0x809440939052)) = box17503_13_gram2301_run24 := by decide +kernel

private theorem box17503_13_gram2301_run : box17503_13_gram2299_right.bind (run row17503Orientation.signs 27 0x80944093905292a150814351a2514051215093a891a890a851a4a943954354a143815081503193a853a851a851a4a94384a154a1a381) = box17503_13_gram2301_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x80944093905292a150814351a2514051215093a891a890a851a4a943954354a143815081503193a853a851a851a4a94384a154a1a381 box17503_13_gram2301_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x80944093905292a150814351a2514051215093a891a890a851a4a943954354a1438150815031 box17503_13_gram2301_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x80944093905292a150814351a2514051215093a891a8 box17503_13_gram2301_run16_eq (box17503_13_gram2301_run24_eq)))

def box17503_13_gram2301 : Tree 11 := .close 27 0x80944093905292a150814351a2514051215093a891a890a851a4a943954354a143815081503193a853a851a851a4a94384a154a1a381
private theorem box17503_13_gram2301_checked : box17503_13_gram2301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2299_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2301_run (by decide +kernel)

def box17503_13_gram2299 : Tree 11 := .split 13 0x508193a851a454a1a94151a89184918384a1a381938143818031 1 10 (169291329480318) box17503_13_gram2300 box17503_13_gram2301
private theorem box17503_13_gram2299_checked : box17503_13_gram2299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2295_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2299_run box17503_13_gram2299_left_eq box17503_13_gram2299_right_eq box17503_13_gram2300_checked box17503_13_gram2301_checked

def box17503_13_gram2295 : Tree 11 := .split 5 0x51a454a151a495a8a285 1 8 (164169362333132) box17503_13_gram2296 box17503_13_gram2299
private theorem box17503_13_gram2295_checked : box17503_13_gram2295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2294_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2295_run box17503_13_gram2295_left_eq box17503_13_gram2295_right_eq box17503_13_gram2296_checked box17503_13_gram2299_checked

private def box17503_13_gram2302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2294_right.bind (run row17503Orientation.signs 8 0x93a8a94151a43254918354a1425151a454a151a454a1938195a853a851a8a285918484a1))).map Grid.toRows)
private def box17503_13_gram2302_run0 : Option (Grid 11) := box17503_13_gram2302_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2302_run0_eq : (box17503_13_gram2294_right.bind (run row17503Orientation.signs 8 0x93a8a94151a43254918354a1425151a454a151a454a1938195a853a851a8a285918484a1)) = box17503_13_gram2302_run0 := by decide +kernel

private def box17503_13_gram2302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2302_run0.bind (run row17503Orientation.signs 8 0x93a8a94151a43254918354a1425151a454a151a4))).map Grid.toRows)
private def box17503_13_gram2302_run8 : Option (Grid 11) := box17503_13_gram2302_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2302_run8_eq : (box17503_13_gram2302_run0.bind (run row17503Orientation.signs 8 0x93a8a94151a43254918354a1425151a454a151a4)) = box17503_13_gram2302_run8 := by decide +kernel

private def box17503_13_gram2302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2302_run8.bind (run row17503Orientation.signs 2 0x93a8a941))).map Grid.toRows)
private def box17503_13_gram2302_run16 : Option (Grid 11) := box17503_13_gram2302_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2302_run16_eq : (box17503_13_gram2302_run8.bind (run row17503Orientation.signs 2 0x93a8a941)) = box17503_13_gram2302_run16 := by decide +kernel

private theorem box17503_13_gram2302_run : box17503_13_gram2294_right.bind (run row17503Orientation.signs 18 0x93a8a94151a43254918354a1425151a454a151a454a1938195a853a851a8a285918484a1) = box17503_13_gram2302_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x93a8a94151a43254918354a1425151a454a151a454a1938195a853a851a8a285918484a1 box17503_13_gram2302_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8a94151a43254918354a1425151a454a151a4 box17503_13_gram2302_run8_eq (box17503_13_gram2302_run16_eq))

private def box17503_13_gram2302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2302_run16 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram2302_left : Option (Grid 11) := box17503_13_gram2302_leftRows.map Grid.ofRows
private theorem box17503_13_gram2302_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2302_run16 0 0 1 8 (164169362333132) false = box17503_13_gram2302_left := by decide +kernel

private def box17503_13_gram2302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2302_run16 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram2302_right : Option (Grid 11) := box17503_13_gram2302_rightRows.map Grid.ofRows
private theorem box17503_13_gram2302_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2302_run16 0 0 1 8 (164169362333132) true = box17503_13_gram2302_right := by decide +kernel

private def box17503_13_gram2303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2302_left.bind (run row17503Orientation.signs 8 0x32a0a2512130328582a0a251213093a851a43254a94354a143814251213051a8325484a1a3814381a081425180312130))).map Grid.toRows)
private def box17503_13_gram2303_run0 : Option (Grid 11) := box17503_13_gram2303_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2303_run0_eq : (box17503_13_gram2302_left.bind (run row17503Orientation.signs 8 0x32a0a2512130328582a0a251213093a851a43254a94354a143814251213051a8325484a1a3814381a081425180312130)) = box17503_13_gram2303_run0 := by decide +kernel

private def box17503_13_gram2303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2303_run0.bind (run row17503Orientation.signs 8 0x32a0a2512130328582a0a251213093a851a43254a94354a143814251213051a8))).map Grid.toRows)
private def box17503_13_gram2303_run8 : Option (Grid 11) := box17503_13_gram2303_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2303_run8_eq : (box17503_13_gram2303_run0.bind (run row17503Orientation.signs 8 0x32a0a2512130328582a0a251213093a851a43254a94354a143814251213051a8)) = box17503_13_gram2303_run8 := by decide +kernel

private def box17503_13_gram2303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2303_run8.bind (run row17503Orientation.signs 8 0x32a0a2512130328582a0a251213093a8))).map Grid.toRows)
private def box17503_13_gram2303_run16 : Option (Grid 11) := box17503_13_gram2303_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2303_run16_eq : (box17503_13_gram2303_run8.bind (run row17503Orientation.signs 8 0x32a0a2512130328582a0a251213093a8)) = box17503_13_gram2303_run16 := by decide +kernel

private theorem box17503_13_gram2303_run : box17503_13_gram2302_left.bind (run row17503Orientation.signs 24 0x32a0a2512130328582a0a251213093a851a43254a94354a143814251213051a8325484a1a3814381a081425180312130) = box17503_13_gram2303_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x32a0a2512130328582a0a251213093a851a43254a94354a143814251213051a8325484a1a3814381a081425180312130 box17503_13_gram2303_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x32a0a2512130328582a0a251213093a851a43254a94354a143814251213051a8 box17503_13_gram2303_run8_eq (box17503_13_gram2303_run16_eq))

private def box17503_13_gram2303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2303_run16 0 0 1 10 (169291329480318) false).map Grid.toRows)
private def box17503_13_gram2303_left : Option (Grid 11) := box17503_13_gram2303_leftRows.map Grid.ofRows
private theorem box17503_13_gram2303_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2303_run16 0 0 1 10 (169291329480318) false = box17503_13_gram2303_left := by decide +kernel

private def box17503_13_gram2303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2303_run16 0 0 1 10 (169291329480318) true).map Grid.toRows)
private def box17503_13_gram2303_right : Option (Grid 11) := box17503_13_gram2303_rightRows.map Grid.ofRows
private theorem box17503_13_gram2303_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2303_run16 0 0 1 10 (169291329480318) true = box17503_13_gram2303_right := by decide +kernel

private def box17503_13_gram2304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2303_left.bind (run row17503Orientation.signs 8 0x90629231213032106054219354a150816571405132a0612075a893a851a890a850a8918487a3a94384a1a381a081))).map Grid.toRows)
private def box17503_13_gram2304_run0 : Option (Grid 11) := box17503_13_gram2304_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2304_run0_eq : (box17503_13_gram2303_left.bind (run row17503Orientation.signs 8 0x90629231213032106054219354a150816571405132a0612075a893a851a890a850a8918487a3a94384a1a381a081)) = box17503_13_gram2304_run0 := by decide +kernel

private def box17503_13_gram2304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2304_run0.bind (run row17503Orientation.signs 8 0x90629231213032106054219354a150816571405132a0612075a893a851a8))).map Grid.toRows)
private def box17503_13_gram2304_run8 : Option (Grid 11) := box17503_13_gram2304_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2304_run8_eq : (box17503_13_gram2304_run0.bind (run row17503Orientation.signs 8 0x90629231213032106054219354a150816571405132a0612075a893a851a8)) = box17503_13_gram2304_run8 := by decide +kernel

private def box17503_13_gram2304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2304_run8.bind (run row17503Orientation.signs 7 0x90629231213032106054219354a1))).map Grid.toRows)
private def box17503_13_gram2304_run16 : Option (Grid 11) := box17503_13_gram2304_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2304_run16_eq : (box17503_13_gram2304_run8.bind (run row17503Orientation.signs 7 0x90629231213032106054219354a1)) = box17503_13_gram2304_run16 := by decide +kernel

private theorem box17503_13_gram2304_run : box17503_13_gram2303_left.bind (run row17503Orientation.signs 23 0x90629231213032106054219354a150816571405132a0612075a893a851a890a850a8918487a3a94384a1a381a081) = box17503_13_gram2304_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90629231213032106054219354a150816571405132a0612075a893a851a890a850a8918487a3a94384a1a381a081 box17503_13_gram2304_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90629231213032106054219354a150816571405132a0612075a893a851a8 box17503_13_gram2304_run8_eq (box17503_13_gram2304_run16_eq))

def box17503_13_gram2304 : Tree 11 := .close 23 0x90629231213032106054219354a150816571405132a0612075a893a851a890a850a8918487a3a94384a1a381a081
private theorem box17503_13_gram2304_checked : box17503_13_gram2304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2303_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2304_run (by decide +kernel)

private def box17503_13_gram2305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2303_right.bind (run row17503Orientation.signs 8 0x905292519541958091802130905254a19581508132a092a851a890a850a851a4918492a3a94384a154a1a381a25182a02130))).map Grid.toRows)
private def box17503_13_gram2305_run0 : Option (Grid 11) := box17503_13_gram2305_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2305_run0_eq : (box17503_13_gram2303_right.bind (run row17503Orientation.signs 8 0x905292519541958091802130905254a19581508132a092a851a890a850a851a4918492a3a94384a154a1a381a25182a02130)) = box17503_13_gram2305_run0 := by decide +kernel

private def box17503_13_gram2305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2305_run0.bind (run row17503Orientation.signs 8 0x905292519541958091802130905254a19581508132a092a851a890a850a851a49184))).map Grid.toRows)
private def box17503_13_gram2305_run8 : Option (Grid 11) := box17503_13_gram2305_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2305_run8_eq : (box17503_13_gram2305_run0.bind (run row17503Orientation.signs 8 0x905292519541958091802130905254a19581508132a092a851a890a850a851a49184)) = box17503_13_gram2305_run8 := by decide +kernel

private def box17503_13_gram2305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2305_run8.bind (run row17503Orientation.signs 8 0x905292519541958091802130905254a19581))).map Grid.toRows)
private def box17503_13_gram2305_run16 : Option (Grid 11) := box17503_13_gram2305_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2305_run16_eq : (box17503_13_gram2305_run8.bind (run row17503Orientation.signs 8 0x905292519541958091802130905254a19581)) = box17503_13_gram2305_run16 := by decide +kernel

private def box17503_13_gram2305_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2305_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_13_gram2305_run24 : Option (Grid 11) := box17503_13_gram2305_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2305_run24_eq : (box17503_13_gram2305_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_13_gram2305_run24 := by decide +kernel

private theorem box17503_13_gram2305_run : box17503_13_gram2303_right.bind (run row17503Orientation.signs 25 0x905292519541958091802130905254a19581508132a092a851a890a850a851a4918492a3a94384a154a1a381a25182a02130) = box17503_13_gram2305_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905292519541958091802130905254a19581508132a092a851a890a850a851a4918492a3a94384a154a1a381a25182a02130 box17503_13_gram2305_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905292519541958091802130905254a19581508132a092a851a890a850a851a49184 box17503_13_gram2305_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905292519541958091802130905254a19581 box17503_13_gram2305_run16_eq (box17503_13_gram2305_run24_eq)))

def box17503_13_gram2305 : Tree 11 := .close 25 0x905292519541958091802130905254a19581508132a092a851a890a850a851a4918492a3a94384a154a1a381a25182a02130
private theorem box17503_13_gram2305_checked : box17503_13_gram2305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2303_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2305_run (by decide +kernel)

def box17503_13_gram2303 : Tree 11 := .split 24 0x32a0a2512130328582a0a251213093a851a43254a94354a143814251213051a8325484a1a3814381a081425180312130 1 10 (169291329480318) box17503_13_gram2304 box17503_13_gram2305
private theorem box17503_13_gram2303_checked : box17503_13_gram2303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2302_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2303_run box17503_13_gram2303_left_eq box17503_13_gram2303_right_eq box17503_13_gram2304_checked box17503_13_gram2305_checked

private def box17503_13_gram2306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2302_right.bind (run row17503Orientation.signs 8 0x541040985092905292a890a882a592a3a943954354a15381a251215093a851a850a8a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_13_gram2306_run0 : Option (Grid 11) := box17503_13_gram2306_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2306_run0_eq : (box17503_13_gram2302_right.bind (run row17503Orientation.signs 8 0x541040985092905292a890a882a592a3a943954354a15381a251215093a851a850a8a94384a1a3814381a08150818031)) = box17503_13_gram2306_run0 := by decide +kernel

private def box17503_13_gram2306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2306_run0.bind (run row17503Orientation.signs 8 0x541040985092905292a890a882a592a3a943954354a15381a251215093a851a8))).map Grid.toRows)
private def box17503_13_gram2306_run8 : Option (Grid 11) := box17503_13_gram2306_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2306_run8_eq : (box17503_13_gram2306_run0.bind (run row17503Orientation.signs 8 0x541040985092905292a890a882a592a3a943954354a15381a251215093a851a8)) = box17503_13_gram2306_run8 := by decide +kernel

private def box17503_13_gram2306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2306_run8.bind (run row17503Orientation.signs 8 0x541040985092905292a890a882a592a3))).map Grid.toRows)
private def box17503_13_gram2306_run16 : Option (Grid 11) := box17503_13_gram2306_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2306_run16_eq : (box17503_13_gram2306_run8.bind (run row17503Orientation.signs 8 0x541040985092905292a890a882a592a3)) = box17503_13_gram2306_run16 := by decide +kernel

private theorem box17503_13_gram2306_run : box17503_13_gram2302_right.bind (run row17503Orientation.signs 24 0x541040985092905292a890a882a592a3a943954354a15381a251215093a851a850a8a94384a1a3814381a08150818031) = box17503_13_gram2306_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x541040985092905292a890a882a592a3a943954354a15381a251215093a851a850a8a94384a1a3814381a08150818031 box17503_13_gram2306_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x541040985092905292a890a882a592a3a943954354a15381a251215093a851a8 box17503_13_gram2306_run8_eq (box17503_13_gram2306_run16_eq))

def box17503_13_gram2306 : Tree 11 := .close 24 0x541040985092905292a890a882a592a3a943954354a15381a251215093a851a850a8a94384a1a3814381a08150818031
private theorem box17503_13_gram2306_checked : box17503_13_gram2306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2302_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2306_run (by decide +kernel)

def box17503_13_gram2302 : Tree 11 := .split 18 0x93a8a94151a43254918354a1425151a454a151a454a1938195a853a851a8a285918484a1 1 8 (164169362333132) box17503_13_gram2303 box17503_13_gram2306
private theorem box17503_13_gram2302_checked : box17503_13_gram2302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2294_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2302_run box17503_13_gram2302_left_eq box17503_13_gram2302_right_eq box17503_13_gram2303_checked box17503_13_gram2306_checked

def box17503_13_gram2294 : Tree 11 := .split 4 0x904140a1a371a041 8 10 (-14568752610478) box17503_13_gram2295 box17503_13_gram2302
private theorem box17503_13_gram2294_checked : box17503_13_gram2294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2276_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2294_run box17503_13_gram2294_left_eq box17503_13_gram2294_right_eq box17503_13_gram2295_checked box17503_13_gram2302_checked

def box17503_13_gram2276 : Tree 11 := .split 0 0x0 1 10 (163102426405524) box17503_13_gram2277 box17503_13_gram2294
theorem box17503_13_gram2276_checked : box17503_13_gram2276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2275_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2276_run box17503_13_gram2276_left_eq box17503_13_gram2276_right_eq box17503_13_gram2277_checked box17503_13_gram2294_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
