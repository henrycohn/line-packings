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
private def box17503_13_gram1804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1803_left.bind (run row17503Orientation.signs 3 0x904140a1a081))).map Grid.toRows)
private def box17503_13_gram1804_run0 : Option (Grid 11) := box17503_13_gram1804_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1804_run0_eq : (box17503_13_gram1803_left.bind (run row17503Orientation.signs 3 0x904140a1a081)) = box17503_13_gram1804_run0 := by decide +kernel

private theorem box17503_13_gram1804_run : box17503_13_gram1803_left.bind (run row17503Orientation.signs 3 0x904140a1a081) = box17503_13_gram1804_run0 :=
  box17503_13_gram1804_run0_eq

private def box17503_13_gram1804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1804_run0 0 0 8 10 (-39324364909653) false).map Grid.toRows)
private def box17503_13_gram1804_left : Option (Grid 11) := box17503_13_gram1804_leftRows.map Grid.ofRows
private theorem box17503_13_gram1804_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1804_run0 0 0 8 10 (-39324364909653) false = box17503_13_gram1804_left := by decide +kernel

private def box17503_13_gram1804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1804_run0 0 0 8 10 (-39324364909653) true).map Grid.toRows)
private def box17503_13_gram1804_right : Option (Grid 11) := box17503_13_gram1804_rightRows.map Grid.ofRows
private theorem box17503_13_gram1804_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1804_run0 0 0 8 10 (-39324364909653) true = box17503_13_gram1804_right := by decide +kernel

private def box17503_13_gram1805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1804_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_13_gram1805_run0 : Option (Grid 11) := box17503_13_gram1805_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1805_run0_eq : (box17503_13_gram1804_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_13_gram1805_run0 := by decide +kernel

private theorem box17503_13_gram1805_run : box17503_13_gram1804_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_13_gram1805_run0 :=
  box17503_13_gram1805_run0_eq

private def box17503_13_gram1805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1805_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1805_left : Option (Grid 11) := box17503_13_gram1805_leftRows.map Grid.ofRows
private theorem box17503_13_gram1805_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1805_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1805_left := by decide +kernel

private def box17503_13_gram1805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1805_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1805_right : Option (Grid 11) := box17503_13_gram1805_rightRows.map Grid.ofRows
private theorem box17503_13_gram1805_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1805_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1805_right := by decide +kernel

private def box17503_13_gram1806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1805_left.bind (run row17503Orientation.signs 8 0xa84084104098905292a121a0a980a94095a8a28591a49052a98182a0a980a2859285905282a0a28592859084954393814381408182a0a285918484a082a0a28582a0a285918354a19381408182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1806_run0 : Option (Grid 11) := box17503_13_gram1806_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1806_run0_eq : (box17503_13_gram1805_left.bind (run row17503Orientation.signs 8 0xa84084104098905292a121a0a980a94095a8a28591a49052a98182a0a980a2859285905282a0a28592859084954393814381408182a0a285918484a082a0a28582a0a285918354a19381408182a053a851a850a89184918384a1a3819381a0818031)) = box17503_13_gram1806_run0 := by decide +kernel

private def box17503_13_gram1806_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1806_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a121a0a980a94095a8a28591a49052a98182a0a980a2859285905282a0a28592859084954393814381408182a0a285918484a082a0a28582a0a285918354a19381408182a053a851a8))).map Grid.toRows)
private def box17503_13_gram1806_run8 : Option (Grid 11) := box17503_13_gram1806_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1806_run8_eq : (box17503_13_gram1806_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a121a0a980a94095a8a28591a49052a98182a0a980a2859285905282a0a28592859084954393814381408182a0a285918484a082a0a28582a0a285918354a19381408182a053a851a8)) = box17503_13_gram1806_run8 := by decide +kernel

private def box17503_13_gram1806_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1806_run8.bind (run row17503Orientation.signs 8 0xa84084104098905292a121a0a980a94095a8a28591a49052a98182a0a980a2859285905282a0a28592859084954393814381408182a0a285918484a082a0a28582a0))).map Grid.toRows)
private def box17503_13_gram1806_run16 : Option (Grid 11) := box17503_13_gram1806_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1806_run16_eq : (box17503_13_gram1806_run8.bind (run row17503Orientation.signs 8 0xa84084104098905292a121a0a980a94095a8a28591a49052a98182a0a980a2859285905282a0a28592859084954393814381408182a0a285918484a082a0a28582a0)) = box17503_13_gram1806_run16 := by decide +kernel

private def box17503_13_gram1806_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1806_run16.bind (run row17503Orientation.signs 8 0xa84084104098905292a121a0a980a94095a8a28591a49052a98182a0a980a2859285905282a0a28592859084954393814381))).map Grid.toRows)
private def box17503_13_gram1806_run24 : Option (Grid 11) := box17503_13_gram1806_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1806_run24_eq : (box17503_13_gram1806_run16.bind (run row17503Orientation.signs 8 0xa84084104098905292a121a0a980a94095a8a28591a49052a98182a0a980a2859285905282a0a28592859084954393814381)) = box17503_13_gram1806_run24 := by decide +kernel

private def box17503_13_gram1806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1806_run24.bind (run row17503Orientation.signs 8 0xa84084104098905292a121a0a980a94095a8a28591a49052a98182a0a980a2859285))).map Grid.toRows)
private def box17503_13_gram1806_run32 : Option (Grid 11) := box17503_13_gram1806_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1806_run32_eq : (box17503_13_gram1806_run24.bind (run row17503Orientation.signs 8 0xa84084104098905292a121a0a980a94095a8a28591a49052a98182a0a980a2859285)) = box17503_13_gram1806_run32 := by decide +kernel

private def box17503_13_gram1806_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1806_run32.bind (run row17503Orientation.signs 8 0xa84084104098905292a121a0a980a94095a8))).map Grid.toRows)
private def box17503_13_gram1806_run40 : Option (Grid 11) := box17503_13_gram1806_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1806_run40_eq : (box17503_13_gram1806_run32.bind (run row17503Orientation.signs 8 0xa84084104098905292a121a0a980a94095a8)) = box17503_13_gram1806_run40 := by decide +kernel

private def box17503_13_gram1806_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1806_run40.bind (run row17503Orientation.signs 1 0xa840))).map Grid.toRows)
private def box17503_13_gram1806_run48 : Option (Grid 11) := box17503_13_gram1806_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1806_run48_eq : (box17503_13_gram1806_run40.bind (run row17503Orientation.signs 1 0xa840)) = box17503_13_gram1806_run48 := by decide +kernel

private theorem box17503_13_gram1806_run : box17503_13_gram1805_left.bind (run row17503Orientation.signs 49 0xa84084104098905292a121a0a980a94095a8a28591a49052a98182a0a980a2859285905282a0a28592859084954393814381408182a0a285918484a082a0a28582a0a285918354a19381408182a053a851a850a89184918384a1a3819381a0818031) = box17503_13_gram1806_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa84084104098905292a121a0a980a94095a8a28591a49052a98182a0a980a2859285905282a0a28592859084954393814381408182a0a285918484a082a0a28582a0a285918354a19381408182a053a851a850a89184918384a1a3819381a0818031 box17503_13_gram1806_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa84084104098905292a121a0a980a94095a8a28591a49052a98182a0a980a2859285905282a0a28592859084954393814381408182a0a285918484a082a0a28582a0a285918354a19381408182a053a851a8 box17503_13_gram1806_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa84084104098905292a121a0a980a94095a8a28591a49052a98182a0a980a2859285905282a0a28592859084954393814381408182a0a285918484a082a0a28582a0 box17503_13_gram1806_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa84084104098905292a121a0a980a94095a8a28591a49052a98182a0a980a2859285905282a0a28592859084954393814381 box17503_13_gram1806_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa84084104098905292a121a0a980a94095a8a28591a49052a98182a0a980a2859285 box17503_13_gram1806_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa84084104098905292a121a0a980a94095a8 box17503_13_gram1806_run40_eq (box17503_13_gram1806_run48_eq))))))

def box17503_13_gram1806 : Tree 11 := .close 49 0xa84084104098905292a121a0a980a94095a8a28591a49052a98182a0a980a2859285905282a0a28592859084954393814381408182a0a285918484a082a0a28582a0a285918354a19381408182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_13_gram1806_checked : box17503_13_gram1806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1805_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1806_run (by decide +kernel)

private def box17503_13_gram1807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1805_right.bind (run row17503Orientation.signs 8 0xa285918382a0a285938182a042a0a2859183938182a0a2859183938182a0918484a1a0818031))).map Grid.toRows)
private def box17503_13_gram1807_run0 : Option (Grid 11) := box17503_13_gram1807_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1807_run0_eq : (box17503_13_gram1805_right.bind (run row17503Orientation.signs 8 0xa285918382a0a285938182a042a0a2859183938182a0a2859183938182a0918484a1a0818031)) = box17503_13_gram1807_run0 := by decide +kernel

private def box17503_13_gram1807_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1807_run0.bind (run row17503Orientation.signs 8 0xa285918382a0a285938182a042a0a2859183938182a0))).map Grid.toRows)
private def box17503_13_gram1807_run8 : Option (Grid 11) := box17503_13_gram1807_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1807_run8_eq : (box17503_13_gram1807_run0.bind (run row17503Orientation.signs 8 0xa285918382a0a285938182a042a0a2859183938182a0)) = box17503_13_gram1807_run8 := by decide +kernel

private def box17503_13_gram1807_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1807_run8.bind (run row17503Orientation.signs 3 0xa285918382a0))).map Grid.toRows)
private def box17503_13_gram1807_run16 : Option (Grid 11) := box17503_13_gram1807_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1807_run16_eq : (box17503_13_gram1807_run8.bind (run row17503Orientation.signs 3 0xa285918382a0)) = box17503_13_gram1807_run16 := by decide +kernel

private theorem box17503_13_gram1807_run : box17503_13_gram1805_right.bind (run row17503Orientation.signs 19 0xa285918382a0a285938182a042a0a2859183938182a0a2859183938182a0918484a1a0818031) = box17503_13_gram1807_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa285918382a0a285938182a042a0a2859183938182a0a2859183938182a0918484a1a0818031 box17503_13_gram1807_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa285918382a0a285938182a042a0a2859183938182a0 box17503_13_gram1807_run8_eq (box17503_13_gram1807_run16_eq))

private def box17503_13_gram1807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1807_run16 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1807_left : Option (Grid 11) := box17503_13_gram1807_leftRows.map Grid.ofRows
private theorem box17503_13_gram1807_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1807_run16 0 0 1 10 (132157911031555) false = box17503_13_gram1807_left := by decide +kernel

private def box17503_13_gram1807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1807_run16 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1807_right : Option (Grid 11) := box17503_13_gram1807_rightRows.map Grid.ofRows
private theorem box17503_13_gram1807_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1807_run16 0 0 1 10 (132157911031555) true = box17503_13_gram1807_right := by decide +kernel

private def box17503_13_gram1808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1807_left.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a121a0324093a84298a2859285a943954354a1a9819381438182a053a851a850a8a285918484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_13_gram1808_run0 : Option (Grid 11) := box17503_13_gram1808_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1808_run0_eq : (box17503_13_gram1807_left.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a121a0324093a84298a2859285a943954354a1a9819381438182a053a851a850a8a285918484a140a1a381a08182a0)) = box17503_13_gram1808_run0 := by decide +kernel

private def box17503_13_gram1808_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1808_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a121a0324093a84298a2859285a943954354a1a9819381438182a053a851a8))).map Grid.toRows)
private def box17503_13_gram1808_run8 : Option (Grid 11) := box17503_13_gram1808_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1808_run8_eq : (box17503_13_gram1808_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a121a0324093a84298a2859285a943954354a1a9819381438182a053a851a8)) = box17503_13_gram1808_run8 := by decide +kernel

private def box17503_13_gram1808_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1808_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a121a0324093a84298a2859285a943))).map Grid.toRows)
private def box17503_13_gram1808_run16 : Option (Grid 11) := box17503_13_gram1808_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1808_run16_eq : (box17503_13_gram1808_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a121a0324093a84298a2859285a943)) = box17503_13_gram1808_run16 := by decide +kernel

private def box17503_13_gram1808_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1808_run16.bind (run row17503Orientation.signs 5 0x4210409821a442939052))).map Grid.toRows)
private def box17503_13_gram1808_run24 : Option (Grid 11) := box17503_13_gram1808_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1808_run24_eq : (box17503_13_gram1808_run16.bind (run row17503Orientation.signs 5 0x4210409821a442939052)) = box17503_13_gram1808_run24 := by decide +kernel

private theorem box17503_13_gram1808_run : box17503_13_gram1807_left.bind (run row17503Orientation.signs 29 0x4210409821a44293905242a121a0324093a84298a2859285a943954354a1a9819381438182a053a851a850a8a285918484a140a1a381a08182a0) = box17503_13_gram1808_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x4210409821a44293905242a121a0324093a84298a2859285a943954354a1a9819381438182a053a851a850a8a285918484a140a1a381a08182a0 box17503_13_gram1808_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x4210409821a44293905242a121a0324093a84298a2859285a943954354a1a9819381438182a053a851a8 box17503_13_gram1808_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x4210409821a44293905242a121a0324093a84298a2859285a943 box17503_13_gram1808_run16_eq (box17503_13_gram1808_run24_eq)))

def box17503_13_gram1808 : Tree 11 := .close 29 0x4210409821a44293905242a121a0324093a84298a2859285a943954354a1a9819381438182a053a851a850a8a285918484a140a1a381a08182a0
private theorem box17503_13_gram1808_checked : box17503_13_gram1808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1807_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1808_run (by decide +kernel)

private def box17503_13_gram1809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1807_right.bind (run row17503Orientation.signs 8 0x4098809490529285954354a1438182a093a853a851a850a8a28584a140a1a381a081a94182a0))).map Grid.toRows)
private def box17503_13_gram1809_run0 : Option (Grid 11) := box17503_13_gram1809_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1809_run0_eq : (box17503_13_gram1807_right.bind (run row17503Orientation.signs 8 0x4098809490529285954354a1438182a093a853a851a850a8a28584a140a1a381a081a94182a0)) = box17503_13_gram1809_run0 := by decide +kernel

private def box17503_13_gram1809_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1809_run0.bind (run row17503Orientation.signs 8 0x4098809490529285954354a1438182a093a853a851a8))).map Grid.toRows)
private def box17503_13_gram1809_run8 : Option (Grid 11) := box17503_13_gram1809_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1809_run8_eq : (box17503_13_gram1809_run0.bind (run row17503Orientation.signs 8 0x4098809490529285954354a1438182a093a853a851a8)) = box17503_13_gram1809_run8 := by decide +kernel

private def box17503_13_gram1809_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1809_run8.bind (run row17503Orientation.signs 3 0x409880949052))).map Grid.toRows)
private def box17503_13_gram1809_run16 : Option (Grid 11) := box17503_13_gram1809_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1809_run16_eq : (box17503_13_gram1809_run8.bind (run row17503Orientation.signs 3 0x409880949052)) = box17503_13_gram1809_run16 := by decide +kernel

private theorem box17503_13_gram1809_run : box17503_13_gram1807_right.bind (run row17503Orientation.signs 19 0x4098809490529285954354a1438182a093a853a851a850a8a28584a140a1a381a081a94182a0) = box17503_13_gram1809_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x4098809490529285954354a1438182a093a853a851a850a8a28584a140a1a381a081a94182a0 box17503_13_gram1809_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x4098809490529285954354a1438182a093a853a851a8 box17503_13_gram1809_run8_eq (box17503_13_gram1809_run16_eq))

def box17503_13_gram1809 : Tree 11 := .close 19 0x4098809490529285954354a1438182a093a853a851a850a8a28584a140a1a381a081a94182a0
private theorem box17503_13_gram1809_checked : box17503_13_gram1809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1807_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1809_run (by decide +kernel)

def box17503_13_gram1807 : Tree 11 := .split 19 0xa285918382a0a285938182a042a0a2859183938182a0a2859183938182a0918484a1a0818031 1 10 (132157911031555) box17503_13_gram1808 box17503_13_gram1809
private theorem box17503_13_gram1807_checked : box17503_13_gram1807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1805_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1807_run box17503_13_gram1807_left_eq box17503_13_gram1807_right_eq box17503_13_gram1808_checked box17503_13_gram1809_checked

def box17503_13_gram1805 : Tree 11 := .split 2 0xa25151a8 1 8 (164169362333132) box17503_13_gram1806 box17503_13_gram1807
private theorem box17503_13_gram1805_checked : box17503_13_gram1805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1804_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1805_run box17503_13_gram1805_left_eq box17503_13_gram1805_right_eq box17503_13_gram1806_checked box17503_13_gram1807_checked

private def box17503_13_gram1810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1804_right.bind (run row17503Orientation.signs 2 0x54a151a8))).map Grid.toRows)
private def box17503_13_gram1810_run0 : Option (Grid 11) := box17503_13_gram1810_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1810_run0_eq : (box17503_13_gram1804_right.bind (run row17503Orientation.signs 2 0x54a151a8)) = box17503_13_gram1810_run0 := by decide +kernel

private theorem box17503_13_gram1810_run : box17503_13_gram1804_right.bind (run row17503Orientation.signs 2 0x54a151a8) = box17503_13_gram1810_run0 :=
  box17503_13_gram1810_run0_eq

private def box17503_13_gram1810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1810_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1810_left : Option (Grid 11) := box17503_13_gram1810_leftRows.map Grid.ofRows
private theorem box17503_13_gram1810_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1810_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1810_left := by decide +kernel

private def box17503_13_gram1810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1810_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1810_right : Option (Grid 11) := box17503_13_gram1810_rightRows.map Grid.ofRows
private theorem box17503_13_gram1810_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1810_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1810_right := by decide +kernel

private def box17503_13_gram1811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1810_left.bind (run row17503Orientation.signs 8 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285918491839381438184a082a0a28591839381408184a082a0a28582a0a28582a0a28591849183408184a082a070a887a175a174a154a1938140817451a25175a853a851a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1811_run0 : Option (Grid 11) := box17503_13_gram1811_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1811_run0_eq : (box17503_13_gram1810_left.bind (run row17503Orientation.signs 8 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285918491839381438184a082a0a28591839381408184a082a0a28582a0a28582a0a28591849183408184a082a070a887a175a174a154a1938140817451a25175a853a851a8918487a384a1a381a0818031)) = box17503_13_gram1811_run0 := by decide +kernel

private def box17503_13_gram1811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1811_run0.bind (run row17503Orientation.signs 8 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285918491839381438184a082a0a28591839381408184a082a0a28582a0a28582a0a28591849183408184a082a070a887a175a174a154a1938140817451a25175a8))).map Grid.toRows)
private def box17503_13_gram1811_run8 : Option (Grid 11) := box17503_13_gram1811_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1811_run8_eq : (box17503_13_gram1811_run0.bind (run row17503Orientation.signs 8 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285918491839381438184a082a0a28591839381408184a082a0a28582a0a28582a0a28591849183408184a082a070a887a175a174a154a1938140817451a25175a8)) = box17503_13_gram1811_run8 := by decide +kernel

private def box17503_13_gram1811_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1811_run8.bind (run row17503Orientation.signs 8 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285918491839381438184a082a0a28591839381408184a082a0a28582a0a28582a0a28591849183408184a082a070a887a1))).map Grid.toRows)
private def box17503_13_gram1811_run16 : Option (Grid 11) := box17503_13_gram1811_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1811_run16_eq : (box17503_13_gram1811_run8.bind (run row17503Orientation.signs 8 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285918491839381438184a082a0a28591839381408184a082a0a28582a0a28582a0a28591849183408184a082a070a887a1)) = box17503_13_gram1811_run16 := by decide +kernel

private def box17503_13_gram1811_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1811_run16.bind (run row17503Orientation.signs 8 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285918491839381438184a082a0a28591839381408184a082a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram1811_run24 : Option (Grid 11) := box17503_13_gram1811_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1811_run24_eq : (box17503_13_gram1811_run16.bind (run row17503Orientation.signs 8 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285918491839381438184a082a0a28591839381408184a082a0a28582a0a28582a0)) = box17503_13_gram1811_run24 := by decide +kernel

private def box17503_13_gram1811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1811_run24.bind (run row17503Orientation.signs 8 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285918491839381438184a082a0a2859183))).map Grid.toRows)
private def box17503_13_gram1811_run32 : Option (Grid 11) := box17503_13_gram1811_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1811_run32_eq : (box17503_13_gram1811_run24.bind (run row17503Orientation.signs 8 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285918491839381438184a082a0a2859183)) = box17503_13_gram1811_run32 := by decide +kernel

private def box17503_13_gram1811_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1811_run32.bind (run row17503Orientation.signs 8 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285))).map Grid.toRows)
private def box17503_13_gram1811_run40 : Option (Grid 11) := box17503_13_gram1811_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1811_run40_eq : (box17503_13_gram1811_run32.bind (run row17503Orientation.signs 8 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285)) = box17503_13_gram1811_run40 := by decide +kernel

private def box17503_13_gram1811_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1811_run40.bind (run row17503Orientation.signs 8 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285))).map Grid.toRows)
private def box17503_13_gram1811_run48 : Option (Grid 11) := box17503_13_gram1811_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1811_run48_eq : (box17503_13_gram1811_run40.bind (run row17503Orientation.signs 8 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285)) = box17503_13_gram1811_run48 := by decide +kernel

private def box17503_13_gram1811_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1811_run48.bind (run row17503Orientation.signs 8 0xa285928560729062725182a021307296a2859285607282a0))).map Grid.toRows)
private def box17503_13_gram1811_run56 : Option (Grid 11) := box17503_13_gram1811_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1811_run56_eq : (box17503_13_gram1811_run48.bind (run row17503Orientation.signs 8 0xa285928560729062725182a021307296a2859285607282a0)) = box17503_13_gram1811_run56 := by decide +kernel

private def box17503_13_gram1811_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1811_run56.bind (run row17503Orientation.signs 4 0xa285928560729062))).map Grid.toRows)
private def box17503_13_gram1811_run64 : Option (Grid 11) := box17503_13_gram1811_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1811_run64_eq : (box17503_13_gram1811_run56.bind (run row17503Orientation.signs 4 0xa285928560729062)) = box17503_13_gram1811_run64 := by decide +kernel

private theorem box17503_13_gram1811_run : box17503_13_gram1810_left.bind (run row17503Orientation.signs 68 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285918491839381438184a082a0a28591839381408184a082a0a28582a0a28582a0a28591849183408184a082a070a887a175a174a154a1938140817451a25175a853a851a8918487a384a1a381a0818031) = box17503_13_gram1811_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285918491839381438184a082a0a28591839381408184a082a0a28582a0a28582a0a28591849183408184a082a070a887a175a174a154a1938140817451a25175a853a851a8918487a384a1a381a0818031 box17503_13_gram1811_run0_eq (run_from_eq row17503Orientation.signs 8 52 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285918491839381438184a082a0a28591839381408184a082a0a28582a0a28582a0a28591849183408184a082a070a887a175a174a154a1938140817451a25175a8 box17503_13_gram1811_run8_eq (run_from_eq row17503Orientation.signs 8 44 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285918491839381438184a082a0a28591839381408184a082a0a28582a0a28582a0a28591849183408184a082a070a887a1 box17503_13_gram1811_run16_eq (run_from_eq row17503Orientation.signs 8 36 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285918491839381438184a082a0a28591839381408184a082a0a28582a0a28582a0 box17503_13_gram1811_run24_eq (run_from_eq row17503Orientation.signs 8 28 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285918491839381438184a082a0a2859183 box17503_13_gram1811_run32_eq (run_from_eq row17503Orientation.signs 8 20 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285 box17503_13_gram1811_run40_eq (run_from_eq row17503Orientation.signs 8 12 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285 box17503_13_gram1811_run48_eq (run_from_eq row17503Orientation.signs 8 4 0xa285928560729062725182a021307296a2859285607282a0 box17503_13_gram1811_run56_eq (box17503_13_gram1811_run64_eq))))))))

private def box17503_13_gram1811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1811_run64 0 0 8 10 (-33135461834859) false).map Grid.toRows)
private def box17503_13_gram1811_left : Option (Grid 11) := box17503_13_gram1811_leftRows.map Grid.ofRows
private theorem box17503_13_gram1811_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1811_run64 0 0 8 10 (-33135461834859) false = box17503_13_gram1811_left := by decide +kernel

private def box17503_13_gram1811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1811_run64 0 0 8 10 (-33135461834859) true).map Grid.toRows)
private def box17503_13_gram1811_right : Option (Grid 11) := box17503_13_gram1811_rightRows.map Grid.ofRows
private theorem box17503_13_gram1811_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1811_run64 0 0 8 10 (-33135461834859) true = box17503_13_gram1811_right := by decide +kernel

private def box17503_13_gram1812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1811_left.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a9807296a285928595439762905254a1725182a021a095a875a893a853a892a851a850a8a28592859543a981a3814381a08184a0a980))).map Grid.toRows)
private def box17503_13_gram1812_run0 : Option (Grid 11) := box17503_13_gram1812_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1812_run0_eq : (box17503_13_gram1811_left.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a9807296a285928595439762905254a1725182a021a095a875a893a853a892a851a850a8a28592859543a981a3814381a08184a0a980)) = box17503_13_gram1812_run0 := by decide +kernel

private def box17503_13_gram1812_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1812_run0.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a9807296a285928595439762905254a1725182a021a095a875a893a853a892a851a850a8a285))).map Grid.toRows)
private def box17503_13_gram1812_run8 : Option (Grid 11) := box17503_13_gram1812_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1812_run8_eq : (box17503_13_gram1812_run0.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a9807296a285928595439762905254a1725182a021a095a875a893a853a892a851a850a8a285)) = box17503_13_gram1812_run8 := by decide +kernel

private def box17503_13_gram1812_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1812_run8.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a9807296a285928595439762905254a1725182a021a0))).map Grid.toRows)
private def box17503_13_gram1812_run16 : Option (Grid 11) := box17503_13_gram1812_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1812_run16_eq : (box17503_13_gram1812_run8.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a9807296a285928595439762905254a1725182a021a0)) = box17503_13_gram1812_run16 := by decide +kernel

private def box17503_13_gram1812_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1812_run16.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a9807296a285))).map Grid.toRows)
private def box17503_13_gram1812_run24 : Option (Grid 11) := box17503_13_gram1812_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1812_run24_eq : (box17503_13_gram1812_run16.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a9807296a285)) = box17503_13_gram1812_run24 := by decide +kernel

private def box17503_13_gram1812_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1812_run24.bind (run row17503Orientation.signs 3 0x219772969276))).map Grid.toRows)
private def box17503_13_gram1812_run32 : Option (Grid 11) := box17503_13_gram1812_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1812_run32_eq : (box17503_13_gram1812_run24.bind (run row17503Orientation.signs 3 0x219772969276)) = box17503_13_gram1812_run32 := by decide +kernel

private theorem box17503_13_gram1812_run : box17503_13_gram1811_left.bind (run row17503Orientation.signs 35 0x21977296927697a491a49762725121a0a9807296a285928595439762905254a1725182a021a095a875a893a853a892a851a850a8a28592859543a981a3814381a08184a0a980) = box17503_13_gram1812_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21977296927697a491a49762725121a0a9807296a285928595439762905254a1725182a021a095a875a893a853a892a851a850a8a28592859543a981a3814381a08184a0a980 box17503_13_gram1812_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21977296927697a491a49762725121a0a9807296a285928595439762905254a1725182a021a095a875a893a853a892a851a850a8a285 box17503_13_gram1812_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21977296927697a491a49762725121a0a9807296a285928595439762905254a1725182a021a0 box17503_13_gram1812_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21977296927697a491a49762725121a0a9807296a285 box17503_13_gram1812_run24_eq (box17503_13_gram1812_run32_eq))))

def box17503_13_gram1812 : Tree 11 := .close 35 0x21977296927697a491a49762725121a0a9807296a285928595439762905254a1725182a021a095a875a893a853a892a851a850a8a28592859543a981a3814381a08184a0a980
private theorem box17503_13_gram1812_checked : box17503_13_gram1812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1811_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1812_run (by decide +kernel)

private def box17503_13_gram1813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1811_right.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240213093a8429832a772969276a285928597a491a491839543976254a1a981938143814081725184a082a0a980213075a832a851a87296a285928591849543906287a184a1a3814381a081408184a082a0))).map Grid.toRows)
private def box17503_13_gram1813_run0 : Option (Grid 11) := box17503_13_gram1813_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1813_run0_eq : (box17503_13_gram1811_right.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240213093a8429832a772969276a285928597a491a491839543976254a1a981938143814081725184a082a0a980213075a832a851a87296a285928591849543906287a184a1a3814381a081408184a082a0)) = box17503_13_gram1813_run0 := by decide +kernel

private def box17503_13_gram1813_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1813_run0.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240213093a8429832a772969276a285928597a491a491839543976254a1a981938143814081725184a082a0a980213075a832a851a87296a2859285918495439062))).map Grid.toRows)
private def box17503_13_gram1813_run8 : Option (Grid 11) := box17503_13_gram1813_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1813_run8_eq : (box17503_13_gram1813_run0.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240213093a8429832a772969276a285928597a491a491839543976254a1a981938143814081725184a082a0a980213075a832a851a87296a2859285918495439062)) = box17503_13_gram1813_run8 := by decide +kernel

private def box17503_13_gram1813_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1813_run8.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240213093a8429832a772969276a285928597a491a491839543976254a1a981938143814081725184a082a0a980213075a8))).map Grid.toRows)
private def box17503_13_gram1813_run16 : Option (Grid 11) := box17503_13_gram1813_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1813_run16_eq : (box17503_13_gram1813_run8.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240213093a8429832a772969276a285928597a491a491839543976254a1a981938143814081725184a082a0a980213075a8)) = box17503_13_gram1813_run16 := by decide +kernel

private def box17503_13_gram1813_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1813_run16.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240213093a8429832a772969276a285928597a491a491839543976254a1a9819381))).map Grid.toRows)
private def box17503_13_gram1813_run24 : Option (Grid 11) := box17503_13_gram1813_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1813_run24_eq : (box17503_13_gram1813_run16.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240213093a8429832a772969276a285928597a491a491839543976254a1a9819381)) = box17503_13_gram1813_run24 := by decide +kernel

private def box17503_13_gram1813_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1813_run24.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240213093a8429832a772969276a2859285))).map Grid.toRows)
private def box17503_13_gram1813_run32 : Option (Grid 11) := box17503_13_gram1813_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1813_run32_eq : (box17503_13_gram1813_run24.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240213093a8429832a772969276a2859285)) = box17503_13_gram1813_run32 := by decide +kernel

private def box17503_13_gram1813_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1813_run32.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240))).map Grid.toRows)
private def box17503_13_gram1813_run40 : Option (Grid 11) := box17503_13_gram1813_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1813_run40_eq : (box17503_13_gram1813_run32.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240)) = box17503_13_gram1813_run40 := by decide +kernel

private def box17503_13_gram1813_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1813_run40.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28521a442939762))).map Grid.toRows)
private def box17503_13_gram1813_run48 : Option (Grid 11) := box17503_13_gram1813_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1813_run48_eq : (box17503_13_gram1813_run40.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28521a442939762)) = box17503_13_gram1813_run48 := by decide +kernel

private theorem box17503_13_gram1813_run : box17503_13_gram1811_right.bind (run row17503Orientation.signs 56 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240213093a8429832a772969276a285928597a491a491839543976254a1a981938143814081725184a082a0a980213075a832a851a87296a285928591849543906287a184a1a3814381a081408184a082a0) = box17503_13_gram1813_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240213093a8429832a772969276a285928597a491a491839543976254a1a981938143814081725184a082a0a980213075a832a851a87296a285928591849543906287a184a1a3814381a081408184a082a0 box17503_13_gram1813_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240213093a8429832a772969276a285928597a491a491839543976254a1a981938143814081725184a082a0a980213075a832a851a87296a2859285918495439062 box17503_13_gram1813_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240213093a8429832a772969276a285928597a491a491839543976254a1a981938143814081725184a082a0a980213075a8 box17503_13_gram1813_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240213093a8429832a772969276a285928597a491a491839543976254a1a9819381 box17503_13_gram1813_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240213093a8429832a772969276a2859285 box17503_13_gram1813_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240 box17503_13_gram1813_run40_eq (box17503_13_gram1813_run48_eq))))))

def box17503_13_gram1813 : Tree 11 := .close 56 0x21a7a28772969276a28521a4429397629381438172519231972184a082a03240213093a8429832a772969276a285928597a491a491839543976254a1a981938143814081725184a082a0a980213075a832a851a87296a285928591849543906287a184a1a3814381a081408184a082a0
private theorem box17503_13_gram1813_checked : box17503_13_gram1813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1811_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1813_run (by decide +kernel)

def box17503_13_gram1811 : Tree 11 := .split 68 0xa285928560729062725182a021307296a2859285607282a0324042987296a285928582a042a0a285328582a0a28595439781938182a0a285918491839381438184a082a0a28591839381408184a082a0a28582a0a28582a0a28591849183408184a082a070a887a175a174a154a1938140817451a25175a853a851a8918487a384a1a381a0818031 8 10 (-33135461834859) box17503_13_gram1812 box17503_13_gram1813
private theorem box17503_13_gram1811_checked : box17503_13_gram1811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1810_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1811_run box17503_13_gram1811_left_eq box17503_13_gram1811_right_eq box17503_13_gram1812_checked box17503_13_gram1813_checked

private def box17503_13_gram1814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1810_right.bind (run row17503Orientation.signs 8 0x918393a8a94182a0918374a193817451a25175a851a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1814_run0 : Option (Grid 11) := box17503_13_gram1814_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1814_run0_eq : (box17503_13_gram1810_right.bind (run row17503Orientation.signs 8 0x918393a8a94182a0918374a193817451a25175a851a8918487a384a1a381a0818031)) = box17503_13_gram1814_run0 := by decide +kernel

private def box17503_13_gram1814_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1814_run0.bind (run row17503Orientation.signs 8 0x918393a8a94182a0918374a193817451a251))).map Grid.toRows)
private def box17503_13_gram1814_run8 : Option (Grid 11) := box17503_13_gram1814_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1814_run8_eq : (box17503_13_gram1814_run0.bind (run row17503Orientation.signs 8 0x918393a8a94182a0918374a193817451a251)) = box17503_13_gram1814_run8 := by decide +kernel

private def box17503_13_gram1814_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1814_run8.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_13_gram1814_run16 : Option (Grid 11) := box17503_13_gram1814_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1814_run16_eq : (box17503_13_gram1814_run8.bind (run row17503Orientation.signs 1 0x9183)) = box17503_13_gram1814_run16 := by decide +kernel

private theorem box17503_13_gram1814_run : box17503_13_gram1810_right.bind (run row17503Orientation.signs 17 0x918393a8a94182a0918374a193817451a25175a851a8918487a384a1a381a0818031) = box17503_13_gram1814_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x918393a8a94182a0918374a193817451a25175a851a8918487a384a1a381a0818031 box17503_13_gram1814_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x918393a8a94182a0918374a193817451a251 box17503_13_gram1814_run8_eq (box17503_13_gram1814_run16_eq))

private def box17503_13_gram1814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1814_run16 0 0 8 10 (-33135461834859) false).map Grid.toRows)
private def box17503_13_gram1814_left : Option (Grid 11) := box17503_13_gram1814_leftRows.map Grid.ofRows
private theorem box17503_13_gram1814_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1814_run16 0 0 8 10 (-33135461834859) false = box17503_13_gram1814_left := by decide +kernel

private def box17503_13_gram1814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1814_run16 0 0 8 10 (-33135461834859) true).map Grid.toRows)
private def box17503_13_gram1814_right : Option (Grid 11) := box17503_13_gram1814_rightRows.map Grid.ofRows
private theorem box17503_13_gram1814_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1814_run16 0 0 8 10 (-33135461834859) true = box17503_13_gram1814_right := by decide +kernel

private def box17503_13_gram1815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1814_left.bind (run row17503Orientation.signs 8 0x21a921a7a28772969276928597a491a4725121a0a980a940a285905282a0a2859285954382a093a890a8a285a94182a0a285918375a154a14381408182a095a893a853a851a850a8a285918487a384a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1815_run0 : Option (Grid 11) := box17503_13_gram1815_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1815_run0_eq : (box17503_13_gram1814_left.bind (run row17503Orientation.signs 8 0x21a921a7a28772969276928597a491a4725121a0a980a940a285905282a0a2859285954382a093a890a8a285a94182a0a285918375a154a14381408182a095a893a853a851a850a8a285918487a384a1a381a081a941)) = box17503_13_gram1815_run0 := by decide +kernel

private def box17503_13_gram1815_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1815_run0.bind (run row17503Orientation.signs 8 0x21a921a7a28772969276928597a491a4725121a0a980a940a285905282a0a2859285954382a093a890a8a285a94182a0a285918375a154a14381408182a095a893a853a851a8))).map Grid.toRows)
private def box17503_13_gram1815_run8 : Option (Grid 11) := box17503_13_gram1815_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1815_run8_eq : (box17503_13_gram1815_run0.bind (run row17503Orientation.signs 8 0x21a921a7a28772969276928597a491a4725121a0a980a940a285905282a0a2859285954382a093a890a8a285a94182a0a285918375a154a14381408182a095a893a853a851a8)) = box17503_13_gram1815_run8 := by decide +kernel

private def box17503_13_gram1815_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1815_run8.bind (run row17503Orientation.signs 8 0x21a921a7a28772969276928597a491a4725121a0a980a940a285905282a0a2859285954382a093a890a8a285a94182a0a285918375a1))).map Grid.toRows)
private def box17503_13_gram1815_run16 : Option (Grid 11) := box17503_13_gram1815_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1815_run16_eq : (box17503_13_gram1815_run8.bind (run row17503Orientation.signs 8 0x21a921a7a28772969276928597a491a4725121a0a980a940a285905282a0a2859285954382a093a890a8a285a94182a0a285918375a1)) = box17503_13_gram1815_run16 := by decide +kernel

private def box17503_13_gram1815_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1815_run16.bind (run row17503Orientation.signs 8 0x21a921a7a28772969276928597a491a4725121a0a980a940a285905282a0a2859285954382a0))).map Grid.toRows)
private def box17503_13_gram1815_run24 : Option (Grid 11) := box17503_13_gram1815_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1815_run24_eq : (box17503_13_gram1815_run16.bind (run row17503Orientation.signs 8 0x21a921a7a28772969276928597a491a4725121a0a980a940a285905282a0a2859285954382a0)) = box17503_13_gram1815_run24 := by decide +kernel

private def box17503_13_gram1815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1815_run24.bind (run row17503Orientation.signs 8 0x21a921a7a28772969276928597a491a4725121a0a980))).map Grid.toRows)
private def box17503_13_gram1815_run32 : Option (Grid 11) := box17503_13_gram1815_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1815_run32_eq : (box17503_13_gram1815_run24.bind (run row17503Orientation.signs 8 0x21a921a7a28772969276928597a491a4725121a0a980)) = box17503_13_gram1815_run32 := by decide +kernel

private def box17503_13_gram1815_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1815_run32.bind (run row17503Orientation.signs 3 0x21a921a7a287))).map Grid.toRows)
private def box17503_13_gram1815_run40 : Option (Grid 11) := box17503_13_gram1815_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1815_run40_eq : (box17503_13_gram1815_run32.bind (run row17503Orientation.signs 3 0x21a921a7a287)) = box17503_13_gram1815_run40 := by decide +kernel

private theorem box17503_13_gram1815_run : box17503_13_gram1814_left.bind (run row17503Orientation.signs 43 0x21a921a7a28772969276928597a491a4725121a0a980a940a285905282a0a2859285954382a093a890a8a285a94182a0a285918375a154a14381408182a095a893a853a851a850a8a285918487a384a1a381a081a941) = box17503_13_gram1815_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x21a921a7a28772969276928597a491a4725121a0a980a940a285905282a0a2859285954382a093a890a8a285a94182a0a285918375a154a14381408182a095a893a853a851a850a8a285918487a384a1a381a081a941 box17503_13_gram1815_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x21a921a7a28772969276928597a491a4725121a0a980a940a285905282a0a2859285954382a093a890a8a285a94182a0a285918375a154a14381408182a095a893a853a851a8 box17503_13_gram1815_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x21a921a7a28772969276928597a491a4725121a0a980a940a285905282a0a2859285954382a093a890a8a285a94182a0a285918375a1 box17503_13_gram1815_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x21a921a7a28772969276928597a491a4725121a0a980a940a285905282a0a2859285954382a0 box17503_13_gram1815_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x21a921a7a28772969276928597a491a4725121a0a980 box17503_13_gram1815_run32_eq (box17503_13_gram1815_run40_eq)))))

def box17503_13_gram1815 : Tree 11 := .close 43 0x21a921a7a28772969276928597a491a4725121a0a980a940a285905282a0a2859285954382a093a890a8a285a94182a0a285918375a154a14381408182a095a893a853a851a850a8a285918487a384a1a381a081a941
private theorem box17503_13_gram1815_checked : box17503_13_gram1815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1814_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1815_run (by decide +kernel)

private def box17503_13_gram1816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1814_right.bind (run row17503Orientation.signs 8 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a2859183905282a093a892a8a285a94182a0a2859285918382a093a8a285a94182a0a285918382a093a8a285a94182a09183954375a154a14381a251215095a875a893a853a851a850a8a285918484a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1816_run0 : Option (Grid 11) := box17503_13_gram1816_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1816_run0_eq : (box17503_13_gram1814_right.bind (run row17503Orientation.signs 8 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a2859183905282a093a892a8a285a94182a0a2859285918382a093a8a285a94182a0a285918382a093a8a285a94182a09183954375a154a14381a251215095a875a893a853a851a850a8a285918484a1a381a081a941)) = box17503_13_gram1816_run0 := by decide +kernel

private def box17503_13_gram1816_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1816_run0.bind (run row17503Orientation.signs 8 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a2859183905282a093a892a8a285a94182a0a2859285918382a093a8a285a94182a0a285918382a093a8a285a94182a09183954375a154a14381a251215095a875a893a853a8))).map Grid.toRows)
private def box17503_13_gram1816_run8 : Option (Grid 11) := box17503_13_gram1816_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1816_run8_eq : (box17503_13_gram1816_run0.bind (run row17503Orientation.signs 8 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a2859183905282a093a892a8a285a94182a0a2859285918382a093a8a285a94182a0a285918382a093a8a285a94182a09183954375a154a14381a251215095a875a893a853a8)) = box17503_13_gram1816_run8 := by decide +kernel

private def box17503_13_gram1816_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1816_run8.bind (run row17503Orientation.signs 8 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a2859183905282a093a892a8a285a94182a0a2859285918382a093a8a285a94182a0a285918382a093a8a285a94182a09183954375a1))).map Grid.toRows)
private def box17503_13_gram1816_run16 : Option (Grid 11) := box17503_13_gram1816_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1816_run16_eq : (box17503_13_gram1816_run8.bind (run row17503Orientation.signs 8 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a2859183905282a093a892a8a285a94182a0a2859285918382a093a8a285a94182a0a285918382a093a8a285a94182a09183954375a1)) = box17503_13_gram1816_run16 := by decide +kernel

private def box17503_13_gram1816_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1816_run16.bind (run row17503Orientation.signs 8 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a2859183905282a093a892a8a285a94182a0a2859285918382a093a8a285a94182a0a2859183))).map Grid.toRows)
private def box17503_13_gram1816_run24 : Option (Grid 11) := box17503_13_gram1816_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1816_run24_eq : (box17503_13_gram1816_run16.bind (run row17503Orientation.signs 8 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a2859183905282a093a892a8a285a94182a0a2859285918382a093a8a285a94182a0a2859183)) = box17503_13_gram1816_run24 := by decide +kernel

private def box17503_13_gram1816_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1816_run24.bind (run row17503Orientation.signs 8 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a2859183905282a093a892a8a285a94182a0a2859285))).map Grid.toRows)
private def box17503_13_gram1816_run32 : Option (Grid 11) := box17503_13_gram1816_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1816_run32_eq : (box17503_13_gram1816_run24.bind (run row17503Orientation.signs 8 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a2859183905282a093a892a8a285a94182a0a2859285)) = box17503_13_gram1816_run32 := by decide +kernel

private def box17503_13_gram1816_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1816_run32.bind (run row17503Orientation.signs 8 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a28591839052))).map Grid.toRows)
private def box17503_13_gram1816_run40 : Option (Grid 11) := box17503_13_gram1816_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1816_run40_eq : (box17503_13_gram1816_run32.bind (run row17503Orientation.signs 8 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a28591839052)) = box17503_13_gram1816_run40 := by decide +kernel

private def box17503_13_gram1816_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1816_run40.bind (run row17503Orientation.signs 8 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a285))).map Grid.toRows)
private def box17503_13_gram1816_run48 : Option (Grid 11) := box17503_13_gram1816_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1816_run48_eq : (box17503_13_gram1816_run40.bind (run row17503Orientation.signs 8 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a285)) = box17503_13_gram1816_run48 := by decide +kernel

private def box17503_13_gram1816_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1816_run48.bind (run row17503Orientation.signs 8 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a8))).map Grid.toRows)
private def box17503_13_gram1816_run56 : Option (Grid 11) := box17503_13_gram1816_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1816_run56_eq : (box17503_13_gram1816_run48.bind (run row17503Orientation.signs 8 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a8)) = box17503_13_gram1816_run56 := by decide +kernel

private def box17503_13_gram1816_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1816_run56.bind (run row17503Orientation.signs 8 0x95a893a892a8729697a491a491839052a941a98095a893a892a8))).map Grid.toRows)
private def box17503_13_gram1816_run64 : Option (Grid 11) := box17503_13_gram1816_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1816_run64_eq : (box17503_13_gram1816_run56.bind (run row17503Orientation.signs 8 0x95a893a892a8729697a491a491839052a941a98095a893a892a8)) = box17503_13_gram1816_run64 := by decide +kernel

private def box17503_13_gram1816_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1816_run64.bind (run row17503Orientation.signs 5 0x95a893a892a8729697a4))).map Grid.toRows)
private def box17503_13_gram1816_run72 : Option (Grid 11) := box17503_13_gram1816_run72Rows.map Grid.ofRows
private theorem box17503_13_gram1816_run72_eq : (box17503_13_gram1816_run64.bind (run row17503Orientation.signs 5 0x95a893a892a8729697a4)) = box17503_13_gram1816_run72 := by decide +kernel

private theorem box17503_13_gram1816_run : box17503_13_gram1814_right.bind (run row17503Orientation.signs 77 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a2859183905282a093a892a8a285a94182a0a2859285918382a093a8a285a94182a0a285918382a093a8a285a94182a09183954375a154a14381a251215095a875a893a853a851a850a8a285918484a1a381a081a941) = box17503_13_gram1816_run72 :=
  run_from_eq row17503Orientation.signs 8 69 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a2859183905282a093a892a8a285a94182a0a2859285918382a093a8a285a94182a0a285918382a093a8a285a94182a09183954375a154a14381a251215095a875a893a853a851a850a8a285918484a1a381a081a941 box17503_13_gram1816_run0_eq (run_from_eq row17503Orientation.signs 8 61 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a2859183905282a093a892a8a285a94182a0a2859285918382a093a8a285a94182a0a285918382a093a8a285a94182a09183954375a154a14381a251215095a875a893a853a8 box17503_13_gram1816_run8_eq (run_from_eq row17503Orientation.signs 8 53 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a2859183905282a093a892a8a285a94182a0a2859285918382a093a8a285a94182a0a285918382a093a8a285a94182a09183954375a1 box17503_13_gram1816_run16_eq (run_from_eq row17503Orientation.signs 8 45 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a2859183905282a093a892a8a285a94182a0a2859285918382a093a8a285a94182a0a2859183 box17503_13_gram1816_run24_eq (run_from_eq row17503Orientation.signs 8 37 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a2859183905282a093a892a8a285a94182a0a2859285 box17503_13_gram1816_run32_eq (run_from_eq row17503Orientation.signs 8 29 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a28591839052 box17503_13_gram1816_run40_eq (run_from_eq row17503Orientation.signs 8 21 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a285 box17503_13_gram1816_run48_eq (run_from_eq row17503Orientation.signs 8 13 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a8 box17503_13_gram1816_run56_eq (run_from_eq row17503Orientation.signs 8 5 0x95a893a892a8729697a491a491839052a941a98095a893a892a8 box17503_13_gram1816_run64_eq (box17503_13_gram1816_run72_eq)))))))))

private def box17503_13_gram1816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1816_run72 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1816_left : Option (Grid 11) := box17503_13_gram1816_leftRows.map Grid.ofRows
private theorem box17503_13_gram1816_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1816_run72 0 0 1 10 (132157911031555) false = box17503_13_gram1816_left := by decide +kernel

private def box17503_13_gram1816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1816_run72 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1816_right : Option (Grid 11) := box17503_13_gram1816_rightRows.map Grid.ofRows
private theorem box17503_13_gram1816_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1816_run72 0 0 1 10 (132157911031555) true = box17503_13_gram1816_right := by decide +kernel

private def box17503_13_gram1817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1816_left.bind (run row17503Orientation.signs 8 0x9521958021a992a851a882a721a7a28772969276a285728597a491a49183954350929762905287a175a174a154a17251a941903182a021a0a980))).map Grid.toRows)
private def box17503_13_gram1817_run0 : Option (Grid 11) := box17503_13_gram1817_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1817_run0_eq : (box17503_13_gram1816_left.bind (run row17503Orientation.signs 8 0x9521958021a992a851a882a721a7a28772969276a285728597a491a49183954350929762905287a175a174a154a17251a941903182a021a0a980)) = box17503_13_gram1817_run0 := by decide +kernel

private def box17503_13_gram1817_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1817_run0.bind (run row17503Orientation.signs 8 0x9521958021a992a851a882a721a7a28772969276a285728597a491a49183954350929762905287a175a1))).map Grid.toRows)
private def box17503_13_gram1817_run8 : Option (Grid 11) := box17503_13_gram1817_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1817_run8_eq : (box17503_13_gram1817_run0.bind (run row17503Orientation.signs 8 0x9521958021a992a851a882a721a7a28772969276a285728597a491a49183954350929762905287a175a1)) = box17503_13_gram1817_run8 := by decide +kernel

private def box17503_13_gram1817_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1817_run8.bind (run row17503Orientation.signs 8 0x9521958021a992a851a882a721a7a28772969276a285728597a4))).map Grid.toRows)
private def box17503_13_gram1817_run16 : Option (Grid 11) := box17503_13_gram1817_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1817_run16_eq : (box17503_13_gram1817_run8.bind (run row17503Orientation.signs 8 0x9521958021a992a851a882a721a7a28772969276a285728597a4)) = box17503_13_gram1817_run16 := by decide +kernel

private def box17503_13_gram1817_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1817_run16.bind (run row17503Orientation.signs 5 0x9521958021a992a851a8))).map Grid.toRows)
private def box17503_13_gram1817_run24 : Option (Grid 11) := box17503_13_gram1817_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1817_run24_eq : (box17503_13_gram1817_run16.bind (run row17503Orientation.signs 5 0x9521958021a992a851a8)) = box17503_13_gram1817_run24 := by decide +kernel

private theorem box17503_13_gram1817_run : box17503_13_gram1816_left.bind (run row17503Orientation.signs 29 0x9521958021a992a851a882a721a7a28772969276a285728597a491a49183954350929762905287a175a174a154a17251a941903182a021a0a980) = box17503_13_gram1817_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9521958021a992a851a882a721a7a28772969276a285728597a491a49183954350929762905287a175a174a154a17251a941903182a021a0a980 box17503_13_gram1817_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9521958021a992a851a882a721a7a28772969276a285728597a491a49183954350929762905287a175a1 box17503_13_gram1817_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9521958021a992a851a882a721a7a28772969276a285728597a4 box17503_13_gram1817_run16_eq (box17503_13_gram1817_run24_eq)))

def box17503_13_gram1817 : Tree 11 := .close 29 0x9521958021a992a851a882a721a7a28772969276a285728597a491a49183954350929762905287a175a174a154a17251a941903182a021a0a980
private theorem box17503_13_gram1817_checked : box17503_13_gram1817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1816_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1817_run (by decide +kernel)

private def box17503_13_gram1818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1816_right.bind (run row17503Orientation.signs 8 0x9076709360729762905297a19581725192319031a9809580215075a893a851a870a850a87296328597a491a487a35092905274a1a381a081a9419031a980))).map Grid.toRows)
private def box17503_13_gram1818_run0 : Option (Grid 11) := box17503_13_gram1818_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1818_run0_eq : (box17503_13_gram1816_right.bind (run row17503Orientation.signs 8 0x9076709360729762905297a19581725192319031a9809580215075a893a851a870a850a87296328597a491a487a35092905274a1a381a081a9419031a980)) = box17503_13_gram1818_run0 := by decide +kernel

private def box17503_13_gram1818_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1818_run0.bind (run row17503Orientation.signs 8 0x9076709360729762905297a19581725192319031a9809580215075a893a851a870a850a87296328597a491a487a3))).map Grid.toRows)
private def box17503_13_gram1818_run8 : Option (Grid 11) := box17503_13_gram1818_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1818_run8_eq : (box17503_13_gram1818_run0.bind (run row17503Orientation.signs 8 0x9076709360729762905297a19581725192319031a9809580215075a893a851a870a850a87296328597a491a487a3)) = box17503_13_gram1818_run8 := by decide +kernel

private def box17503_13_gram1818_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1818_run8.bind (run row17503Orientation.signs 8 0x9076709360729762905297a19581725192319031a9809580215075a893a8))).map Grid.toRows)
private def box17503_13_gram1818_run16 : Option (Grid 11) := box17503_13_gram1818_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1818_run16_eq : (box17503_13_gram1818_run8.bind (run row17503Orientation.signs 8 0x9076709360729762905297a19581725192319031a9809580215075a893a8)) = box17503_13_gram1818_run16 := by decide +kernel

private def box17503_13_gram1818_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1818_run16.bind (run row17503Orientation.signs 7 0x9076709360729762905297a19581))).map Grid.toRows)
private def box17503_13_gram1818_run24 : Option (Grid 11) := box17503_13_gram1818_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1818_run24_eq : (box17503_13_gram1818_run16.bind (run row17503Orientation.signs 7 0x9076709360729762905297a19581)) = box17503_13_gram1818_run24 := by decide +kernel

private theorem box17503_13_gram1818_run : box17503_13_gram1816_right.bind (run row17503Orientation.signs 31 0x9076709360729762905297a19581725192319031a9809580215075a893a851a870a850a87296328597a491a487a35092905274a1a381a081a9419031a980) = box17503_13_gram1818_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9076709360729762905297a19581725192319031a9809580215075a893a851a870a850a87296328597a491a487a35092905274a1a381a081a9419031a980 box17503_13_gram1818_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9076709360729762905297a19581725192319031a9809580215075a893a851a870a850a87296328597a491a487a3 box17503_13_gram1818_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9076709360729762905297a19581725192319031a9809580215075a893a8 box17503_13_gram1818_run16_eq (box17503_13_gram1818_run24_eq)))

def box17503_13_gram1818 : Tree 11 := .close 31 0x9076709360729762905297a19581725192319031a9809580215075a893a851a870a850a87296328597a491a487a35092905274a1a381a081a9419031a980
private theorem box17503_13_gram1818_checked : box17503_13_gram1818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1816_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1818_run (by decide +kernel)

def box17503_13_gram1816 : Tree 11 := .split 77 0x95a893a892a8729697a491a491839052a941a98095a893a892a8a28591a49183905282a0a98095a893a892a8a285905282a0a98095a892a8a2859052a94182a0a98092a8a2859183905282a093a892a8a285a94182a0a2859285918382a093a8a285a94182a0a285918382a093a8a285a94182a09183954375a154a14381a251215095a875a893a853a851a850a8a285918484a1a381a081a941 1 10 (132157911031555) box17503_13_gram1817 box17503_13_gram1818
private theorem box17503_13_gram1816_checked : box17503_13_gram1816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1814_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1816_run box17503_13_gram1816_left_eq box17503_13_gram1816_right_eq box17503_13_gram1817_checked box17503_13_gram1818_checked

def box17503_13_gram1814 : Tree 11 := .split 17 0x918393a8a94182a0918374a193817451a25175a851a8918487a384a1a381a0818031 8 10 (-33135461834859) box17503_13_gram1815 box17503_13_gram1816
private theorem box17503_13_gram1814_checked : box17503_13_gram1814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1810_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1814_run box17503_13_gram1814_left_eq box17503_13_gram1814_right_eq box17503_13_gram1815_checked box17503_13_gram1816_checked

def box17503_13_gram1810 : Tree 11 := .split 2 0x54a151a8 1 8 (164169362333132) box17503_13_gram1811 box17503_13_gram1814
private theorem box17503_13_gram1810_checked : box17503_13_gram1810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1804_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1810_run box17503_13_gram1810_left_eq box17503_13_gram1810_right_eq box17503_13_gram1811_checked box17503_13_gram1814_checked

def box17503_13_gram1804 : Tree 11 := .split 3 0x904140a1a081 8 10 (-39324364909653) box17503_13_gram1805 box17503_13_gram1810
theorem box17503_13_gram1804_checked : box17503_13_gram1804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1803_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1804_run box17503_13_gram1804_left_eq box17503_13_gram1804_right_eq box17503_13_gram1805_checked box17503_13_gram1810_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
