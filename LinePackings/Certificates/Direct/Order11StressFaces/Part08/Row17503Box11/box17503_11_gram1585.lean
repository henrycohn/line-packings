module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1584_left.bind (run row17503Orientation.signs 3 0x903193819183))).map Grid.toRows)
private def box17503_11_gram1585_run0 : Option (Grid 11) := box17503_11_gram1585_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1585_run0_eq : (box17503_11_gram1584_left.bind (run row17503Orientation.signs 3 0x903193819183)) = box17503_11_gram1585_run0 := by decide +kernel

private theorem box17503_11_gram1585_run : box17503_11_gram1584_left.bind (run row17503Orientation.signs 3 0x903193819183) = box17503_11_gram1585_run0 :=
  box17503_11_gram1585_run0_eq

private def box17503_11_gram1585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1585_run0 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1585_left : Option (Grid 11) := box17503_11_gram1585_leftRows.map Grid.ofRows
private theorem box17503_11_gram1585_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1585_run0 0 0 8 10 (-37184014893588) false = box17503_11_gram1585_left := by decide +kernel

private def box17503_11_gram1585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1585_run0 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1585_right : Option (Grid 11) := box17503_11_gram1585_rightRows.map Grid.ofRows
private theorem box17503_11_gram1585_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1585_run0 0 0 8 10 (-37184014893588) true = box17503_11_gram1585_right := by decide +kernel

private theorem box17503_11_gram1586_run : box17503_11_gram1585_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1585_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1585_left

private def box17503_11_gram1586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1585_left 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1586_left : Option (Grid 11) := box17503_11_gram1586_leftRows.map Grid.ofRows
private theorem box17503_11_gram1586_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1585_left 0 0 1 8 (187267179800668) false = box17503_11_gram1586_left := by decide +kernel

private def box17503_11_gram1586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1585_left 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1586_right : Option (Grid 11) := box17503_11_gram1586_rightRows.map Grid.ofRows
private theorem box17503_11_gram1586_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1585_left 0 0 1 8 (187267179800668) true = box17503_11_gram1586_right := by decide +kernel

private def box17503_11_gram1587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1586_left.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a04381a251903153a851a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1587_run0 : Option (Grid 11) := box17503_11_gram1587_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1587_run0_eq : (box17503_11_gram1586_left.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a04381a251903153a851a8918484a1a3819381a0818031)) = box17503_11_gram1587_run0 := by decide +kernel

private def box17503_11_gram1587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1587_run0.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a04381a2519031))).map Grid.toRows)
private def box17503_11_gram1587_run8 : Option (Grid 11) := box17503_11_gram1587_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1587_run8_eq : (box17503_11_gram1587_run0.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a04381a2519031)) = box17503_11_gram1587_run8 := by decide +kernel

private def box17503_11_gram1587_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1587_run8.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a0a285918382a0a285))).map Grid.toRows)
private def box17503_11_gram1587_run16 : Option (Grid 11) := box17503_11_gram1587_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1587_run16_eq : (box17503_11_gram1587_run8.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a0a285918382a0a285)) = box17503_11_gram1587_run16 := by decide +kernel

private def box17503_11_gram1587_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1587_run16.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94182a0a28582a0a285918382a093a8a285))).map Grid.toRows)
private def box17503_11_gram1587_run24 : Option (Grid 11) := box17503_11_gram1587_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1587_run24_eq : (box17503_11_gram1587_run16.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94182a0a28582a0a285918382a093a8a285)) = box17503_11_gram1587_run24 := by decide +kernel

private def box17503_11_gram1587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1587_run24.bind (run row17503Orientation.signs 5 0x93a8a28582a0a285a941))).map Grid.toRows)
private def box17503_11_gram1587_run32 : Option (Grid 11) := box17503_11_gram1587_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1587_run32_eq : (box17503_11_gram1587_run24.bind (run row17503Orientation.signs 5 0x93a8a28582a0a285a941)) = box17503_11_gram1587_run32 := by decide +kernel

private theorem box17503_11_gram1587_run : box17503_11_gram1586_left.bind (run row17503Orientation.signs 37 0x93a8a28582a0a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a04381a251903153a851a8918484a1a3819381a0818031) = box17503_11_gram1587_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x93a8a28582a0a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a04381a251903153a851a8918484a1a3819381a0818031 box17503_11_gram1587_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x93a8a28582a0a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a04381a2519031 box17503_11_gram1587_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x93a8a28582a0a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a0a285918382a0a285 box17503_11_gram1587_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x93a8a28582a0a285a94182a0a28582a0a285918382a093a8a285 box17503_11_gram1587_run24_eq (box17503_11_gram1587_run32_eq))))

private def box17503_11_gram1587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1587_run32 0 0 1 10 (130756380179380) false).map Grid.toRows)
private def box17503_11_gram1587_left : Option (Grid 11) := box17503_11_gram1587_leftRows.map Grid.ofRows
private theorem box17503_11_gram1587_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1587_run32 0 0 1 10 (130756380179380) false = box17503_11_gram1587_left := by decide +kernel

private def box17503_11_gram1587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1587_run32 0 0 1 10 (130756380179380) true).map Grid.toRows)
private def box17503_11_gram1587_right : Option (Grid 11) := box17503_11_gram1587_rightRows.map Grid.ofRows
private theorem box17503_11_gram1587_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1587_run32 0 0 1 10 (130756380179380) true = box17503_11_gram1587_right := by decide +kernel

private def box17503_11_gram1588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1587_left.bind (run row17503Orientation.signs 8 0x40988094905295a89285954354a14381a94182a093a853a851a850a89184918384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1588_run0 : Option (Grid 11) := box17503_11_gram1588_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1588_run0_eq : (box17503_11_gram1587_left.bind (run row17503Orientation.signs 8 0x40988094905295a89285954354a14381a94182a093a853a851a850a89184918384a140a1a381a081)) = box17503_11_gram1588_run0 := by decide +kernel

private def box17503_11_gram1588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1588_run0.bind (run row17503Orientation.signs 8 0x40988094905295a89285954354a14381a94182a093a853a8))).map Grid.toRows)
private def box17503_11_gram1588_run8 : Option (Grid 11) := box17503_11_gram1588_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1588_run8_eq : (box17503_11_gram1588_run0.bind (run row17503Orientation.signs 8 0x40988094905295a89285954354a14381a94182a093a853a8)) = box17503_11_gram1588_run8 := by decide +kernel

private def box17503_11_gram1588_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1588_run8.bind (run row17503Orientation.signs 4 0x40988094905295a8))).map Grid.toRows)
private def box17503_11_gram1588_run16 : Option (Grid 11) := box17503_11_gram1588_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1588_run16_eq : (box17503_11_gram1588_run8.bind (run row17503Orientation.signs 4 0x40988094905295a8)) = box17503_11_gram1588_run16 := by decide +kernel

private theorem box17503_11_gram1588_run : box17503_11_gram1587_left.bind (run row17503Orientation.signs 20 0x40988094905295a89285954354a14381a94182a093a853a851a850a89184918384a140a1a381a081) = box17503_11_gram1588_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x40988094905295a89285954354a14381a94182a093a853a851a850a89184918384a140a1a381a081 box17503_11_gram1588_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x40988094905295a89285954354a14381a94182a093a853a8 box17503_11_gram1588_run8_eq (box17503_11_gram1588_run16_eq))

def box17503_11_gram1588 : Tree 11 := .close 20 0x40988094905295a89285954354a14381a94182a093a853a851a850a89184918384a140a1a381a081
private theorem box17503_11_gram1588_checked : box17503_11_gram1588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1587_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1588_run (by decide +kernel)

private def box17503_11_gram1589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1587_right.bind (run row17503Orientation.signs 8 0x809440939052849095a893a89285a94395439043905254a1438182a093a853a851a850a8a2859285a943954384a154a140a1a381a08182a0))).map Grid.toRows)
private def box17503_11_gram1589_run0 : Option (Grid 11) := box17503_11_gram1589_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1589_run0_eq : (box17503_11_gram1587_right.bind (run row17503Orientation.signs 8 0x809440939052849095a893a89285a94395439043905254a1438182a093a853a851a850a8a2859285a943954384a154a140a1a381a08182a0)) = box17503_11_gram1589_run0 := by decide +kernel

private def box17503_11_gram1589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1589_run0.bind (run row17503Orientation.signs 8 0x809440939052849095a893a89285a94395439043905254a1438182a093a853a851a850a8a2859285))).map Grid.toRows)
private def box17503_11_gram1589_run8 : Option (Grid 11) := box17503_11_gram1589_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1589_run8_eq : (box17503_11_gram1589_run0.bind (run row17503Orientation.signs 8 0x809440939052849095a893a89285a94395439043905254a1438182a093a853a851a850a8a2859285)) = box17503_11_gram1589_run8 := by decide +kernel

private def box17503_11_gram1589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1589_run8.bind (run row17503Orientation.signs 8 0x809440939052849095a893a89285a94395439043905254a1))).map Grid.toRows)
private def box17503_11_gram1589_run16 : Option (Grid 11) := box17503_11_gram1589_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1589_run16_eq : (box17503_11_gram1589_run8.bind (run row17503Orientation.signs 8 0x809440939052849095a893a89285a94395439043905254a1)) = box17503_11_gram1589_run16 := by decide +kernel

private def box17503_11_gram1589_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1589_run16.bind (run row17503Orientation.signs 4 0x8094409390528490))).map Grid.toRows)
private def box17503_11_gram1589_run24 : Option (Grid 11) := box17503_11_gram1589_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1589_run24_eq : (box17503_11_gram1589_run16.bind (run row17503Orientation.signs 4 0x8094409390528490)) = box17503_11_gram1589_run24 := by decide +kernel

private theorem box17503_11_gram1589_run : box17503_11_gram1587_right.bind (run row17503Orientation.signs 28 0x809440939052849095a893a89285a94395439043905254a1438182a093a853a851a850a8a2859285a943954384a154a140a1a381a08182a0) = box17503_11_gram1589_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809440939052849095a893a89285a94395439043905254a1438182a093a853a851a850a8a2859285a943954384a154a140a1a381a08182a0 box17503_11_gram1589_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809440939052849095a893a89285a94395439043905254a1438182a093a853a851a850a8a2859285 box17503_11_gram1589_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809440939052849095a893a89285a94395439043905254a1 box17503_11_gram1589_run16_eq (box17503_11_gram1589_run24_eq)))

def box17503_11_gram1589 : Tree 11 := .close 28 0x809440939052849095a893a89285a94395439043905254a1438182a093a853a851a850a8a2859285a943954384a154a140a1a381a08182a0
private theorem box17503_11_gram1589_checked : box17503_11_gram1589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1587_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1589_run (by decide +kernel)

def box17503_11_gram1587 : Tree 11 := .split 37 0x93a8a28582a0a285a94182a0a28582a0a285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a04381a251903153a851a8918484a1a3819381a0818031 1 10 (130756380179380) box17503_11_gram1588 box17503_11_gram1589
private theorem box17503_11_gram1587_checked : box17503_11_gram1587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1586_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1587_run box17503_11_gram1587_left_eq box17503_11_gram1587_right_eq box17503_11_gram1588_checked box17503_11_gram1589_checked

private def box17503_11_gram1590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1586_right.bind (run row17503Orientation.signs 8 0x93a8a943954393a854a14381a94153a891a851a884a150a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1590_run0 : Option (Grid 11) := box17503_11_gram1590_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1590_run0_eq : (box17503_11_gram1586_right.bind (run row17503Orientation.signs 8 0x93a8a943954393a854a14381a94153a891a851a884a150a1a381a0818031)) = box17503_11_gram1590_run0 := by decide +kernel

private def box17503_11_gram1590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1590_run0.bind (run row17503Orientation.signs 7 0x93a8a943954393a854a14381a941))).map Grid.toRows)
private def box17503_11_gram1590_run8 : Option (Grid 11) := box17503_11_gram1590_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1590_run8_eq : (box17503_11_gram1590_run0.bind (run row17503Orientation.signs 7 0x93a8a943954393a854a14381a941)) = box17503_11_gram1590_run8 := by decide +kernel

private theorem box17503_11_gram1590_run : box17503_11_gram1586_right.bind (run row17503Orientation.signs 15 0x93a8a943954393a854a14381a94153a891a851a884a150a1a381a0818031) = box17503_11_gram1590_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a8a943954393a854a14381a94153a891a851a884a150a1a381a0818031 box17503_11_gram1590_run0_eq (box17503_11_gram1590_run8_eq)

private def box17503_11_gram1590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1590_run8 0 0 1 10 (130756380179380) false).map Grid.toRows)
private def box17503_11_gram1590_left : Option (Grid 11) := box17503_11_gram1590_leftRows.map Grid.ofRows
private theorem box17503_11_gram1590_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1590_run8 0 0 1 10 (130756380179380) false = box17503_11_gram1590_left := by decide +kernel

private def box17503_11_gram1590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1590_run8 0 0 1 10 (130756380179380) true).map Grid.toRows)
private def box17503_11_gram1590_right : Option (Grid 11) := box17503_11_gram1590_rightRows.map Grid.ofRows
private theorem box17503_11_gram1590_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1590_run8 0 0 1 10 (130756380179380) true = box17503_11_gram1590_right := by decide +kernel

private def box17503_11_gram1591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1590_left.bind (run row17503Orientation.signs 4 0x438193a884a1a381))).map Grid.toRows)
private def box17503_11_gram1591_run0 : Option (Grid 11) := box17503_11_gram1591_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1591_run0_eq : (box17503_11_gram1590_left.bind (run row17503Orientation.signs 4 0x438193a884a1a381)) = box17503_11_gram1591_run0 := by decide +kernel

private theorem box17503_11_gram1591_run : box17503_11_gram1590_left.bind (run row17503Orientation.signs 4 0x438193a884a1a381) = box17503_11_gram1591_run0 :=
  box17503_11_gram1591_run0_eq

private def box17503_11_gram1591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1591_run0 0 0 8 10 (-43422172579308) false).map Grid.toRows)
private def box17503_11_gram1591_left : Option (Grid 11) := box17503_11_gram1591_leftRows.map Grid.ofRows
private theorem box17503_11_gram1591_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1591_run0 0 0 8 10 (-43422172579308) false = box17503_11_gram1591_left := by decide +kernel

private def box17503_11_gram1591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1591_run0 0 0 8 10 (-43422172579308) true).map Grid.toRows)
private def box17503_11_gram1591_right : Option (Grid 11) := box17503_11_gram1591_rightRows.map Grid.ofRows
private theorem box17503_11_gram1591_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1591_run0 0 0 8 10 (-43422172579308) true = box17503_11_gram1591_right := by decide +kernel

private def box17503_11_gram1592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1591_left.bind (run row17503Orientation.signs 8 0x20544293504350a140a14251a04121a032404310421093a84098a943905254a192a14381a2515031215095a893a853a851a850a891849183a94384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1592_run0 : Option (Grid 11) := box17503_11_gram1592_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1592_run0_eq : (box17503_11_gram1591_left.bind (run row17503Orientation.signs 8 0x20544293504350a140a14251a04121a032404310421093a84098a943905254a192a14381a2515031215095a893a853a851a850a891849183a94384a140a1a381a081)) = box17503_11_gram1592_run0 := by decide +kernel

private def box17503_11_gram1592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1592_run0.bind (run row17503Orientation.signs 8 0x20544293504350a140a14251a04121a032404310421093a84098a943905254a192a14381a2515031215095a893a853a851a8))).map Grid.toRows)
private def box17503_11_gram1592_run8 : Option (Grid 11) := box17503_11_gram1592_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1592_run8_eq : (box17503_11_gram1592_run0.bind (run row17503Orientation.signs 8 0x20544293504350a140a14251a04121a032404310421093a84098a943905254a192a14381a2515031215095a893a853a851a8)) = box17503_11_gram1592_run8 := by decide +kernel

private def box17503_11_gram1592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1592_run8.bind (run row17503Orientation.signs 8 0x20544293504350a140a14251a04121a032404310421093a84098a943905254a192a1))).map Grid.toRows)
private def box17503_11_gram1592_run16 : Option (Grid 11) := box17503_11_gram1592_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1592_run16_eq : (box17503_11_gram1592_run8.bind (run row17503Orientation.signs 8 0x20544293504350a140a14251a04121a032404310421093a84098a943905254a192a1)) = box17503_11_gram1592_run16 := by decide +kernel

private def box17503_11_gram1592_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1592_run16.bind (run row17503Orientation.signs 8 0x20544293504350a140a14251a04121a03240))).map Grid.toRows)
private def box17503_11_gram1592_run24 : Option (Grid 11) := box17503_11_gram1592_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1592_run24_eq : (box17503_11_gram1592_run16.bind (run row17503Orientation.signs 8 0x20544293504350a140a14251a04121a03240)) = box17503_11_gram1592_run24 := by decide +kernel

private def box17503_11_gram1592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1592_run24.bind (run row17503Orientation.signs 1 0x2054))).map Grid.toRows)
private def box17503_11_gram1592_run32 : Option (Grid 11) := box17503_11_gram1592_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1592_run32_eq : (box17503_11_gram1592_run24.bind (run row17503Orientation.signs 1 0x2054)) = box17503_11_gram1592_run32 := by decide +kernel

private theorem box17503_11_gram1592_run : box17503_11_gram1591_left.bind (run row17503Orientation.signs 33 0x20544293504350a140a14251a04121a032404310421093a84098a943905254a192a14381a2515031215095a893a853a851a850a891849183a94384a140a1a381a081) = box17503_11_gram1592_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x20544293504350a140a14251a04121a032404310421093a84098a943905254a192a14381a2515031215095a893a853a851a850a891849183a94384a140a1a381a081 box17503_11_gram1592_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x20544293504350a140a14251a04121a032404310421093a84098a943905254a192a14381a2515031215095a893a853a851a8 box17503_11_gram1592_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x20544293504350a140a14251a04121a032404310421093a84098a943905254a192a1 box17503_11_gram1592_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x20544293504350a140a14251a04121a03240 box17503_11_gram1592_run24_eq (box17503_11_gram1592_run32_eq))))

def box17503_11_gram1592 : Tree 11 := .close 33 0x20544293504350a140a14251a04121a032404310421093a84098a943905254a192a14381a2515031215095a893a853a851a850a891849183a94384a140a1a381a081
private theorem box17503_11_gram1592_checked : box17503_11_gram1592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1591_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1592_run (by decide +kernel)

private def box17503_11_gram1593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1591_right.bind (run row17503Orientation.signs 8 0x4098905292a1a251215095a851a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1593_run0 : Option (Grid 11) := box17503_11_gram1593_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1593_run0_eq : (box17503_11_gram1591_right.bind (run row17503Orientation.signs 8 0x4098905292a1a251215095a851a850a89184a94384a140a1a381a081)) = box17503_11_gram1593_run0 := by decide +kernel

private def box17503_11_gram1593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1593_run0.bind (run row17503Orientation.signs 6 0x4098905292a1a251215095a8))).map Grid.toRows)
private def box17503_11_gram1593_run8 : Option (Grid 11) := box17503_11_gram1593_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1593_run8_eq : (box17503_11_gram1593_run0.bind (run row17503Orientation.signs 6 0x4098905292a1a251215095a8)) = box17503_11_gram1593_run8 := by decide +kernel

private theorem box17503_11_gram1593_run : box17503_11_gram1591_right.bind (run row17503Orientation.signs 14 0x4098905292a1a251215095a851a850a89184a94384a140a1a381a081) = box17503_11_gram1593_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x4098905292a1a251215095a851a850a89184a94384a140a1a381a081 box17503_11_gram1593_run0_eq (box17503_11_gram1593_run8_eq)

def box17503_11_gram1593 : Tree 11 := .close 14 0x4098905292a1a251215095a851a850a89184a94384a140a1a381a081
private theorem box17503_11_gram1593_checked : box17503_11_gram1593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1591_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1593_run (by decide +kernel)

def box17503_11_gram1591 : Tree 11 := .split 4 0x438193a884a1a381 8 10 (-43422172579308) box17503_11_gram1592 box17503_11_gram1593
private theorem box17503_11_gram1591_checked : box17503_11_gram1591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1590_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1591_run box17503_11_gram1591_left_eq box17503_11_gram1591_right_eq box17503_11_gram1592_checked box17503_11_gram1593_checked

private def box17503_11_gram1594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1590_right.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a94350439052438182a0849095a893a88295a2859285a943905282a095a893a882959285a943a25182a0215095a893a8a943504354a14381a251215093a853a851a890a850a851a4a94384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1594_run0 : Option (Grid 11) := box17503_11_gram1594_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1594_run0_eq : (box17503_11_gram1590_right.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a94350439052438182a0849095a893a88295a2859285a943905282a095a893a882959285a943a25182a0215095a893a8a943504354a14381a251215093a853a851a890a850a851a4a94384a140a1a381a081)) = box17503_11_gram1594_run0 := by decide +kernel

private def box17503_11_gram1594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1594_run0.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a94350439052438182a0849095a893a88295a2859285a943905282a095a893a882959285a943a25182a0215095a893a8a943504354a14381a251215093a853a851a8))).map Grid.toRows)
private def box17503_11_gram1594_run8 : Option (Grid 11) := box17503_11_gram1594_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1594_run8_eq : (box17503_11_gram1594_run0.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a94350439052438182a0849095a893a88295a2859285a943905282a095a893a882959285a943a25182a0215095a893a8a943504354a14381a251215093a853a851a8)) = box17503_11_gram1594_run8 := by decide +kernel

private def box17503_11_gram1594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1594_run8.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a94350439052438182a0849095a893a88295a2859285a943905282a095a893a882959285a943a25182a0215095a893a8a943))).map Grid.toRows)
private def box17503_11_gram1594_run16 : Option (Grid 11) := box17503_11_gram1594_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1594_run16_eq : (box17503_11_gram1594_run8.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a94350439052438182a0849095a893a88295a2859285a943905282a095a893a882959285a943a25182a0215095a893a8a943)) = box17503_11_gram1594_run16 := by decide +kernel

private def box17503_11_gram1594_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1594_run16.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a94350439052438182a0849095a893a88295a2859285a943905282a095a893a88295))).map Grid.toRows)
private def box17503_11_gram1594_run24 : Option (Grid 11) := box17503_11_gram1594_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1594_run24_eq : (box17503_11_gram1594_run16.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a94350439052438182a0849095a893a88295a2859285a943905282a095a893a88295)) = box17503_11_gram1594_run24 := by decide +kernel

private def box17503_11_gram1594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1594_run24.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a94350439052438182a0849095a893a88295))).map Grid.toRows)
private def box17503_11_gram1594_run32 : Option (Grid 11) := box17503_11_gram1594_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1594_run32_eq : (box17503_11_gram1594_run24.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a94350439052438182a0849095a893a88295)) = box17503_11_gram1594_run32 := by decide +kernel

private def box17503_11_gram1594_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1594_run32.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a943))).map Grid.toRows)
private def box17503_11_gram1594_run40 : Option (Grid 11) := box17503_11_gram1594_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1594_run40_eq : (box17503_11_gram1594_run32.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a943)) = box17503_11_gram1594_run40 := by decide +kernel

private def box17503_11_gram1594_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1594_run40.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a251))).map Grid.toRows)
private def box17503_11_gram1594_run48 : Option (Grid 11) := box17503_11_gram1594_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1594_run48_eq : (box17503_11_gram1594_run40.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a251)) = box17503_11_gram1594_run48 := by decide +kernel

private def box17503_11_gram1594_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1594_run48.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a08490))).map Grid.toRows)
private def box17503_11_gram1594_run56 : Option (Grid 11) := box17503_11_gram1594_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1594_run56_eq : (box17503_11_gram1594_run48.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a08490)) = box17503_11_gram1594_run56 := by decide +kernel

private def box17503_11_gram1594_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1594_run56.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a8))).map Grid.toRows)
private def box17503_11_gram1594_run64 : Option (Grid 11) := box17503_11_gram1594_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1594_run64_eq : (box17503_11_gram1594_run56.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a8)) = box17503_11_gram1594_run64 := by decide +kernel

private def box17503_11_gram1594_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1594_run64.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a285))).map Grid.toRows)
private def box17503_11_gram1594_run72 : Option (Grid 11) := box17503_11_gram1594_run72Rows.map Grid.ofRows
private theorem box17503_11_gram1594_run72_eq : (box17503_11_gram1594_run64.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a285)) = box17503_11_gram1594_run72 := by decide +kernel

private def box17503_11_gram1594_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1594_run72.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251))).map Grid.toRows)
private def box17503_11_gram1594_run80 : Option (Grid 11) := box17503_11_gram1594_run80Rows.map Grid.ofRows
private theorem box17503_11_gram1594_run80_eq : (box17503_11_gram1594_run72.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251)) = box17503_11_gram1594_run80 := by decide +kernel

private def box17503_11_gram1594_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1594_run80.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8))).map Grid.toRows)
private def box17503_11_gram1594_run88 : Option (Grid 11) := box17503_11_gram1594_run88Rows.map Grid.ofRows
private theorem box17503_11_gram1594_run88_eq : (box17503_11_gram1594_run80.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8)) = box17503_11_gram1594_run88 := by decide +kernel

private def box17503_11_gram1594_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1594_run88.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a943904350439052))).map Grid.toRows)
private def box17503_11_gram1594_run96 : Option (Grid 11) := box17503_11_gram1594_run96Rows.map Grid.ofRows
private theorem box17503_11_gram1594_run96_eq : (box17503_11_gram1594_run88.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a943904350439052)) = box17503_11_gram1594_run96 := by decide +kernel

private def box17503_11_gram1594_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1594_run96.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a8))).map Grid.toRows)
private def box17503_11_gram1594_run104 : Option (Grid 11) := box17503_11_gram1594_run104Rows.map Grid.ofRows
private theorem box17503_11_gram1594_run104_eq : (box17503_11_gram1594_run96.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a8)) = box17503_11_gram1594_run104 := by decide +kernel

private def box17503_11_gram1594_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1594_run104.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251))).map Grid.toRows)
private def box17503_11_gram1594_run112 : Option (Grid 11) := box17503_11_gram1594_run112Rows.map Grid.ofRows
private theorem box17503_11_gram1594_run112_eq : (box17503_11_gram1594_run104.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251)) = box17503_11_gram1594_run112 := by decide +kernel

private def box17503_11_gram1594_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1594_run112.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098))).map Grid.toRows)
private def box17503_11_gram1594_run120 : Option (Grid 11) := box17503_11_gram1594_run120Rows.map Grid.ofRows
private theorem box17503_11_gram1594_run120_eq : (box17503_11_gram1594_run112.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098)) = box17503_11_gram1594_run120 := by decide +kernel

private def box17503_11_gram1594_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1594_run120.bind (run row17503Orientation.signs 6 0x1053509292a190a150a1a251))).map Grid.toRows)
private def box17503_11_gram1594_run128 : Option (Grid 11) := box17503_11_gram1594_run128Rows.map Grid.ofRows
private theorem box17503_11_gram1594_run128_eq : (box17503_11_gram1594_run120.bind (run row17503Orientation.signs 6 0x1053509292a190a150a1a251)) = box17503_11_gram1594_run128 := by decide +kernel

private theorem box17503_11_gram1594_run : box17503_11_gram1590_right.bind (run row17503Orientation.signs 134 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a94350439052438182a0849095a893a88295a2859285a943905282a095a893a882959285a943a25182a0215095a893a8a943504354a14381a251215093a853a851a890a850a851a4a94384a140a1a381a081) = box17503_11_gram1594_run128 :=
  run_from_eq row17503Orientation.signs 8 126 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a94350439052438182a0849095a893a88295a2859285a943905282a095a893a882959285a943a25182a0215095a893a8a943504354a14381a251215093a853a851a890a850a851a4a94384a140a1a381a081 box17503_11_gram1594_run0_eq (run_from_eq row17503Orientation.signs 8 118 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a94350439052438182a0849095a893a88295a2859285a943905282a095a893a882959285a943a25182a0215095a893a8a943504354a14381a251215093a853a851a8 box17503_11_gram1594_run8_eq (run_from_eq row17503Orientation.signs 8 110 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a94350439052438182a0849095a893a88295a2859285a943905282a095a893a882959285a943a25182a0215095a893a8a943 box17503_11_gram1594_run16_eq (run_from_eq row17503Orientation.signs 8 102 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a94350439052438182a0849095a893a88295a2859285a943905282a095a893a88295 box17503_11_gram1594_run24_eq (run_from_eq row17503Orientation.signs 8 94 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a94350439052438182a0849095a893a88295 box17503_11_gram1594_run32_eq (run_from_eq row17503Orientation.signs 8 86 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a943 box17503_11_gram1594_run40_eq (run_from_eq row17503Orientation.signs 8 78 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a251 box17503_11_gram1594_run48_eq (run_from_eq row17503Orientation.signs 8 70 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a08490 box17503_11_gram1594_run56_eq (run_from_eq row17503Orientation.signs 8 62 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a8 box17503_11_gram1594_run64_eq (run_from_eq row17503Orientation.signs 8 54 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a285 box17503_11_gram1594_run72_eq (run_from_eq row17503Orientation.signs 8 46 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251 box17503_11_gram1594_run80_eq (run_from_eq row17503Orientation.signs 8 38 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8 box17503_11_gram1594_run88_eq (run_from_eq row17503Orientation.signs 8 30 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a943904350439052 box17503_11_gram1594_run96_eq (run_from_eq row17503Orientation.signs 8 22 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a8 box17503_11_gram1594_run104_eq (run_from_eq row17503Orientation.signs 8 14 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251 box17503_11_gram1594_run112_eq (run_from_eq row17503Orientation.signs 8 6 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098 box17503_11_gram1594_run120_eq (box17503_11_gram1594_run128_eq))))))))))))))))

def box17503_11_gram1594 : Tree 11 := .close 134 0x1053509292a190a150a1a251a941a04121a0a980918090a8a2984098829592859184a943905292a14381a251a04182a021a084909130a31095a893a850a84098a2859184a9439043504390524381a251a04121a0849095a893a850a8409882959285a943504390524381a251a04182a08490215095a893a84098a2859285a943504390524381849095a893a882959285a94350439052438182a0849095a893a89285a943504390524381a25182a08490215095a893a8a2859285a94350439052438182a0849095a893a88295a2859285a943905282a095a893a882959285a943a25182a0215095a893a8a943504354a14381a251215093a853a851a890a850a851a4a94384a140a1a381a081
private theorem box17503_11_gram1594_checked : box17503_11_gram1594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1590_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1594_run (by decide +kernel)

def box17503_11_gram1590 : Tree 11 := .split 15 0x93a8a943954393a854a14381a94153a891a851a884a150a1a381a0818031 1 10 (130756380179380) box17503_11_gram1591 box17503_11_gram1594
private theorem box17503_11_gram1590_checked : box17503_11_gram1590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1586_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1590_run box17503_11_gram1590_left_eq box17503_11_gram1590_right_eq box17503_11_gram1591_checked box17503_11_gram1594_checked

def box17503_11_gram1586 : Tree 11 := .split 0 0x0 1 8 (187267179800668) box17503_11_gram1587 box17503_11_gram1590
private theorem box17503_11_gram1586_checked : box17503_11_gram1586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1585_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1586_run box17503_11_gram1586_left_eq box17503_11_gram1586_right_eq box17503_11_gram1587_checked box17503_11_gram1590_checked

private theorem box17503_11_gram1595_run : box17503_11_gram1585_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1585_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1585_right

private def box17503_11_gram1595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1585_right 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1595_left : Option (Grid 11) := box17503_11_gram1595_leftRows.map Grid.ofRows
private theorem box17503_11_gram1595_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1585_right 0 0 1 8 (187267179800668) false = box17503_11_gram1595_left := by decide +kernel

private def box17503_11_gram1595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1585_right 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1595_right : Option (Grid 11) := box17503_11_gram1595_rightRows.map Grid.ofRows
private theorem box17503_11_gram1595_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1585_right 0 0 1 8 (187267179800668) true = box17503_11_gram1595_right := by decide +kernel

private def box17503_11_gram1596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1595_left.bind (run row17503Orientation.signs 8 0x918393a8a941918487a3918384a1a38193818031))).map Grid.toRows)
private def box17503_11_gram1596_run0 : Option (Grid 11) := box17503_11_gram1596_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1596_run0_eq : (box17503_11_gram1595_left.bind (run row17503Orientation.signs 8 0x918393a8a941918487a3918384a1a38193818031)) = box17503_11_gram1596_run0 := by decide +kernel

private def box17503_11_gram1596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1596_run0.bind (run row17503Orientation.signs 2 0x918393a8))).map Grid.toRows)
private def box17503_11_gram1596_run8 : Option (Grid 11) := box17503_11_gram1596_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1596_run8_eq : (box17503_11_gram1596_run0.bind (run row17503Orientation.signs 2 0x918393a8)) = box17503_11_gram1596_run8 := by decide +kernel

private theorem box17503_11_gram1596_run : box17503_11_gram1595_left.bind (run row17503Orientation.signs 10 0x918393a8a941918487a3918384a1a38193818031) = box17503_11_gram1596_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x918393a8a941918487a3918384a1a38193818031 box17503_11_gram1596_run0_eq (box17503_11_gram1596_run8_eq)

private def box17503_11_gram1596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1596_run8 0 0 1 10 (130756380179380) false).map Grid.toRows)
private def box17503_11_gram1596_left : Option (Grid 11) := box17503_11_gram1596_leftRows.map Grid.ofRows
private theorem box17503_11_gram1596_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1596_run8 0 0 1 10 (130756380179380) false = box17503_11_gram1596_left := by decide +kernel

private def box17503_11_gram1596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1596_run8 0 0 1 10 (130756380179380) true).map Grid.toRows)
private def box17503_11_gram1596_right : Option (Grid 11) := box17503_11_gram1596_rightRows.map Grid.ofRows
private theorem box17503_11_gram1596_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1596_run8 0 0 1 10 (130756380179380) true = box17503_11_gram1596_right := by decide +kernel

private def box17503_11_gram1597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1596_left.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041a9809580918050a84098918390629285607282a093a890a87296a285928582a097a8a285a94182a09183954354a14381a25193a853a851a870a8918487a184a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1597_run0 : Option (Grid 11) := box17503_11_gram1597_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1597_run0_eq : (box17503_11_gram1596_left.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041a9809580918050a84098918390629285607282a093a890a87296a285928582a097a8a285a94182a09183954354a14381a25193a853a851a870a8918487a184a1a381a081a941)) = box17503_11_gram1597_run0 := by decide +kernel

private def box17503_11_gram1597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1597_run0.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041a9809580918050a84098918390629285607282a093a890a87296a285928582a097a8a285a94182a09183954354a14381a25193a853a8))).map Grid.toRows)
private def box17503_11_gram1597_run8 : Option (Grid 11) := box17503_11_gram1597_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1597_run8_eq : (box17503_11_gram1597_run0.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041a9809580918050a84098918390629285607282a093a890a87296a285928582a097a8a285a94182a09183954354a14381a25193a853a8)) = box17503_11_gram1597_run8 := by decide +kernel

private def box17503_11_gram1597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1597_run8.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041a9809580918050a84098918390629285607282a093a890a87296a285928582a097a8a285a941))).map Grid.toRows)
private def box17503_11_gram1597_run16 : Option (Grid 11) := box17503_11_gram1597_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1597_run16_eq : (box17503_11_gram1597_run8.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041a9809580918050a84098918390629285607282a093a890a87296a285928582a097a8a285a941)) = box17503_11_gram1597_run16 := by decide +kernel

private def box17503_11_gram1597_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1597_run16.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041a9809580918050a84098918390629285607282a093a8))).map Grid.toRows)
private def box17503_11_gram1597_run24 : Option (Grid 11) := box17503_11_gram1597_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1597_run24_eq : (box17503_11_gram1597_run16.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041a9809580918050a84098918390629285607282a093a8)) = box17503_11_gram1597_run24 := by decide +kernel

private def box17503_11_gram1597_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1597_run24.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041a98095809180))).map Grid.toRows)
private def box17503_11_gram1597_run32 : Option (Grid 11) := box17503_11_gram1597_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1597_run32_eq : (box17503_11_gram1597_run24.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041a98095809180)) = box17503_11_gram1597_run32 := by decide +kernel

private def box17503_11_gram1597_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1597_run32.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_11_gram1597_run40 : Option (Grid 11) := box17503_11_gram1597_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1597_run40_eq : (box17503_11_gram1597_run32.bind (run row17503Orientation.signs 1 0x9052)) = box17503_11_gram1597_run40 := by decide +kernel

private theorem box17503_11_gram1597_run : box17503_11_gram1596_left.bind (run row17503Orientation.signs 41 0x905295a190a150a1a941a041a9809580918050a84098918390629285607282a093a890a87296a285928582a097a8a285a94182a09183954354a14381a25193a853a851a870a8918487a184a1a381a081a941) = box17503_11_gram1597_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x905295a190a150a1a941a041a9809580918050a84098918390629285607282a093a890a87296a285928582a097a8a285a94182a09183954354a14381a25193a853a851a870a8918487a184a1a381a081a941 box17503_11_gram1597_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x905295a190a150a1a941a041a9809580918050a84098918390629285607282a093a890a87296a285928582a097a8a285a94182a09183954354a14381a25193a853a8 box17503_11_gram1597_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x905295a190a150a1a941a041a9809580918050a84098918390629285607282a093a890a87296a285928582a097a8a285a941 box17503_11_gram1597_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x905295a190a150a1a941a041a9809580918050a84098918390629285607282a093a8 box17503_11_gram1597_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x905295a190a150a1a941a041a98095809180 box17503_11_gram1597_run32_eq (box17503_11_gram1597_run40_eq)))))

def box17503_11_gram1597 : Tree 11 := .close 41 0x905295a190a150a1a941a041a9809580918050a84098918390629285607282a093a890a87296a285928582a097a8a285a94182a09183954354a14381a25193a853a851a870a8918487a184a1a381a081a941
private theorem box17503_11_gram1597_checked : box17503_11_gram1597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1596_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1597_run (by decide +kernel)

private def box17503_11_gram1598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1596_right.bind (run row17503Orientation.signs 8 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183607282a093a87296a2859285a94182a097a8a2859183a94182a093a8a2859183a94182a093a8a28582a09183954375a154a14381a251a94193a853a851a870a850a8918487a384a140a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1598_run0 : Option (Grid 11) := box17503_11_gram1598_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1598_run0_eq : (box17503_11_gram1596_right.bind (run row17503Orientation.signs 8 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183607282a093a87296a2859285a94182a097a8a2859183a94182a093a8a2859183a94182a093a8a28582a09183954375a154a14381a251a94193a853a851a870a850a8918487a384a140a1a381a081a941)) = box17503_11_gram1598_run0 := by decide +kernel

private def box17503_11_gram1598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1598_run0.bind (run row17503Orientation.signs 8 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183607282a093a87296a2859285a94182a097a8a2859183a94182a093a8a2859183a94182a093a8a28582a09183954375a154a14381a251a94193a853a851a870a8))).map Grid.toRows)
private def box17503_11_gram1598_run8 : Option (Grid 11) := box17503_11_gram1598_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1598_run8_eq : (box17503_11_gram1598_run0.bind (run row17503Orientation.signs 8 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183607282a093a87296a2859285a94182a097a8a2859183a94182a093a8a2859183a94182a093a8a28582a09183954375a154a14381a251a94193a853a851a870a8)) = box17503_11_gram1598_run8 := by decide +kernel

private def box17503_11_gram1598_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1598_run8.bind (run row17503Orientation.signs 8 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183607282a093a87296a2859285a94182a097a8a2859183a94182a093a8a2859183a94182a093a8a28582a09183954375a1))).map Grid.toRows)
private def box17503_11_gram1598_run16 : Option (Grid 11) := box17503_11_gram1598_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1598_run16_eq : (box17503_11_gram1598_run8.bind (run row17503Orientation.signs 8 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183607282a093a87296a2859285a94182a097a8a2859183a94182a093a8a2859183a94182a093a8a28582a09183954375a1)) = box17503_11_gram1598_run16 := by decide +kernel

private def box17503_11_gram1598_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1598_run16.bind (run row17503Orientation.signs 8 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183607282a093a87296a2859285a94182a097a8a2859183a94182a093a8a2859183))).map Grid.toRows)
private def box17503_11_gram1598_run24 : Option (Grid 11) := box17503_11_gram1598_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1598_run24_eq : (box17503_11_gram1598_run16.bind (run row17503Orientation.signs 8 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183607282a093a87296a2859285a94182a097a8a2859183a94182a093a8a2859183)) = box17503_11_gram1598_run24 := by decide +kernel

private def box17503_11_gram1598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1598_run24.bind (run row17503Orientation.signs 8 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183607282a093a87296a2859285a94182a0))).map Grid.toRows)
private def box17503_11_gram1598_run32 : Option (Grid 11) := box17503_11_gram1598_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1598_run32_eq : (box17503_11_gram1598_run24.bind (run row17503Orientation.signs 8 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183607282a093a87296a2859285a94182a0)) = box17503_11_gram1598_run32 := by decide +kernel

private def box17503_11_gram1598_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1598_run32.bind (run row17503Orientation.signs 8 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183))).map Grid.toRows)
private def box17503_11_gram1598_run40 : Option (Grid 11) := box17503_11_gram1598_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1598_run40_eq : (box17503_11_gram1598_run32.bind (run row17503Orientation.signs 8 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183)) = box17503_11_gram1598_run40 := by decide +kernel

private def box17503_11_gram1598_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1598_run40.bind (run row17503Orientation.signs 8 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296))).map Grid.toRows)
private def box17503_11_gram1598_run48 : Option (Grid 11) := box17503_11_gram1598_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1598_run48_eq : (box17503_11_gram1598_run40.bind (run row17503Orientation.signs 8 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296)) = box17503_11_gram1598_run48 := by decide +kernel

private def box17503_11_gram1598_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1598_run48.bind (run row17503Orientation.signs 8 0x9084905295a192a150a140a1a2717251a941a04121a0))).map Grid.toRows)
private def box17503_11_gram1598_run56 : Option (Grid 11) := box17503_11_gram1598_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1598_run56_eq : (box17503_11_gram1598_run48.bind (run row17503Orientation.signs 8 0x9084905295a192a150a140a1a2717251a941a04121a0)) = box17503_11_gram1598_run56 := by decide +kernel

private def box17503_11_gram1598_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1598_run56.bind (run row17503Orientation.signs 3 0x9084905295a1))).map Grid.toRows)
private def box17503_11_gram1598_run64 : Option (Grid 11) := box17503_11_gram1598_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1598_run64_eq : (box17503_11_gram1598_run56.bind (run row17503Orientation.signs 3 0x9084905295a1)) = box17503_11_gram1598_run64 := by decide +kernel

private theorem box17503_11_gram1598_run : box17503_11_gram1596_right.bind (run row17503Orientation.signs 67 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183607282a093a87296a2859285a94182a097a8a2859183a94182a093a8a2859183a94182a093a8a28582a09183954375a154a14381a251a94193a853a851a870a850a8918487a384a140a1a381a081a941) = box17503_11_gram1598_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183607282a093a87296a2859285a94182a097a8a2859183a94182a093a8a2859183a94182a093a8a28582a09183954375a154a14381a251a94193a853a851a870a850a8918487a384a140a1a381a081a941 box17503_11_gram1598_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183607282a093a87296a2859285a94182a097a8a2859183a94182a093a8a2859183a94182a093a8a28582a09183954375a154a14381a251a94193a853a851a870a8 box17503_11_gram1598_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183607282a093a87296a2859285a94182a097a8a2859183a94182a093a8a2859183a94182a093a8a28582a09183954375a1 box17503_11_gram1598_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183607282a093a87296a2859285a94182a097a8a2859183a94182a093a8a2859183 box17503_11_gram1598_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183607282a093a87296a2859285a94182a0 box17503_11_gram1598_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183 box17503_11_gram1598_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296 box17503_11_gram1598_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x9084905295a192a150a140a1a2717251a941a04121a0 box17503_11_gram1598_run56_eq (box17503_11_gram1598_run64_eq))))))))

def box17503_11_gram1598 : Tree 11 := .close 67 0x9084905295a192a150a140a1a2717251a941a04121a08490a9809180913093a890a840987296a28592859062a94182a0a28592859183607282a093a87296a2859285a94182a097a8a2859183a94182a093a8a2859183a94182a093a8a28582a09183954375a154a14381a251a94193a853a851a870a850a8918487a384a140a1a381a081a941
private theorem box17503_11_gram1598_checked : box17503_11_gram1598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1596_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1598_run (by decide +kernel)

def box17503_11_gram1596 : Tree 11 := .split 10 0x918393a8a941918487a3918384a1a38193818031 1 10 (130756380179380) box17503_11_gram1597 box17503_11_gram1598
private theorem box17503_11_gram1596_checked : box17503_11_gram1596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1595_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1596_run box17503_11_gram1596_left_eq box17503_11_gram1596_right_eq box17503_11_gram1597_checked box17503_11_gram1598_checked

private def box17503_11_gram1599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1595_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a89381a9419183a3818031))).map Grid.toRows)
private def box17503_11_gram1599_run0 : Option (Grid 11) := box17503_11_gram1599_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1599_run0_eq : (box17503_11_gram1595_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a89381a9419183a3818031)) = box17503_11_gram1599_run0 := by decide +kernel

private def box17503_11_gram1599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1599_run0.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_11_gram1599_run8 : Option (Grid 11) := box17503_11_gram1599_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1599_run8_eq : (box17503_11_gram1599_run0.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_11_gram1599_run8 := by decide +kernel

private theorem box17503_11_gram1599_run : box17503_11_gram1595_right.bind (run row17503Orientation.signs 9 0x93a8a941918393a89381a9419183a3818031) = box17503_11_gram1599_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x93a8a941918393a89381a9419183a3818031 box17503_11_gram1599_run0_eq (box17503_11_gram1599_run8_eq)

private def box17503_11_gram1599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1599_run8 0 0 1 10 (130756380179380) false).map Grid.toRows)
private def box17503_11_gram1599_left : Option (Grid 11) := box17503_11_gram1599_leftRows.map Grid.ofRows
private theorem box17503_11_gram1599_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1599_run8 0 0 1 10 (130756380179380) false = box17503_11_gram1599_left := by decide +kernel

private def box17503_11_gram1599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1599_run8 0 0 1 10 (130756380179380) true).map Grid.toRows)
private def box17503_11_gram1599_right : Option (Grid 11) := box17503_11_gram1599_rightRows.map Grid.ofRows
private theorem box17503_11_gram1599_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1599_run8 0 0 1 10 (130756380179380) true = box17503_11_gram1599_right := by decide +kernel

private def box17503_11_gram1600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1599_left.bind (run row17503Orientation.signs 8 0x9183954354a1438193a853a851a8918487a384a1a381))).map Grid.toRows)
private def box17503_11_gram1600_run0 : Option (Grid 11) := box17503_11_gram1600_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1600_run0_eq : (box17503_11_gram1599_left.bind (run row17503Orientation.signs 8 0x9183954354a1438193a853a851a8918487a384a1a381)) = box17503_11_gram1600_run0 := by decide +kernel

private def box17503_11_gram1600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1600_run0.bind (run row17503Orientation.signs 3 0x9183954354a1))).map Grid.toRows)
private def box17503_11_gram1600_run8 : Option (Grid 11) := box17503_11_gram1600_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1600_run8_eq : (box17503_11_gram1600_run0.bind (run row17503Orientation.signs 3 0x9183954354a1)) = box17503_11_gram1600_run8 := by decide +kernel

private theorem box17503_11_gram1600_run : box17503_11_gram1599_left.bind (run row17503Orientation.signs 11 0x9183954354a1438193a853a851a8918487a384a1a381) = box17503_11_gram1600_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9183954354a1438193a853a851a8918487a384a1a381 box17503_11_gram1600_run0_eq (box17503_11_gram1600_run8_eq)

private def box17503_11_gram1600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1600_run8 0 0 8 10 (-30945857207869) false).map Grid.toRows)
private def box17503_11_gram1600_left : Option (Grid 11) := box17503_11_gram1600_leftRows.map Grid.ofRows
private theorem box17503_11_gram1600_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1600_run8 0 0 8 10 (-30945857207869) false = box17503_11_gram1600_left := by decide +kernel

private def box17503_11_gram1600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1600_run8 0 0 8 10 (-30945857207869) true).map Grid.toRows)
private def box17503_11_gram1600_right : Option (Grid 11) := box17503_11_gram1600_rightRows.map Grid.ofRows
private theorem box17503_11_gram1600_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1600_run8 0 0 8 10 (-30945857207869) true = box17503_11_gram1600_right := by decide +kernel

private def box17503_11_gram1601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1600_left.bind (run row17503Orientation.signs 8 0x80944093905292a1a251215095a890a850a840a1a081a941))).map Grid.toRows)
private def box17503_11_gram1601_run0 : Option (Grid 11) := box17503_11_gram1601_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1601_run0_eq : (box17503_11_gram1600_left.bind (run row17503Orientation.signs 8 0x80944093905292a1a251215095a890a850a840a1a081a941)) = box17503_11_gram1601_run0 := by decide +kernel

private def box17503_11_gram1601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1601_run0.bind (run row17503Orientation.signs 4 0x80944093905292a1))).map Grid.toRows)
private def box17503_11_gram1601_run8 : Option (Grid 11) := box17503_11_gram1601_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1601_run8_eq : (box17503_11_gram1601_run0.bind (run row17503Orientation.signs 4 0x80944093905292a1)) = box17503_11_gram1601_run8 := by decide +kernel

private theorem box17503_11_gram1601_run : box17503_11_gram1600_left.bind (run row17503Orientation.signs 12 0x80944093905292a1a251215095a890a850a840a1a081a941) = box17503_11_gram1601_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x80944093905292a1a251215095a890a850a840a1a081a941 box17503_11_gram1601_run0_eq (box17503_11_gram1601_run8_eq)

def box17503_11_gram1601 : Tree 11 := .close 12 0x80944093905292a1a251215095a890a850a840a1a081a941
private theorem box17503_11_gram1601_checked : box17503_11_gram1601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1600_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1601_run (by decide +kernel)

private def box17503_11_gram1602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1600_right.bind (run row17503Orientation.signs 8 0x905295a89276954354a192a1a2517251215097a875a851a890a850a887a1a081a941))).map Grid.toRows)
private def box17503_11_gram1602_run0 : Option (Grid 11) := box17503_11_gram1602_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1602_run0_eq : (box17503_11_gram1600_right.bind (run row17503Orientation.signs 8 0x905295a89276954354a192a1a2517251215097a875a851a890a850a887a1a081a941)) = box17503_11_gram1602_run0 := by decide +kernel

private def box17503_11_gram1602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1602_run0.bind (run row17503Orientation.signs 8 0x905295a89276954354a192a1a25172512150))).map Grid.toRows)
private def box17503_11_gram1602_run8 : Option (Grid 11) := box17503_11_gram1602_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1602_run8_eq : (box17503_11_gram1602_run0.bind (run row17503Orientation.signs 8 0x905295a89276954354a192a1a25172512150)) = box17503_11_gram1602_run8 := by decide +kernel

private def box17503_11_gram1602_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1602_run8.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_11_gram1602_run16 : Option (Grid 11) := box17503_11_gram1602_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1602_run16_eq : (box17503_11_gram1602_run8.bind (run row17503Orientation.signs 1 0x9052)) = box17503_11_gram1602_run16 := by decide +kernel

private theorem box17503_11_gram1602_run : box17503_11_gram1600_right.bind (run row17503Orientation.signs 17 0x905295a89276954354a192a1a2517251215097a875a851a890a850a887a1a081a941) = box17503_11_gram1602_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x905295a89276954354a192a1a2517251215097a875a851a890a850a887a1a081a941 box17503_11_gram1602_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x905295a89276954354a192a1a25172512150 box17503_11_gram1602_run8_eq (box17503_11_gram1602_run16_eq))

def box17503_11_gram1602 : Tree 11 := .close 17 0x905295a89276954354a192a1a2517251215097a875a851a890a850a887a1a081a941
private theorem box17503_11_gram1602_checked : box17503_11_gram1602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1600_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1602_run (by decide +kernel)

def box17503_11_gram1600 : Tree 11 := .split 11 0x9183954354a1438193a853a851a8918487a384a1a381 8 10 (-30945857207869) box17503_11_gram1601 box17503_11_gram1602
private theorem box17503_11_gram1600_checked : box17503_11_gram1600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1599_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1600_run box17503_11_gram1600_left_eq box17503_11_gram1600_right_eq box17503_11_gram1601_checked box17503_11_gram1602_checked

private def box17503_11_gram1603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1599_right.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849095a840989285905292a1a94182a095a890a89183954354a14381a251a941215093a853a851a850a851a49184918384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1603_run0 : Option (Grid 11) := box17503_11_gram1603_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1603_run0_eq : (box17503_11_gram1599_right.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849095a840989285905292a1a94182a095a890a89183954354a14381a251a941215093a853a851a850a851a49184918384a140a1a381a081)) = box17503_11_gram1603_run0 := by decide +kernel

private def box17503_11_gram1603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1603_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849095a840989285905292a1a94182a095a890a89183954354a14381a251a941215093a853a851a8))).map Grid.toRows)
private def box17503_11_gram1603_run8 : Option (Grid 11) := box17503_11_gram1603_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1603_run8_eq : (box17503_11_gram1603_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849095a840989285905292a1a94182a095a890a89183954354a14381a251a941215093a853a851a8)) = box17503_11_gram1603_run8 := by decide +kernel

private def box17503_11_gram1603_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1603_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849095a840989285905292a1a94182a095a890a891839543))).map Grid.toRows)
private def box17503_11_gram1603_run16 : Option (Grid 11) := box17503_11_gram1603_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1603_run16_eq : (box17503_11_gram1603_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849095a840989285905292a1a94182a095a890a891839543)) = box17503_11_gram1603_run16 := by decide +kernel

private def box17503_11_gram1603_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1603_run16.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849095a840989285))).map Grid.toRows)
private def box17503_11_gram1603_run24 : Option (Grid 11) := box17503_11_gram1603_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1603_run24_eq : (box17503_11_gram1603_run16.bind (run row17503Orientation.signs 8 0x8094905250a140a1a041849095a840989285)) = box17503_11_gram1603_run24 := by decide +kernel

private def box17503_11_gram1603_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1603_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_11_gram1603_run32 : Option (Grid 11) := box17503_11_gram1603_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1603_run32_eq : (box17503_11_gram1603_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_11_gram1603_run32 := by decide +kernel

private theorem box17503_11_gram1603_run : box17503_11_gram1599_right.bind (run row17503Orientation.signs 33 0x8094905250a140a1a041849095a840989285905292a1a94182a095a890a89183954354a14381a251a941215093a853a851a850a851a49184918384a140a1a381a081) = box17503_11_gram1603_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8094905250a140a1a041849095a840989285905292a1a94182a095a890a89183954354a14381a251a941215093a853a851a850a851a49184918384a140a1a381a081 box17503_11_gram1603_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8094905250a140a1a041849095a840989285905292a1a94182a095a890a89183954354a14381a251a941215093a853a851a8 box17503_11_gram1603_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8094905250a140a1a041849095a840989285905292a1a94182a095a890a891839543 box17503_11_gram1603_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905250a140a1a041849095a840989285 box17503_11_gram1603_run24_eq (box17503_11_gram1603_run32_eq))))

def box17503_11_gram1603 : Tree 11 := .close 33 0x8094905250a140a1a041849095a840989285905292a1a94182a095a890a89183954354a14381a251a941215093a853a851a850a851a49184918384a140a1a381a081
private theorem box17503_11_gram1603_checked : box17503_11_gram1603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1599_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1603_run (by decide +kernel)

def box17503_11_gram1599 : Tree 11 := .split 9 0x93a8a941918393a89381a9419183a3818031 1 10 (130756380179380) box17503_11_gram1600 box17503_11_gram1603
private theorem box17503_11_gram1599_checked : box17503_11_gram1599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1595_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1599_run box17503_11_gram1599_left_eq box17503_11_gram1599_right_eq box17503_11_gram1600_checked box17503_11_gram1603_checked

def box17503_11_gram1595 : Tree 11 := .split 0 0x0 1 8 (187267179800668) box17503_11_gram1596 box17503_11_gram1599
private theorem box17503_11_gram1595_checked : box17503_11_gram1595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1585_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1595_run box17503_11_gram1595_left_eq box17503_11_gram1595_right_eq box17503_11_gram1596_checked box17503_11_gram1599_checked

def box17503_11_gram1585 : Tree 11 := .split 3 0x903193819183 8 10 (-37184014893588) box17503_11_gram1586 box17503_11_gram1595
theorem box17503_11_gram1585_checked : box17503_11_gram1585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1584_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1585_run box17503_11_gram1585_left_eq box17503_11_gram1585_right_eq box17503_11_gram1586_checked box17503_11_gram1595_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
