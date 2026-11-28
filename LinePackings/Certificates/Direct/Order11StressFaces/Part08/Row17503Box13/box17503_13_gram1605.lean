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
private theorem box17503_13_gram1605_run : box17503_13_gram1604_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1604_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1604_left

private def box17503_13_gram1605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1604_left 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram1605_left : Option (Grid 11) := box17503_13_gram1605_leftRows.map Grid.ofRows
private theorem box17503_13_gram1605_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1604_left 0 0 1 10 (138346814106349) false = box17503_13_gram1605_left := by decide +kernel

private def box17503_13_gram1605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1604_left 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram1605_right : Option (Grid 11) := box17503_13_gram1605_rightRows.map Grid.ofRows
private theorem box17503_13_gram1605_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1604_left 0 0 1 10 (138346814106349) true = box17503_13_gram1605_right := by decide +kernel

private theorem box17503_13_gram1606_run : box17503_13_gram1605_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1605_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1605_left

private def box17503_13_gram1606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1605_left 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram1606_left : Option (Grid 11) := box17503_13_gram1606_leftRows.map Grid.ofRows
private theorem box17503_13_gram1606_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1605_left 0 0 8 10 (-64079977208828) false = box17503_13_gram1606_left := by decide +kernel

private def box17503_13_gram1606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1605_left 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram1606_right : Option (Grid 11) := box17503_13_gram1606_rightRows.map Grid.ofRows
private theorem box17503_13_gram1606_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1605_left 0 0 8 10 (-64079977208828) true = box17503_13_gram1606_right := by decide +kernel

private def box17503_13_gram1607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1606_left.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_13_gram1607_run0 : Option (Grid 11) := box17503_13_gram1607_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1607_run0_eq : (box17503_13_gram1606_left.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_13_gram1607_run0 := by decide +kernel

private theorem box17503_13_gram1607_run : box17503_13_gram1606_left.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_13_gram1607_run0 :=
  box17503_13_gram1607_run0_eq

private def box17503_13_gram1607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1607_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1607_left : Option (Grid 11) := box17503_13_gram1607_leftRows.map Grid.ofRows
private theorem box17503_13_gram1607_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1607_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1607_left := by decide +kernel

private def box17503_13_gram1607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1607_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1607_right : Option (Grid 11) := box17503_13_gram1607_rightRows.map Grid.ofRows
private theorem box17503_13_gram1607_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1607_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1607_right := by decide +kernel

private def box17503_13_gram1608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1607_left.bind (run row17503Orientation.signs 8 0x908490a2a0418490a94040989052a285928582a0a28582a09084954354a1a981938143814081a251215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1608_run0 : Option (Grid 11) := box17503_13_gram1608_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1608_run0_eq : (box17503_13_gram1607_left.bind (run row17503Orientation.signs 8 0x908490a2a0418490a94040989052a285928582a0a28582a09084954354a1a981938143814081a251215053a851a850a8918484a1a381a0818031)) = box17503_13_gram1608_run0 := by decide +kernel

private def box17503_13_gram1608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1608_run0.bind (run row17503Orientation.signs 8 0x908490a2a0418490a94040989052a285928582a0a28582a09084954354a1a981938143814081a2512150))).map Grid.toRows)
private def box17503_13_gram1608_run8 : Option (Grid 11) := box17503_13_gram1608_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1608_run8_eq : (box17503_13_gram1608_run0.bind (run row17503Orientation.signs 8 0x908490a2a0418490a94040989052a285928582a0a28582a09084954354a1a981938143814081a2512150)) = box17503_13_gram1608_run8 := by decide +kernel

private def box17503_13_gram1608_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1608_run8.bind (run row17503Orientation.signs 8 0x908490a2a0418490a94040989052a285928582a0a28582a09084))).map Grid.toRows)
private def box17503_13_gram1608_run16 : Option (Grid 11) := box17503_13_gram1608_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1608_run16_eq : (box17503_13_gram1608_run8.bind (run row17503Orientation.signs 8 0x908490a2a0418490a94040989052a285928582a0a28582a09084)) = box17503_13_gram1608_run16 := by decide +kernel

private def box17503_13_gram1608_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1608_run16.bind (run row17503Orientation.signs 5 0x908490a2a0418490a940))).map Grid.toRows)
private def box17503_13_gram1608_run24 : Option (Grid 11) := box17503_13_gram1608_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1608_run24_eq : (box17503_13_gram1608_run16.bind (run row17503Orientation.signs 5 0x908490a2a0418490a940)) = box17503_13_gram1608_run24 := by decide +kernel

private theorem box17503_13_gram1608_run : box17503_13_gram1607_left.bind (run row17503Orientation.signs 29 0x908490a2a0418490a94040989052a285928582a0a28582a09084954354a1a981938143814081a251215053a851a850a8918484a1a381a0818031) = box17503_13_gram1608_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x908490a2a0418490a94040989052a285928582a0a28582a09084954354a1a981938143814081a251215053a851a850a8918484a1a381a0818031 box17503_13_gram1608_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x908490a2a0418490a94040989052a285928582a0a28582a09084954354a1a981938143814081a2512150 box17503_13_gram1608_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x908490a2a0418490a94040989052a285928582a0a28582a09084 box17503_13_gram1608_run16_eq (box17503_13_gram1608_run24_eq)))

def box17503_13_gram1608 : Tree 11 := .close 29 0x908490a2a0418490a94040989052a285928582a0a28582a09084954354a1a981938143814081a251215053a851a850a8918484a1a381a0818031
private theorem box17503_13_gram1608_checked : box17503_13_gram1608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1607_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1608_run (by decide +kernel)

private def box17503_13_gram1609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1607_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0954354a193814381a251a94153a891a851a884a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1609_run0 : Option (Grid 11) := box17503_13_gram1609_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1609_run0_eq : (box17503_13_gram1607_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0954354a193814381a251a94153a891a851a884a1a381a0818031)) = box17503_13_gram1609_run0 := by decide +kernel

private def box17503_13_gram1609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1609_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0954354a193814381a251))).map Grid.toRows)
private def box17503_13_gram1609_run8 : Option (Grid 11) := box17503_13_gram1609_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1609_run8_eq : (box17503_13_gram1609_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0954354a193814381a251)) = box17503_13_gram1609_run8 := by decide +kernel

private def box17503_13_gram1609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1609_run8.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_13_gram1609_run16 : Option (Grid 11) := box17503_13_gram1609_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1609_run16_eq : (box17503_13_gram1609_run8.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_13_gram1609_run16 := by decide +kernel

private theorem box17503_13_gram1609_run : box17503_13_gram1607_right.bind (run row17503Orientation.signs 19 0xa28582a0a28582a0a28582a0954354a193814381a251a94153a891a851a884a1a381a0818031) = box17503_13_gram1609_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa28582a0a28582a0a28582a0954354a193814381a251a94153a891a851a884a1a381a0818031 box17503_13_gram1609_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a0954354a193814381a251 box17503_13_gram1609_run8_eq (box17503_13_gram1609_run16_eq))

private def box17503_13_gram1609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1609_run16 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1609_left : Option (Grid 11) := box17503_13_gram1609_leftRows.map Grid.ofRows
private theorem box17503_13_gram1609_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1609_run16 0 0 1 10 (132157911031555) false = box17503_13_gram1609_left := by decide +kernel

private def box17503_13_gram1609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1609_run16 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1609_right : Option (Grid 11) := box17503_13_gram1609_rightRows.map Grid.ofRows
private theorem box17503_13_gram1609_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1609_run16 0 0 1 10 (132157911031555) true = box17503_13_gram1609_right := by decide +kernel

private def box17503_13_gram1610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1609_left.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a285a943438182a093a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1610_run0 : Option (Grid 11) := box17503_13_gram1610_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1610_run0_eq : (box17503_13_gram1609_left.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a285a943438182a093a850a89184a94384a140a1a381a081)) = box17503_13_gram1610_run0 := by decide +kernel

private def box17503_13_gram1610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1610_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a285a943438182a0))).map Grid.toRows)
private def box17503_13_gram1610_run8 : Option (Grid 11) := box17503_13_gram1610_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1610_run8_eq : (box17503_13_gram1610_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a121a0a285a943438182a0)) = box17503_13_gram1610_run8 := by decide +kernel

private def box17503_13_gram1610_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1610_run8.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_13_gram1610_run16 : Option (Grid 11) := box17503_13_gram1610_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1610_run16_eq : (box17503_13_gram1610_run8.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_13_gram1610_run16 := by decide +kernel

private theorem box17503_13_gram1610_run : box17503_13_gram1609_left.bind (run row17503Orientation.signs 18 0x8410409890a2905292a121a0a285a943438182a093a850a89184a94384a140a1a381a081) = box17503_13_gram1610_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8410409890a2905292a121a0a285a943438182a093a850a89184a94384a140a1a381a081 box17503_13_gram1610_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8410409890a2905292a121a0a285a943438182a0 box17503_13_gram1610_run8_eq (box17503_13_gram1610_run16_eq))

def box17503_13_gram1610 : Tree 11 := .close 18 0x8410409890a2905292a121a0a285a943438182a093a850a89184a94384a140a1a381a081
private theorem box17503_13_gram1610_checked : box17503_13_gram1610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1609_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1610_run (by decide +kernel)

private def box17503_13_gram1611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1609_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a140a1a941a04191809130409891849084905284909285905295a89285a94395a893a8a943504354a1438182a021a093a853a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1611_run0 : Option (Grid 11) := box17503_13_gram1611_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1611_run0_eq : (box17503_13_gram1609_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a140a1a941a04191809130409891849084905284909285905295a89285a94395a893a8a943504354a1438182a021a093a853a851a850a8a94384a140a1a381a081)) = box17503_13_gram1611_run0 := by decide +kernel

private def box17503_13_gram1611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1611_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a140a1a941a04191809130409891849084905284909285905295a89285a94395a893a8a943504354a1438182a021a093a8))).map Grid.toRows)
private def box17503_13_gram1611_run8 : Option (Grid 11) := box17503_13_gram1611_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1611_run8_eq : (box17503_13_gram1611_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a140a1a941a04191809130409891849084905284909285905295a89285a94395a893a8a943504354a1438182a021a093a8)) = box17503_13_gram1611_run8 := by decide +kernel

private def box17503_13_gram1611_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1611_run8.bind (run row17503Orientation.signs 8 0x4098809490a2905292a140a1a941a04191809130409891849084905284909285905295a89285a94395a8))).map Grid.toRows)
private def box17503_13_gram1611_run16 : Option (Grid 11) := box17503_13_gram1611_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1611_run16_eq : (box17503_13_gram1611_run8.bind (run row17503Orientation.signs 8 0x4098809490a2905292a140a1a941a04191809130409891849084905284909285905295a89285a94395a8)) = box17503_13_gram1611_run16 := by decide +kernel

private def box17503_13_gram1611_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1611_run16.bind (run row17503Orientation.signs 8 0x4098809490a2905292a140a1a941a04191809130409891849084))).map Grid.toRows)
private def box17503_13_gram1611_run24 : Option (Grid 11) := box17503_13_gram1611_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1611_run24_eq : (box17503_13_gram1611_run16.bind (run row17503Orientation.signs 8 0x4098809490a2905292a140a1a941a04191809130409891849084)) = box17503_13_gram1611_run24 := by decide +kernel

private def box17503_13_gram1611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1611_run24.bind (run row17503Orientation.signs 5 0x4098809490a2905292a1))).map Grid.toRows)
private def box17503_13_gram1611_run32 : Option (Grid 11) := box17503_13_gram1611_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1611_run32_eq : (box17503_13_gram1611_run24.bind (run row17503Orientation.signs 5 0x4098809490a2905292a1)) = box17503_13_gram1611_run32 := by decide +kernel

private theorem box17503_13_gram1611_run : box17503_13_gram1609_right.bind (run row17503Orientation.signs 37 0x4098809490a2905292a140a1a941a04191809130409891849084905284909285905295a89285a94395a893a8a943504354a1438182a021a093a853a851a850a8a94384a140a1a381a081) = box17503_13_gram1611_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x4098809490a2905292a140a1a941a04191809130409891849084905284909285905295a89285a94395a893a8a943504354a1438182a021a093a853a851a850a8a94384a140a1a381a081 box17503_13_gram1611_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x4098809490a2905292a140a1a941a04191809130409891849084905284909285905295a89285a94395a893a8a943504354a1438182a021a093a8 box17503_13_gram1611_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x4098809490a2905292a140a1a941a04191809130409891849084905284909285905295a89285a94395a8 box17503_13_gram1611_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x4098809490a2905292a140a1a941a04191809130409891849084 box17503_13_gram1611_run24_eq (box17503_13_gram1611_run32_eq))))

def box17503_13_gram1611 : Tree 11 := .close 37 0x4098809490a2905292a140a1a941a04191809130409891849084905284909285905295a89285a94395a893a8a943504354a1438182a021a093a853a851a850a8a94384a140a1a381a081
private theorem box17503_13_gram1611_checked : box17503_13_gram1611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1609_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1611_run (by decide +kernel)

def box17503_13_gram1609 : Tree 11 := .split 19 0xa28582a0a28582a0a28582a0954354a193814381a251a94153a891a851a884a1a381a0818031 1 10 (132157911031555) box17503_13_gram1610 box17503_13_gram1611
private theorem box17503_13_gram1609_checked : box17503_13_gram1609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1607_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1609_run box17503_13_gram1609_left_eq box17503_13_gram1609_right_eq box17503_13_gram1610_checked box17503_13_gram1611_checked

def box17503_13_gram1607 : Tree 11 := .split 3 0x9031938191a8 1 8 (164169362333132) box17503_13_gram1608 box17503_13_gram1609
private theorem box17503_13_gram1607_checked : box17503_13_gram1607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1606_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1607_run box17503_13_gram1607_left_eq box17503_13_gram1607_right_eq box17503_13_gram1608_checked box17503_13_gram1609_checked

private def box17503_13_gram1612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1606_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_13_gram1612_run0 : Option (Grid 11) := box17503_13_gram1612_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1612_run0_eq : (box17503_13_gram1606_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_13_gram1612_run0 := by decide +kernel

private theorem box17503_13_gram1612_run : box17503_13_gram1606_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_13_gram1612_run0 :=
  box17503_13_gram1612_run0_eq

private def box17503_13_gram1612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1612_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1612_left : Option (Grid 11) := box17503_13_gram1612_leftRows.map Grid.ofRows
private theorem box17503_13_gram1612_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1612_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1612_left := by decide +kernel

private def box17503_13_gram1612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1612_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1612_right : Option (Grid 11) := box17503_13_gram1612_rightRows.map Grid.ofRows
private theorem box17503_13_gram1612_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1612_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1612_right := by decide +kernel

private def box17503_13_gram1613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1612_left.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a28582a0a2859084918354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1613_run0 : Option (Grid 11) := box17503_13_gram1613_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1613_run0_eq : (box17503_13_gram1612_left.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a28582a0a2859084918354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031)) = box17503_13_gram1613_run0 := by decide +kernel

private def box17503_13_gram1613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1613_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a28582a0a2859084918354a1a981938143814081903182a053a8))).map Grid.toRows)
private def box17503_13_gram1613_run8 : Option (Grid 11) := box17503_13_gram1613_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1613_run8_eq : (box17503_13_gram1613_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a28582a0a2859084918354a1a981938143814081903182a053a8)) = box17503_13_gram1613_run8 := by decide +kernel

private def box17503_13_gram1613_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1613_run8.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a28582a0a28590849183))).map Grid.toRows)
private def box17503_13_gram1613_run16 : Option (Grid 11) := box17503_13_gram1613_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1613_run16_eq : (box17503_13_gram1613_run8.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a28582a0a28590849183)) = box17503_13_gram1613_run16 := by decide +kernel

private def box17503_13_gram1613_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1613_run16.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a2859285))).map Grid.toRows)
private def box17503_13_gram1613_run24 : Option (Grid 11) := box17503_13_gram1613_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1613_run24_eq : (box17503_13_gram1613_run16.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a2859285)) = box17503_13_gram1613_run24 := by decide +kernel

private def box17503_13_gram1613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1613_run24.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0))).map Grid.toRows)
private def box17503_13_gram1613_run32 : Option (Grid 11) := box17503_13_gram1613_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1613_run32_eq : (box17503_13_gram1613_run24.bind (run row17503Orientation.signs 8 0xa092905292a190a150a1a04191a021a0)) = box17503_13_gram1613_run32 := by decide +kernel

private theorem box17503_13_gram1613_run : box17503_13_gram1612_left.bind (run row17503Orientation.signs 40 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a28582a0a2859084918354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031) = box17503_13_gram1613_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a28582a0a2859084918354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031 box17503_13_gram1613_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a28582a0a2859084918354a1a981938143814081903182a053a8 box17503_13_gram1613_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a28582a0a28590849183 box17503_13_gram1613_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a2859285 box17503_13_gram1613_run24_eq (box17503_13_gram1613_run32_eq))))

def box17503_13_gram1613 : Tree 11 := .close 40 0xa092905292a190a150a1a04191a021a0a980a9404098a285905282a0a28592859543938182a0a28582a0a2859084918354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031
private theorem box17503_13_gram1613_checked : box17503_13_gram1613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1612_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1613_run (by decide +kernel)

private def box17503_13_gram1614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1612_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a2859381438182a091a8918484a1a0818031))).map Grid.toRows)
private def box17503_13_gram1614_run0 : Option (Grid 11) := box17503_13_gram1614_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1614_run0_eq : (box17503_13_gram1612_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a2859381438182a091a8918484a1a0818031)) = box17503_13_gram1614_run0 := by decide +kernel

private def box17503_13_gram1614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1614_run0.bind (run row17503Orientation.signs 4 0x82a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram1614_run8 : Option (Grid 11) := box17503_13_gram1614_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1614_run8_eq : (box17503_13_gram1614_run0.bind (run row17503Orientation.signs 4 0x82a0a28582a0a285)) = box17503_13_gram1614_run8 := by decide +kernel

private theorem box17503_13_gram1614_run : box17503_13_gram1612_right.bind (run row17503Orientation.signs 12 0x82a0a28582a0a2859381438182a091a8918484a1a0818031) = box17503_13_gram1614_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x82a0a28582a0a2859381438182a091a8918484a1a0818031 box17503_13_gram1614_run0_eq (box17503_13_gram1614_run8_eq)

private def box17503_13_gram1614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1614_run8 0 0 8 10 (-57891074134034) false).map Grid.toRows)
private def box17503_13_gram1614_left : Option (Grid 11) := box17503_13_gram1614_leftRows.map Grid.ofRows
private theorem box17503_13_gram1614_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1614_run8 0 0 8 10 (-57891074134034) false = box17503_13_gram1614_left := by decide +kernel

private def box17503_13_gram1614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1614_run8 0 0 8 10 (-57891074134034) true).map Grid.toRows)
private def box17503_13_gram1614_right : Option (Grid 11) := box17503_13_gram1614_rightRows.map Grid.ofRows
private theorem box17503_13_gram1614_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1614_run8 0 0 8 10 (-57891074134034) true = box17503_13_gram1614_right := by decide +kernel

private def box17503_13_gram1615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1614_left.bind (run row17503Orientation.signs 8 0x409890529285954354a14381408182a093a853a851a850a8a285a94384a1a981a381a081))).map Grid.toRows)
private def box17503_13_gram1615_run0 : Option (Grid 11) := box17503_13_gram1615_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1615_run0_eq : (box17503_13_gram1614_left.bind (run row17503Orientation.signs 8 0x409890529285954354a14381408182a093a853a851a850a8a285a94384a1a981a381a081)) = box17503_13_gram1615_run0 := by decide +kernel

private def box17503_13_gram1615_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1615_run0.bind (run row17503Orientation.signs 8 0x409890529285954354a14381408182a093a853a8))).map Grid.toRows)
private def box17503_13_gram1615_run8 : Option (Grid 11) := box17503_13_gram1615_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1615_run8_eq : (box17503_13_gram1615_run0.bind (run row17503Orientation.signs 8 0x409890529285954354a14381408182a093a853a8)) = box17503_13_gram1615_run8 := by decide +kernel

private def box17503_13_gram1615_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1615_run8.bind (run row17503Orientation.signs 2 0x40989052))).map Grid.toRows)
private def box17503_13_gram1615_run16 : Option (Grid 11) := box17503_13_gram1615_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1615_run16_eq : (box17503_13_gram1615_run8.bind (run row17503Orientation.signs 2 0x40989052)) = box17503_13_gram1615_run16 := by decide +kernel

private theorem box17503_13_gram1615_run : box17503_13_gram1614_left.bind (run row17503Orientation.signs 18 0x409890529285954354a14381408182a093a853a851a850a8a285a94384a1a981a381a081) = box17503_13_gram1615_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x409890529285954354a14381408182a093a853a851a850a8a285a94384a1a981a381a081 box17503_13_gram1615_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x409890529285954354a14381408182a093a853a8 box17503_13_gram1615_run8_eq (box17503_13_gram1615_run16_eq))

def box17503_13_gram1615 : Tree 11 := .close 18 0x409890529285954354a14381408182a093a853a851a850a8a285a94384a1a981a381a081
private theorem box17503_13_gram1615_checked : box17503_13_gram1615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1614_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1615_run (by decide +kernel)

private def box17503_13_gram1616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1614_right.bind (run row17503Orientation.signs 8 0x4098905295a89285a943954354a1a9819381408182a053a851a850a8a285918484a1a381a081))).map Grid.toRows)
private def box17503_13_gram1616_run0 : Option (Grid 11) := box17503_13_gram1616_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1616_run0_eq : (box17503_13_gram1614_right.bind (run row17503Orientation.signs 8 0x4098905295a89285a943954354a1a9819381408182a053a851a850a8a285918484a1a381a081)) = box17503_13_gram1616_run0 := by decide +kernel

private def box17503_13_gram1616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1616_run0.bind (run row17503Orientation.signs 8 0x4098905295a89285a943954354a1a9819381408182a0))).map Grid.toRows)
private def box17503_13_gram1616_run8 : Option (Grid 11) := box17503_13_gram1616_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1616_run8_eq : (box17503_13_gram1616_run0.bind (run row17503Orientation.signs 8 0x4098905295a89285a943954354a1a9819381408182a0)) = box17503_13_gram1616_run8 := by decide +kernel

private def box17503_13_gram1616_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1616_run8.bind (run row17503Orientation.signs 3 0x4098905295a8))).map Grid.toRows)
private def box17503_13_gram1616_run16 : Option (Grid 11) := box17503_13_gram1616_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1616_run16_eq : (box17503_13_gram1616_run8.bind (run row17503Orientation.signs 3 0x4098905295a8)) = box17503_13_gram1616_run16 := by decide +kernel

private theorem box17503_13_gram1616_run : box17503_13_gram1614_right.bind (run row17503Orientation.signs 19 0x4098905295a89285a943954354a1a9819381408182a053a851a850a8a285918484a1a381a081) = box17503_13_gram1616_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x4098905295a89285a943954354a1a9819381408182a053a851a850a8a285918484a1a381a081 box17503_13_gram1616_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x4098905295a89285a943954354a1a9819381408182a0 box17503_13_gram1616_run8_eq (box17503_13_gram1616_run16_eq))

def box17503_13_gram1616 : Tree 11 := .close 19 0x4098905295a89285a943954354a1a9819381408182a053a851a850a8a285918484a1a381a081
private theorem box17503_13_gram1616_checked : box17503_13_gram1616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1614_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1616_run (by decide +kernel)

def box17503_13_gram1614 : Tree 11 := .split 12 0x82a0a28582a0a2859381438182a091a8918484a1a0818031 8 10 (-57891074134034) box17503_13_gram1615 box17503_13_gram1616
private theorem box17503_13_gram1614_checked : box17503_13_gram1614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1612_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1614_run box17503_13_gram1614_left_eq box17503_13_gram1614_right_eq box17503_13_gram1615_checked box17503_13_gram1616_checked

def box17503_13_gram1612 : Tree 11 := .split 2 0xa25151a8 1 8 (164169362333132) box17503_13_gram1613 box17503_13_gram1614
private theorem box17503_13_gram1612_checked : box17503_13_gram1612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1606_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1612_run box17503_13_gram1612_left_eq box17503_13_gram1612_right_eq box17503_13_gram1613_checked box17503_13_gram1614_checked

def box17503_13_gram1606 : Tree 11 := .split 0 0x0 8 10 (-64079977208828) box17503_13_gram1607 box17503_13_gram1612
private theorem box17503_13_gram1606_checked : box17503_13_gram1606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1605_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1606_run box17503_13_gram1606_left_eq box17503_13_gram1606_right_eq box17503_13_gram1607_checked box17503_13_gram1612_checked

private def box17503_13_gram1617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1605_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_13_gram1617_run0 : Option (Grid 11) := box17503_13_gram1617_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1617_run0_eq : (box17503_13_gram1605_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_13_gram1617_run0 := by decide +kernel

private theorem box17503_13_gram1617_run : box17503_13_gram1605_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_13_gram1617_run0 :=
  box17503_13_gram1617_run0_eq

private def box17503_13_gram1617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1617_run0 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram1617_left : Option (Grid 11) := box17503_13_gram1617_leftRows.map Grid.ofRows
private theorem box17503_13_gram1617_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1617_run0 0 0 8 10 (-64079977208828) false = box17503_13_gram1617_left := by decide +kernel

private def box17503_13_gram1617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1617_run0 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram1617_right : Option (Grid 11) := box17503_13_gram1617_rightRows.map Grid.ofRows
private theorem box17503_13_gram1617_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1617_run0 0 0 8 10 (-64079977208828) true = box17503_13_gram1617_right := by decide +kernel

private def box17503_13_gram1618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1617_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_13_gram1618_run0 : Option (Grid 11) := box17503_13_gram1618_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1618_run0_eq : (box17503_13_gram1617_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_13_gram1618_run0 := by decide +kernel

private theorem box17503_13_gram1618_run : box17503_13_gram1617_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_13_gram1618_run0 :=
  box17503_13_gram1618_run0_eq

private def box17503_13_gram1618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1618_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1618_left : Option (Grid 11) := box17503_13_gram1618_leftRows.map Grid.ofRows
private theorem box17503_13_gram1618_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1618_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1618_left := by decide +kernel

private def box17503_13_gram1618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1618_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1618_right : Option (Grid 11) := box17503_13_gram1618_rightRows.map Grid.ofRows
private theorem box17503_13_gram1618_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1618_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1618_right := by decide +kernel

private def box17503_13_gram1619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1618_left.bind (run row17503Orientation.signs 8 0x4098809490a290524081a9419180928591849084849095a8a94390524381408184909285905295a8a2859285a94382a095a893a8a285a94382a093a8a943954354a143814081a25153a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1619_run0 : Option (Grid 11) := box17503_13_gram1619_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1619_run0_eq : (box17503_13_gram1618_left.bind (run row17503Orientation.signs 8 0x4098809490a290524081a9419180928591849084849095a8a94390524381408184909285905295a8a2859285a94382a095a893a8a285a94382a093a8a943954354a143814081a25153a851a850a884a1a3819381a0818031)) = box17503_13_gram1619_run0 := by decide +kernel

private def box17503_13_gram1619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1619_run0.bind (run row17503Orientation.signs 8 0x4098809490a290524081a9419180928591849084849095a8a94390524381408184909285905295a8a2859285a94382a095a893a8a285a94382a093a8a943954354a143814081a251))).map Grid.toRows)
private def box17503_13_gram1619_run8 : Option (Grid 11) := box17503_13_gram1619_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1619_run8_eq : (box17503_13_gram1619_run0.bind (run row17503Orientation.signs 8 0x4098809490a290524081a9419180928591849084849095a8a94390524381408184909285905295a8a2859285a94382a095a893a8a285a94382a093a8a943954354a143814081a251)) = box17503_13_gram1619_run8 := by decide +kernel

private def box17503_13_gram1619_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1619_run8.bind (run row17503Orientation.signs 8 0x4098809490a290524081a9419180928591849084849095a8a94390524381408184909285905295a8a2859285a94382a095a893a8a285a943))).map Grid.toRows)
private def box17503_13_gram1619_run16 : Option (Grid 11) := box17503_13_gram1619_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1619_run16_eq : (box17503_13_gram1619_run8.bind (run row17503Orientation.signs 8 0x4098809490a290524081a9419180928591849084849095a8a94390524381408184909285905295a8a2859285a94382a095a893a8a285a943)) = box17503_13_gram1619_run16 := by decide +kernel

private def box17503_13_gram1619_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1619_run16.bind (run row17503Orientation.signs 8 0x4098809490a290524081a9419180928591849084849095a8a94390524381408184909285905295a8))).map Grid.toRows)
private def box17503_13_gram1619_run24 : Option (Grid 11) := box17503_13_gram1619_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1619_run24_eq : (box17503_13_gram1619_run16.bind (run row17503Orientation.signs 8 0x4098809490a290524081a9419180928591849084849095a8a94390524381408184909285905295a8)) = box17503_13_gram1619_run24 := by decide +kernel

private def box17503_13_gram1619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1619_run24.bind (run row17503Orientation.signs 8 0x4098809490a290524081a9419180928591849084849095a8))).map Grid.toRows)
private def box17503_13_gram1619_run32 : Option (Grid 11) := box17503_13_gram1619_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1619_run32_eq : (box17503_13_gram1619_run24.bind (run row17503Orientation.signs 8 0x4098809490a290524081a9419180928591849084849095a8)) = box17503_13_gram1619_run32 := by decide +kernel

private def box17503_13_gram1619_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1619_run32.bind (run row17503Orientation.signs 4 0x4098809490a29052))).map Grid.toRows)
private def box17503_13_gram1619_run40 : Option (Grid 11) := box17503_13_gram1619_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1619_run40_eq : (box17503_13_gram1619_run32.bind (run row17503Orientation.signs 4 0x4098809490a29052)) = box17503_13_gram1619_run40 := by decide +kernel

private theorem box17503_13_gram1619_run : box17503_13_gram1618_left.bind (run row17503Orientation.signs 44 0x4098809490a290524081a9419180928591849084849095a8a94390524381408184909285905295a8a2859285a94382a095a893a8a285a94382a093a8a943954354a143814081a25153a851a850a884a1a3819381a0818031) = box17503_13_gram1619_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x4098809490a290524081a9419180928591849084849095a8a94390524381408184909285905295a8a2859285a94382a095a893a8a285a94382a093a8a943954354a143814081a25153a851a850a884a1a3819381a0818031 box17503_13_gram1619_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x4098809490a290524081a9419180928591849084849095a8a94390524381408184909285905295a8a2859285a94382a095a893a8a285a94382a093a8a943954354a143814081a251 box17503_13_gram1619_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x4098809490a290524081a9419180928591849084849095a8a94390524381408184909285905295a8a2859285a94382a095a893a8a285a943 box17503_13_gram1619_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x4098809490a290524081a9419180928591849084849095a8a94390524381408184909285905295a8 box17503_13_gram1619_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x4098809490a290524081a9419180928591849084849095a8 box17503_13_gram1619_run32_eq (box17503_13_gram1619_run40_eq)))))

def box17503_13_gram1619 : Tree 11 := .close 44 0x4098809490a290524081a9419180928591849084849095a8a94390524381408184909285905295a8a2859285a94382a095a893a8a285a94382a093a8a943954354a143814081a25153a851a850a884a1a3819381a0818031
private theorem box17503_13_gram1619_checked : box17503_13_gram1619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1618_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1619_run (by decide +kernel)

private def box17503_13_gram1620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1618_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a19381438153a891a851a884a1a38184318031))).map Grid.toRows)
private def box17503_13_gram1620_run0 : Option (Grid 11) := box17503_13_gram1620_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1620_run0_eq : (box17503_13_gram1618_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a19381438153a891a851a884a1a38184318031)) = box17503_13_gram1620_run0 := by decide +kernel

private def box17503_13_gram1620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1620_run0.bind (run row17503Orientation.signs 5 0x93a8a943954354a19381))).map Grid.toRows)
private def box17503_13_gram1620_run8 : Option (Grid 11) := box17503_13_gram1620_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1620_run8_eq : (box17503_13_gram1620_run0.bind (run row17503Orientation.signs 5 0x93a8a943954354a19381)) = box17503_13_gram1620_run8 := by decide +kernel

private theorem box17503_13_gram1620_run : box17503_13_gram1618_right.bind (run row17503Orientation.signs 13 0x93a8a943954354a19381438153a891a851a884a1a38184318031) = box17503_13_gram1620_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a8a943954354a19381438153a891a851a884a1a38184318031 box17503_13_gram1620_run0_eq (box17503_13_gram1620_run8_eq)

private def box17503_13_gram1620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1620_run8 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1620_left : Option (Grid 11) := box17503_13_gram1620_leftRows.map Grid.ofRows
private theorem box17503_13_gram1620_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1620_run8 0 0 1 10 (144535717181143) false = box17503_13_gram1620_left := by decide +kernel

private def box17503_13_gram1620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1620_run8 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1620_right : Option (Grid 11) := box17503_13_gram1620_rightRows.map Grid.ofRows
private theorem box17503_13_gram1620_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1620_run8 0 0 1 10 (144535717181143) true = box17503_13_gram1620_right := by decide +kernel

private def box17503_13_gram1621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1620_left.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381a9418490918095a892859052a94182a09180a2859285905282a095a88295a2859285a943904382a095a893a88295a2859285a94382a095a893a8a9434381a25193a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1621_run0 : Option (Grid 11) := box17503_13_gram1621_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1621_run0_eq : (box17503_13_gram1620_left.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381a9418490918095a892859052a94182a09180a2859285905282a095a88295a2859285a943904382a095a893a88295a2859285a94382a095a893a8a9434381a25193a851a850a8a94384a140a1a381a081)) = box17503_13_gram1621_run0 := by decide +kernel

private def box17503_13_gram1621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1621_run0.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381a9418490918095a892859052a94182a09180a2859285905282a095a88295a2859285a943904382a095a893a88295a2859285a94382a095a893a8a9434381a251))).map Grid.toRows)
private def box17503_13_gram1621_run8 : Option (Grid 11) := box17503_13_gram1621_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1621_run8_eq : (box17503_13_gram1621_run0.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381a9418490918095a892859052a94182a09180a2859285905282a095a88295a2859285a943904382a095a893a88295a2859285a94382a095a893a8a9434381a251)) = box17503_13_gram1621_run8 := by decide +kernel

private def box17503_13_gram1621_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1621_run8.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381a9418490918095a892859052a94182a09180a2859285905282a095a88295a2859285a943904382a095a893a88295a285))).map Grid.toRows)
private def box17503_13_gram1621_run16 : Option (Grid 11) := box17503_13_gram1621_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1621_run16_eq : (box17503_13_gram1621_run8.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381a9418490918095a892859052a94182a09180a2859285905282a095a88295a2859285a943904382a095a893a88295a285)) = box17503_13_gram1621_run16 := by decide +kernel

private def box17503_13_gram1621_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1621_run16.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381a9418490918095a892859052a94182a09180a2859285905282a095a88295a285))).map Grid.toRows)
private def box17503_13_gram1621_run24 : Option (Grid 11) := box17503_13_gram1621_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1621_run24_eq : (box17503_13_gram1621_run16.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381a9418490918095a892859052a94182a09180a2859285905282a095a88295a285)) = box17503_13_gram1621_run24 := by decide +kernel

private def box17503_13_gram1621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1621_run24.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381a9418490918095a892859052a94182a0))).map Grid.toRows)
private def box17503_13_gram1621_run32 : Option (Grid 11) := box17503_13_gram1621_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1621_run32_eq : (box17503_13_gram1621_run24.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381a9418490918095a892859052a94182a0)) = box17503_13_gram1621_run32 := by decide +kernel

private def box17503_13_gram1621_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1621_run32.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381))).map Grid.toRows)
private def box17503_13_gram1621_run40 : Option (Grid 11) := box17503_13_gram1621_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1621_run40_eq : (box17503_13_gram1621_run32.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381)) = box17503_13_gram1621_run40 := by decide +kernel

private def box17503_13_gram1621_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1621_run40.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941))).map Grid.toRows)
private def box17503_13_gram1621_run48 : Option (Grid 11) := box17503_13_gram1621_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1621_run48_eq : (box17503_13_gram1621_run40.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941)) = box17503_13_gram1621_run48 := by decide +kernel

private def box17503_13_gram1621_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1621_run48.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a09180))).map Grid.toRows)
private def box17503_13_gram1621_run56 : Option (Grid 11) := box17503_13_gram1621_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1621_run56_eq : (box17503_13_gram1621_run48.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a09180)) = box17503_13_gram1621_run56 := by decide +kernel

private def box17503_13_gram1621_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1621_run56.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295))).map Grid.toRows)
private def box17503_13_gram1621_run64 : Option (Grid 11) := box17503_13_gram1621_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1621_run64_eq : (box17503_13_gram1621_run56.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295)) = box17503_13_gram1621_run64 := by decide +kernel

private def box17503_13_gram1621_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1621_run64.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941))).map Grid.toRows)
private def box17503_13_gram1621_run72 : Option (Grid 11) := box17503_13_gram1621_run72Rows.map Grid.ofRows
private theorem box17503_13_gram1621_run72_eq : (box17503_13_gram1621_run64.bind (run row17503Orientation.signs 8 0x40988094409390a2a092905292a1a941)) = box17503_13_gram1621_run72 := by decide +kernel

private theorem box17503_13_gram1621_run : box17503_13_gram1620_left.bind (run row17503Orientation.signs 80 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381a9418490918095a892859052a94182a09180a2859285905282a095a88295a2859285a943904382a095a893a88295a2859285a94382a095a893a8a9434381a25193a851a850a8a94384a140a1a381a081) = box17503_13_gram1621_run72 :=
  run_from_eq row17503Orientation.signs 8 72 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381a9418490918095a892859052a94182a09180a2859285905282a095a88295a2859285a943904382a095a893a88295a2859285a94382a095a893a8a9434381a25193a851a850a8a94384a140a1a381a081 box17503_13_gram1621_run0_eq (run_from_eq row17503Orientation.signs 8 64 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381a9418490918095a892859052a94182a09180a2859285905282a095a88295a2859285a943904382a095a893a88295a2859285a94382a095a893a8a9434381a251 box17503_13_gram1621_run8_eq (run_from_eq row17503Orientation.signs 8 56 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381a9418490918095a892859052a94182a09180a2859285905282a095a88295a2859285a943904382a095a893a88295a285 box17503_13_gram1621_run16_eq (run_from_eq row17503Orientation.signs 8 48 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381a9418490918095a892859052a94182a09180a2859285905282a095a88295a285 box17503_13_gram1621_run24_eq (run_from_eq row17503Orientation.signs 8 40 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381a9418490918095a892859052a94182a0 box17503_13_gram1621_run32_eq (run_from_eq row17503Orientation.signs 8 32 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381 box17503_13_gram1621_run40_eq (run_from_eq row17503Orientation.signs 8 24 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941 box17503_13_gram1621_run48_eq (run_from_eq row17503Orientation.signs 8 16 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a09180 box17503_13_gram1621_run56_eq (run_from_eq row17503Orientation.signs 8 8 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295 box17503_13_gram1621_run64_eq (box17503_13_gram1621_run72_eq)))))))))

def box17503_13_gram1621 : Tree 11 := .close 80 0x40988094409390a2a092905292a1a941a28091802130321082a995a832a88295a285928590439052a94182a021a0918095a893a88295a285928590439052a941918095a893a882959285904390524381a9418490918095a892859052a94182a09180a2859285905282a095a88295a2859285a943904382a095a893a88295a2859285a94382a095a893a8a9434381a25193a851a850a8a94384a140a1a381a081
private theorem box17503_13_gram1621_checked : box17503_13_gram1621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1620_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1621_run (by decide +kernel)

private def box17503_13_gram1622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1620_right.bind (run row17503Orientation.signs 8 0x9052908182a021a0a285928582a08295a28582a095a88295a285a94395a893a882959285a94382a095a893a8a9434381a251215093a891a851a850a851a4a94384a154a1a381a081))).map Grid.toRows)
private def box17503_13_gram1622_run0 : Option (Grid 11) := box17503_13_gram1622_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1622_run0_eq : (box17503_13_gram1620_right.bind (run row17503Orientation.signs 8 0x9052908182a021a0a285928582a08295a28582a095a88295a285a94395a893a882959285a94382a095a893a8a9434381a251215093a891a851a850a851a4a94384a154a1a381a081)) = box17503_13_gram1622_run0 := by decide +kernel

private def box17503_13_gram1622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1622_run0.bind (run row17503Orientation.signs 8 0x9052908182a021a0a285928582a08295a28582a095a88295a285a94395a893a882959285a94382a095a893a8a9434381a251215093a891a8))).map Grid.toRows)
private def box17503_13_gram1622_run8 : Option (Grid 11) := box17503_13_gram1622_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1622_run8_eq : (box17503_13_gram1622_run0.bind (run row17503Orientation.signs 8 0x9052908182a021a0a285928582a08295a28582a095a88295a285a94395a893a882959285a94382a095a893a8a9434381a251215093a891a8)) = box17503_13_gram1622_run8 := by decide +kernel

private def box17503_13_gram1622_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1622_run8.bind (run row17503Orientation.signs 8 0x9052908182a021a0a285928582a08295a28582a095a88295a285a94395a893a882959285a94382a0))).map Grid.toRows)
private def box17503_13_gram1622_run16 : Option (Grid 11) := box17503_13_gram1622_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1622_run16_eq : (box17503_13_gram1622_run8.bind (run row17503Orientation.signs 8 0x9052908182a021a0a285928582a08295a28582a095a88295a285a94395a893a882959285a94382a0)) = box17503_13_gram1622_run16 := by decide +kernel

private def box17503_13_gram1622_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1622_run16.bind (run row17503Orientation.signs 8 0x9052908182a021a0a285928582a08295a28582a095a88295))).map Grid.toRows)
private def box17503_13_gram1622_run24 : Option (Grid 11) := box17503_13_gram1622_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1622_run24_eq : (box17503_13_gram1622_run16.bind (run row17503Orientation.signs 8 0x9052908182a021a0a285928582a08295a28582a095a88295)) = box17503_13_gram1622_run24 := by decide +kernel

private def box17503_13_gram1622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1622_run24.bind (run row17503Orientation.signs 4 0x9052908182a021a0))).map Grid.toRows)
private def box17503_13_gram1622_run32 : Option (Grid 11) := box17503_13_gram1622_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1622_run32_eq : (box17503_13_gram1622_run24.bind (run row17503Orientation.signs 4 0x9052908182a021a0)) = box17503_13_gram1622_run32 := by decide +kernel

private theorem box17503_13_gram1622_run : box17503_13_gram1620_right.bind (run row17503Orientation.signs 36 0x9052908182a021a0a285928582a08295a28582a095a88295a285a94395a893a882959285a94382a095a893a8a9434381a251215093a891a851a850a851a4a94384a154a1a381a081) = box17503_13_gram1622_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9052908182a021a0a285928582a08295a28582a095a88295a285a94395a893a882959285a94382a095a893a8a9434381a251215093a891a851a850a851a4a94384a154a1a381a081 box17503_13_gram1622_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9052908182a021a0a285928582a08295a28582a095a88295a285a94395a893a882959285a94382a095a893a8a9434381a251215093a891a8 box17503_13_gram1622_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9052908182a021a0a285928582a08295a28582a095a88295a285a94395a893a882959285a94382a0 box17503_13_gram1622_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9052908182a021a0a285928582a08295a28582a095a88295 box17503_13_gram1622_run24_eq (box17503_13_gram1622_run32_eq))))

private def box17503_13_gram1622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1622_run32 0 0 8 10 (-70268880283622) false).map Grid.toRows)
private def box17503_13_gram1622_left : Option (Grid 11) := box17503_13_gram1622_leftRows.map Grid.ofRows
private theorem box17503_13_gram1622_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1622_run32 0 0 8 10 (-70268880283622) false = box17503_13_gram1622_left := by decide +kernel

private def box17503_13_gram1622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1622_run32 0 0 8 10 (-70268880283622) true).map Grid.toRows)
private def box17503_13_gram1622_right : Option (Grid 11) := box17503_13_gram1622_rightRows.map Grid.ofRows
private theorem box17503_13_gram1622_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1622_run32 0 0 8 10 (-70268880283622) true = box17503_13_gram1622_right := by decide +kernel

private def box17503_13_gram1623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1622_left.bind (run row17503Orientation.signs 8 0x605460929052605292a19081a25165215021918021306120321032a86598509886a7a697829591a46194a943905254a192a143819081a25182a0213064a997a895a893a832a851a8a28591a487a3a94387a184a140a1a381a08191803210))).map Grid.toRows)
private def box17503_13_gram1623_run0 : Option (Grid 11) := box17503_13_gram1623_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1623_run0_eq : (box17503_13_gram1622_left.bind (run row17503Orientation.signs 8 0x605460929052605292a19081a25165215021918021306120321032a86598509886a7a697829591a46194a943905254a192a143819081a25182a0213064a997a895a893a832a851a8a28591a487a3a94387a184a140a1a381a08191803210)) = box17503_13_gram1623_run0 := by decide +kernel

private def box17503_13_gram1623_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1623_run0.bind (run row17503Orientation.signs 8 0x605460929052605292a19081a25165215021918021306120321032a86598509886a7a697829591a46194a943905254a192a143819081a25182a0213064a997a895a893a832a851a8a28591a487a3))).map Grid.toRows)
private def box17503_13_gram1623_run8 : Option (Grid 11) := box17503_13_gram1623_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1623_run8_eq : (box17503_13_gram1623_run0.bind (run row17503Orientation.signs 8 0x605460929052605292a19081a25165215021918021306120321032a86598509886a7a697829591a46194a943905254a192a143819081a25182a0213064a997a895a893a832a851a8a28591a487a3)) = box17503_13_gram1623_run8 := by decide +kernel

private def box17503_13_gram1623_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1623_run8.bind (run row17503Orientation.signs 8 0x605460929052605292a19081a25165215021918021306120321032a86598509886a7a697829591a46194a943905254a192a143819081a25182a0213064a9))).map Grid.toRows)
private def box17503_13_gram1623_run16 : Option (Grid 11) := box17503_13_gram1623_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1623_run16_eq : (box17503_13_gram1623_run8.bind (run row17503Orientation.signs 8 0x605460929052605292a19081a25165215021918021306120321032a86598509886a7a697829591a46194a943905254a192a143819081a25182a0213064a9)) = box17503_13_gram1623_run16 := by decide +kernel

private def box17503_13_gram1623_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1623_run16.bind (run row17503Orientation.signs 8 0x605460929052605292a19081a25165215021918021306120321032a86598509886a7a697829591a46194a9439052))).map Grid.toRows)
private def box17503_13_gram1623_run24 : Option (Grid 11) := box17503_13_gram1623_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1623_run24_eq : (box17503_13_gram1623_run16.bind (run row17503Orientation.signs 8 0x605460929052605292a19081a25165215021918021306120321032a86598509886a7a697829591a46194a9439052)) = box17503_13_gram1623_run24 := by decide +kernel

private def box17503_13_gram1623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1623_run24.bind (run row17503Orientation.signs 8 0x605460929052605292a19081a25165215021918021306120321032a86598))).map Grid.toRows)
private def box17503_13_gram1623_run32 : Option (Grid 11) := box17503_13_gram1623_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1623_run32_eq : (box17503_13_gram1623_run24.bind (run row17503Orientation.signs 8 0x605460929052605292a19081a25165215021918021306120321032a86598)) = box17503_13_gram1623_run32 := by decide +kernel

private def box17503_13_gram1623_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1623_run32.bind (run row17503Orientation.signs 7 0x605460929052605292a19081a251))).map Grid.toRows)
private def box17503_13_gram1623_run40 : Option (Grid 11) := box17503_13_gram1623_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1623_run40_eq : (box17503_13_gram1623_run32.bind (run row17503Orientation.signs 7 0x605460929052605292a19081a251)) = box17503_13_gram1623_run40 := by decide +kernel

private theorem box17503_13_gram1623_run : box17503_13_gram1622_left.bind (run row17503Orientation.signs 47 0x605460929052605292a19081a25165215021918021306120321032a86598509886a7a697829591a46194a943905254a192a143819081a25182a0213064a997a895a893a832a851a8a28591a487a3a94387a184a140a1a381a08191803210) = box17503_13_gram1623_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x605460929052605292a19081a25165215021918021306120321032a86598509886a7a697829591a46194a943905254a192a143819081a25182a0213064a997a895a893a832a851a8a28591a487a3a94387a184a140a1a381a08191803210 box17503_13_gram1623_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x605460929052605292a19081a25165215021918021306120321032a86598509886a7a697829591a46194a943905254a192a143819081a25182a0213064a997a895a893a832a851a8a28591a487a3 box17503_13_gram1623_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x605460929052605292a19081a25165215021918021306120321032a86598509886a7a697829591a46194a943905254a192a143819081a25182a0213064a9 box17503_13_gram1623_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x605460929052605292a19081a25165215021918021306120321032a86598509886a7a697829591a46194a9439052 box17503_13_gram1623_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x605460929052605292a19081a25165215021918021306120321032a86598 box17503_13_gram1623_run32_eq (box17503_13_gram1623_run40_eq)))))

def box17503_13_gram1623 : Tree 11 := .close 47 0x605460929052605292a19081a25165215021918021306120321032a86598509886a7a697829591a46194a943905254a192a143819081a25182a0213064a997a895a893a832a851a8a28591a487a3a94387a184a140a1a381a08191803210
private theorem box17503_13_gram1623_checked : box17503_13_gram1623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1622_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1623_run (by decide +kernel)

private def box17503_13_gram1624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1622_right.bind (run row17503Orientation.signs 8 0x943292a142a1a2913290a280928091808240324042302130321082a932a993a8a29842988295a2859285a9439043905292a14381a251425182a0213095a893a832a851a8a28591a4a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_13_gram1624_run0 : Option (Grid 11) := box17503_13_gram1624_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1624_run0_eq : (box17503_13_gram1622_right.bind (run row17503Orientation.signs 8 0x943292a142a1a2913290a280928091808240324042302130321082a932a993a8a29842988295a2859285a9439043905292a14381a251425182a0213095a893a832a851a8a28591a4a94384a140a1a381a08182a0)) = box17503_13_gram1624_run0 := by decide +kernel

private def box17503_13_gram1624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1624_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2913290a280928091808240324042302130321082a932a993a8a29842988295a2859285a9439043905292a14381a251425182a0213095a893a832a851a8))).map Grid.toRows)
private def box17503_13_gram1624_run8 : Option (Grid 11) := box17503_13_gram1624_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1624_run8_eq : (box17503_13_gram1624_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2913290a280928091808240324042302130321082a932a993a8a29842988295a2859285a9439043905292a14381a251425182a0213095a893a832a851a8)) = box17503_13_gram1624_run8 := by decide +kernel

private def box17503_13_gram1624_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1624_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2913290a280928091808240324042302130321082a932a993a8a29842988295a2859285a9439043905292a14381))).map Grid.toRows)
private def box17503_13_gram1624_run16 : Option (Grid 11) := box17503_13_gram1624_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1624_run16_eq : (box17503_13_gram1624_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2913290a280928091808240324042302130321082a932a993a8a29842988295a2859285a9439043905292a14381)) = box17503_13_gram1624_run16 := by decide +kernel

private def box17503_13_gram1624_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1624_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a2913290a280928091808240324042302130321082a932a993a8a2984298))).map Grid.toRows)
private def box17503_13_gram1624_run24 : Option (Grid 11) := box17503_13_gram1624_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1624_run24_eq : (box17503_13_gram1624_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a2913290a280928091808240324042302130321082a932a993a8a2984298)) = box17503_13_gram1624_run24 := by decide +kernel

private def box17503_13_gram1624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1624_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a2913290a2809280918082403240))).map Grid.toRows)
private def box17503_13_gram1624_run32 : Option (Grid 11) := box17503_13_gram1624_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1624_run32_eq : (box17503_13_gram1624_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a2913290a2809280918082403240)) = box17503_13_gram1624_run32 := by decide +kernel

private def box17503_13_gram1624_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1624_run32.bind (run row17503Orientation.signs 2 0x943292a1))).map Grid.toRows)
private def box17503_13_gram1624_run40 : Option (Grid 11) := box17503_13_gram1624_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1624_run40_eq : (box17503_13_gram1624_run32.bind (run row17503Orientation.signs 2 0x943292a1)) = box17503_13_gram1624_run40 := by decide +kernel

private theorem box17503_13_gram1624_run : box17503_13_gram1622_right.bind (run row17503Orientation.signs 42 0x943292a142a1a2913290a280928091808240324042302130321082a932a993a8a29842988295a2859285a9439043905292a14381a251425182a0213095a893a832a851a8a28591a4a94384a140a1a381a08182a0) = box17503_13_gram1624_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x943292a142a1a2913290a280928091808240324042302130321082a932a993a8a29842988295a2859285a9439043905292a14381a251425182a0213095a893a832a851a8a28591a4a94384a140a1a381a08182a0 box17503_13_gram1624_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x943292a142a1a2913290a280928091808240324042302130321082a932a993a8a29842988295a2859285a9439043905292a14381a251425182a0213095a893a832a851a8 box17503_13_gram1624_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x943292a142a1a2913290a280928091808240324042302130321082a932a993a8a29842988295a2859285a9439043905292a14381 box17503_13_gram1624_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x943292a142a1a2913290a280928091808240324042302130321082a932a993a8a2984298 box17503_13_gram1624_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x943292a142a1a2913290a2809280918082403240 box17503_13_gram1624_run32_eq (box17503_13_gram1624_run40_eq)))))

def box17503_13_gram1624 : Tree 11 := .close 42 0x943292a142a1a2913290a280928091808240324042302130321082a932a993a8a29842988295a2859285a9439043905292a14381a251425182a0213095a893a832a851a8a28591a4a94384a140a1a381a08182a0
private theorem box17503_13_gram1624_checked : box17503_13_gram1624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1622_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1624_run (by decide +kernel)

def box17503_13_gram1622 : Tree 11 := .split 36 0x9052908182a021a0a285928582a08295a28582a095a88295a285a94395a893a882959285a94382a095a893a8a9434381a251215093a891a851a850a851a4a94384a154a1a381a081 8 10 (-70268880283622) box17503_13_gram1623 box17503_13_gram1624
private theorem box17503_13_gram1622_checked : box17503_13_gram1622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1620_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1622_run box17503_13_gram1622_left_eq box17503_13_gram1622_right_eq box17503_13_gram1623_checked box17503_13_gram1624_checked

def box17503_13_gram1620 : Tree 11 := .split 13 0x93a8a943954354a19381438153a891a851a884a1a38184318031 1 10 (144535717181143) box17503_13_gram1621 box17503_13_gram1622
private theorem box17503_13_gram1620_checked : box17503_13_gram1620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1618_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1620_run box17503_13_gram1620_left_eq box17503_13_gram1620_right_eq box17503_13_gram1621_checked box17503_13_gram1622_checked

def box17503_13_gram1618 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (164169362333132) box17503_13_gram1619 box17503_13_gram1620
private theorem box17503_13_gram1618_checked : box17503_13_gram1618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1617_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1618_run box17503_13_gram1618_left_eq box17503_13_gram1618_right_eq box17503_13_gram1619_checked box17503_13_gram1620_checked

private def box17503_13_gram1625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1617_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_13_gram1625_run0 : Option (Grid 11) := box17503_13_gram1625_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1625_run0_eq : (box17503_13_gram1617_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_13_gram1625_run0 := by decide +kernel

private theorem box17503_13_gram1625_run : box17503_13_gram1617_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_13_gram1625_run0 :=
  box17503_13_gram1625_run0_eq

private def box17503_13_gram1625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1625_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1625_left : Option (Grid 11) := box17503_13_gram1625_leftRows.map Grid.ofRows
private theorem box17503_13_gram1625_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1625_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1625_left := by decide +kernel

private def box17503_13_gram1625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1625_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1625_right : Option (Grid 11) := box17503_13_gram1625_rightRows.map Grid.ofRows
private theorem box17503_13_gram1625_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1625_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1625_right := by decide +kernel

private def box17503_13_gram1626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1625_left.bind (run row17503Orientation.signs 8 0x40989052928582a095a8a285a943954382a093a8a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1626_run0 : Option (Grid 11) := box17503_13_gram1626_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1626_run0_eq : (box17503_13_gram1625_left.bind (run row17503Orientation.signs 8 0x40989052928582a095a8a285a943954382a093a8a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031)) = box17503_13_gram1626_run0 := by decide +kernel

private def box17503_13_gram1626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1626_run0.bind (run row17503Orientation.signs 8 0x40989052928582a095a8a285a943954382a093a8a94354a1a981938143814081a2512150))).map Grid.toRows)
private def box17503_13_gram1626_run8 : Option (Grid 11) := box17503_13_gram1626_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1626_run8_eq : (box17503_13_gram1626_run0.bind (run row17503Orientation.signs 8 0x40989052928582a095a8a285a943954382a093a8a94354a1a981938143814081a2512150)) = box17503_13_gram1626_run8 := by decide +kernel

private def box17503_13_gram1626_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1626_run8.bind (run row17503Orientation.signs 8 0x40989052928582a095a8a285a943954382a093a8))).map Grid.toRows)
private def box17503_13_gram1626_run16 : Option (Grid 11) := box17503_13_gram1626_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1626_run16_eq : (box17503_13_gram1626_run8.bind (run row17503Orientation.signs 8 0x40989052928582a095a8a285a943954382a093a8)) = box17503_13_gram1626_run16 := by decide +kernel

private def box17503_13_gram1626_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1626_run16.bind (run row17503Orientation.signs 2 0x40989052))).map Grid.toRows)
private def box17503_13_gram1626_run24 : Option (Grid 11) := box17503_13_gram1626_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1626_run24_eq : (box17503_13_gram1626_run16.bind (run row17503Orientation.signs 2 0x40989052)) = box17503_13_gram1626_run24 := by decide +kernel

private theorem box17503_13_gram1626_run : box17503_13_gram1625_left.bind (run row17503Orientation.signs 26 0x40989052928582a095a8a285a943954382a093a8a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031) = box17503_13_gram1626_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x40989052928582a095a8a285a943954382a093a8a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031 box17503_13_gram1626_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x40989052928582a095a8a285a943954382a093a8a94354a1a981938143814081a2512150 box17503_13_gram1626_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x40989052928582a095a8a285a943954382a093a8 box17503_13_gram1626_run16_eq (box17503_13_gram1626_run24_eq)))

def box17503_13_gram1626 : Tree 11 := .close 26 0x40989052928582a095a8a285a943954382a093a8a94354a1a981938143814081a251215053a851a850a8918484a1a381a0818031
private theorem box17503_13_gram1626_checked : box17503_13_gram1626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1625_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1626_run (by decide +kernel)

private def box17503_13_gram1627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1625_right.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94382a093a8a28582a0a285a94382a0a28582a0954354a193814381a251a94153a891a851a884a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1627_run0 : Option (Grid 11) := box17503_13_gram1627_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1627_run0_eq : (box17503_13_gram1625_right.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94382a093a8a28582a0a285a94382a0a28582a0954354a193814381a251a94153a891a851a884a1a381a0818031)) = box17503_13_gram1627_run0 := by decide +kernel

private def box17503_13_gram1627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1627_run0.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94382a093a8a28582a0a285a94382a0a28582a0954354a193814381a251))).map Grid.toRows)
private def box17503_13_gram1627_run8 : Option (Grid 11) := box17503_13_gram1627_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1627_run8_eq : (box17503_13_gram1627_run0.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94382a093a8a28582a0a285a94382a0a28582a0954354a193814381a251)) = box17503_13_gram1627_run8 := by decide +kernel

private def box17503_13_gram1627_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1627_run8.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94382a093a8a28582a0a285a943))).map Grid.toRows)
private def box17503_13_gram1627_run16 : Option (Grid 11) := box17503_13_gram1627_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1627_run16_eq : (box17503_13_gram1627_run8.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94382a093a8a28582a0a285a943)) = box17503_13_gram1627_run16 := by decide +kernel

private def box17503_13_gram1627_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1627_run16.bind (run row17503Orientation.signs 3 0x93a8a28582a0))).map Grid.toRows)
private def box17503_13_gram1627_run24 : Option (Grid 11) := box17503_13_gram1627_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1627_run24_eq : (box17503_13_gram1627_run16.bind (run row17503Orientation.signs 3 0x93a8a28582a0)) = box17503_13_gram1627_run24 := by decide +kernel

private theorem box17503_13_gram1627_run : box17503_13_gram1625_right.bind (run row17503Orientation.signs 27 0x93a8a28582a0a285a94382a093a8a28582a0a285a94382a0a28582a0954354a193814381a251a94153a891a851a884a1a381a0818031) = box17503_13_gram1627_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x93a8a28582a0a285a94382a093a8a28582a0a285a94382a0a28582a0954354a193814381a251a94153a891a851a884a1a381a0818031 box17503_13_gram1627_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x93a8a28582a0a285a94382a093a8a28582a0a285a94382a0a28582a0954354a193814381a251 box17503_13_gram1627_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x93a8a28582a0a285a94382a093a8a28582a0a285a943 box17503_13_gram1627_run16_eq (box17503_13_gram1627_run24_eq)))

private def box17503_13_gram1627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1627_run24 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1627_left : Option (Grid 11) := box17503_13_gram1627_leftRows.map Grid.ofRows
private theorem box17503_13_gram1627_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1627_run24 0 0 1 10 (144535717181143) false = box17503_13_gram1627_left := by decide +kernel

private def box17503_13_gram1627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1627_run24 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1627_right : Option (Grid 11) := box17503_13_gram1627_rightRows.map Grid.ofRows
private theorem box17503_13_gram1627_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1627_run24 0 0 1 10 (144535717181143) true = box17503_13_gram1627_right := by decide +kernel

private def box17503_13_gram1628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1627_left.bind (run row17503Orientation.signs 8 0x841040989052928582a095a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1628_run0 : Option (Grid 11) := box17503_13_gram1628_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1628_run0_eq : (box17503_13_gram1627_left.bind (run row17503Orientation.signs 8 0x841040989052928582a095a850a8a94384a140a1a381a081)) = box17503_13_gram1628_run0 := by decide +kernel

private def box17503_13_gram1628_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1628_run0.bind (run row17503Orientation.signs 4 0x8410409890529285))).map Grid.toRows)
private def box17503_13_gram1628_run8 : Option (Grid 11) := box17503_13_gram1628_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1628_run8_eq : (box17503_13_gram1628_run0.bind (run row17503Orientation.signs 4 0x8410409890529285)) = box17503_13_gram1628_run8 := by decide +kernel

private theorem box17503_13_gram1628_run : box17503_13_gram1627_left.bind (run row17503Orientation.signs 12 0x841040989052928582a095a850a8a94384a140a1a381a081) = box17503_13_gram1628_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x841040989052928582a095a850a8a94384a140a1a381a081 box17503_13_gram1628_run0_eq (box17503_13_gram1628_run8_eq)

def box17503_13_gram1628 : Tree 11 := .close 12 0x841040989052928582a095a850a8a94384a140a1a381a081
private theorem box17503_13_gram1628_checked : box17503_13_gram1628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1627_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1628_run (by decide +kernel)

private def box17503_13_gram1629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1627_right.bind (run row17503Orientation.signs 8 0x321021a4325442933240431093a8a2984298409882959285a943905221a095a893a8a2859285a943504354a14381425182a021a095a893a853a851a850a8a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1629_run0 : Option (Grid 11) := box17503_13_gram1629_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1629_run0_eq : (box17503_13_gram1627_right.bind (run row17503Orientation.signs 8 0x321021a4325442933240431093a8a2984298409882959285a943905221a095a893a8a2859285a943504354a14381425182a021a095a893a853a851a850a8a94384a154a140a1a381a081)) = box17503_13_gram1629_run0 := by decide +kernel

private def box17503_13_gram1629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1629_run0.bind (run row17503Orientation.signs 8 0x321021a4325442933240431093a8a2984298409882959285a943905221a095a893a8a2859285a943504354a14381425182a021a095a893a853a8))).map Grid.toRows)
private def box17503_13_gram1629_run8 : Option (Grid 11) := box17503_13_gram1629_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1629_run8_eq : (box17503_13_gram1629_run0.bind (run row17503Orientation.signs 8 0x321021a4325442933240431093a8a2984298409882959285a943905221a095a893a8a2859285a943504354a14381425182a021a095a893a853a8)) = box17503_13_gram1629_run8 := by decide +kernel

private def box17503_13_gram1629_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1629_run8.bind (run row17503Orientation.signs 8 0x321021a4325442933240431093a8a2984298409882959285a943905221a095a893a8a2859285a9435043))).map Grid.toRows)
private def box17503_13_gram1629_run16 : Option (Grid 11) := box17503_13_gram1629_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1629_run16_eq : (box17503_13_gram1629_run8.bind (run row17503Orientation.signs 8 0x321021a4325442933240431093a8a2984298409882959285a943905221a095a893a8a2859285a9435043)) = box17503_13_gram1629_run16 := by decide +kernel

private def box17503_13_gram1629_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1629_run16.bind (run row17503Orientation.signs 8 0x321021a4325442933240431093a8a2984298409882959285a943))).map Grid.toRows)
private def box17503_13_gram1629_run24 : Option (Grid 11) := box17503_13_gram1629_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1629_run24_eq : (box17503_13_gram1629_run16.bind (run row17503Orientation.signs 8 0x321021a4325442933240431093a8a2984298409882959285a943)) = box17503_13_gram1629_run24 := by decide +kernel

private def box17503_13_gram1629_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1629_run24.bind (run row17503Orientation.signs 5 0x321021a4325442933240))).map Grid.toRows)
private def box17503_13_gram1629_run32 : Option (Grid 11) := box17503_13_gram1629_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1629_run32_eq : (box17503_13_gram1629_run24.bind (run row17503Orientation.signs 5 0x321021a4325442933240)) = box17503_13_gram1629_run32 := by decide +kernel

private theorem box17503_13_gram1629_run : box17503_13_gram1627_right.bind (run row17503Orientation.signs 37 0x321021a4325442933240431093a8a2984298409882959285a943905221a095a893a8a2859285a943504354a14381425182a021a095a893a853a851a850a8a94384a154a140a1a381a081) = box17503_13_gram1629_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x321021a4325442933240431093a8a2984298409882959285a943905221a095a893a8a2859285a943504354a14381425182a021a095a893a853a851a850a8a94384a154a140a1a381a081 box17503_13_gram1629_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x321021a4325442933240431093a8a2984298409882959285a943905221a095a893a8a2859285a943504354a14381425182a021a095a893a853a8 box17503_13_gram1629_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x321021a4325442933240431093a8a2984298409882959285a943905221a095a893a8a2859285a9435043 box17503_13_gram1629_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a4325442933240431093a8a2984298409882959285a943 box17503_13_gram1629_run24_eq (box17503_13_gram1629_run32_eq))))

def box17503_13_gram1629 : Tree 11 := .close 37 0x321021a4325442933240431093a8a2984298409882959285a943905221a095a893a8a2859285a943504354a14381425182a021a095a893a853a851a850a8a94384a154a140a1a381a081
private theorem box17503_13_gram1629_checked : box17503_13_gram1629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1627_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1629_run (by decide +kernel)

def box17503_13_gram1627 : Tree 11 := .split 27 0x93a8a28582a0a285a94382a093a8a28582a0a285a94382a0a28582a0954354a193814381a251a94153a891a851a884a1a381a0818031 1 10 (144535717181143) box17503_13_gram1628 box17503_13_gram1629
private theorem box17503_13_gram1627_checked : box17503_13_gram1627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1625_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1627_run box17503_13_gram1627_left_eq box17503_13_gram1627_right_eq box17503_13_gram1628_checked box17503_13_gram1629_checked

def box17503_13_gram1625 : Tree 11 := .split 1 0x91a8 1 8 (164169362333132) box17503_13_gram1626 box17503_13_gram1627
private theorem box17503_13_gram1625_checked : box17503_13_gram1625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1617_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1625_run box17503_13_gram1625_left_eq box17503_13_gram1625_right_eq box17503_13_gram1626_checked box17503_13_gram1627_checked

def box17503_13_gram1617 : Tree 11 := .split 1 0x91a4 8 10 (-64079977208828) box17503_13_gram1618 box17503_13_gram1625
private theorem box17503_13_gram1617_checked : box17503_13_gram1617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1605_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1617_run box17503_13_gram1617_left_eq box17503_13_gram1617_right_eq box17503_13_gram1618_checked box17503_13_gram1625_checked

def box17503_13_gram1605 : Tree 11 := .split 0 0x0 1 10 (138346814106349) box17503_13_gram1606 box17503_13_gram1617
theorem box17503_13_gram1605_checked : box17503_13_gram1605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1604_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1605_run box17503_13_gram1605_left_eq box17503_13_gram1605_right_eq box17503_13_gram1606_checked box17503_13_gram1617_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
