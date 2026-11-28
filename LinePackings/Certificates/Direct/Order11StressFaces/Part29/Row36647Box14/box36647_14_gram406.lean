module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram386_right.bind (run row36647Orientation.signs 3 0x43a8a465a265))).map Grid.toRows)
private def box36647_14_gram406_run0 : Option (Grid 11) := box36647_14_gram406_run0Rows.map Grid.ofRows
private theorem box36647_14_gram406_run0_eq : (box36647_14_gram386_right.bind (run row36647Orientation.signs 3 0x43a8a465a265)) = box36647_14_gram406_run0 := by decide +kernel

private theorem box36647_14_gram406_run : box36647_14_gram386_right.bind (run row36647Orientation.signs 3 0x43a8a465a265) = box36647_14_gram406_run0 :=
  box36647_14_gram406_run0_eq

private def box36647_14_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram406_run0 0 0 4 5 (15741129565987) false).map Grid.toRows)
private def box36647_14_gram406_left : Option (Grid 11) := box36647_14_gram406_leftRows.map Grid.ofRows
private theorem box36647_14_gram406_left_eq : splitChild? row36647Orientation.signs box36647_14_gram406_run0 0 0 4 5 (15741129565987) false = box36647_14_gram406_left := by decide +kernel

private def box36647_14_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram406_run0 0 0 4 5 (15741129565987) true).map Grid.toRows)
private def box36647_14_gram406_right : Option (Grid 11) := box36647_14_gram406_rightRows.map Grid.ofRows
private theorem box36647_14_gram406_right_eq : splitChild? row36647Orientation.signs box36647_14_gram406_run0 0 0 4 5 (15741129565987) true = box36647_14_gram406_right := by decide +kernel

private def box36647_14_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram406_left.bind (run row36647Orientation.signs 6 0x915421544265a05260525041))).map Grid.toRows)
private def box36647_14_gram407_run0 : Option (Grid 11) := box36647_14_gram407_run0Rows.map Grid.ofRows
private theorem box36647_14_gram407_run0_eq : (box36647_14_gram406_left.bind (run row36647Orientation.signs 6 0x915421544265a05260525041)) = box36647_14_gram407_run0 := by decide +kernel

private theorem box36647_14_gram407_run : box36647_14_gram406_left.bind (run row36647Orientation.signs 6 0x915421544265a05260525041) = box36647_14_gram407_run0 :=
  box36647_14_gram407_run0_eq

private def box36647_14_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram407_run0 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram407_left : Option (Grid 11) := box36647_14_gram407_leftRows.map Grid.ofRows
private theorem box36647_14_gram407_left_eq : splitChild? row36647Orientation.signs box36647_14_gram407_run0 0 0 4 6 (-163680793849423) false = box36647_14_gram407_left := by decide +kernel

private def box36647_14_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram407_run0 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram407_right : Option (Grid 11) := box36647_14_gram407_rightRows.map Grid.ofRows
private theorem box36647_14_gram407_right_eq : splitChild? row36647Orientation.signs box36647_14_gram407_run0 0 0 4 6 (-163680793849423) true = box36647_14_gram407_right := by decide +kernel

private def box36647_14_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram407_left.bind (run row36647Orientation.signs 3 0x869461949864))).map Grid.toRows)
private def box36647_14_gram408_run0 : Option (Grid 11) := box36647_14_gram408_run0Rows.map Grid.ofRows
private theorem box36647_14_gram408_run0_eq : (box36647_14_gram407_left.bind (run row36647Orientation.signs 3 0x869461949864)) = box36647_14_gram408_run0 := by decide +kernel

private theorem box36647_14_gram408_run : box36647_14_gram407_left.bind (run row36647Orientation.signs 3 0x869461949864) = box36647_14_gram408_run0 :=
  box36647_14_gram408_run0_eq

private def box36647_14_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram408_run0 0 0 5 6 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram408_left : Option (Grid 11) := box36647_14_gram408_leftRows.map Grid.ofRows
private theorem box36647_14_gram408_left_eq : splitChild? row36647Orientation.signs box36647_14_gram408_run0 0 0 5 6 (139024183135517) false = box36647_14_gram408_left := by decide +kernel

private def box36647_14_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram408_run0 0 0 5 6 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram408_right : Option (Grid 11) := box36647_14_gram408_rightRows.map Grid.ofRows
private theorem box36647_14_gram408_right_eq : splitChild? row36647Orientation.signs box36647_14_gram408_run0 0 0 5 6 (139024183135517) true = box36647_14_gram408_right := by decide +kernel

private def box36647_14_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram408_left.bind (run row36647Orientation.signs 8 0x85a680658754865485a6865485a68654904185a686a49154405282a67495a465a2654265216595648564))).map Grid.toRows)
private def box36647_14_gram409_run0 : Option (Grid 11) := box36647_14_gram409_run0Rows.map Grid.ofRows
private theorem box36647_14_gram409_run0_eq : (box36647_14_gram408_left.bind (run row36647Orientation.signs 8 0x85a680658754865485a6865485a68654904185a686a49154405282a67495a465a2654265216595648564)) = box36647_14_gram409_run0 := by decide +kernel

private def box36647_14_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram409_run0.bind (run row36647Orientation.signs 8 0x85a680658754865485a6865485a68654904185a686a491544052))).map Grid.toRows)
private def box36647_14_gram409_run8 : Option (Grid 11) := box36647_14_gram409_run8Rows.map Grid.ofRows
private theorem box36647_14_gram409_run8_eq : (box36647_14_gram409_run0.bind (run row36647Orientation.signs 8 0x85a680658754865485a6865485a68654904185a686a491544052)) = box36647_14_gram409_run8 := by decide +kernel

private def box36647_14_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram409_run8.bind (run row36647Orientation.signs 5 0x85a680658754865485a6))).map Grid.toRows)
private def box36647_14_gram409_run16 : Option (Grid 11) := box36647_14_gram409_run16Rows.map Grid.ofRows
private theorem box36647_14_gram409_run16_eq : (box36647_14_gram409_run8.bind (run row36647Orientation.signs 5 0x85a680658754865485a6)) = box36647_14_gram409_run16 := by decide +kernel

private theorem box36647_14_gram409_run : box36647_14_gram408_left.bind (run row36647Orientation.signs 21 0x85a680658754865485a6865485a68654904185a686a49154405282a67495a465a2654265216595648564) = box36647_14_gram409_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x85a680658754865485a6865485a68654904185a686a49154405282a67495a465a2654265216595648564 box36647_14_gram409_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x85a680658754865485a6865485a68654904185a686a491544052 box36647_14_gram409_run8_eq (box36647_14_gram409_run16_eq))

private def box36647_14_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram409_run16 0 0 4 5 (9576976887510) false).map Grid.toRows)
private def box36647_14_gram409_left : Option (Grid 11) := box36647_14_gram409_leftRows.map Grid.ofRows
private theorem box36647_14_gram409_left_eq : splitChild? row36647Orientation.signs box36647_14_gram409_run16 0 0 4 5 (9576976887510) false = box36647_14_gram409_left := by decide +kernel

private def box36647_14_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram409_run16 0 0 4 5 (9576976887510) true).map Grid.toRows)
private def box36647_14_gram409_right : Option (Grid 11) := box36647_14_gram409_rightRows.map Grid.ofRows
private theorem box36647_14_gram409_right_eq : splitChild? row36647Orientation.signs box36647_14_gram409_run16 0 0 4 5 (9576976887510) true = box36647_14_gram409_right := by decide +kernel

private def box36647_14_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram409_left.bind (run row36647Orientation.signs 8 0x823082a686a53274725474924382854132708160821085a682a68096749542658194956498548654915481546154708360525041))).map Grid.toRows)
private def box36647_14_gram410_run0 : Option (Grid 11) := box36647_14_gram410_run0Rows.map Grid.ofRows
private theorem box36647_14_gram410_run0_eq : (box36647_14_gram409_left.bind (run row36647Orientation.signs 8 0x823082a686a53274725474924382854132708160821085a682a68096749542658194956498548654915481546154708360525041)) = box36647_14_gram410_run0 := by decide +kernel

private def box36647_14_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram410_run0.bind (run row36647Orientation.signs 8 0x823082a686a53274725474924382854132708160821085a682a680967495426581949564))).map Grid.toRows)
private def box36647_14_gram410_run8 : Option (Grid 11) := box36647_14_gram410_run8Rows.map Grid.ofRows
private theorem box36647_14_gram410_run8_eq : (box36647_14_gram410_run0.bind (run row36647Orientation.signs 8 0x823082a686a53274725474924382854132708160821085a682a680967495426581949564)) = box36647_14_gram410_run8 := by decide +kernel

private def box36647_14_gram410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram410_run8.bind (run row36647Orientation.signs 8 0x823082a686a53274725474924382854132708160))).map Grid.toRows)
private def box36647_14_gram410_run16 : Option (Grid 11) := box36647_14_gram410_run16Rows.map Grid.ofRows
private theorem box36647_14_gram410_run16_eq : (box36647_14_gram410_run8.bind (run row36647Orientation.signs 8 0x823082a686a53274725474924382854132708160)) = box36647_14_gram410_run16 := by decide +kernel

private def box36647_14_gram410_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram410_run16.bind (run row36647Orientation.signs 2 0x823082a6))).map Grid.toRows)
private def box36647_14_gram410_run24 : Option (Grid 11) := box36647_14_gram410_run24Rows.map Grid.ofRows
private theorem box36647_14_gram410_run24_eq : (box36647_14_gram410_run16.bind (run row36647Orientation.signs 2 0x823082a6)) = box36647_14_gram410_run24 := by decide +kernel

private theorem box36647_14_gram410_run : box36647_14_gram409_left.bind (run row36647Orientation.signs 26 0x823082a686a53274725474924382854132708160821085a682a68096749542658194956498548654915481546154708360525041) = box36647_14_gram410_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x823082a686a53274725474924382854132708160821085a682a68096749542658194956498548654915481546154708360525041 box36647_14_gram410_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x823082a686a53274725474924382854132708160821085a682a680967495426581949564 box36647_14_gram410_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x823082a686a53274725474924382854132708160 box36647_14_gram410_run16_eq (box36647_14_gram410_run24_eq)))

def box36647_14_gram410 : Tree 11 := .close 26 0x823082a686a53274725474924382854132708160821085a682a68096749542658194956498548654915481546154708360525041
private theorem box36647_14_gram410_checked : box36647_14_gram410.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram409_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram410_run (by decide +kernel)

private def box36647_14_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram409_right.bind (run row36647Orientation.signs 8 0xa120a09880659854865460528542a06150619041821082a985a692a681a6a165216580658194a984a9649854865491546154405250615041a4654265619495649154))).map Grid.toRows)
private def box36647_14_gram411_run0 : Option (Grid 11) := box36647_14_gram411_run0Rows.map Grid.ofRows
private theorem box36647_14_gram411_run0_eq : (box36647_14_gram409_right.bind (run row36647Orientation.signs 8 0xa120a09880659854865460528542a06150619041821082a985a692a681a6a165216580658194a984a9649854865491546154405250615041a4654265619495649154)) = box36647_14_gram411_run0 := by decide +kernel

private def box36647_14_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram411_run0.bind (run row36647Orientation.signs 8 0xa120a09880659854865460528542a06150619041821082a985a692a681a6a165216580658194a984a9649854865491546154))).map Grid.toRows)
private def box36647_14_gram411_run8 : Option (Grid 11) := box36647_14_gram411_run8Rows.map Grid.ofRows
private theorem box36647_14_gram411_run8_eq : (box36647_14_gram411_run0.bind (run row36647Orientation.signs 8 0xa120a09880659854865460528542a06150619041821082a985a692a681a6a165216580658194a984a9649854865491546154)) = box36647_14_gram411_run8 := by decide +kernel

private def box36647_14_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram411_run8.bind (run row36647Orientation.signs 8 0xa120a09880659854865460528542a06150619041821082a985a692a681a6a1652165))).map Grid.toRows)
private def box36647_14_gram411_run16 : Option (Grid 11) := box36647_14_gram411_run16Rows.map Grid.ofRows
private theorem box36647_14_gram411_run16_eq : (box36647_14_gram411_run8.bind (run row36647Orientation.signs 8 0xa120a09880659854865460528542a06150619041821082a985a692a681a6a1652165)) = box36647_14_gram411_run16 := by decide +kernel

private def box36647_14_gram411_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram411_run16.bind (run row36647Orientation.signs 8 0xa120a09880659854865460528542a0615061))).map Grid.toRows)
private def box36647_14_gram411_run24 : Option (Grid 11) := box36647_14_gram411_run24Rows.map Grid.ofRows
private theorem box36647_14_gram411_run24_eq : (box36647_14_gram411_run16.bind (run row36647Orientation.signs 8 0xa120a09880659854865460528542a0615061)) = box36647_14_gram411_run24 := by decide +kernel

private def box36647_14_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram411_run24.bind (run row36647Orientation.signs 1 0xa120))).map Grid.toRows)
private def box36647_14_gram411_run32 : Option (Grid 11) := box36647_14_gram411_run32Rows.map Grid.ofRows
private theorem box36647_14_gram411_run32_eq : (box36647_14_gram411_run24.bind (run row36647Orientation.signs 1 0xa120)) = box36647_14_gram411_run32 := by decide +kernel

private theorem box36647_14_gram411_run : box36647_14_gram409_right.bind (run row36647Orientation.signs 33 0xa120a09880659854865460528542a06150619041821082a985a692a681a6a165216580658194a984a9649854865491546154405250615041a4654265619495649154) = box36647_14_gram411_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0xa120a09880659854865460528542a06150619041821082a985a692a681a6a165216580658194a984a9649854865491546154405250615041a4654265619495649154 box36647_14_gram411_run0_eq (run_from_eq row36647Orientation.signs 8 17 0xa120a09880659854865460528542a06150619041821082a985a692a681a6a165216580658194a984a9649854865491546154 box36647_14_gram411_run8_eq (run_from_eq row36647Orientation.signs 8 9 0xa120a09880659854865460528542a06150619041821082a985a692a681a6a1652165 box36647_14_gram411_run16_eq (run_from_eq row36647Orientation.signs 8 1 0xa120a09880659854865460528542a0615061 box36647_14_gram411_run24_eq (box36647_14_gram411_run32_eq))))

def box36647_14_gram411 : Tree 11 := .close 33 0xa120a09880659854865460528542a06150619041821082a985a692a681a6a165216580658194a984a9649854865491546154405250615041a4654265619495649154
private theorem box36647_14_gram411_checked : box36647_14_gram411.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram409_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram411_run (by decide +kernel)

def box36647_14_gram409 : Tree 11 := .split 21 0x85a680658754865485a6865485a68654904185a686a49154405282a67495a465a2654265216595648564 4 5 (9576976887510) box36647_14_gram410 box36647_14_gram411
private theorem box36647_14_gram409_checked : box36647_14_gram409.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram408_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram409_run box36647_14_gram409_left_eq box36647_14_gram409_right_eq box36647_14_gram410_checked box36647_14_gram411_checked

private def box36647_14_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram408_right.bind (run row36647Orientation.signs 8 0x85a6904186a4a984a96482a6a465a265426521654065956450626052))).map Grid.toRows)
private def box36647_14_gram412_run0 : Option (Grid 11) := box36647_14_gram412_run0Rows.map Grid.ofRows
private theorem box36647_14_gram412_run0_eq : (box36647_14_gram408_right.bind (run row36647Orientation.signs 8 0x85a6904186a4a984a96482a6a465a265426521654065956450626052)) = box36647_14_gram412_run0 := by decide +kernel

private def box36647_14_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram412_run0.bind (run row36647Orientation.signs 6 0x85a6904186a4a984a96482a6))).map Grid.toRows)
private def box36647_14_gram412_run8 : Option (Grid 11) := box36647_14_gram412_run8Rows.map Grid.ofRows
private theorem box36647_14_gram412_run8_eq : (box36647_14_gram412_run0.bind (run row36647Orientation.signs 6 0x85a6904186a4a984a96482a6)) = box36647_14_gram412_run8 := by decide +kernel

private theorem box36647_14_gram412_run : box36647_14_gram408_right.bind (run row36647Orientation.signs 14 0x85a6904186a4a984a96482a6a465a265426521654065956450626052) = box36647_14_gram412_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x85a6904186a4a984a96482a6a465a265426521654065956450626052 box36647_14_gram412_run0_eq (box36647_14_gram412_run8_eq)

private def box36647_14_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram412_run8 0 0 4 5 (9576976887510) false).map Grid.toRows)
private def box36647_14_gram412_left : Option (Grid 11) := box36647_14_gram412_leftRows.map Grid.ofRows
private theorem box36647_14_gram412_left_eq : splitChild? row36647Orientation.signs box36647_14_gram412_run8 0 0 4 5 (9576976887510) false = box36647_14_gram412_left := by decide +kernel

private def box36647_14_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram412_run8 0 0 4 5 (9576976887510) true).map Grid.toRows)
private def box36647_14_gram412_right : Option (Grid 11) := box36647_14_gram412_rightRows.map Grid.ofRows
private theorem box36647_14_gram412_right_eq : splitChild? row36647Orientation.signs box36647_14_gram412_run8 0 0 4 5 (9576976887510) true = box36647_14_gram412_right := by decide +kernel

private def box36647_14_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram412_left.bind (run row36647Orientation.signs 8 0x432121a0327031606320a0988096908663843274a964985486547254a154708343828742854290413270821082a985a680967495a465426581949564985486549254915481546154315490547062a052605240525041))).map Grid.toRows)
private def box36647_14_gram413_run0 : Option (Grid 11) := box36647_14_gram413_run0Rows.map Grid.ofRows
private theorem box36647_14_gram413_run0_eq : (box36647_14_gram412_left.bind (run row36647Orientation.signs 8 0x432121a0327031606320a0988096908663843274a964985486547254a154708343828742854290413270821082a985a680967495a465426581949564985486549254915481546154315490547062a052605240525041)) = box36647_14_gram413_run0 := by decide +kernel

private def box36647_14_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram413_run0.bind (run row36647Orientation.signs 8 0x432121a0327031606320a0988096908663843274a964985486547254a154708343828742854290413270821082a985a680967495a46542658194956498548654925491548154))).map Grid.toRows)
private def box36647_14_gram413_run8 : Option (Grid 11) := box36647_14_gram413_run8Rows.map Grid.ofRows
private theorem box36647_14_gram413_run8_eq : (box36647_14_gram413_run0.bind (run row36647Orientation.signs 8 0x432121a0327031606320a0988096908663843274a964985486547254a154708343828742854290413270821082a985a680967495a46542658194956498548654925491548154)) = box36647_14_gram413_run8 := by decide +kernel

private def box36647_14_gram413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram413_run8.bind (run row36647Orientation.signs 8 0x432121a0327031606320a0988096908663843274a964985486547254a154708343828742854290413270821082a985a680967495a465))).map Grid.toRows)
private def box36647_14_gram413_run16 : Option (Grid 11) := box36647_14_gram413_run16Rows.map Grid.ofRows
private theorem box36647_14_gram413_run16_eq : (box36647_14_gram413_run8.bind (run row36647Orientation.signs 8 0x432121a0327031606320a0988096908663843274a964985486547254a154708343828742854290413270821082a985a680967495a465)) = box36647_14_gram413_run16 := by decide +kernel

private def box36647_14_gram413_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram413_run16.bind (run row36647Orientation.signs 8 0x432121a0327031606320a0988096908663843274a964985486547254a1547083438287428542))).map Grid.toRows)
private def box36647_14_gram413_run24 : Option (Grid 11) := box36647_14_gram413_run24Rows.map Grid.ofRows
private theorem box36647_14_gram413_run24_eq : (box36647_14_gram413_run16.bind (run row36647Orientation.signs 8 0x432121a0327031606320a0988096908663843274a964985486547254a1547083438287428542)) = box36647_14_gram413_run24 := by decide +kernel

private def box36647_14_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram413_run24.bind (run row36647Orientation.signs 8 0x432121a0327031606320a0988096908663843274a964))).map Grid.toRows)
private def box36647_14_gram413_run32 : Option (Grid 11) := box36647_14_gram413_run32Rows.map Grid.ofRows
private theorem box36647_14_gram413_run32_eq : (box36647_14_gram413_run24.bind (run row36647Orientation.signs 8 0x432121a0327031606320a0988096908663843274a964)) = box36647_14_gram413_run32 := by decide +kernel

private def box36647_14_gram413_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram413_run32.bind (run row36647Orientation.signs 3 0x432121a03270))).map Grid.toRows)
private def box36647_14_gram413_run40 : Option (Grid 11) := box36647_14_gram413_run40Rows.map Grid.ofRows
private theorem box36647_14_gram413_run40_eq : (box36647_14_gram413_run32.bind (run row36647Orientation.signs 3 0x432121a03270)) = box36647_14_gram413_run40 := by decide +kernel

private theorem box36647_14_gram413_run : box36647_14_gram412_left.bind (run row36647Orientation.signs 43 0x432121a0327031606320a0988096908663843274a964985486547254a154708343828742854290413270821082a985a680967495a465426581949564985486549254915481546154315490547062a052605240525041) = box36647_14_gram413_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x432121a0327031606320a0988096908663843274a964985486547254a154708343828742854290413270821082a985a680967495a465426581949564985486549254915481546154315490547062a052605240525041 box36647_14_gram413_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x432121a0327031606320a0988096908663843274a964985486547254a154708343828742854290413270821082a985a680967495a46542658194956498548654925491548154 box36647_14_gram413_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x432121a0327031606320a0988096908663843274a964985486547254a154708343828742854290413270821082a985a680967495a465 box36647_14_gram413_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x432121a0327031606320a0988096908663843274a964985486547254a1547083438287428542 box36647_14_gram413_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x432121a0327031606320a0988096908663843274a964 box36647_14_gram413_run32_eq (box36647_14_gram413_run40_eq)))))

def box36647_14_gram413 : Tree 11 := .close 43 0x432121a0327031606320a0988096908663843274a964985486547254a154708343828742854290413270821082a985a680967495a465426581949564985486549254915481546154315490547062a052605240525041
private theorem box36647_14_gram413_checked : box36647_14_gram413.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram412_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram413_run (by decide +kernel)

private def box36647_14_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram412_right.bind (run row36647Orientation.signs 8 0xa210a0988096a98686a5a1659854215461528542a0618610821082a985a681a6a165216580658654615461525061904185a692a62165859481946194865491546152405242659564985460525041))).map Grid.toRows)
private def box36647_14_gram414_run0 : Option (Grid 11) := box36647_14_gram414_run0Rows.map Grid.ofRows
private theorem box36647_14_gram414_run0_eq : (box36647_14_gram412_right.bind (run row36647Orientation.signs 8 0xa210a0988096a98686a5a1659854215461528542a0618610821082a985a681a6a165216580658654615461525061904185a692a62165859481946194865491546152405242659564985460525041)) = box36647_14_gram414_run0 := by decide +kernel

private def box36647_14_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram414_run0.bind (run row36647Orientation.signs 8 0xa210a0988096a98686a5a1659854215461528542a0618610821082a985a681a6a165216580658654615461525061904185a692a621658594819461948654))).map Grid.toRows)
private def box36647_14_gram414_run8 : Option (Grid 11) := box36647_14_gram414_run8Rows.map Grid.ofRows
private theorem box36647_14_gram414_run8_eq : (box36647_14_gram414_run0.bind (run row36647Orientation.signs 8 0xa210a0988096a98686a5a1659854215461528542a0618610821082a985a681a6a165216580658654615461525061904185a692a621658594819461948654)) = box36647_14_gram414_run8 := by decide +kernel

private def box36647_14_gram414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram414_run8.bind (run row36647Orientation.signs 8 0xa210a0988096a98686a5a1659854215461528542a0618610821082a985a681a6a165216580658654615461525061))).map Grid.toRows)
private def box36647_14_gram414_run16 : Option (Grid 11) := box36647_14_gram414_run16Rows.map Grid.ofRows
private theorem box36647_14_gram414_run16_eq : (box36647_14_gram414_run8.bind (run row36647Orientation.signs 8 0xa210a0988096a98686a5a1659854215461528542a0618610821082a985a681a6a165216580658654615461525061)) = box36647_14_gram414_run16 := by decide +kernel

private def box36647_14_gram414_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram414_run16.bind (run row36647Orientation.signs 8 0xa210a0988096a98686a5a1659854215461528542a0618610821082a985a6))).map Grid.toRows)
private def box36647_14_gram414_run24 : Option (Grid 11) := box36647_14_gram414_run24Rows.map Grid.ofRows
private theorem box36647_14_gram414_run24_eq : (box36647_14_gram414_run16.bind (run row36647Orientation.signs 8 0xa210a0988096a98686a5a1659854215461528542a0618610821082a985a6)) = box36647_14_gram414_run24 := by decide +kernel

private def box36647_14_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram414_run24.bind (run row36647Orientation.signs 7 0xa210a0988096a98686a5a1659854))).map Grid.toRows)
private def box36647_14_gram414_run32 : Option (Grid 11) := box36647_14_gram414_run32Rows.map Grid.ofRows
private theorem box36647_14_gram414_run32_eq : (box36647_14_gram414_run24.bind (run row36647Orientation.signs 7 0xa210a0988096a98686a5a1659854)) = box36647_14_gram414_run32 := by decide +kernel

private theorem box36647_14_gram414_run : box36647_14_gram412_right.bind (run row36647Orientation.signs 39 0xa210a0988096a98686a5a1659854215461528542a0618610821082a985a681a6a165216580658654615461525061904185a692a62165859481946194865491546152405242659564985460525041) = box36647_14_gram414_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0xa210a0988096a98686a5a1659854215461528542a0618610821082a985a681a6a165216580658654615461525061904185a692a62165859481946194865491546152405242659564985460525041 box36647_14_gram414_run0_eq (run_from_eq row36647Orientation.signs 8 23 0xa210a0988096a98686a5a1659854215461528542a0618610821082a985a681a6a165216580658654615461525061904185a692a621658594819461948654 box36647_14_gram414_run8_eq (run_from_eq row36647Orientation.signs 8 15 0xa210a0988096a98686a5a1659854215461528542a0618610821082a985a681a6a165216580658654615461525061 box36647_14_gram414_run16_eq (run_from_eq row36647Orientation.signs 8 7 0xa210a0988096a98686a5a1659854215461528542a0618610821082a985a6 box36647_14_gram414_run24_eq (box36647_14_gram414_run32_eq))))

def box36647_14_gram414 : Tree 11 := .close 39 0xa210a0988096a98686a5a1659854215461528542a0618610821082a985a681a6a165216580658654615461525061904185a692a62165859481946194865491546152405242659564985460525041
private theorem box36647_14_gram414_checked : box36647_14_gram414.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram412_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram414_run (by decide +kernel)

def box36647_14_gram412 : Tree 11 := .split 14 0x85a6904186a4a984a96482a6a465a265426521654065956450626052 4 5 (9576976887510) box36647_14_gram413 box36647_14_gram414
private theorem box36647_14_gram412_checked : box36647_14_gram412.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram408_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram412_run box36647_14_gram412_left_eq box36647_14_gram412_right_eq box36647_14_gram413_checked box36647_14_gram414_checked

def box36647_14_gram408 : Tree 11 := .split 3 0x869461949864 5 6 (139024183135517) box36647_14_gram409 box36647_14_gram412
private theorem box36647_14_gram408_checked : box36647_14_gram408.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram407_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram408_run box36647_14_gram408_left_eq box36647_14_gram408_right_eq box36647_14_gram409_checked box36647_14_gram412_checked

private def box36647_14_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram407_right.bind (run row36647Orientation.signs 2 0x61526194))).map Grid.toRows)
private def box36647_14_gram415_run0 : Option (Grid 11) := box36647_14_gram415_run0Rows.map Grid.ofRows
private theorem box36647_14_gram415_run0_eq : (box36647_14_gram407_right.bind (run row36647Orientation.signs 2 0x61526194)) = box36647_14_gram415_run0 := by decide +kernel

private theorem box36647_14_gram415_run : box36647_14_gram407_right.bind (run row36647Orientation.signs 2 0x61526194) = box36647_14_gram415_run0 :=
  box36647_14_gram415_run0_eq

private def box36647_14_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram415_run0 0 0 5 6 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram415_left : Option (Grid 11) := box36647_14_gram415_leftRows.map Grid.ofRows
private theorem box36647_14_gram415_left_eq : splitChild? row36647Orientation.signs box36647_14_gram415_run0 0 0 5 6 (139024183135517) false = box36647_14_gram415_left := by decide +kernel

private def box36647_14_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram415_run0 0 0 5 6 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram415_right : Option (Grid 11) := box36647_14_gram415_rightRows.map Grid.ofRows
private theorem box36647_14_gram415_right_eq : splitChild? row36647Orientation.signs box36647_14_gram415_run0 0 0 5 6 (139024183135517) true = box36647_14_gram415_right := by decide +kernel

private def box36647_14_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram415_left.bind (run row36647Orientation.signs 8 0x806198648164904186a4a9644061a465a265216540659564916461525061))).map Grid.toRows)
private def box36647_14_gram416_run0 : Option (Grid 11) := box36647_14_gram416_run0Rows.map Grid.ofRows
private theorem box36647_14_gram416_run0_eq : (box36647_14_gram415_left.bind (run row36647Orientation.signs 8 0x806198648164904186a4a9644061a465a265216540659564916461525061)) = box36647_14_gram416_run0 := by decide +kernel

private def box36647_14_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram416_run0.bind (run row36647Orientation.signs 7 0x806198648164904186a4a9644061))).map Grid.toRows)
private def box36647_14_gram416_run8 : Option (Grid 11) := box36647_14_gram416_run8Rows.map Grid.ofRows
private theorem box36647_14_gram416_run8_eq : (box36647_14_gram416_run0.bind (run row36647Orientation.signs 7 0x806198648164904186a4a9644061)) = box36647_14_gram416_run8 := by decide +kernel

private theorem box36647_14_gram416_run : box36647_14_gram415_left.bind (run row36647Orientation.signs 15 0x806198648164904186a4a9644061a465a265216540659564916461525061) = box36647_14_gram416_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x806198648164904186a4a9644061a465a265216540659564916461525061 box36647_14_gram416_run0_eq (box36647_14_gram416_run8_eq)

private def box36647_14_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram416_run8 0 0 4 5 (9576976887510) false).map Grid.toRows)
private def box36647_14_gram416_left : Option (Grid 11) := box36647_14_gram416_leftRows.map Grid.ofRows
private theorem box36647_14_gram416_left_eq : splitChild? row36647Orientation.signs box36647_14_gram416_run8 0 0 4 5 (9576976887510) false = box36647_14_gram416_left := by decide +kernel

private def box36647_14_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram416_run8 0 0 4 5 (9576976887510) true).map Grid.toRows)
private def box36647_14_gram416_right : Option (Grid 11) := box36647_14_gram416_rightRows.map Grid.ofRows
private theorem box36647_14_gram416_right_eq : splitChild? row36647Orientation.signs box36647_14_gram416_run8 0 0 4 5 (9576976887510) true = box36647_14_gram416_right := by decide +kernel

private def box36647_14_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram416_left.bind (run row36647Orientation.signs 8 0x21a5a120a0988096a084a05260525041))).map Grid.toRows)
private def box36647_14_gram417_run0 : Option (Grid 11) := box36647_14_gram417_run0Rows.map Grid.ofRows
private theorem box36647_14_gram417_run0_eq : (box36647_14_gram416_left.bind (run row36647Orientation.signs 8 0x21a5a120a0988096a084a05260525041)) = box36647_14_gram417_run0 := by decide +kernel

private theorem box36647_14_gram417_run : box36647_14_gram416_left.bind (run row36647Orientation.signs 8 0x21a5a120a0988096a084a05260525041) = box36647_14_gram417_run0 :=
  box36647_14_gram417_run0_eq

def box36647_14_gram417 : Tree 11 := .close 8 0x21a5a120a0988096a084a05260525041
private theorem box36647_14_gram417_checked : box36647_14_gram417.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram416_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram417_run (by decide +kernel)

private def box36647_14_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram416_right.bind (run row36647Orientation.signs 8 0xa120a098a1652165a0846154a061806140616194915460525041))).map Grid.toRows)
private def box36647_14_gram418_run0 : Option (Grid 11) := box36647_14_gram418_run0Rows.map Grid.ofRows
private theorem box36647_14_gram418_run0_eq : (box36647_14_gram416_right.bind (run row36647Orientation.signs 8 0xa120a098a1652165a0846154a061806140616194915460525041)) = box36647_14_gram418_run0 := by decide +kernel

private def box36647_14_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram418_run0.bind (run row36647Orientation.signs 5 0xa120a098a1652165a084))).map Grid.toRows)
private def box36647_14_gram418_run8 : Option (Grid 11) := box36647_14_gram418_run8Rows.map Grid.ofRows
private theorem box36647_14_gram418_run8_eq : (box36647_14_gram418_run0.bind (run row36647Orientation.signs 5 0xa120a098a1652165a084)) = box36647_14_gram418_run8 := by decide +kernel

private theorem box36647_14_gram418_run : box36647_14_gram416_right.bind (run row36647Orientation.signs 13 0xa120a098a1652165a0846154a061806140616194915460525041) = box36647_14_gram418_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0xa120a098a1652165a0846154a061806140616194915460525041 box36647_14_gram418_run0_eq (box36647_14_gram418_run8_eq)

def box36647_14_gram418 : Tree 11 := .close 13 0xa120a098a1652165a0846154a061806140616194915460525041
private theorem box36647_14_gram418_checked : box36647_14_gram418.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram416_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram418_run (by decide +kernel)

def box36647_14_gram416 : Tree 11 := .split 15 0x806198648164904186a4a9644061a465a265216540659564916461525061 4 5 (9576976887510) box36647_14_gram417 box36647_14_gram418
private theorem box36647_14_gram416_checked : box36647_14_gram416.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram415_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram416_run box36647_14_gram416_left_eq box36647_14_gram416_right_eq box36647_14_gram417_checked box36647_14_gram418_checked

private def box36647_14_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram415_right.bind (run row36647Orientation.signs 8 0x9041809698644061904185a686a4a964916461524052a465a265426521654065956450626052))).map Grid.toRows)
private def box36647_14_gram419_run0 : Option (Grid 11) := box36647_14_gram419_run0Rows.map Grid.ofRows
private theorem box36647_14_gram419_run0_eq : (box36647_14_gram415_right.bind (run row36647Orientation.signs 8 0x9041809698644061904185a686a4a964916461524052a465a265426521654065956450626052)) = box36647_14_gram419_run0 := by decide +kernel

private def box36647_14_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram419_run0.bind (run row36647Orientation.signs 8 0x9041809698644061904185a686a4a964916461524052))).map Grid.toRows)
private def box36647_14_gram419_run8 : Option (Grid 11) := box36647_14_gram419_run8Rows.map Grid.ofRows
private theorem box36647_14_gram419_run8_eq : (box36647_14_gram419_run0.bind (run row36647Orientation.signs 8 0x9041809698644061904185a686a4a964916461524052)) = box36647_14_gram419_run8 := by decide +kernel

private def box36647_14_gram419_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram419_run8.bind (run row36647Orientation.signs 3 0x904180969864))).map Grid.toRows)
private def box36647_14_gram419_run16 : Option (Grid 11) := box36647_14_gram419_run16Rows.map Grid.ofRows
private theorem box36647_14_gram419_run16_eq : (box36647_14_gram419_run8.bind (run row36647Orientation.signs 3 0x904180969864)) = box36647_14_gram419_run16 := by decide +kernel

private theorem box36647_14_gram419_run : box36647_14_gram415_right.bind (run row36647Orientation.signs 19 0x9041809698644061904185a686a4a964916461524052a465a265426521654065956450626052) = box36647_14_gram419_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x9041809698644061904185a686a4a964916461524052a465a265426521654065956450626052 box36647_14_gram419_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x9041809698644061904185a686a4a964916461524052 box36647_14_gram419_run8_eq (box36647_14_gram419_run16_eq))

private def box36647_14_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram419_run16 0 0 4 5 (9576976887510) false).map Grid.toRows)
private def box36647_14_gram419_left : Option (Grid 11) := box36647_14_gram419_leftRows.map Grid.ofRows
private theorem box36647_14_gram419_left_eq : splitChild? row36647Orientation.signs box36647_14_gram419_run16 0 0 4 5 (9576976887510) false = box36647_14_gram419_left := by decide +kernel

private def box36647_14_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram419_run16 0 0 4 5 (9576976887510) true).map Grid.toRows)
private def box36647_14_gram419_right : Option (Grid 11) := box36647_14_gram419_rightRows.map Grid.ofRows
private theorem box36647_14_gram419_right_eq : splitChild? row36647Orientation.signs box36647_14_gram419_run16 0 0 4 5 (9576976887510) true = box36647_14_gram419_right := by decide +kernel

private def box36647_14_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram419_left.bind (run row36647Orientation.signs 8 0xa120a098809690869864a1549054504286a15061a9608160a0988096a46542658194a08495649154605240525041))).map Grid.toRows)
private def box36647_14_gram420_run0 : Option (Grid 11) := box36647_14_gram420_run0Rows.map Grid.ofRows
private theorem box36647_14_gram420_run0_eq : (box36647_14_gram419_left.bind (run row36647Orientation.signs 8 0xa120a098809690869864a1549054504286a15061a9608160a0988096a46542658194a08495649154605240525041)) = box36647_14_gram420_run0 := by decide +kernel

private def box36647_14_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram420_run0.bind (run row36647Orientation.signs 8 0xa120a098809690869864a1549054504286a15061a9608160a0988096a465))).map Grid.toRows)
private def box36647_14_gram420_run8 : Option (Grid 11) := box36647_14_gram420_run8Rows.map Grid.ofRows
private theorem box36647_14_gram420_run8_eq : (box36647_14_gram420_run0.bind (run row36647Orientation.signs 8 0xa120a098809690869864a1549054504286a15061a9608160a0988096a465)) = box36647_14_gram420_run8 := by decide +kernel

private def box36647_14_gram420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram420_run8.bind (run row36647Orientation.signs 7 0xa120a098809690869864a1549054))).map Grid.toRows)
private def box36647_14_gram420_run16 : Option (Grid 11) := box36647_14_gram420_run16Rows.map Grid.ofRows
private theorem box36647_14_gram420_run16_eq : (box36647_14_gram420_run8.bind (run row36647Orientation.signs 7 0xa120a098809690869864a1549054)) = box36647_14_gram420_run16 := by decide +kernel

private theorem box36647_14_gram420_run : box36647_14_gram419_left.bind (run row36647Orientation.signs 23 0xa120a098809690869864a1549054504286a15061a9608160a0988096a46542658194a08495649154605240525041) = box36647_14_gram420_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa120a098809690869864a1549054504286a15061a9608160a0988096a46542658194a08495649154605240525041 box36647_14_gram420_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa120a098809690869864a1549054504286a15061a9608160a0988096a465 box36647_14_gram420_run8_eq (box36647_14_gram420_run16_eq))

def box36647_14_gram420 : Tree 11 := .close 23 0xa120a098809690869864a1549054504286a15061a9608160a0988096a46542658194a08495649154605240525041
private theorem box36647_14_gram420_checked : box36647_14_gram420.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram419_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram420_run (by decide +kernel)

private def box36647_14_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram419_right.bind (run row36647Orientation.signs 8 0xa120a098a165a08480545042a061406190414265216561949154))).map Grid.toRows)
private def box36647_14_gram421_run0 : Option (Grid 11) := box36647_14_gram421_run0Rows.map Grid.ofRows
private theorem box36647_14_gram421_run0_eq : (box36647_14_gram419_right.bind (run row36647Orientation.signs 8 0xa120a098a165a08480545042a061406190414265216561949154)) = box36647_14_gram421_run0 := by decide +kernel

private def box36647_14_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram421_run0.bind (run row36647Orientation.signs 5 0xa120a098a165a0848054))).map Grid.toRows)
private def box36647_14_gram421_run8 : Option (Grid 11) := box36647_14_gram421_run8Rows.map Grid.ofRows
private theorem box36647_14_gram421_run8_eq : (box36647_14_gram421_run0.bind (run row36647Orientation.signs 5 0xa120a098a165a0848054)) = box36647_14_gram421_run8 := by decide +kernel

private theorem box36647_14_gram421_run : box36647_14_gram419_right.bind (run row36647Orientation.signs 13 0xa120a098a165a08480545042a061406190414265216561949154) = box36647_14_gram421_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0xa120a098a165a08480545042a061406190414265216561949154 box36647_14_gram421_run0_eq (box36647_14_gram421_run8_eq)

def box36647_14_gram421 : Tree 11 := .close 13 0xa120a098a165a08480545042a061406190414265216561949154
private theorem box36647_14_gram421_checked : box36647_14_gram421.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram419_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram421_run (by decide +kernel)

def box36647_14_gram419 : Tree 11 := .split 19 0x9041809698644061904185a686a4a964916461524052a465a265426521654065956450626052 4 5 (9576976887510) box36647_14_gram420 box36647_14_gram421
private theorem box36647_14_gram419_checked : box36647_14_gram419.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram415_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram419_run box36647_14_gram419_left_eq box36647_14_gram419_right_eq box36647_14_gram420_checked box36647_14_gram421_checked

def box36647_14_gram415 : Tree 11 := .split 2 0x61526194 5 6 (139024183135517) box36647_14_gram416 box36647_14_gram419
private theorem box36647_14_gram415_checked : box36647_14_gram415.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram407_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram415_run box36647_14_gram415_left_eq box36647_14_gram415_right_eq box36647_14_gram416_checked box36647_14_gram419_checked

def box36647_14_gram407 : Tree 11 := .split 6 0x915421544265a05260525041 4 6 (-163680793849423) box36647_14_gram408 box36647_14_gram415
private theorem box36647_14_gram407_checked : box36647_14_gram407.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram406_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram407_run box36647_14_gram407_left_eq box36647_14_gram407_right_eq box36647_14_gram408_checked box36647_14_gram415_checked

private def box36647_14_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram406_right.bind (run row36647Orientation.signs 8 0x9154a062605242512165956464526152425121a66194915442659564))).map Grid.toRows)
private def box36647_14_gram422_run0 : Option (Grid 11) := box36647_14_gram422_run0Rows.map Grid.ofRows
private theorem box36647_14_gram422_run0_eq : (box36647_14_gram406_right.bind (run row36647Orientation.signs 8 0x9154a062605242512165956464526152425121a66194915442659564)) = box36647_14_gram422_run0 := by decide +kernel

private def box36647_14_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram422_run0.bind (run row36647Orientation.signs 6 0x9154a0626052425121659564))).map Grid.toRows)
private def box36647_14_gram422_run8 : Option (Grid 11) := box36647_14_gram422_run8Rows.map Grid.ofRows
private theorem box36647_14_gram422_run8_eq : (box36647_14_gram422_run0.bind (run row36647Orientation.signs 6 0x9154a0626052425121659564)) = box36647_14_gram422_run8 := by decide +kernel

private theorem box36647_14_gram422_run : box36647_14_gram406_right.bind (run row36647Orientation.signs 14 0x9154a062605242512165956464526152425121a66194915442659564) = box36647_14_gram422_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x9154a062605242512165956464526152425121a66194915442659564 box36647_14_gram422_run0_eq (box36647_14_gram422_run8_eq)

private def box36647_14_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram422_run8 0 0 5 6 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram422_left : Option (Grid 11) := box36647_14_gram422_leftRows.map Grid.ofRows
private theorem box36647_14_gram422_left_eq : splitChild? row36647Orientation.signs box36647_14_gram422_run8 0 0 5 6 (139024183135517) false = box36647_14_gram422_left := by decide +kernel

private def box36647_14_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram422_run8 0 0 5 6 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram422_right : Option (Grid 11) := box36647_14_gram422_rightRows.map Grid.ofRows
private theorem box36647_14_gram422_right_eq : splitChild? row36647Orientation.signs box36647_14_gram422_run8 0 0 5 6 (139024183135517) true = box36647_14_gram422_right := by decide +kernel

private def box36647_14_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram422_left.bind (run row36647Orientation.signs 8 0x81a6806560525061502185a6a16586a48694615421546452a465a2654265216581946194916464526152))).map Grid.toRows)
private def box36647_14_gram423_run0 : Option (Grid 11) := box36647_14_gram423_run0Rows.map Grid.ofRows
private theorem box36647_14_gram423_run0_eq : (box36647_14_gram422_left.bind (run row36647Orientation.signs 8 0x81a6806560525061502185a6a16586a48694615421546452a465a2654265216581946194916464526152)) = box36647_14_gram423_run0 := by decide +kernel

private def box36647_14_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram423_run0.bind (run row36647Orientation.signs 8 0x81a6806560525061502185a6a16586a48694615421546452a465))).map Grid.toRows)
private def box36647_14_gram423_run8 : Option (Grid 11) := box36647_14_gram423_run8Rows.map Grid.ofRows
private theorem box36647_14_gram423_run8_eq : (box36647_14_gram423_run0.bind (run row36647Orientation.signs 8 0x81a6806560525061502185a6a16586a48694615421546452a465)) = box36647_14_gram423_run8 := by decide +kernel

private def box36647_14_gram423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram423_run8.bind (run row36647Orientation.signs 5 0x81a68065605250615021))).map Grid.toRows)
private def box36647_14_gram423_run16 : Option (Grid 11) := box36647_14_gram423_run16Rows.map Grid.ofRows
private theorem box36647_14_gram423_run16_eq : (box36647_14_gram423_run8.bind (run row36647Orientation.signs 5 0x81a68065605250615021)) = box36647_14_gram423_run16 := by decide +kernel

private theorem box36647_14_gram423_run : box36647_14_gram422_left.bind (run row36647Orientation.signs 21 0x81a6806560525061502185a6a16586a48694615421546452a465a2654265216581946194916464526152) = box36647_14_gram423_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x81a6806560525061502185a6a16586a48694615421546452a465a2654265216581946194916464526152 box36647_14_gram423_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x81a6806560525061502185a6a16586a48694615421546452a465 box36647_14_gram423_run8_eq (box36647_14_gram423_run16_eq))

private def box36647_14_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram423_run16 0 0 4 6 (-165733477081703) false).map Grid.toRows)
private def box36647_14_gram423_left : Option (Grid 11) := box36647_14_gram423_leftRows.map Grid.ofRows
private theorem box36647_14_gram423_left_eq : splitChild? row36647Orientation.signs box36647_14_gram423_run16 0 0 4 6 (-165733477081703) false = box36647_14_gram423_left := by decide +kernel

private def box36647_14_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram423_run16 0 0 4 6 (-165733477081703) true).map Grid.toRows)
private def box36647_14_gram423_right : Option (Grid 11) := box36647_14_gram423_rightRows.map Grid.ofRows
private theorem box36647_14_gram423_right_eq : splitChild? row36647Orientation.signs box36647_14_gram423_run16 0 0 4 6 (-165733477081703) true = box36647_14_gram423_right := by decide +kernel

private def box36647_14_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram423_left.bind (run row36647Orientation.signs 8 0x84a2a482823082a686a532747254438285423270821082a9a96498549254806185a682a681a67495a465a16586a48694819498649564916461547062))).map Grid.toRows)
private def box36647_14_gram424_run0 : Option (Grid 11) := box36647_14_gram424_run0Rows.map Grid.ofRows
private theorem box36647_14_gram424_run0_eq : (box36647_14_gram423_left.bind (run row36647Orientation.signs 8 0x84a2a482823082a686a532747254438285423270821082a9a96498549254806185a682a681a67495a465a16586a48694819498649564916461547062)) = box36647_14_gram424_run0 := by decide +kernel

private def box36647_14_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram424_run0.bind (run row36647Orientation.signs 8 0x84a2a482823082a686a532747254438285423270821082a9a96498549254806185a682a681a67495a465a165))).map Grid.toRows)
private def box36647_14_gram424_run8 : Option (Grid 11) := box36647_14_gram424_run8Rows.map Grid.ofRows
private theorem box36647_14_gram424_run8_eq : (box36647_14_gram424_run0.bind (run row36647Orientation.signs 8 0x84a2a482823082a686a532747254438285423270821082a9a96498549254806185a682a681a67495a465a165)) = box36647_14_gram424_run8 := by decide +kernel

private def box36647_14_gram424_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram424_run8.bind (run row36647Orientation.signs 8 0x84a2a482823082a686a532747254438285423270821082a9a9649854))).map Grid.toRows)
private def box36647_14_gram424_run16 : Option (Grid 11) := box36647_14_gram424_run16Rows.map Grid.ofRows
private theorem box36647_14_gram424_run16_eq : (box36647_14_gram424_run8.bind (run row36647Orientation.signs 8 0x84a2a482823082a686a532747254438285423270821082a9a9649854)) = box36647_14_gram424_run16 := by decide +kernel

private def box36647_14_gram424_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram424_run16.bind (run row36647Orientation.signs 6 0x84a2a482823082a686a53274))).map Grid.toRows)
private def box36647_14_gram424_run24 : Option (Grid 11) := box36647_14_gram424_run24Rows.map Grid.ofRows
private theorem box36647_14_gram424_run24_eq : (box36647_14_gram424_run16.bind (run row36647Orientation.signs 6 0x84a2a482823082a686a53274)) = box36647_14_gram424_run24 := by decide +kernel

private theorem box36647_14_gram424_run : box36647_14_gram423_left.bind (run row36647Orientation.signs 30 0x84a2a482823082a686a532747254438285423270821082a9a96498549254806185a682a681a67495a465a16586a48694819498649564916461547062) = box36647_14_gram424_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x84a2a482823082a686a532747254438285423270821082a9a96498549254806185a682a681a67495a465a16586a48694819498649564916461547062 box36647_14_gram424_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x84a2a482823082a686a532747254438285423270821082a9a96498549254806185a682a681a67495a465a165 box36647_14_gram424_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x84a2a482823082a686a532747254438285423270821082a9a9649854 box36647_14_gram424_run16_eq (box36647_14_gram424_run24_eq)))

def box36647_14_gram424 : Tree 11 := .close 30 0x84a2a482823082a686a532747254438285423270821082a9a96498549254806185a682a681a67495a465a16586a48694819498649564916461547062
private theorem box36647_14_gram424_checked : box36647_14_gram424.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram423_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram424_run (by decide +kernel)

private def box36647_14_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram423_right.bind (run row36647Orientation.signs 8 0xa210a098908690758694a9649864708364526052874286a1a0618061506195419041821082a681a674954265a165406586a481949864956491646154605280615061))).map Grid.toRows)
private def box36647_14_gram425_run0 : Option (Grid 11) := box36647_14_gram425_run0Rows.map Grid.ofRows
private theorem box36647_14_gram425_run0_eq : (box36647_14_gram423_right.bind (run row36647Orientation.signs 8 0xa210a098908690758694a9649864708364526052874286a1a0618061506195419041821082a681a674954265a165406586a481949864956491646154605280615061)) = box36647_14_gram425_run0 := by decide +kernel

private def box36647_14_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram425_run0.bind (run row36647Orientation.signs 8 0xa210a098908690758694a9649864708364526052874286a1a0618061506195419041821082a681a674954265a165406586a4))).map Grid.toRows)
private def box36647_14_gram425_run8 : Option (Grid 11) := box36647_14_gram425_run8Rows.map Grid.ofRows
private theorem box36647_14_gram425_run8_eq : (box36647_14_gram425_run0.bind (run row36647Orientation.signs 8 0xa210a098908690758694a9649864708364526052874286a1a0618061506195419041821082a681a674954265a165406586a4)) = box36647_14_gram425_run8 := by decide +kernel

private def box36647_14_gram425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram425_run8.bind (run row36647Orientation.signs 8 0xa210a098908690758694a9649864708364526052874286a1a0618061506195419041))).map Grid.toRows)
private def box36647_14_gram425_run16 : Option (Grid 11) := box36647_14_gram425_run16Rows.map Grid.ofRows
private theorem box36647_14_gram425_run16_eq : (box36647_14_gram425_run8.bind (run row36647Orientation.signs 8 0xa210a098908690758694a9649864708364526052874286a1a0618061506195419041)) = box36647_14_gram425_run16 := by decide +kernel

private def box36647_14_gram425_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram425_run16.bind (run row36647Orientation.signs 8 0xa210a098908690758694a964986470836452))).map Grid.toRows)
private def box36647_14_gram425_run24 : Option (Grid 11) := box36647_14_gram425_run24Rows.map Grid.ofRows
private theorem box36647_14_gram425_run24_eq : (box36647_14_gram425_run16.bind (run row36647Orientation.signs 8 0xa210a098908690758694a964986470836452)) = box36647_14_gram425_run24 := by decide +kernel

private def box36647_14_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram425_run24.bind (run row36647Orientation.signs 1 0xa210))).map Grid.toRows)
private def box36647_14_gram425_run32 : Option (Grid 11) := box36647_14_gram425_run32Rows.map Grid.ofRows
private theorem box36647_14_gram425_run32_eq : (box36647_14_gram425_run24.bind (run row36647Orientation.signs 1 0xa210)) = box36647_14_gram425_run32 := by decide +kernel

private theorem box36647_14_gram425_run : box36647_14_gram423_right.bind (run row36647Orientation.signs 33 0xa210a098908690758694a9649864708364526052874286a1a0618061506195419041821082a681a674954265a165406586a481949864956491646154605280615061) = box36647_14_gram425_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0xa210a098908690758694a9649864708364526052874286a1a0618061506195419041821082a681a674954265a165406586a481949864956491646154605280615061 box36647_14_gram425_run0_eq (run_from_eq row36647Orientation.signs 8 17 0xa210a098908690758694a9649864708364526052874286a1a0618061506195419041821082a681a674954265a165406586a4 box36647_14_gram425_run8_eq (run_from_eq row36647Orientation.signs 8 9 0xa210a098908690758694a9649864708364526052874286a1a0618061506195419041 box36647_14_gram425_run16_eq (run_from_eq row36647Orientation.signs 8 1 0xa210a098908690758694a964986470836452 box36647_14_gram425_run24_eq (box36647_14_gram425_run32_eq))))

def box36647_14_gram425 : Tree 11 := .close 33 0xa210a098908690758694a9649864708364526052874286a1a0618061506195419041821082a681a674954265a165406586a481949864956491646154605280615061
private theorem box36647_14_gram425_checked : box36647_14_gram425.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram423_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram425_run (by decide +kernel)

def box36647_14_gram423 : Tree 11 := .split 21 0x81a6806560525061502185a6a16586a48694615421546452a465a2654265216581946194916464526152 4 6 (-165733477081703) box36647_14_gram424 box36647_14_gram425
private theorem box36647_14_gram423_checked : box36647_14_gram423.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram422_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram423_run box36647_14_gram423_left_eq box36647_14_gram423_right_eq box36647_14_gram424_checked box36647_14_gram425_checked

private def box36647_14_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram422_right.bind (run row36647Orientation.signs 8 0x6152605250612154615260525061216586946194915464526152a465a26542652165619495646452))).map Grid.toRows)
private def box36647_14_gram426_run0 : Option (Grid 11) := box36647_14_gram426_run0Rows.map Grid.ofRows
private theorem box36647_14_gram426_run0_eq : (box36647_14_gram422_right.bind (run row36647Orientation.signs 8 0x6152605250612154615260525061216586946194915464526152a465a26542652165619495646452)) = box36647_14_gram426_run0 := by decide +kernel

private def box36647_14_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram426_run0.bind (run row36647Orientation.signs 8 0x615260525061215461526052506121658694619491546452))).map Grid.toRows)
private def box36647_14_gram426_run8 : Option (Grid 11) := box36647_14_gram426_run8Rows.map Grid.ofRows
private theorem box36647_14_gram426_run8_eq : (box36647_14_gram426_run0.bind (run row36647Orientation.signs 8 0x615260525061215461526052506121658694619491546452)) = box36647_14_gram426_run8 := by decide +kernel

private def box36647_14_gram426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram426_run8.bind (run row36647Orientation.signs 4 0x6152605250612154))).map Grid.toRows)
private def box36647_14_gram426_run16 : Option (Grid 11) := box36647_14_gram426_run16Rows.map Grid.ofRows
private theorem box36647_14_gram426_run16_eq : (box36647_14_gram426_run8.bind (run row36647Orientation.signs 4 0x6152605250612154)) = box36647_14_gram426_run16 := by decide +kernel

private theorem box36647_14_gram426_run : box36647_14_gram422_right.bind (run row36647Orientation.signs 20 0x6152605250612154615260525061216586946194915464526152a465a26542652165619495646452) = box36647_14_gram426_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x6152605250612154615260525061216586946194915464526152a465a26542652165619495646452 box36647_14_gram426_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x615260525061215461526052506121658694619491546452 box36647_14_gram426_run8_eq (box36647_14_gram426_run16_eq))

private def box36647_14_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram426_run16 0 0 4 6 (-166424950391946) false).map Grid.toRows)
private def box36647_14_gram426_left : Option (Grid 11) := box36647_14_gram426_leftRows.map Grid.ofRows
private theorem box36647_14_gram426_left_eq : splitChild? row36647Orientation.signs box36647_14_gram426_run16 0 0 4 6 (-166424950391946) false = box36647_14_gram426_left := by decide +kernel

private def box36647_14_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram426_run16 0 0 4 6 (-166424950391946) true).map Grid.toRows)
private def box36647_14_gram426_right : Option (Grid 11) := box36647_14_gram426_rightRows.map Grid.ofRows
private theorem box36647_14_gram426_right_eq : splitChild? row36647Orientation.signs box36647_14_gram426_run16 0 0 4 6 (-166424950391946) true = box36647_14_gram426_right := by decide +kernel

private def box36647_14_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram426_left.bind (run row36647Orientation.signs 8 0xa210a098a084904140a89854805440a88065a0615061405185a686a4a964915460525061a465a16586949864956491646154))).map Grid.toRows)
private def box36647_14_gram427_run0 : Option (Grid 11) := box36647_14_gram427_run0Rows.map Grid.ofRows
private theorem box36647_14_gram427_run0_eq : (box36647_14_gram426_left.bind (run row36647Orientation.signs 8 0xa210a098a084904140a89854805440a88065a0615061405185a686a4a964915460525061a465a16586949864956491646154)) = box36647_14_gram427_run0 := by decide +kernel

private def box36647_14_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram427_run0.bind (run row36647Orientation.signs 8 0xa210a098a084904140a89854805440a88065a0615061405185a686a4a96491546052))).map Grid.toRows)
private def box36647_14_gram427_run8 : Option (Grid 11) := box36647_14_gram427_run8Rows.map Grid.ofRows
private theorem box36647_14_gram427_run8_eq : (box36647_14_gram427_run0.bind (run row36647Orientation.signs 8 0xa210a098a084904140a89854805440a88065a0615061405185a686a4a96491546052)) = box36647_14_gram427_run8 := by decide +kernel

private def box36647_14_gram427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram427_run8.bind (run row36647Orientation.signs 8 0xa210a098a084904140a89854805440a88065))).map Grid.toRows)
private def box36647_14_gram427_run16 : Option (Grid 11) := box36647_14_gram427_run16Rows.map Grid.ofRows
private theorem box36647_14_gram427_run16_eq : (box36647_14_gram427_run8.bind (run row36647Orientation.signs 8 0xa210a098a084904140a89854805440a88065)) = box36647_14_gram427_run16 := by decide +kernel

private def box36647_14_gram427_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram427_run16.bind (run row36647Orientation.signs 1 0xa210))).map Grid.toRows)
private def box36647_14_gram427_run24 : Option (Grid 11) := box36647_14_gram427_run24Rows.map Grid.ofRows
private theorem box36647_14_gram427_run24_eq : (box36647_14_gram427_run16.bind (run row36647Orientation.signs 1 0xa210)) = box36647_14_gram427_run24 := by decide +kernel

private theorem box36647_14_gram427_run : box36647_14_gram426_left.bind (run row36647Orientation.signs 25 0xa210a098a084904140a89854805440a88065a0615061405185a686a4a964915460525061a465a16586949864956491646154) = box36647_14_gram427_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0xa210a098a084904140a89854805440a88065a0615061405185a686a4a964915460525061a465a16586949864956491646154 box36647_14_gram427_run0_eq (run_from_eq row36647Orientation.signs 8 9 0xa210a098a084904140a89854805440a88065a0615061405185a686a4a96491546052 box36647_14_gram427_run8_eq (run_from_eq row36647Orientation.signs 8 1 0xa210a098a084904140a89854805440a88065 box36647_14_gram427_run16_eq (box36647_14_gram427_run24_eq)))

def box36647_14_gram427 : Tree 11 := .close 25 0xa210a098a084904140a89854805440a88065a0615061405185a686a4a964915460525061a465a16586949864956491646154
private theorem box36647_14_gram427_checked : box36647_14_gram427.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram426_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram427_run (by decide +kernel)

private def box36647_14_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram426_right.bind (run row36647Orientation.signs 8 0x90a8a098a084a964986486a1a961a0618061406190418041402181a6a4654265a1652165406586a4819491646154))).map Grid.toRows)
private def box36647_14_gram428_run0 : Option (Grid 11) := box36647_14_gram428_run0Rows.map Grid.ofRows
private theorem box36647_14_gram428_run0_eq : (box36647_14_gram426_right.bind (run row36647Orientation.signs 8 0x90a8a098a084a964986486a1a961a0618061406190418041402181a6a4654265a1652165406586a4819491646154)) = box36647_14_gram428_run0 := by decide +kernel

private def box36647_14_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram428_run0.bind (run row36647Orientation.signs 8 0x90a8a098a084a964986486a1a961a0618061406190418041402181a6a465))).map Grid.toRows)
private def box36647_14_gram428_run8 : Option (Grid 11) := box36647_14_gram428_run8Rows.map Grid.ofRows
private theorem box36647_14_gram428_run8_eq : (box36647_14_gram428_run0.bind (run row36647Orientation.signs 8 0x90a8a098a084a964986486a1a961a0618061406190418041402181a6a465)) = box36647_14_gram428_run8 := by decide +kernel

private def box36647_14_gram428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram428_run8.bind (run row36647Orientation.signs 7 0x90a8a098a084a964986486a1a961))).map Grid.toRows)
private def box36647_14_gram428_run16 : Option (Grid 11) := box36647_14_gram428_run16Rows.map Grid.ofRows
private theorem box36647_14_gram428_run16_eq : (box36647_14_gram428_run8.bind (run row36647Orientation.signs 7 0x90a8a098a084a964986486a1a961)) = box36647_14_gram428_run16 := by decide +kernel

private theorem box36647_14_gram428_run : box36647_14_gram426_right.bind (run row36647Orientation.signs 23 0x90a8a098a084a964986486a1a961a0618061406190418041402181a6a4654265a1652165406586a4819491646154) = box36647_14_gram428_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x90a8a098a084a964986486a1a961a0618061406190418041402181a6a4654265a1652165406586a4819491646154 box36647_14_gram428_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x90a8a098a084a964986486a1a961a0618061406190418041402181a6a465 box36647_14_gram428_run8_eq (box36647_14_gram428_run16_eq))

def box36647_14_gram428 : Tree 11 := .close 23 0x90a8a098a084a964986486a1a961a0618061406190418041402181a6a4654265a1652165406586a4819491646154
private theorem box36647_14_gram428_checked : box36647_14_gram428.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram426_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram428_run (by decide +kernel)

def box36647_14_gram426 : Tree 11 := .split 20 0x6152605250612154615260525061216586946194915464526152a465a26542652165619495646452 4 6 (-166424950391946) box36647_14_gram427 box36647_14_gram428
private theorem box36647_14_gram426_checked : box36647_14_gram426.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram422_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram426_run box36647_14_gram426_left_eq box36647_14_gram426_right_eq box36647_14_gram427_checked box36647_14_gram428_checked

def box36647_14_gram422 : Tree 11 := .split 14 0x9154a062605242512165956464526152425121a66194915442659564 5 6 (139024183135517) box36647_14_gram423 box36647_14_gram426
private theorem box36647_14_gram422_checked : box36647_14_gram422.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram406_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram422_run box36647_14_gram422_left_eq box36647_14_gram422_right_eq box36647_14_gram423_checked box36647_14_gram426_checked

def box36647_14_gram406 : Tree 11 := .split 3 0x43a8a465a265 4 5 (15741129565987) box36647_14_gram407 box36647_14_gram422
theorem box36647_14_gram406_checked : box36647_14_gram406.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram386_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram406_run box36647_14_gram406_left_eq box36647_14_gram406_right_eq box36647_14_gram407_checked box36647_14_gram422_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
