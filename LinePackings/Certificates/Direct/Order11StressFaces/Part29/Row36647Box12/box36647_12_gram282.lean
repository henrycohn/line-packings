module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram256_right.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_12_gram282_run0 : Option (Grid 11) := box36647_12_gram282_run0Rows.map Grid.ofRows
private theorem box36647_12_gram282_run0_eq : (box36647_12_gram256_right.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_12_gram282_run0 := by decide +kernel

private theorem box36647_12_gram282_run : box36647_12_gram256_right.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_12_gram282_run0 :=
  box36647_12_gram282_run0_eq

private def box36647_12_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram282_run0 0 0 5 6 (125243122861795) false).map Grid.toRows)
private def box36647_12_gram282_left : Option (Grid 11) := box36647_12_gram282_leftRows.map Grid.ofRows
private theorem box36647_12_gram282_left_eq : splitChild? row36647Orientation.signs box36647_12_gram282_run0 0 0 5 6 (125243122861795) false = box36647_12_gram282_left := by decide +kernel

private def box36647_12_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram282_run0 0 0 5 6 (125243122861795) true).map Grid.toRows)
private def box36647_12_gram282_right : Option (Grid 11) := box36647_12_gram282_rightRows.map Grid.ofRows
private theorem box36647_12_gram282_right_eq : splitChild? row36647Orientation.signs box36647_12_gram282_run0 0 0 5 6 (125243122861795) true = box36647_12_gram282_right := by decide +kernel

private def box36647_12_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram282_left.bind (run row36647Orientation.signs 8 0x216561949164615243a842a621a6a465a265))).map Grid.toRows)
private def box36647_12_gram283_run0 : Option (Grid 11) := box36647_12_gram283_run0Rows.map Grid.ofRows
private theorem box36647_12_gram283_run0_eq : (box36647_12_gram282_left.bind (run row36647Orientation.signs 8 0x216561949164615243a842a621a6a465a265)) = box36647_12_gram283_run0 := by decide +kernel

private def box36647_12_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram283_run0.bind (run row36647Orientation.signs 1 0x2165))).map Grid.toRows)
private def box36647_12_gram283_run8 : Option (Grid 11) := box36647_12_gram283_run8Rows.map Grid.ofRows
private theorem box36647_12_gram283_run8_eq : (box36647_12_gram283_run0.bind (run row36647Orientation.signs 1 0x2165)) = box36647_12_gram283_run8 := by decide +kernel

private theorem box36647_12_gram283_run : box36647_12_gram282_left.bind (run row36647Orientation.signs 9 0x216561949164615243a842a621a6a465a265) = box36647_12_gram283_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x216561949164615243a842a621a6a465a265 box36647_12_gram283_run0_eq (box36647_12_gram283_run8_eq)

private def box36647_12_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram283_run8 0 0 4 5 (13398837472052) false).map Grid.toRows)
private def box36647_12_gram283_left : Option (Grid 11) := box36647_12_gram283_leftRows.map Grid.ofRows
private theorem box36647_12_gram283_left_eq : splitChild? row36647Orientation.signs box36647_12_gram283_run8 0 0 4 5 (13398837472052) false = box36647_12_gram283_left := by decide +kernel

private def box36647_12_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram283_run8 0 0 4 5 (13398837472052) true).map Grid.toRows)
private def box36647_12_gram283_right : Option (Grid 11) := box36647_12_gram283_rightRows.map Grid.ofRows
private theorem box36647_12_gram283_right_eq : splitChild? row36647Orientation.signs box36647_12_gram283_run8 0 0 4 5 (13398837472052) true = box36647_12_gram283_right := by decide +kernel

private def box36647_12_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram283_left.bind (run row36647Orientation.signs 2 0xa0525041))).map Grid.toRows)
private def box36647_12_gram284_run0 : Option (Grid 11) := box36647_12_gram284_run0Rows.map Grid.ofRows
private theorem box36647_12_gram284_run0_eq : (box36647_12_gram283_left.bind (run row36647Orientation.signs 2 0xa0525041)) = box36647_12_gram284_run0 := by decide +kernel

private theorem box36647_12_gram284_run : box36647_12_gram283_left.bind (run row36647Orientation.signs 2 0xa0525041) = box36647_12_gram284_run0 :=
  box36647_12_gram284_run0_eq

private def box36647_12_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram284_run0 0 0 4 6 (-162524551325044) false).map Grid.toRows)
private def box36647_12_gram284_left : Option (Grid 11) := box36647_12_gram284_leftRows.map Grid.ofRows
private theorem box36647_12_gram284_left_eq : splitChild? row36647Orientation.signs box36647_12_gram284_run0 0 0 4 6 (-162524551325044) false = box36647_12_gram284_left := by decide +kernel

private def box36647_12_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram284_run0 0 0 4 6 (-162524551325044) true).map Grid.toRows)
private def box36647_12_gram284_right : Option (Grid 11) := box36647_12_gram284_rightRows.map Grid.ofRows
private theorem box36647_12_gram284_right_eq : splitChild? row36647Orientation.signs box36647_12_gram284_run0 0 0 4 6 (-162524551325044) true = box36647_12_gram284_right := by decide +kernel

private def box36647_12_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram284_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6819498648564865491544052502185a64265216586a4869461949564))).map Grid.toRows)
private def box36647_12_gram285_run0 : Option (Grid 11) := box36647_12_gram285_run0Rows.map Grid.ofRows
private theorem box36647_12_gram285_run0_eq : (box36647_12_gram284_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6819498648564865491544052502185a64265216586a4869461949564)) = box36647_12_gram285_run0 := by decide +kernel

private def box36647_12_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram285_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6819498648564865491544052))).map Grid.toRows)
private def box36647_12_gram285_run8 : Option (Grid 11) := box36647_12_gram285_run8Rows.map Grid.ofRows
private theorem box36647_12_gram285_run8_eq : (box36647_12_gram285_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6819498648564865491544052)) = box36647_12_gram285_run8 := by decide +kernel

private def box36647_12_gram285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram285_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_12_gram285_run16 : Option (Grid 11) := box36647_12_gram285_run16Rows.map Grid.ofRows
private theorem box36647_12_gram285_run16_eq : (box36647_12_gram285_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6)) = box36647_12_gram285_run16 := by decide +kernel

private theorem box36647_12_gram285_run : box36647_12_gram284_left.bind (run row36647Orientation.signs 23 0x85a6865485a6865485a6865485a6865485a6819498648564865491544052502185a64265216586a4869461949564) = box36647_12_gram285_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a6865485a6865485a6865485a6865485a6819498648564865491544052502185a64265216586a4869461949564 box36647_12_gram285_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865485a6865485a6819498648564865491544052 box36647_12_gram285_run8_eq (box36647_12_gram285_run16_eq))

private def box36647_12_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram285_run16 0 0 5 6 (112815980040712) false).map Grid.toRows)
private def box36647_12_gram285_left : Option (Grid 11) := box36647_12_gram285_leftRows.map Grid.ofRows
private theorem box36647_12_gram285_left_eq : splitChild? row36647Orientation.signs box36647_12_gram285_run16 0 0 5 6 (112815980040712) false = box36647_12_gram285_left := by decide +kernel

private def box36647_12_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram285_run16 0 0 5 6 (112815980040712) true).map Grid.toRows)
private def box36647_12_gram285_right : Option (Grid 11) := box36647_12_gram285_rightRows.map Grid.ofRows
private theorem box36647_12_gram285_right_eq : splitChild? row36647Orientation.signs box36647_12_gram285_run16 0 0 5 6 (112815980040712) true = box36647_12_gram285_right := by decide +kernel

private def box36647_12_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram285_left.bind (run row36647Orientation.signs 8 0xa120a09890838073a0928092938293729072874290418290821092a681658065a984a964986486547254915470838742405190415021821085a682a681a67495a465a2654265a1652165806595648564865461526052))).map Grid.toRows)
private def box36647_12_gram286_run0 : Option (Grid 11) := box36647_12_gram286_run0Rows.map Grid.ofRows
private theorem box36647_12_gram286_run0_eq : (box36647_12_gram285_left.bind (run row36647Orientation.signs 8 0xa120a09890838073a0928092938293729072874290418290821092a681658065a984a964986486547254915470838742405190415021821085a682a681a67495a465a2654265a1652165806595648564865461526052)) = box36647_12_gram286_run0 := by decide +kernel

private def box36647_12_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram286_run0.bind (run row36647Orientation.signs 8 0xa120a09890838073a0928092938293729072874290418290821092a681658065a984a964986486547254915470838742405190415021821085a682a681a67495a465a2654265))).map Grid.toRows)
private def box36647_12_gram286_run8 : Option (Grid 11) := box36647_12_gram286_run8Rows.map Grid.ofRows
private theorem box36647_12_gram286_run8_eq : (box36647_12_gram286_run0.bind (run row36647Orientation.signs 8 0xa120a09890838073a0928092938293729072874290418290821092a681658065a984a964986486547254915470838742405190415021821085a682a681a67495a465a2654265)) = box36647_12_gram286_run8 := by decide +kernel

private def box36647_12_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram286_run8.bind (run row36647Orientation.signs 8 0xa120a09890838073a0928092938293729072874290418290821092a681658065a984a964986486547254915470838742405190415021))).map Grid.toRows)
private def box36647_12_gram286_run16 : Option (Grid 11) := box36647_12_gram286_run16Rows.map Grid.ofRows
private theorem box36647_12_gram286_run16_eq : (box36647_12_gram286_run8.bind (run row36647Orientation.signs 8 0xa120a09890838073a0928092938293729072874290418290821092a681658065a984a964986486547254915470838742405190415021)) = box36647_12_gram286_run16 := by decide +kernel

private def box36647_12_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram286_run16.bind (run row36647Orientation.signs 8 0xa120a09890838073a0928092938293729072874290418290821092a681658065a984a9649864))).map Grid.toRows)
private def box36647_12_gram286_run24 : Option (Grid 11) := box36647_12_gram286_run24Rows.map Grid.ofRows
private theorem box36647_12_gram286_run24_eq : (box36647_12_gram286_run16.bind (run row36647Orientation.signs 8 0xa120a09890838073a0928092938293729072874290418290821092a681658065a984a9649864)) = box36647_12_gram286_run24 := by decide +kernel

private def box36647_12_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram286_run24.bind (run row36647Orientation.signs 8 0xa120a09890838073a092809293829372907287429041))).map Grid.toRows)
private def box36647_12_gram286_run32 : Option (Grid 11) := box36647_12_gram286_run32Rows.map Grid.ofRows
private theorem box36647_12_gram286_run32_eq : (box36647_12_gram286_run24.bind (run row36647Orientation.signs 8 0xa120a09890838073a092809293829372907287429041)) = box36647_12_gram286_run32 := by decide +kernel

private def box36647_12_gram286_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram286_run32.bind (run row36647Orientation.signs 3 0xa120a0989083))).map Grid.toRows)
private def box36647_12_gram286_run40 : Option (Grid 11) := box36647_12_gram286_run40Rows.map Grid.ofRows
private theorem box36647_12_gram286_run40_eq : (box36647_12_gram286_run32.bind (run row36647Orientation.signs 3 0xa120a0989083)) = box36647_12_gram286_run40 := by decide +kernel

private theorem box36647_12_gram286_run : box36647_12_gram285_left.bind (run row36647Orientation.signs 43 0xa120a09890838073a0928092938293729072874290418290821092a681658065a984a964986486547254915470838742405190415021821085a682a681a67495a465a2654265a1652165806595648564865461526052) = box36647_12_gram286_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0xa120a09890838073a0928092938293729072874290418290821092a681658065a984a964986486547254915470838742405190415021821085a682a681a67495a465a2654265a1652165806595648564865461526052 box36647_12_gram286_run0_eq (run_from_eq row36647Orientation.signs 8 27 0xa120a09890838073a0928092938293729072874290418290821092a681658065a984a964986486547254915470838742405190415021821085a682a681a67495a465a2654265 box36647_12_gram286_run8_eq (run_from_eq row36647Orientation.signs 8 19 0xa120a09890838073a0928092938293729072874290418290821092a681658065a984a964986486547254915470838742405190415021 box36647_12_gram286_run16_eq (run_from_eq row36647Orientation.signs 8 11 0xa120a09890838073a0928092938293729072874290418290821092a681658065a984a9649864 box36647_12_gram286_run24_eq (run_from_eq row36647Orientation.signs 8 3 0xa120a09890838073a092809293829372907287429041 box36647_12_gram286_run32_eq (box36647_12_gram286_run40_eq)))))

def box36647_12_gram286 : Tree 11 := .close 43 0xa120a09890838073a0928092938293729072874290418290821092a681658065a984a964986486547254915470838742405190415021821085a682a681a67495a465a2654265a1652165806595648564865461526052
private theorem box36647_12_gram286_checked : box36647_12_gram286.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram285_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram286_run (by decide +kernel)

private def box36647_12_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram285_right.bind (run row36647Orientation.signs 8 0x21a0a120a098a084986486548092a07290724072a752904182a985a692a6a765a984a96498648654765472547083405287428061821085a682a681a67495a465a2654265a165216580659564865461526052))).map Grid.toRows)
private def box36647_12_gram287_run0 : Option (Grid 11) := box36647_12_gram287_run0Rows.map Grid.ofRows
private theorem box36647_12_gram287_run0_eq : (box36647_12_gram285_right.bind (run row36647Orientation.signs 8 0x21a0a120a098a084986486548092a07290724072a752904182a985a692a6a765a984a96498648654765472547083405287428061821085a682a681a67495a465a2654265a165216580659564865461526052)) = box36647_12_gram287_run0 := by decide +kernel

private def box36647_12_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram287_run0.bind (run row36647Orientation.signs 8 0x21a0a120a098a084986486548092a07290724072a752904182a985a692a6a765a984a96498648654765472547083405287428061821085a682a681a67495a465a265))).map Grid.toRows)
private def box36647_12_gram287_run8 : Option (Grid 11) := box36647_12_gram287_run8Rows.map Grid.ofRows
private theorem box36647_12_gram287_run8_eq : (box36647_12_gram287_run0.bind (run row36647Orientation.signs 8 0x21a0a120a098a084986486548092a07290724072a752904182a985a692a6a765a984a96498648654765472547083405287428061821085a682a681a67495a465a265)) = box36647_12_gram287_run8 := by decide +kernel

private def box36647_12_gram287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram287_run8.bind (run row36647Orientation.signs 8 0x21a0a120a098a084986486548092a07290724072a752904182a985a692a6a765a984a9649864865476547254708340528742))).map Grid.toRows)
private def box36647_12_gram287_run16 : Option (Grid 11) := box36647_12_gram287_run16Rows.map Grid.ofRows
private theorem box36647_12_gram287_run16_eq : (box36647_12_gram287_run8.bind (run row36647Orientation.signs 8 0x21a0a120a098a084986486548092a07290724072a752904182a985a692a6a765a984a9649864865476547254708340528742)) = box36647_12_gram287_run16 := by decide +kernel

private def box36647_12_gram287_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram287_run16.bind (run row36647Orientation.signs 8 0x21a0a120a098a084986486548092a07290724072a752904182a985a692a6a765a984))).map Grid.toRows)
private def box36647_12_gram287_run24 : Option (Grid 11) := box36647_12_gram287_run24Rows.map Grid.ofRows
private theorem box36647_12_gram287_run24_eq : (box36647_12_gram287_run16.bind (run row36647Orientation.signs 8 0x21a0a120a098a084986486548092a07290724072a752904182a985a692a6a765a984)) = box36647_12_gram287_run24 := by decide +kernel

private def box36647_12_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram287_run24.bind (run row36647Orientation.signs 8 0x21a0a120a098a084986486548092a0729072))).map Grid.toRows)
private def box36647_12_gram287_run32 : Option (Grid 11) := box36647_12_gram287_run32Rows.map Grid.ofRows
private theorem box36647_12_gram287_run32_eq : (box36647_12_gram287_run24.bind (run row36647Orientation.signs 8 0x21a0a120a098a084986486548092a0729072)) = box36647_12_gram287_run32 := by decide +kernel

private def box36647_12_gram287_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram287_run32.bind (run row36647Orientation.signs 1 0x21a0))).map Grid.toRows)
private def box36647_12_gram287_run40 : Option (Grid 11) := box36647_12_gram287_run40Rows.map Grid.ofRows
private theorem box36647_12_gram287_run40_eq : (box36647_12_gram287_run32.bind (run row36647Orientation.signs 1 0x21a0)) = box36647_12_gram287_run40 := by decide +kernel

private theorem box36647_12_gram287_run : box36647_12_gram285_right.bind (run row36647Orientation.signs 41 0x21a0a120a098a084986486548092a07290724072a752904182a985a692a6a765a984a96498648654765472547083405287428061821085a682a681a67495a465a2654265a165216580659564865461526052) = box36647_12_gram287_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x21a0a120a098a084986486548092a07290724072a752904182a985a692a6a765a984a96498648654765472547083405287428061821085a682a681a67495a465a2654265a165216580659564865461526052 box36647_12_gram287_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x21a0a120a098a084986486548092a07290724072a752904182a985a692a6a765a984a96498648654765472547083405287428061821085a682a681a67495a465a265 box36647_12_gram287_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x21a0a120a098a084986486548092a07290724072a752904182a985a692a6a765a984a9649864865476547254708340528742 box36647_12_gram287_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x21a0a120a098a084986486548092a07290724072a752904182a985a692a6a765a984 box36647_12_gram287_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x21a0a120a098a084986486548092a0729072 box36647_12_gram287_run32_eq (box36647_12_gram287_run40_eq)))))

def box36647_12_gram287 : Tree 11 := .close 41 0x21a0a120a098a084986486548092a07290724072a752904182a985a692a6a765a984a96498648654765472547083405287428061821085a682a681a67495a465a2654265a165216580659564865461526052
private theorem box36647_12_gram287_checked : box36647_12_gram287.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram285_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram287_run (by decide +kernel)

def box36647_12_gram285 : Tree 11 := .split 23 0x85a6865485a6865485a6865485a6865485a6819498648564865491544052502185a64265216586a4869461949564 5 6 (112815980040712) box36647_12_gram286 box36647_12_gram287
private theorem box36647_12_gram285_checked : box36647_12_gram285.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram284_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram285_run box36647_12_gram285_left_eq box36647_12_gram285_right_eq box36647_12_gram286_checked box36647_12_gram287_checked

private def box36647_12_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram284_right.bind (run row36647Orientation.signs 5 0x5021216586a461949864))).map Grid.toRows)
private def box36647_12_gram288_run0 : Option (Grid 11) := box36647_12_gram288_run0Rows.map Grid.ofRows
private theorem box36647_12_gram288_run0_eq : (box36647_12_gram284_right.bind (run row36647Orientation.signs 5 0x5021216586a461949864)) = box36647_12_gram288_run0 := by decide +kernel

private theorem box36647_12_gram288_run : box36647_12_gram284_right.bind (run row36647Orientation.signs 5 0x5021216586a461949864) = box36647_12_gram288_run0 :=
  box36647_12_gram288_run0_eq

private def box36647_12_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram288_run0 0 0 5 6 (112815980040712) false).map Grid.toRows)
private def box36647_12_gram288_left : Option (Grid 11) := box36647_12_gram288_leftRows.map Grid.ofRows
private theorem box36647_12_gram288_left_eq : splitChild? row36647Orientation.signs box36647_12_gram288_run0 0 0 5 6 (112815980040712) false = box36647_12_gram288_left := by decide +kernel

private def box36647_12_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram288_run0 0 0 5 6 (112815980040712) true).map Grid.toRows)
private def box36647_12_gram288_right : Option (Grid 11) := box36647_12_gram288_rightRows.map Grid.ofRows
private theorem box36647_12_gram288_right_eq : splitChild? row36647Orientation.signs box36647_12_gram288_run0 0 0 5 6 (112815980040712) true = box36647_12_gram288_right := by decide +kernel

private def box36647_12_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram288_left.bind (run row36647Orientation.signs 8 0xa210a09880739072a062874260a1829080a9a0989864725470838273a09280928742904182a992a686a4a984a084a96498648061406182a57495a465a2654265a1654065819495648564916461526052))).map Grid.toRows)
private def box36647_12_gram289_run0 : Option (Grid 11) := box36647_12_gram289_run0Rows.map Grid.ofRows
private theorem box36647_12_gram289_run0_eq : (box36647_12_gram288_left.bind (run row36647Orientation.signs 8 0xa210a09880739072a062874260a1829080a9a0989864725470838273a09280928742904182a992a686a4a984a084a96498648061406182a57495a465a2654265a1654065819495648564916461526052)) = box36647_12_gram289_run0 := by decide +kernel

private def box36647_12_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram289_run0.bind (run row36647Orientation.signs 8 0xa210a09880739072a062874260a1829080a9a0989864725470838273a09280928742904182a992a686a4a984a084a96498648061406182a57495a465a2654265))).map Grid.toRows)
private def box36647_12_gram289_run8 : Option (Grid 11) := box36647_12_gram289_run8Rows.map Grid.ofRows
private theorem box36647_12_gram289_run8_eq : (box36647_12_gram289_run0.bind (run row36647Orientation.signs 8 0xa210a09880739072a062874260a1829080a9a0989864725470838273a09280928742904182a992a686a4a984a084a96498648061406182a57495a465a2654265)) = box36647_12_gram289_run8 := by decide +kernel

private def box36647_12_gram289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram289_run8.bind (run row36647Orientation.signs 8 0xa210a09880739072a062874260a1829080a9a0989864725470838273a09280928742904182a992a686a4a984a084a964))).map Grid.toRows)
private def box36647_12_gram289_run16 : Option (Grid 11) := box36647_12_gram289_run16Rows.map Grid.ofRows
private theorem box36647_12_gram289_run16_eq : (box36647_12_gram289_run8.bind (run row36647Orientation.signs 8 0xa210a09880739072a062874260a1829080a9a0989864725470838273a09280928742904182a992a686a4a984a084a964)) = box36647_12_gram289_run16 := by decide +kernel

private def box36647_12_gram289_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram289_run16.bind (run row36647Orientation.signs 8 0xa210a09880739072a062874260a1829080a9a0989864725470838273a0928092))).map Grid.toRows)
private def box36647_12_gram289_run24 : Option (Grid 11) := box36647_12_gram289_run24Rows.map Grid.ofRows
private theorem box36647_12_gram289_run24_eq : (box36647_12_gram289_run16.bind (run row36647Orientation.signs 8 0xa210a09880739072a062874260a1829080a9a0989864725470838273a0928092)) = box36647_12_gram289_run24 := by decide +kernel

private def box36647_12_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram289_run24.bind (run row36647Orientation.signs 8 0xa210a09880739072a062874260a18290))).map Grid.toRows)
private def box36647_12_gram289_run32 : Option (Grid 11) := box36647_12_gram289_run32Rows.map Grid.ofRows
private theorem box36647_12_gram289_run32_eq : (box36647_12_gram289_run24.bind (run row36647Orientation.signs 8 0xa210a09880739072a062874260a18290)) = box36647_12_gram289_run32 := by decide +kernel

private theorem box36647_12_gram289_run : box36647_12_gram288_left.bind (run row36647Orientation.signs 40 0xa210a09880739072a062874260a1829080a9a0989864725470838273a09280928742904182a992a686a4a984a084a96498648061406182a57495a465a2654265a1654065819495648564916461526052) = box36647_12_gram289_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0xa210a09880739072a062874260a1829080a9a0989864725470838273a09280928742904182a992a686a4a984a084a96498648061406182a57495a465a2654265a1654065819495648564916461526052 box36647_12_gram289_run0_eq (run_from_eq row36647Orientation.signs 8 24 0xa210a09880739072a062874260a1829080a9a0989864725470838273a09280928742904182a992a686a4a984a084a96498648061406182a57495a465a2654265 box36647_12_gram289_run8_eq (run_from_eq row36647Orientation.signs 8 16 0xa210a09880739072a062874260a1829080a9a0989864725470838273a09280928742904182a992a686a4a984a084a964 box36647_12_gram289_run16_eq (run_from_eq row36647Orientation.signs 8 8 0xa210a09880739072a062874260a1829080a9a0989864725470838273a0928092 box36647_12_gram289_run24_eq (box36647_12_gram289_run32_eq))))

def box36647_12_gram289 : Tree 11 := .close 40 0xa210a09880739072a062874260a1829080a9a0989864725470838273a09280928742904182a992a686a4a984a084a96498648061406182a57495a465a2654265a1654065819495648564916461526052
private theorem box36647_12_gram289_checked : box36647_12_gram289.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram288_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram289_run (by decide +kernel)

private def box36647_12_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram288_right.bind (run row36647Orientation.signs 8 0x21a0a120a09898648061904186a4a084a964a052504280614061a465a2654265a16540658194916461526052))).map Grid.toRows)
private def box36647_12_gram290_run0 : Option (Grid 11) := box36647_12_gram290_run0Rows.map Grid.ofRows
private theorem box36647_12_gram290_run0_eq : (box36647_12_gram288_right.bind (run row36647Orientation.signs 8 0x21a0a120a09898648061904186a4a084a964a052504280614061a465a2654265a16540658194916461526052)) = box36647_12_gram290_run0 := by decide +kernel

private def box36647_12_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram290_run0.bind (run row36647Orientation.signs 8 0x21a0a120a09898648061904186a4a084a964a052504280614061a465))).map Grid.toRows)
private def box36647_12_gram290_run8 : Option (Grid 11) := box36647_12_gram290_run8Rows.map Grid.ofRows
private theorem box36647_12_gram290_run8_eq : (box36647_12_gram290_run0.bind (run row36647Orientation.signs 8 0x21a0a120a09898648061904186a4a084a964a052504280614061a465)) = box36647_12_gram290_run8 := by decide +kernel

private def box36647_12_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram290_run8.bind (run row36647Orientation.signs 6 0x21a0a120a098986480619041))).map Grid.toRows)
private def box36647_12_gram290_run16 : Option (Grid 11) := box36647_12_gram290_run16Rows.map Grid.ofRows
private theorem box36647_12_gram290_run16_eq : (box36647_12_gram290_run8.bind (run row36647Orientation.signs 6 0x21a0a120a098986480619041)) = box36647_12_gram290_run16 := by decide +kernel

private theorem box36647_12_gram290_run : box36647_12_gram288_right.bind (run row36647Orientation.signs 22 0x21a0a120a09898648061904186a4a084a964a052504280614061a465a2654265a16540658194916461526052) = box36647_12_gram290_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x21a0a120a09898648061904186a4a084a964a052504280614061a465a2654265a16540658194916461526052 box36647_12_gram290_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x21a0a120a09898648061904186a4a084a964a052504280614061a465 box36647_12_gram290_run8_eq (box36647_12_gram290_run16_eq))

def box36647_12_gram290 : Tree 11 := .close 22 0x21a0a120a09898648061904186a4a084a964a052504280614061a465a2654265a16540658194916461526052
private theorem box36647_12_gram290_checked : box36647_12_gram290.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram288_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram290_run (by decide +kernel)

def box36647_12_gram288 : Tree 11 := .split 5 0x5021216586a461949864 5 6 (112815980040712) box36647_12_gram289 box36647_12_gram290
private theorem box36647_12_gram288_checked : box36647_12_gram288.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram284_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram288_run box36647_12_gram288_left_eq box36647_12_gram288_right_eq box36647_12_gram289_checked box36647_12_gram290_checked

def box36647_12_gram284 : Tree 11 := .split 2 0xa0525041 4 6 (-162524551325044) box36647_12_gram285 box36647_12_gram288
private theorem box36647_12_gram284_checked : box36647_12_gram284.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram283_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram284_run box36647_12_gram284_left_eq box36647_12_gram284_right_eq box36647_12_gram285_checked box36647_12_gram288_checked

private def box36647_12_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram283_right.bind (run row36647Orientation.signs 6 0x6052502186a4215442654251))).map Grid.toRows)
private def box36647_12_gram291_run0 : Option (Grid 11) := box36647_12_gram291_run0Rows.map Grid.ofRows
private theorem box36647_12_gram291_run0_eq : (box36647_12_gram283_right.bind (run row36647Orientation.signs 6 0x6052502186a4215442654251)) = box36647_12_gram291_run0 := by decide +kernel

private theorem box36647_12_gram291_run : box36647_12_gram283_right.bind (run row36647Orientation.signs 6 0x6052502186a4215442654251) = box36647_12_gram291_run0 :=
  box36647_12_gram291_run0_eq

private def box36647_12_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram291_run0 0 0 4 6 (-162524551325044) false).map Grid.toRows)
private def box36647_12_gram291_left : Option (Grid 11) := box36647_12_gram291_leftRows.map Grid.ofRows
private theorem box36647_12_gram291_left_eq : splitChild? row36647Orientation.signs box36647_12_gram291_run0 0 0 4 6 (-162524551325044) false = box36647_12_gram291_left := by decide +kernel

private def box36647_12_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram291_run0 0 0 4 6 (-162524551325044) true).map Grid.toRows)
private def box36647_12_gram291_right : Option (Grid 11) := box36647_12_gram291_rightRows.map Grid.ofRows
private theorem box36647_12_gram291_right_eq : splitChild? row36647Orientation.signs box36647_12_gram291_run0 0 0 4 6 (-162524551325044) true = box36647_12_gram291_right := by decide +kernel

private def box36647_12_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram291_left.bind (run row36647Orientation.signs 8 0x85a686a4a96498648564a46586946154))).map Grid.toRows)
private def box36647_12_gram292_run0 : Option (Grid 11) := box36647_12_gram292_run0Rows.map Grid.ofRows
private theorem box36647_12_gram292_run0_eq : (box36647_12_gram291_left.bind (run row36647Orientation.signs 8 0x85a686a4a96498648564a46586946154)) = box36647_12_gram292_run0 := by decide +kernel

private theorem box36647_12_gram292_run : box36647_12_gram291_left.bind (run row36647Orientation.signs 8 0x85a686a4a96498648564a46586946154) = box36647_12_gram292_run0 :=
  box36647_12_gram292_run0_eq

private def box36647_12_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram292_run0 0 0 5 6 (112815980040712) false).map Grid.toRows)
private def box36647_12_gram292_left : Option (Grid 11) := box36647_12_gram292_leftRows.map Grid.ofRows
private theorem box36647_12_gram292_left_eq : splitChild? row36647Orientation.signs box36647_12_gram292_run0 0 0 5 6 (112815980040712) false = box36647_12_gram292_left := by decide +kernel

private def box36647_12_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram292_run0 0 0 5 6 (112815980040712) true).map Grid.toRows)
private def box36647_12_gram292_right : Option (Grid 11) := box36647_12_gram292_rightRows.map Grid.ofRows
private theorem box36647_12_gram292_right_eq : splitChild? row36647Orientation.signs box36647_12_gram292_run0 0 0 5 6 (112815980040712) true = box36647_12_gram292_right := by decide +kernel

private def box36647_12_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram292_left.bind (run row36647Orientation.signs 8 0xa852854242518230213080653284827380734372874285423270821082a985a692a681a68065a984a96498649254725470836052874286a180615061502185a682a681a67495a465a2654265a1652165806581949564856491648654615260525061))).map Grid.toRows)
private def box36647_12_gram293_run0 : Option (Grid 11) := box36647_12_gram293_run0Rows.map Grid.ofRows
private theorem box36647_12_gram293_run0_eq : (box36647_12_gram292_left.bind (run row36647Orientation.signs 8 0xa852854242518230213080653284827380734372874285423270821082a985a692a681a68065a984a96498649254725470836052874286a180615061502185a682a681a67495a465a2654265a1652165806581949564856491648654615260525061)) = box36647_12_gram293_run0 := by decide +kernel

private def box36647_12_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram293_run0.bind (run row36647Orientation.signs 8 0xa852854242518230213080653284827380734372874285423270821082a985a692a681a68065a984a96498649254725470836052874286a180615061502185a682a681a67495a465a2654265a16521658065))).map Grid.toRows)
private def box36647_12_gram293_run8 : Option (Grid 11) := box36647_12_gram293_run8Rows.map Grid.ofRows
private theorem box36647_12_gram293_run8_eq : (box36647_12_gram293_run0.bind (run row36647Orientation.signs 8 0xa852854242518230213080653284827380734372874285423270821082a985a692a681a68065a984a96498649254725470836052874286a180615061502185a682a681a67495a465a2654265a16521658065)) = box36647_12_gram293_run8 := by decide +kernel

private def box36647_12_gram293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram293_run8.bind (run row36647Orientation.signs 8 0xa852854242518230213080653284827380734372874285423270821082a985a692a681a68065a984a96498649254725470836052874286a180615061502185a682a6))).map Grid.toRows)
private def box36647_12_gram293_run16 : Option (Grid 11) := box36647_12_gram293_run16Rows.map Grid.ofRows
private theorem box36647_12_gram293_run16_eq : (box36647_12_gram293_run8.bind (run row36647Orientation.signs 8 0xa852854242518230213080653284827380734372874285423270821082a985a692a681a68065a984a96498649254725470836052874286a180615061502185a682a6)) = box36647_12_gram293_run16 := by decide +kernel

private def box36647_12_gram293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram293_run16.bind (run row36647Orientation.signs 8 0xa852854242518230213080653284827380734372874285423270821082a985a692a681a68065a984a9649864925472547083))).map Grid.toRows)
private def box36647_12_gram293_run24 : Option (Grid 11) := box36647_12_gram293_run24Rows.map Grid.ofRows
private theorem box36647_12_gram293_run24_eq : (box36647_12_gram293_run16.bind (run row36647Orientation.signs 8 0xa852854242518230213080653284827380734372874285423270821082a985a692a681a68065a984a9649864925472547083)) = box36647_12_gram293_run24 := by decide +kernel

private def box36647_12_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram293_run24.bind (run row36647Orientation.signs 8 0xa852854242518230213080653284827380734372874285423270821082a985a692a6))).map Grid.toRows)
private def box36647_12_gram293_run32 : Option (Grid 11) := box36647_12_gram293_run32Rows.map Grid.ofRows
private theorem box36647_12_gram293_run32_eq : (box36647_12_gram293_run24.bind (run row36647Orientation.signs 8 0xa852854242518230213080653284827380734372874285423270821082a985a692a6)) = box36647_12_gram293_run32 := by decide +kernel

private def box36647_12_gram293_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram293_run32.bind (run row36647Orientation.signs 8 0xa85285424251823021308065328482738073))).map Grid.toRows)
private def box36647_12_gram293_run40 : Option (Grid 11) := box36647_12_gram293_run40Rows.map Grid.ofRows
private theorem box36647_12_gram293_run40_eq : (box36647_12_gram293_run32.bind (run row36647Orientation.signs 8 0xa85285424251823021308065328482738073)) = box36647_12_gram293_run40 := by decide +kernel

private def box36647_12_gram293_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram293_run40.bind (run row36647Orientation.signs 1 0xa852))).map Grid.toRows)
private def box36647_12_gram293_run48 : Option (Grid 11) := box36647_12_gram293_run48Rows.map Grid.ofRows
private theorem box36647_12_gram293_run48_eq : (box36647_12_gram293_run40.bind (run row36647Orientation.signs 1 0xa852)) = box36647_12_gram293_run48 := by decide +kernel

private theorem box36647_12_gram293_run : box36647_12_gram292_left.bind (run row36647Orientation.signs 49 0xa852854242518230213080653284827380734372874285423270821082a985a692a681a68065a984a96498649254725470836052874286a180615061502185a682a681a67495a465a2654265a1652165806581949564856491648654615260525061) = box36647_12_gram293_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0xa852854242518230213080653284827380734372874285423270821082a985a692a681a68065a984a96498649254725470836052874286a180615061502185a682a681a67495a465a2654265a1652165806581949564856491648654615260525061 box36647_12_gram293_run0_eq (run_from_eq row36647Orientation.signs 8 33 0xa852854242518230213080653284827380734372874285423270821082a985a692a681a68065a984a96498649254725470836052874286a180615061502185a682a681a67495a465a2654265a16521658065 box36647_12_gram293_run8_eq (run_from_eq row36647Orientation.signs 8 25 0xa852854242518230213080653284827380734372874285423270821082a985a692a681a68065a984a96498649254725470836052874286a180615061502185a682a6 box36647_12_gram293_run16_eq (run_from_eq row36647Orientation.signs 8 17 0xa852854242518230213080653284827380734372874285423270821082a985a692a681a68065a984a9649864925472547083 box36647_12_gram293_run24_eq (run_from_eq row36647Orientation.signs 8 9 0xa852854242518230213080653284827380734372874285423270821082a985a692a6 box36647_12_gram293_run32_eq (run_from_eq row36647Orientation.signs 8 1 0xa85285424251823021308065328482738073 box36647_12_gram293_run40_eq (box36647_12_gram293_run48_eq))))))

def box36647_12_gram293 : Tree 11 := .close 49 0xa852854242518230213080653284827380734372874285423270821082a985a692a681a68065a984a96498649254725470836052874286a180615061502185a682a681a67495a465a2654265a1652165806581949564856491648654615260525061
private theorem box36647_12_gram293_checked : box36647_12_gram293.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram292_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram293_run (by decide +kernel)

private def box36647_12_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram292_right.bind (run row36647Orientation.signs 8 0x42a882a686a5a2848273a482874285423270821085a682a681a680657254708374926052874286a1806150615021821085a692a682a681a67495a2654265a165216580658194956491646154615260525061))).map Grid.toRows)
private def box36647_12_gram294_run0 : Option (Grid 11) := box36647_12_gram294_run0Rows.map Grid.ofRows
private theorem box36647_12_gram294_run0_eq : (box36647_12_gram292_right.bind (run row36647Orientation.signs 8 0x42a882a686a5a2848273a482874285423270821085a682a681a680657254708374926052874286a1806150615021821085a692a682a681a67495a2654265a165216580658194956491646154615260525061)) = box36647_12_gram294_run0 := by decide +kernel

private def box36647_12_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram294_run0.bind (run row36647Orientation.signs 8 0x42a882a686a5a2848273a482874285423270821085a682a681a680657254708374926052874286a1806150615021821085a692a682a681a67495a2654265a1652165))).map Grid.toRows)
private def box36647_12_gram294_run8 : Option (Grid 11) := box36647_12_gram294_run8Rows.map Grid.ofRows
private theorem box36647_12_gram294_run8_eq : (box36647_12_gram294_run0.bind (run row36647Orientation.signs 8 0x42a882a686a5a2848273a482874285423270821085a682a681a680657254708374926052874286a1806150615021821085a692a682a681a67495a2654265a1652165)) = box36647_12_gram294_run8 := by decide +kernel

private def box36647_12_gram294_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram294_run8.bind (run row36647Orientation.signs 8 0x42a882a686a5a2848273a482874285423270821085a682a681a680657254708374926052874286a1806150615021821085a6))).map Grid.toRows)
private def box36647_12_gram294_run16 : Option (Grid 11) := box36647_12_gram294_run16Rows.map Grid.ofRows
private theorem box36647_12_gram294_run16_eq : (box36647_12_gram294_run8.bind (run row36647Orientation.signs 8 0x42a882a686a5a2848273a482874285423270821085a682a681a680657254708374926052874286a1806150615021821085a6)) = box36647_12_gram294_run16 := by decide +kernel

private def box36647_12_gram294_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram294_run16.bind (run row36647Orientation.signs 8 0x42a882a686a5a2848273a482874285423270821085a682a681a68065725470837492))).map Grid.toRows)
private def box36647_12_gram294_run24 : Option (Grid 11) := box36647_12_gram294_run24Rows.map Grid.ofRows
private theorem box36647_12_gram294_run24_eq : (box36647_12_gram294_run16.bind (run row36647Orientation.signs 8 0x42a882a686a5a2848273a482874285423270821085a682a681a68065725470837492)) = box36647_12_gram294_run24 := by decide +kernel

private def box36647_12_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram294_run24.bind (run row36647Orientation.signs 8 0x42a882a686a5a2848273a482874285423270))).map Grid.toRows)
private def box36647_12_gram294_run32 : Option (Grid 11) := box36647_12_gram294_run32Rows.map Grid.ofRows
private theorem box36647_12_gram294_run32_eq : (box36647_12_gram294_run24.bind (run row36647Orientation.signs 8 0x42a882a686a5a2848273a482874285423270)) = box36647_12_gram294_run32 := by decide +kernel

private def box36647_12_gram294_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram294_run32.bind (run row36647Orientation.signs 1 0x42a8))).map Grid.toRows)
private def box36647_12_gram294_run40 : Option (Grid 11) := box36647_12_gram294_run40Rows.map Grid.ofRows
private theorem box36647_12_gram294_run40_eq : (box36647_12_gram294_run32.bind (run row36647Orientation.signs 1 0x42a8)) = box36647_12_gram294_run40 := by decide +kernel

private theorem box36647_12_gram294_run : box36647_12_gram292_right.bind (run row36647Orientation.signs 41 0x42a882a686a5a2848273a482874285423270821085a682a681a680657254708374926052874286a1806150615021821085a692a682a681a67495a2654265a165216580658194956491646154615260525061) = box36647_12_gram294_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x42a882a686a5a2848273a482874285423270821085a682a681a680657254708374926052874286a1806150615021821085a692a682a681a67495a2654265a165216580658194956491646154615260525061 box36647_12_gram294_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x42a882a686a5a2848273a482874285423270821085a682a681a680657254708374926052874286a1806150615021821085a692a682a681a67495a2654265a1652165 box36647_12_gram294_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x42a882a686a5a2848273a482874285423270821085a682a681a680657254708374926052874286a1806150615021821085a6 box36647_12_gram294_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x42a882a686a5a2848273a482874285423270821085a682a681a68065725470837492 box36647_12_gram294_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x42a882a686a5a2848273a482874285423270 box36647_12_gram294_run32_eq (box36647_12_gram294_run40_eq)))))

def box36647_12_gram294 : Tree 11 := .close 41 0x42a882a686a5a2848273a482874285423270821085a682a681a680657254708374926052874286a1806150615021821085a692a682a681a67495a2654265a165216580658194956491646154615260525061
private theorem box36647_12_gram294_checked : box36647_12_gram294.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram292_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram294_run (by decide +kernel)

def box36647_12_gram292 : Tree 11 := .split 8 0x85a686a4a96498648564a46586946154 5 6 (112815980040712) box36647_12_gram293 box36647_12_gram294
private theorem box36647_12_gram292_checked : box36647_12_gram292.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram291_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram292_run box36647_12_gram292_left_eq box36647_12_gram292_right_eq box36647_12_gram293_checked box36647_12_gram294_checked

private def box36647_12_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram291_right.bind (run row36647Orientation.signs 8 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270708382736052874250613270821082a99864816470836052874286a180615021823082a98194a9649864816492547254915471542154605286a1506182a67495a4654265a16581949864956491646154))).map Grid.toRows)
private def box36647_12_gram295_run0 : Option (Grid 11) := box36647_12_gram295_run0Rows.map Grid.ofRows
private theorem box36647_12_gram295_run0_eq : (box36647_12_gram291_right.bind (run row36647Orientation.signs 8 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270708382736052874250613270821082a99864816470836052874286a180615021823082a98194a9649864816492547254915471542154605286a1506182a67495a4654265a16581949864956491646154)) = box36647_12_gram295_run0 := by decide +kernel

private def box36647_12_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram295_run0.bind (run row36647Orientation.signs 8 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270708382736052874250613270821082a99864816470836052874286a180615021823082a98194a9649864816492547254915471542154605286a1506182a67495))).map Grid.toRows)
private def box36647_12_gram295_run8 : Option (Grid 11) := box36647_12_gram295_run8Rows.map Grid.ofRows
private theorem box36647_12_gram295_run8_eq : (box36647_12_gram295_run0.bind (run row36647Orientation.signs 8 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270708382736052874250613270821082a99864816470836052874286a180615021823082a98194a9649864816492547254915471542154605286a1506182a67495)) = box36647_12_gram295_run8 := by decide +kernel

private def box36647_12_gram295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram295_run8.bind (run row36647Orientation.signs 8 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270708382736052874250613270821082a99864816470836052874286a180615021823082a98194a9649864816492547254))).map Grid.toRows)
private def box36647_12_gram295_run16 : Option (Grid 11) := box36647_12_gram295_run16Rows.map Grid.ofRows
private theorem box36647_12_gram295_run16_eq : (box36647_12_gram295_run8.bind (run row36647Orientation.signs 8 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270708382736052874250613270821082a99864816470836052874286a180615021823082a98194a9649864816492547254)) = box36647_12_gram295_run16 := by decide +kernel

private def box36647_12_gram295_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram295_run16.bind (run row36647Orientation.signs 8 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270708382736052874250613270821082a99864816470836052874286a180615021))).map Grid.toRows)
private def box36647_12_gram295_run24 : Option (Grid 11) := box36647_12_gram295_run24Rows.map Grid.ofRows
private theorem box36647_12_gram295_run24_eq : (box36647_12_gram295_run16.bind (run row36647Orientation.signs 8 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270708382736052874250613270821082a99864816470836052874286a180615021)) = box36647_12_gram295_run24 := by decide +kernel

private def box36647_12_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram295_run24.bind (run row36647Orientation.signs 8 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270708382736052874250613270821082a9))).map Grid.toRows)
private def box36647_12_gram295_run32 : Option (Grid 11) := box36647_12_gram295_run32Rows.map Grid.ofRows
private theorem box36647_12_gram295_run32_eq : (box36647_12_gram295_run24.bind (run row36647Orientation.signs 8 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270708382736052874250613270821082a9)) = box36647_12_gram295_run32 := by decide +kernel

private def box36647_12_gram295_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram295_run32.bind (run row36647Orientation.signs 8 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270))).map Grid.toRows)
private def box36647_12_gram295_run40 : Option (Grid 11) := box36647_12_gram295_run40Rows.map Grid.ofRows
private theorem box36647_12_gram295_run40_eq : (box36647_12_gram295_run32.bind (run row36647Orientation.signs 8 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270)) = box36647_12_gram295_run40 := by decide +kernel

private def box36647_12_gram295_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram295_run40.bind (run row36647Orientation.signs 8 0x7432435132513120321053977496769476549354725432544382534274519570823071203120321053979354725432543154708343824372807287425342745190413270712053977083827393824382))).map Grid.toRows)
private def box36647_12_gram295_run48 : Option (Grid 11) := box36647_12_gram295_run48Rows.map Grid.ofRows
private theorem box36647_12_gram295_run48_eq : (box36647_12_gram295_run40.bind (run row36647Orientation.signs 8 0x7432435132513120321053977496769476549354725432544382534274519570823071203120321053979354725432543154708343824372807287425342745190413270712053977083827393824382)) = box36647_12_gram295_run48 := by decide +kernel

private def box36647_12_gram295_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram295_run48.bind (run row36647Orientation.signs 8 0x74324351325131203210539774967694765493547254325443825342745195708230712031203210539793547254325431547083438243728072874253427451))).map Grid.toRows)
private def box36647_12_gram295_run56 : Option (Grid 11) := box36647_12_gram295_run56Rows.map Grid.ofRows
private theorem box36647_12_gram295_run56_eq : (box36647_12_gram295_run48.bind (run row36647Orientation.signs 8 0x74324351325131203210539774967694765493547254325443825342745195708230712031203210539793547254325431547083438243728072874253427451)) = box36647_12_gram295_run56 := by decide +kernel

private def box36647_12_gram295_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram295_run56.bind (run row36647Orientation.signs 8 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254))).map Grid.toRows)
private def box36647_12_gram295_run64 : Option (Grid 11) := box36647_12_gram295_run64Rows.map Grid.ofRows
private theorem box36647_12_gram295_run64_eq : (box36647_12_gram295_run56.bind (run row36647Orientation.signs 8 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254)) = box36647_12_gram295_run64 := by decide +kernel

private def box36647_12_gram295_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram295_run64.bind (run row36647Orientation.signs 8 0x7432435132513120321053977496769476549354725432544382534274519570))).map Grid.toRows)
private def box36647_12_gram295_run72 : Option (Grid 11) := box36647_12_gram295_run72Rows.map Grid.ofRows
private theorem box36647_12_gram295_run72_eq : (box36647_12_gram295_run64.bind (run row36647Orientation.signs 8 0x7432435132513120321053977496769476549354725432544382534274519570)) = box36647_12_gram295_run72 := by decide +kernel

private def box36647_12_gram295_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram295_run72.bind (run row36647Orientation.signs 8 0x74324351325131203210539774967694))).map Grid.toRows)
private def box36647_12_gram295_run80 : Option (Grid 11) := box36647_12_gram295_run80Rows.map Grid.ofRows
private theorem box36647_12_gram295_run80_eq : (box36647_12_gram295_run72.bind (run row36647Orientation.signs 8 0x74324351325131203210539774967694)) = box36647_12_gram295_run80 := by decide +kernel

private theorem box36647_12_gram295_run : box36647_12_gram291_right.bind (run row36647Orientation.signs 88 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270708382736052874250613270821082a99864816470836052874286a180615021823082a98194a9649864816492547254915471542154605286a1506182a67495a4654265a16581949864956491646154) = box36647_12_gram295_run80 :=
  run_from_eq row36647Orientation.signs 8 80 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270708382736052874250613270821082a99864816470836052874286a180615021823082a98194a9649864816492547254915471542154605286a1506182a67495a4654265a16581949864956491646154 box36647_12_gram295_run0_eq (run_from_eq row36647Orientation.signs 8 72 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270708382736052874250613270821082a99864816470836052874286a180615021823082a98194a9649864816492547254915471542154605286a1506182a67495 box36647_12_gram295_run8_eq (run_from_eq row36647Orientation.signs 8 64 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270708382736052874250613270821082a99864816470836052874286a180615021823082a98194a9649864816492547254 box36647_12_gram295_run16_eq (run_from_eq row36647Orientation.signs 8 56 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270708382736052874250613270821082a99864816470836052874286a180615021 box36647_12_gram295_run24_eq (run_from_eq row36647Orientation.signs 8 48 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270708382736052874250613270821082a9 box36647_12_gram295_run32_eq (run_from_eq row36647Orientation.signs 8 40 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270 box36647_12_gram295_run40_eq (run_from_eq row36647Orientation.signs 8 32 0x7432435132513120321053977496769476549354725432544382534274519570823071203120321053979354725432543154708343824372807287425342745190413270712053977083827393824382 box36647_12_gram295_run48_eq (run_from_eq row36647Orientation.signs 8 24 0x74324351325131203210539774967694765493547254325443825342745195708230712031203210539793547254325431547083438243728072874253427451 box36647_12_gram295_run56_eq (run_from_eq row36647Orientation.signs 8 16 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254 box36647_12_gram295_run64_eq (run_from_eq row36647Orientation.signs 8 8 0x7432435132513120321053977496769476549354725432544382534274519570 box36647_12_gram295_run72_eq (box36647_12_gram295_run80_eq))))))))))

def box36647_12_gram295 : Tree 11 := .close 88 0x743243513251312032105397749676947654935472543254438253427451957082307120312032105397935472543254315470834382437280728742534274519041327071205397708382739382438280724072874270838273874280613270708382736052874250613270821082a99864816470836052874286a180615021823082a98194a9649864816492547254915471542154605286a1506182a67495a4654265a16581949864956491646154
private theorem box36647_12_gram295_checked : box36647_12_gram295.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram291_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram295_run (by decide +kernel)

def box36647_12_gram291 : Tree 11 := .split 6 0x6052502186a4215442654251 4 6 (-162524551325044) box36647_12_gram292 box36647_12_gram295
private theorem box36647_12_gram291_checked : box36647_12_gram291.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram283_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram291_run box36647_12_gram291_left_eq box36647_12_gram291_right_eq box36647_12_gram292_checked box36647_12_gram295_checked

def box36647_12_gram283 : Tree 11 := .split 9 0x216561949164615243a842a621a6a465a265 4 5 (13398837472052) box36647_12_gram284 box36647_12_gram291
private theorem box36647_12_gram283_checked : box36647_12_gram283.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram282_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram283_run box36647_12_gram283_left_eq box36647_12_gram283_right_eq box36647_12_gram284_checked box36647_12_gram291_checked

private def box36647_12_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram282_right.bind (run row36647Orientation.signs 8 0x21656152a05243a821a6a465a2655062))).map Grid.toRows)
private def box36647_12_gram296_run0 : Option (Grid 11) := box36647_12_gram296_run0Rows.map Grid.ofRows
private theorem box36647_12_gram296_run0_eq : (box36647_12_gram282_right.bind (run row36647Orientation.signs 8 0x21656152a05243a821a6a465a2655062)) = box36647_12_gram296_run0 := by decide +kernel

private theorem box36647_12_gram296_run : box36647_12_gram282_right.bind (run row36647Orientation.signs 8 0x21656152a05243a821a6a465a2655062) = box36647_12_gram296_run0 :=
  box36647_12_gram296_run0_eq

private def box36647_12_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram296_run0 0 0 4 5 (13398837472052) false).map Grid.toRows)
private def box36647_12_gram296_left : Option (Grid 11) := box36647_12_gram296_leftRows.map Grid.ofRows
private theorem box36647_12_gram296_left_eq : splitChild? row36647Orientation.signs box36647_12_gram296_run0 0 0 4 5 (13398837472052) false = box36647_12_gram296_left := by decide +kernel

private def box36647_12_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram296_run0 0 0 4 5 (13398837472052) true).map Grid.toRows)
private def box36647_12_gram296_right : Option (Grid 11) := box36647_12_gram296_rightRows.map Grid.ofRows
private theorem box36647_12_gram296_right_eq : splitChild? row36647Orientation.signs box36647_12_gram296_run0 0 0 4 5 (13398837472052) true = box36647_12_gram296_right := by decide +kernel

private def box36647_12_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram296_left.bind (run row36647Orientation.signs 4 0x9154605242515041))).map Grid.toRows)
private def box36647_12_gram297_run0 : Option (Grid 11) := box36647_12_gram297_run0Rows.map Grid.ofRows
private theorem box36647_12_gram297_run0_eq : (box36647_12_gram296_left.bind (run row36647Orientation.signs 4 0x9154605242515041)) = box36647_12_gram297_run0 := by decide +kernel

private theorem box36647_12_gram297_run : box36647_12_gram296_left.bind (run row36647Orientation.signs 4 0x9154605242515041) = box36647_12_gram297_run0 :=
  box36647_12_gram297_run0_eq

private def box36647_12_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram297_run0 0 0 4 6 (-162524551325044) false).map Grid.toRows)
private def box36647_12_gram297_left : Option (Grid 11) := box36647_12_gram297_leftRows.map Grid.ofRows
private theorem box36647_12_gram297_left_eq : splitChild? row36647Orientation.signs box36647_12_gram297_run0 0 0 4 6 (-162524551325044) false = box36647_12_gram297_left := by decide +kernel

private def box36647_12_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram297_run0 0 0 4 6 (-162524551325044) true).map Grid.toRows)
private def box36647_12_gram297_right : Option (Grid 11) := box36647_12_gram297_rightRows.map Grid.ofRows
private theorem box36647_12_gram297_right_eq : splitChild? row36647Orientation.signs box36647_12_gram297_run0 0 0 4 6 (-162524551325044) true = box36647_12_gram297_right := by decide +kernel

private def box36647_12_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram297_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686a4819485649154a4658694619498649564))).map Grid.toRows)
private def box36647_12_gram298_run0 : Option (Grid 11) := box36647_12_gram298_run0Rows.map Grid.ofRows
private theorem box36647_12_gram298_run0_eq : (box36647_12_gram297_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686a4819485649154a4658694619498649564)) = box36647_12_gram298_run0 := by decide +kernel

private def box36647_12_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram298_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686a4))).map Grid.toRows)
private def box36647_12_gram298_run8 : Option (Grid 11) := box36647_12_gram298_run8Rows.map Grid.ofRows
private theorem box36647_12_gram298_run8_eq : (box36647_12_gram298_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686a4)) = box36647_12_gram298_run8 := by decide +kernel

private def box36647_12_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram298_run8.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_12_gram298_run16 : Option (Grid 11) := box36647_12_gram298_run16Rows.map Grid.ofRows
private theorem box36647_12_gram298_run16_eq : (box36647_12_gram298_run8.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_12_gram298_run16 := by decide +kernel

private theorem box36647_12_gram298_run : box36647_12_gram297_left.bind (run row36647Orientation.signs 18 0x85a6865485a6865485a6865485a6865485a686a4819485649154a4658694619498649564) = box36647_12_gram298_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x85a6865485a6865485a6865485a6865485a686a4819485649154a4658694619498649564 box36647_12_gram298_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a6865485a6865485a686a4 box36647_12_gram298_run8_eq (box36647_12_gram298_run16_eq))

private def box36647_12_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram298_run16 0 0 5 6 (137670265682877) false).map Grid.toRows)
private def box36647_12_gram298_left : Option (Grid 11) := box36647_12_gram298_leftRows.map Grid.ofRows
private theorem box36647_12_gram298_left_eq : splitChild? row36647Orientation.signs box36647_12_gram298_run16 0 0 5 6 (137670265682877) false = box36647_12_gram298_left := by decide +kernel

private def box36647_12_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram298_run16 0 0 5 6 (137670265682877) true).map Grid.toRows)
private def box36647_12_gram298_right : Option (Grid 11) := box36647_12_gram298_rightRows.map Grid.ofRows
private theorem box36647_12_gram298_right_eq : splitChild? row36647Orientation.signs box36647_12_gram298_run16 0 0 5 6 (137670265682877) true = box36647_12_gram298_right := by decide +kernel

private def box36647_12_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram298_left.bind (run row36647Orientation.signs 8 0xa8628652823085a682a68654325443828210539785a6816486549382821082a985a692a682a680658194a984a964816498548654925485a6a465a2654265956485649164865461525061))).map Grid.toRows)
private def box36647_12_gram299_run0 : Option (Grid 11) := box36647_12_gram299_run0Rows.map Grid.ofRows
private theorem box36647_12_gram299_run0_eq : (box36647_12_gram298_left.bind (run row36647Orientation.signs 8 0xa8628652823085a682a68654325443828210539785a6816486549382821082a985a692a682a680658194a984a964816498548654925485a6a465a2654265956485649164865461525061)) = box36647_12_gram299_run0 := by decide +kernel

private def box36647_12_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram299_run0.bind (run row36647Orientation.signs 8 0xa8628652823085a682a68654325443828210539785a6816486549382821082a985a692a682a680658194a984a964816498548654925485a6a465))).map Grid.toRows)
private def box36647_12_gram299_run8 : Option (Grid 11) := box36647_12_gram299_run8Rows.map Grid.ofRows
private theorem box36647_12_gram299_run8_eq : (box36647_12_gram299_run0.bind (run row36647Orientation.signs 8 0xa8628652823085a682a68654325443828210539785a6816486549382821082a985a692a682a680658194a984a964816498548654925485a6a465)) = box36647_12_gram299_run8 := by decide +kernel

private def box36647_12_gram299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram299_run8.bind (run row36647Orientation.signs 8 0xa8628652823085a682a68654325443828210539785a6816486549382821082a985a692a682a680658194))).map Grid.toRows)
private def box36647_12_gram299_run16 : Option (Grid 11) := box36647_12_gram299_run16Rows.map Grid.ofRows
private theorem box36647_12_gram299_run16_eq : (box36647_12_gram299_run8.bind (run row36647Orientation.signs 8 0xa8628652823085a682a68654325443828210539785a6816486549382821082a985a692a682a680658194)) = box36647_12_gram299_run16 := by decide +kernel

private def box36647_12_gram299_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram299_run16.bind (run row36647Orientation.signs 8 0xa8628652823085a682a68654325443828210539785a681648654))).map Grid.toRows)
private def box36647_12_gram299_run24 : Option (Grid 11) := box36647_12_gram299_run24Rows.map Grid.ofRows
private theorem box36647_12_gram299_run24_eq : (box36647_12_gram299_run16.bind (run row36647Orientation.signs 8 0xa8628652823085a682a68654325443828210539785a681648654)) = box36647_12_gram299_run24 := by decide +kernel

private def box36647_12_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram299_run24.bind (run row36647Orientation.signs 5 0xa8628652823085a682a6))).map Grid.toRows)
private def box36647_12_gram299_run32 : Option (Grid 11) := box36647_12_gram299_run32Rows.map Grid.ofRows
private theorem box36647_12_gram299_run32_eq : (box36647_12_gram299_run24.bind (run row36647Orientation.signs 5 0xa8628652823085a682a6)) = box36647_12_gram299_run32 := by decide +kernel

private theorem box36647_12_gram299_run : box36647_12_gram298_left.bind (run row36647Orientation.signs 37 0xa8628652823085a682a68654325443828210539785a6816486549382821082a985a692a682a680658194a984a964816498548654925485a6a465a2654265956485649164865461525061) = box36647_12_gram299_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0xa8628652823085a682a68654325443828210539785a6816486549382821082a985a692a682a680658194a984a964816498548654925485a6a465a2654265956485649164865461525061 box36647_12_gram299_run0_eq (run_from_eq row36647Orientation.signs 8 21 0xa8628652823085a682a68654325443828210539785a6816486549382821082a985a692a682a680658194a984a964816498548654925485a6a465 box36647_12_gram299_run8_eq (run_from_eq row36647Orientation.signs 8 13 0xa8628652823085a682a68654325443828210539785a6816486549382821082a985a692a682a680658194 box36647_12_gram299_run16_eq (run_from_eq row36647Orientation.signs 8 5 0xa8628652823085a682a68654325443828210539785a681648654 box36647_12_gram299_run24_eq (box36647_12_gram299_run32_eq))))

def box36647_12_gram299 : Tree 11 := .close 37 0xa8628652823085a682a68654325443828210539785a6816486549382821082a985a692a682a680658194a984a964816498548654925485a6a465a2654265956485649164865461525061
private theorem box36647_12_gram299_checked : box36647_12_gram299.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram298_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram299_run (by decide +kernel)

private def box36647_12_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram298_right.bind (run row36647Orientation.signs 8 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a9539785a680659854865481547083938232708760821082a985a6806598548654815470838742821082a985a692a682a6806586a4a984a964985476549254815485a67495a465a26542659564865450626052))).map Grid.toRows)
private def box36647_12_gram300_run0 : Option (Grid 11) := box36647_12_gram300_run0Rows.map Grid.ofRows
private theorem box36647_12_gram300_run0_eq : (box36647_12_gram298_right.bind (run row36647Orientation.signs 8 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a9539785a680659854865481547083938232708760821082a985a6806598548654815470838742821082a985a692a682a6806586a4a984a964985476549254815485a67495a465a26542659564865450626052)) = box36647_12_gram300_run0 := by decide +kernel

private def box36647_12_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram300_run0.bind (run row36647Orientation.signs 8 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a9539785a680659854865481547083938232708760821082a985a6806598548654815470838742821082a985a692a682a6806586a4a984a964985476549254815485a6))).map Grid.toRows)
private def box36647_12_gram300_run8 : Option (Grid 11) := box36647_12_gram300_run8Rows.map Grid.ofRows
private theorem box36647_12_gram300_run8_eq : (box36647_12_gram300_run0.bind (run row36647Orientation.signs 8 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a9539785a680659854865481547083938232708760821082a985a6806598548654815470838742821082a985a692a682a6806586a4a984a964985476549254815485a6)) = box36647_12_gram300_run8 := by decide +kernel

private def box36647_12_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram300_run8.bind (run row36647Orientation.signs 8 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a9539785a680659854865481547083938232708760821082a985a6806598548654815470838742821082a985a692a682a68065))).map Grid.toRows)
private def box36647_12_gram300_run16 : Option (Grid 11) := box36647_12_gram300_run16Rows.map Grid.ofRows
private theorem box36647_12_gram300_run16_eq : (box36647_12_gram300_run8.bind (run row36647Orientation.signs 8 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a9539785a680659854865481547083938232708760821082a985a6806598548654815470838742821082a985a692a682a68065)) = box36647_12_gram300_run16 := by decide +kernel

private def box36647_12_gram300_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram300_run16.bind (run row36647Orientation.signs 8 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a9539785a680659854865481547083938232708760821082a985a68065985486548154))).map Grid.toRows)
private def box36647_12_gram300_run24 : Option (Grid 11) := box36647_12_gram300_run24Rows.map Grid.ofRows
private theorem box36647_12_gram300_run24_eq : (box36647_12_gram300_run16.bind (run row36647Orientation.signs 8 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a9539785a680659854865481547083938232708760821082a985a68065985486548154)) = box36647_12_gram300_run24 := by decide +kernel

private def box36647_12_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram300_run24.bind (run row36647Orientation.signs 8 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a9539785a68065985486548154708393823270))).map Grid.toRows)
private def box36647_12_gram300_run32 : Option (Grid 11) := box36647_12_gram300_run32Rows.map Grid.ofRows
private theorem box36647_12_gram300_run32_eq : (box36647_12_gram300_run24.bind (run row36647Orientation.signs 8 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a9539785a68065985486548154708393823270)) = box36647_12_gram300_run32 := by decide +kernel

private def box36647_12_gram300_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram300_run32.bind (run row36647Orientation.signs 8 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a95397))).map Grid.toRows)
private def box36647_12_gram300_run40 : Option (Grid 11) := box36647_12_gram300_run40Rows.map Grid.ofRows
private theorem box36647_12_gram300_run40_eq : (box36647_12_gram300_run32.bind (run row36647Orientation.signs 8 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a95397)) = box36647_12_gram300_run40 := by decide +kernel

private def box36647_12_gram300_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram300_run40.bind (run row36647Orientation.signs 8 0x52a6a28686a582738652854232708230872085a68654))).map Grid.toRows)
private def box36647_12_gram300_run48 : Option (Grid 11) := box36647_12_gram300_run48Rows.map Grid.ofRows
private theorem box36647_12_gram300_run48_eq : (box36647_12_gram300_run40.bind (run row36647Orientation.signs 8 0x52a6a28686a582738652854232708230872085a68654)) = box36647_12_gram300_run48 := by decide +kernel

private def box36647_12_gram300_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram300_run48.bind (run row36647Orientation.signs 3 0x52a6a28686a5))).map Grid.toRows)
private def box36647_12_gram300_run56 : Option (Grid 11) := box36647_12_gram300_run56Rows.map Grid.ofRows
private theorem box36647_12_gram300_run56_eq : (box36647_12_gram300_run48.bind (run row36647Orientation.signs 3 0x52a6a28686a5)) = box36647_12_gram300_run56 := by decide +kernel

private theorem box36647_12_gram300_run : box36647_12_gram298_right.bind (run row36647Orientation.signs 59 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a9539785a680659854865481547083938232708760821082a985a6806598548654815470838742821082a985a692a682a6806586a4a984a964985476549254815485a67495a465a26542659564865450626052) = box36647_12_gram300_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a9539785a680659854865481547083938232708760821082a985a6806598548654815470838742821082a985a692a682a6806586a4a984a964985476549254815485a67495a465a26542659564865450626052 box36647_12_gram300_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a9539785a680659854865481547083938232708760821082a985a6806598548654815470838742821082a985a692a682a6806586a4a984a964985476549254815485a6 box36647_12_gram300_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a9539785a680659854865481547083938232708760821082a985a6806598548654815470838742821082a985a692a682a68065 box36647_12_gram300_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a9539785a680659854865481547083938232708760821082a985a68065985486548154 box36647_12_gram300_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a9539785a68065985486548154708393823270 box36647_12_gram300_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a95397 box36647_12_gram300_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x52a6a28686a582738652854232708230872085a68654 box36647_12_gram300_run48_eq (box36647_12_gram300_run56_eq)))))))

def box36647_12_gram300 : Tree 11 := .close 59 0x52a6a28686a582738652854232708230872085a6865432547083827343828720821082a9539785a680659854865481547083938232708760821082a985a6806598548654815470838742821082a985a692a682a6806586a4a984a964985476549254815485a67495a465a26542659564865450626052
private theorem box36647_12_gram300_checked : box36647_12_gram300.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram298_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram300_run (by decide +kernel)

def box36647_12_gram298 : Tree 11 := .split 18 0x85a6865485a6865485a6865485a6865485a686a4819485649154a4658694619498649564 5 6 (137670265682877) box36647_12_gram299 box36647_12_gram300
private theorem box36647_12_gram298_checked : box36647_12_gram298.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram297_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram298_run box36647_12_gram298_left_eq box36647_12_gram298_right_eq box36647_12_gram299_checked box36647_12_gram300_checked

private def box36647_12_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram297_right.bind (run row36647Orientation.signs 5 0x5061216586a461949864))).map Grid.toRows)
private def box36647_12_gram301_run0 : Option (Grid 11) := box36647_12_gram301_run0Rows.map Grid.ofRows
private theorem box36647_12_gram301_run0_eq : (box36647_12_gram297_right.bind (run row36647Orientation.signs 5 0x5061216586a461949864)) = box36647_12_gram301_run0 := by decide +kernel

private theorem box36647_12_gram301_run : box36647_12_gram297_right.bind (run row36647Orientation.signs 5 0x5061216586a461949864) = box36647_12_gram301_run0 :=
  box36647_12_gram301_run0_eq

private def box36647_12_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram301_run0 0 0 5 6 (137670265682877) false).map Grid.toRows)
private def box36647_12_gram301_left : Option (Grid 11) := box36647_12_gram301_leftRows.map Grid.ofRows
private theorem box36647_12_gram301_left_eq : splitChild? row36647Orientation.signs box36647_12_gram301_run0 0 0 5 6 (137670265682877) false = box36647_12_gram301_left := by decide +kernel

private def box36647_12_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram301_run0 0 0 5 6 (137670265682877) true).map Grid.toRows)
private def box36647_12_gram301_right : Option (Grid 11) := box36647_12_gram301_rightRows.map Grid.ofRows
private theorem box36647_12_gram301_right_eq : splitChild? row36647Orientation.signs box36647_12_gram301_run0 0 0 5 6 (137670265682877) true = box36647_12_gram301_right := by decide +kernel

private def box36647_12_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram301_left.bind (run row36647Orientation.signs 8 0x402121a0a120a0988096a06586a4a084a9649864504286a18061406190414021a465a2654265a165216540658194916461525061))).map Grid.toRows)
private def box36647_12_gram302_run0 : Option (Grid 11) := box36647_12_gram302_run0Rows.map Grid.ofRows
private theorem box36647_12_gram302_run0_eq : (box36647_12_gram301_left.bind (run row36647Orientation.signs 8 0x402121a0a120a0988096a06586a4a084a9649864504286a18061406190414021a465a2654265a165216540658194916461525061)) = box36647_12_gram302_run0 := by decide +kernel

private def box36647_12_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram302_run0.bind (run row36647Orientation.signs 8 0x402121a0a120a0988096a06586a4a084a9649864504286a18061406190414021a465a265))).map Grid.toRows)
private def box36647_12_gram302_run8 : Option (Grid 11) := box36647_12_gram302_run8Rows.map Grid.ofRows
private theorem box36647_12_gram302_run8_eq : (box36647_12_gram302_run0.bind (run row36647Orientation.signs 8 0x402121a0a120a0988096a06586a4a084a9649864504286a18061406190414021a465a265)) = box36647_12_gram302_run8 := by decide +kernel

private def box36647_12_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram302_run8.bind (run row36647Orientation.signs 8 0x402121a0a120a0988096a06586a4a084a9649864))).map Grid.toRows)
private def box36647_12_gram302_run16 : Option (Grid 11) := box36647_12_gram302_run16Rows.map Grid.ofRows
private theorem box36647_12_gram302_run16_eq : (box36647_12_gram302_run8.bind (run row36647Orientation.signs 8 0x402121a0a120a0988096a06586a4a084a9649864)) = box36647_12_gram302_run16 := by decide +kernel

private def box36647_12_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram302_run16.bind (run row36647Orientation.signs 2 0x402121a0))).map Grid.toRows)
private def box36647_12_gram302_run24 : Option (Grid 11) := box36647_12_gram302_run24Rows.map Grid.ofRows
private theorem box36647_12_gram302_run24_eq : (box36647_12_gram302_run16.bind (run row36647Orientation.signs 2 0x402121a0)) = box36647_12_gram302_run24 := by decide +kernel

private theorem box36647_12_gram302_run : box36647_12_gram301_left.bind (run row36647Orientation.signs 26 0x402121a0a120a0988096a06586a4a084a9649864504286a18061406190414021a465a2654265a165216540658194916461525061) = box36647_12_gram302_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x402121a0a120a0988096a06586a4a084a9649864504286a18061406190414021a465a2654265a165216540658194916461525061 box36647_12_gram302_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x402121a0a120a0988096a06586a4a084a9649864504286a18061406190414021a465a265 box36647_12_gram302_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x402121a0a120a0988096a06586a4a084a9649864 box36647_12_gram302_run16_eq (box36647_12_gram302_run24_eq)))

def box36647_12_gram302 : Tree 11 := .close 26 0x402121a0a120a0988096a06586a4a084a9649864504286a18061406190414021a465a2654265a165216540658194916461525061
private theorem box36647_12_gram302_checked : box36647_12_gram302.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram301_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram302_run (by decide +kernel)

private def box36647_12_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram301_right.bind (run row36647Orientation.signs 8 0x21a0a098a08498648054a052904185a6809686a4a96491649054506140619041a465a2652165406561526052))).map Grid.toRows)
private def box36647_12_gram303_run0 : Option (Grid 11) := box36647_12_gram303_run0Rows.map Grid.ofRows
private theorem box36647_12_gram303_run0_eq : (box36647_12_gram301_right.bind (run row36647Orientation.signs 8 0x21a0a098a08498648054a052904185a6809686a4a96491649054506140619041a465a2652165406561526052)) = box36647_12_gram303_run0 := by decide +kernel

private def box36647_12_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram303_run0.bind (run row36647Orientation.signs 8 0x21a0a098a08498648054a052904185a6809686a4a964916490545061))).map Grid.toRows)
private def box36647_12_gram303_run8 : Option (Grid 11) := box36647_12_gram303_run8Rows.map Grid.ofRows
private theorem box36647_12_gram303_run8_eq : (box36647_12_gram303_run0.bind (run row36647Orientation.signs 8 0x21a0a098a08498648054a052904185a6809686a4a964916490545061)) = box36647_12_gram303_run8 := by decide +kernel

private def box36647_12_gram303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram303_run8.bind (run row36647Orientation.signs 6 0x21a0a098a08498648054a052))).map Grid.toRows)
private def box36647_12_gram303_run16 : Option (Grid 11) := box36647_12_gram303_run16Rows.map Grid.ofRows
private theorem box36647_12_gram303_run16_eq : (box36647_12_gram303_run8.bind (run row36647Orientation.signs 6 0x21a0a098a08498648054a052)) = box36647_12_gram303_run16 := by decide +kernel

private theorem box36647_12_gram303_run : box36647_12_gram301_right.bind (run row36647Orientation.signs 22 0x21a0a098a08498648054a052904185a6809686a4a96491649054506140619041a465a2652165406561526052) = box36647_12_gram303_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x21a0a098a08498648054a052904185a6809686a4a96491649054506140619041a465a2652165406561526052 box36647_12_gram303_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x21a0a098a08498648054a052904185a6809686a4a964916490545061 box36647_12_gram303_run8_eq (box36647_12_gram303_run16_eq))

def box36647_12_gram303 : Tree 11 := .close 22 0x21a0a098a08498648054a052904185a6809686a4a96491649054506140619041a465a2652165406561526052
private theorem box36647_12_gram303_checked : box36647_12_gram303.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram301_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram303_run (by decide +kernel)

def box36647_12_gram301 : Tree 11 := .split 5 0x5061216586a461949864 5 6 (137670265682877) box36647_12_gram302 box36647_12_gram303
private theorem box36647_12_gram301_checked : box36647_12_gram301.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram297_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram301_run box36647_12_gram301_left_eq box36647_12_gram301_right_eq box36647_12_gram302_checked box36647_12_gram303_checked

def box36647_12_gram297 : Tree 11 := .split 4 0x9154605242515041 4 6 (-162524551325044) box36647_12_gram298 box36647_12_gram301
private theorem box36647_12_gram297_checked : box36647_12_gram297.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram296_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram297_run box36647_12_gram297_left_eq box36647_12_gram297_right_eq box36647_12_gram298_checked box36647_12_gram301_checked

private def box36647_12_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram296_right.bind (run row36647Orientation.signs 7 0x6194915495646452426586a44251))).map Grid.toRows)
private def box36647_12_gram304_run0 : Option (Grid 11) := box36647_12_gram304_run0Rows.map Grid.ofRows
private theorem box36647_12_gram304_run0_eq : (box36647_12_gram296_right.bind (run row36647Orientation.signs 7 0x6194915495646452426586a44251)) = box36647_12_gram304_run0 := by decide +kernel

private theorem box36647_12_gram304_run : box36647_12_gram296_right.bind (run row36647Orientation.signs 7 0x6194915495646452426586a44251) = box36647_12_gram304_run0 :=
  box36647_12_gram304_run0_eq

private def box36647_12_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram304_run0 0 0 5 6 (137670265682877) false).map Grid.toRows)
private def box36647_12_gram304_left : Option (Grid 11) := box36647_12_gram304_leftRows.map Grid.ofRows
private theorem box36647_12_gram304_left_eq : splitChild? row36647Orientation.signs box36647_12_gram304_run0 0 0 5 6 (137670265682877) false = box36647_12_gram304_left := by decide +kernel

private def box36647_12_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram304_run0 0 0 5 6 (137670265682877) true).map Grid.toRows)
private def box36647_12_gram304_right : Option (Grid 11) := box36647_12_gram304_rightRows.map Grid.ofRows
private theorem box36647_12_gram304_right_eq : splitChild? row36647Orientation.signs box36647_12_gram304_run0 0 0 5 6 (137670265682877) true = box36647_12_gram304_right := by decide +kernel

private def box36647_12_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram304_left.bind (run row36647Orientation.signs 8 0x812080a9a09882a686a5a984a284a084a96498648154a4828542a061806190418610821040a891546052a0618061506185a682a681a68694956491646452605286a1506140515021a2654265a16521658194916461546152))).map Grid.toRows)
private def box36647_12_gram305_run0 : Option (Grid 11) := box36647_12_gram305_run0Rows.map Grid.ofRows
private theorem box36647_12_gram305_run0_eq : (box36647_12_gram304_left.bind (run row36647Orientation.signs 8 0x812080a9a09882a686a5a984a284a084a96498648154a4828542a061806190418610821040a891546052a0618061506185a682a681a68694956491646452605286a1506140515021a2654265a16521658194916461546152)) = box36647_12_gram305_run0 := by decide +kernel

private def box36647_12_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram305_run0.bind (run row36647Orientation.signs 8 0x812080a9a09882a686a5a984a284a084a96498648154a4828542a061806190418610821040a891546052a0618061506185a682a681a68694956491646452605286a1506140515021))).map Grid.toRows)
private def box36647_12_gram305_run8 : Option (Grid 11) := box36647_12_gram305_run8Rows.map Grid.ofRows
private theorem box36647_12_gram305_run8_eq : (box36647_12_gram305_run0.bind (run row36647Orientation.signs 8 0x812080a9a09882a686a5a984a284a084a96498648154a4828542a061806190418610821040a891546052a0618061506185a682a681a68694956491646452605286a1506140515021)) = box36647_12_gram305_run8 := by decide +kernel

private def box36647_12_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram305_run8.bind (run row36647Orientation.signs 8 0x812080a9a09882a686a5a984a284a084a96498648154a4828542a061806190418610821040a891546052a0618061506185a682a681a68694))).map Grid.toRows)
private def box36647_12_gram305_run16 : Option (Grid 11) := box36647_12_gram305_run16Rows.map Grid.ofRows
private theorem box36647_12_gram305_run16_eq : (box36647_12_gram305_run8.bind (run row36647Orientation.signs 8 0x812080a9a09882a686a5a984a284a084a96498648154a4828542a061806190418610821040a891546052a0618061506185a682a681a68694)) = box36647_12_gram305_run16 := by decide +kernel

private def box36647_12_gram305_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram305_run16.bind (run row36647Orientation.signs 8 0x812080a9a09882a686a5a984a284a084a96498648154a4828542a061806190418610821040a89154))).map Grid.toRows)
private def box36647_12_gram305_run24 : Option (Grid 11) := box36647_12_gram305_run24Rows.map Grid.ofRows
private theorem box36647_12_gram305_run24_eq : (box36647_12_gram305_run16.bind (run row36647Orientation.signs 8 0x812080a9a09882a686a5a984a284a084a96498648154a4828542a061806190418610821040a89154)) = box36647_12_gram305_run24 := by decide +kernel

private def box36647_12_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram305_run24.bind (run row36647Orientation.signs 8 0x812080a9a09882a686a5a984a284a084a96498648154a482))).map Grid.toRows)
private def box36647_12_gram305_run32 : Option (Grid 11) := box36647_12_gram305_run32Rows.map Grid.ofRows
private theorem box36647_12_gram305_run32_eq : (box36647_12_gram305_run24.bind (run row36647Orientation.signs 8 0x812080a9a09882a686a5a984a284a084a96498648154a482)) = box36647_12_gram305_run32 := by decide +kernel

private def box36647_12_gram305_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram305_run32.bind (run row36647Orientation.signs 4 0x812080a9a09882a6))).map Grid.toRows)
private def box36647_12_gram305_run40 : Option (Grid 11) := box36647_12_gram305_run40Rows.map Grid.ofRows
private theorem box36647_12_gram305_run40_eq : (box36647_12_gram305_run32.bind (run row36647Orientation.signs 4 0x812080a9a09882a6)) = box36647_12_gram305_run40 := by decide +kernel

private theorem box36647_12_gram305_run : box36647_12_gram304_left.bind (run row36647Orientation.signs 44 0x812080a9a09882a686a5a984a284a084a96498648154a4828542a061806190418610821040a891546052a0618061506185a682a681a68694956491646452605286a1506140515021a2654265a16521658194916461546152) = box36647_12_gram305_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x812080a9a09882a686a5a984a284a084a96498648154a4828542a061806190418610821040a891546052a0618061506185a682a681a68694956491646452605286a1506140515021a2654265a16521658194916461546152 box36647_12_gram305_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x812080a9a09882a686a5a984a284a084a96498648154a4828542a061806190418610821040a891546052a0618061506185a682a681a68694956491646452605286a1506140515021 box36647_12_gram305_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x812080a9a09882a686a5a984a284a084a96498648154a4828542a061806190418610821040a891546052a0618061506185a682a681a68694 box36647_12_gram305_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x812080a9a09882a686a5a984a284a084a96498648154a4828542a061806190418610821040a89154 box36647_12_gram305_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x812080a9a09882a686a5a984a284a084a96498648154a482 box36647_12_gram305_run32_eq (box36647_12_gram305_run40_eq)))))

def box36647_12_gram305 : Tree 11 := .close 44 0x812080a9a09882a686a5a984a284a084a96498648154a4828542a061806190418610821040a891546052a0618061506185a682a681a68694956491646452605286a1506140515021a2654265a16521658194916461546152
private theorem box36647_12_gram305_checked : box36647_12_gram305.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram304_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram305_run (by decide +kernel)

private def box36647_12_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram304_right.bind (run row36647Orientation.signs 8 0x90a8a098806586a4a984a084a9649854a4828542a0619041821040a885a6a16586a48194916461526052a0618061506140518041502182a681a6a465a16586a486948194916491546154215464526152605240525061a465a2654265216561949864956491646152))).map Grid.toRows)
private def box36647_12_gram306_run0 : Option (Grid 11) := box36647_12_gram306_run0Rows.map Grid.ofRows
private theorem box36647_12_gram306_run0_eq : (box36647_12_gram304_right.bind (run row36647Orientation.signs 8 0x90a8a098806586a4a984a084a9649854a4828542a0619041821040a885a6a16586a48194916461526052a0618061506140518041502182a681a6a465a16586a486948194916491546154215464526152605240525061a465a2654265216561949864956491646152)) = box36647_12_gram306_run0 := by decide +kernel

private def box36647_12_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram306_run0.bind (run row36647Orientation.signs 8 0x90a8a098806586a4a984a084a9649854a4828542a0619041821040a885a6a16586a48194916461526052a0618061506140518041502182a681a6a465a16586a486948194916491546154215464526152605240525061a465))).map Grid.toRows)
private def box36647_12_gram306_run8 : Option (Grid 11) := box36647_12_gram306_run8Rows.map Grid.ofRows
private theorem box36647_12_gram306_run8_eq : (box36647_12_gram306_run0.bind (run row36647Orientation.signs 8 0x90a8a098806586a4a984a084a9649854a4828542a0619041821040a885a6a16586a48194916461526052a0618061506140518041502182a681a6a465a16586a486948194916491546154215464526152605240525061a465)) = box36647_12_gram306_run8 := by decide +kernel

private def box36647_12_gram306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram306_run8.bind (run row36647Orientation.signs 8 0x90a8a098806586a4a984a084a9649854a4828542a0619041821040a885a6a16586a48194916461526052a0618061506140518041502182a681a6a465a16586a48694819491649154))).map Grid.toRows)
private def box36647_12_gram306_run16 : Option (Grid 11) := box36647_12_gram306_run16Rows.map Grid.ofRows
private theorem box36647_12_gram306_run16_eq : (box36647_12_gram306_run8.bind (run row36647Orientation.signs 8 0x90a8a098806586a4a984a084a9649854a4828542a0619041821040a885a6a16586a48194916461526052a0618061506140518041502182a681a6a465a16586a48694819491649154)) = box36647_12_gram306_run16 := by decide +kernel

private def box36647_12_gram306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram306_run16.bind (run row36647Orientation.signs 8 0x90a8a098806586a4a984a084a9649854a4828542a0619041821040a885a6a16586a48194916461526052a0618061506140518041502182a6))).map Grid.toRows)
private def box36647_12_gram306_run24 : Option (Grid 11) := box36647_12_gram306_run24Rows.map Grid.ofRows
private theorem box36647_12_gram306_run24_eq : (box36647_12_gram306_run16.bind (run row36647Orientation.signs 8 0x90a8a098806586a4a984a084a9649854a4828542a0619041821040a885a6a16586a48194916461526052a0618061506140518041502182a6)) = box36647_12_gram306_run24 := by decide +kernel

private def box36647_12_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram306_run24.bind (run row36647Orientation.signs 8 0x90a8a098806586a4a984a084a9649854a4828542a0619041821040a885a6a16586a4819491646152))).map Grid.toRows)
private def box36647_12_gram306_run32 : Option (Grid 11) := box36647_12_gram306_run32Rows.map Grid.ofRows
private theorem box36647_12_gram306_run32_eq : (box36647_12_gram306_run24.bind (run row36647Orientation.signs 8 0x90a8a098806586a4a984a084a9649854a4828542a0619041821040a885a6a16586a4819491646152)) = box36647_12_gram306_run32 := by decide +kernel

private def box36647_12_gram306_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram306_run32.bind (run row36647Orientation.signs 8 0x90a8a098806586a4a984a084a9649854a4828542a0619041))).map Grid.toRows)
private def box36647_12_gram306_run40 : Option (Grid 11) := box36647_12_gram306_run40Rows.map Grid.ofRows
private theorem box36647_12_gram306_run40_eq : (box36647_12_gram306_run32.bind (run row36647Orientation.signs 8 0x90a8a098806586a4a984a084a9649854a4828542a0619041)) = box36647_12_gram306_run40 := by decide +kernel

private def box36647_12_gram306_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram306_run40.bind (run row36647Orientation.signs 4 0x90a8a098806586a4))).map Grid.toRows)
private def box36647_12_gram306_run48 : Option (Grid 11) := box36647_12_gram306_run48Rows.map Grid.ofRows
private theorem box36647_12_gram306_run48_eq : (box36647_12_gram306_run40.bind (run row36647Orientation.signs 4 0x90a8a098806586a4)) = box36647_12_gram306_run48 := by decide +kernel

private theorem box36647_12_gram306_run : box36647_12_gram304_right.bind (run row36647Orientation.signs 52 0x90a8a098806586a4a984a084a9649854a4828542a0619041821040a885a6a16586a48194916461526052a0618061506140518041502182a681a6a465a16586a486948194916491546154215464526152605240525061a465a2654265216561949864956491646152) = box36647_12_gram306_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x90a8a098806586a4a984a084a9649854a4828542a0619041821040a885a6a16586a48194916461526052a0618061506140518041502182a681a6a465a16586a486948194916491546154215464526152605240525061a465a2654265216561949864956491646152 box36647_12_gram306_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x90a8a098806586a4a984a084a9649854a4828542a0619041821040a885a6a16586a48194916461526052a0618061506140518041502182a681a6a465a16586a486948194916491546154215464526152605240525061a465 box36647_12_gram306_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x90a8a098806586a4a984a084a9649854a4828542a0619041821040a885a6a16586a48194916461526052a0618061506140518041502182a681a6a465a16586a48694819491649154 box36647_12_gram306_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x90a8a098806586a4a984a084a9649854a4828542a0619041821040a885a6a16586a48194916461526052a0618061506140518041502182a6 box36647_12_gram306_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x90a8a098806586a4a984a084a9649854a4828542a0619041821040a885a6a16586a4819491646152 box36647_12_gram306_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x90a8a098806586a4a984a084a9649854a4828542a0619041 box36647_12_gram306_run40_eq (box36647_12_gram306_run48_eq))))))

def box36647_12_gram306 : Tree 11 := .close 52 0x90a8a098806586a4a984a084a9649854a4828542a0619041821040a885a6a16586a48194916461526052a0618061506140518041502182a681a6a465a16586a486948194916491546154215464526152605240525061a465a2654265216561949864956491646152
private theorem box36647_12_gram306_checked : box36647_12_gram306.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram304_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram306_run (by decide +kernel)

def box36647_12_gram304 : Tree 11 := .split 7 0x6194915495646452426586a44251 5 6 (137670265682877) box36647_12_gram305 box36647_12_gram306
private theorem box36647_12_gram304_checked : box36647_12_gram304.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram296_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram304_run box36647_12_gram304_left_eq box36647_12_gram304_right_eq box36647_12_gram305_checked box36647_12_gram306_checked

def box36647_12_gram296 : Tree 11 := .split 8 0x21656152a05243a821a6a465a2655062 4 5 (13398837472052) box36647_12_gram297 box36647_12_gram304
private theorem box36647_12_gram296_checked : box36647_12_gram296.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram282_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram296_run box36647_12_gram296_left_eq box36647_12_gram296_right_eq box36647_12_gram297_checked box36647_12_gram304_checked

def box36647_12_gram282 : Tree 11 := .split 3 0x619491549564 5 6 (125243122861795) box36647_12_gram283 box36647_12_gram296
theorem box36647_12_gram282_checked : box36647_12_gram282.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram256_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram282_run box36647_12_gram282_left_eq box36647_12_gram282_right_eq box36647_12_gram283_checked box36647_12_gram296_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
