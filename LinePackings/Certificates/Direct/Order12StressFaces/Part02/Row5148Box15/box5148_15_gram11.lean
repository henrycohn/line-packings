module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box15.Bounds

/-! # Gram checks for row 5148 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5148_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram10_left.bind (run row5148Orientation.signs 5 0xa38787a3a683a387a483))).map Grid.toRows)
private def box5148_15_gram11_run0 : Option (Grid 12) := box5148_15_gram11_run0Rows.map Grid.ofRows
private theorem box5148_15_gram11_run0_eq : (box5148_15_gram10_left.bind (run row5148Orientation.signs 5 0xa38787a3a683a387a483)) = box5148_15_gram11_run0 := by decide +kernel

private theorem box5148_15_gram11_run : box5148_15_gram10_left.bind (run row5148Orientation.signs 5 0xa38787a3a683a387a483) = box5148_15_gram11_run0 :=
  box5148_15_gram11_run0_eq

private def box5148_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram11_run0 0 0 2 10 (164743236225479) false).map Grid.toRows)
private def box5148_15_gram11_left : Option (Grid 12) := box5148_15_gram11_leftRows.map Grid.ofRows
private theorem box5148_15_gram11_left_eq : splitChild? row5148Orientation.signs box5148_15_gram11_run0 0 0 2 10 (164743236225479) false = box5148_15_gram11_left := by decide +kernel

private def box5148_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram11_run0 0 0 2 10 (164743236225479) true).map Grid.toRows)
private def box5148_15_gram11_right : Option (Grid 12) := box5148_15_gram11_rightRows.map Grid.ofRows
private theorem box5148_15_gram11_right_eq : splitChild? row5148Orientation.signs box5148_15_gram11_run0 0 0 2 10 (164743236225479) true = box5148_15_gram11_right := by decide +kernel

private def box5148_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram11_left.bind (run row5148Orientation.signs 1 0xa162))).map Grid.toRows)
private def box5148_15_gram12_run0 : Option (Grid 12) := box5148_15_gram12_run0Rows.map Grid.ofRows
private theorem box5148_15_gram12_run0_eq : (box5148_15_gram11_left.bind (run row5148Orientation.signs 1 0xa162)) = box5148_15_gram12_run0 := by decide +kernel

private theorem box5148_15_gram12_run : box5148_15_gram11_left.bind (run row5148Orientation.signs 1 0xa162) = box5148_15_gram12_run0 :=
  box5148_15_gram12_run0_eq

private def box5148_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram12_run0 0 0 2 3 (88202709884782) false).map Grid.toRows)
private def box5148_15_gram12_left : Option (Grid 12) := box5148_15_gram12_leftRows.map Grid.ofRows
private theorem box5148_15_gram12_left_eq : splitChild? row5148Orientation.signs box5148_15_gram12_run0 0 0 2 3 (88202709884782) false = box5148_15_gram12_left := by decide +kernel

private def box5148_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram12_run0 0 0 2 3 (88202709884782) true).map Grid.toRows)
private def box5148_15_gram12_right : Option (Grid 12) := box5148_15_gram12_rightRows.map Grid.ofRows
private theorem box5148_15_gram12_right_eq : splitChild? row5148Orientation.signs box5148_15_gram12_run0 0 0 2 3 (88202709884782) true = box5148_15_gram12_right := by decide +kernel

private def box5148_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram12_left.bind (run row5148Orientation.signs 8 0xba703261a0316130ba732163b063b362a062a632a132603232612130))).map Grid.toRows)
private def box5148_15_gram13_run0 : Option (Grid 12) := box5148_15_gram13_run0Rows.map Grid.ofRows
private theorem box5148_15_gram13_run0_eq : (box5148_15_gram12_left.bind (run row5148Orientation.signs 8 0xba703261a0316130ba732163b063b362a062a632a132603232612130)) = box5148_15_gram13_run0 := by decide +kernel

private def box5148_15_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram13_run0.bind (run row5148Orientation.signs 6 0xba703261a0316130ba732163))).map Grid.toRows)
private def box5148_15_gram13_run8 : Option (Grid 12) := box5148_15_gram13_run8Rows.map Grid.ofRows
private theorem box5148_15_gram13_run8_eq : (box5148_15_gram13_run0.bind (run row5148Orientation.signs 6 0xba703261a0316130ba732163)) = box5148_15_gram13_run8 := by decide +kernel

private theorem box5148_15_gram13_run : box5148_15_gram12_left.bind (run row5148Orientation.signs 14 0xba703261a0316130ba732163b063b362a062a632a132603232612130) = box5148_15_gram13_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0xba703261a0316130ba732163b063b362a062a632a132603232612130 box5148_15_gram13_run0_eq (box5148_15_gram13_run8_eq)

private def box5148_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram13_run8 0 0 3 10 (-112421498256568) false).map Grid.toRows)
private def box5148_15_gram13_left : Option (Grid 12) := box5148_15_gram13_leftRows.map Grid.ofRows
private theorem box5148_15_gram13_left_eq : splitChild? row5148Orientation.signs box5148_15_gram13_run8 0 0 3 10 (-112421498256568) false = box5148_15_gram13_left := by decide +kernel

private def box5148_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram13_run8 0 0 3 10 (-112421498256568) true).map Grid.toRows)
private def box5148_15_gram13_right : Option (Grid 12) := box5148_15_gram13_rightRows.map Grid.ofRows
private theorem box5148_15_gram13_right_eq : splitChild? row5148Orientation.signs box5148_15_gram13_run8 0 0 3 10 (-112421498256568) true = box5148_15_gram13_right := by decide +kernel

private def box5148_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram13_left.bind (run row5148Orientation.signs 8 0x32a8a38782b687a3b2a3ba73b3a2b832ba70a387b0a687a3a683a283b8738263b063a031b3a783a7a38787a3a062a632a132))).map Grid.toRows)
private def box5148_15_gram14_run0 : Option (Grid 12) := box5148_15_gram14_run0Rows.map Grid.ofRows
private theorem box5148_15_gram14_run0_eq : (box5148_15_gram13_left.bind (run row5148Orientation.signs 8 0x32a8a38782b687a3b2a3ba73b3a2b832ba70a387b0a687a3a683a283b8738263b063a031b3a783a7a38787a3a062a632a132)) = box5148_15_gram14_run0 := by decide +kernel

private def box5148_15_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram14_run0.bind (run row5148Orientation.signs 8 0x32a8a38782b687a3b2a3ba73b3a2b832ba70a387b0a687a3a683a283b8738263b063))).map Grid.toRows)
private def box5148_15_gram14_run8 : Option (Grid 12) := box5148_15_gram14_run8Rows.map Grid.ofRows
private theorem box5148_15_gram14_run8_eq : (box5148_15_gram14_run0.bind (run row5148Orientation.signs 8 0x32a8a38782b687a3b2a3ba73b3a2b832ba70a387b0a687a3a683a283b8738263b063)) = box5148_15_gram14_run8 := by decide +kernel

private def box5148_15_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram14_run8.bind (run row5148Orientation.signs 8 0x32a8a38782b687a3b2a3ba73b3a2b832ba70))).map Grid.toRows)
private def box5148_15_gram14_run16 : Option (Grid 12) := box5148_15_gram14_run16Rows.map Grid.ofRows
private theorem box5148_15_gram14_run16_eq : (box5148_15_gram14_run8.bind (run row5148Orientation.signs 8 0x32a8a38782b687a3b2a3ba73b3a2b832ba70)) = box5148_15_gram14_run16 := by decide +kernel

private def box5148_15_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram14_run16.bind (run row5148Orientation.signs 1 0x32a8))).map Grid.toRows)
private def box5148_15_gram14_run24 : Option (Grid 12) := box5148_15_gram14_run24Rows.map Grid.ofRows
private theorem box5148_15_gram14_run24_eq : (box5148_15_gram14_run16.bind (run row5148Orientation.signs 1 0x32a8)) = box5148_15_gram14_run24 := by decide +kernel

private theorem box5148_15_gram14_run : box5148_15_gram13_left.bind (run row5148Orientation.signs 25 0x32a8a38782b687a3b2a3ba73b3a2b832ba70a387b0a687a3a683a283b8738263b063a031b3a783a7a38787a3a062a632a132) = box5148_15_gram14_run24 :=
  run_from_eq row5148Orientation.signs 8 17 0x32a8a38782b687a3b2a3ba73b3a2b832ba70a387b0a687a3a683a283b8738263b063a031b3a783a7a38787a3a062a632a132 box5148_15_gram14_run0_eq (run_from_eq row5148Orientation.signs 8 9 0x32a8a38782b687a3b2a3ba73b3a2b832ba70a387b0a687a3a683a283b8738263b063 box5148_15_gram14_run8_eq (run_from_eq row5148Orientation.signs 8 1 0x32a8a38782b687a3b2a3ba73b3a2b832ba70 box5148_15_gram14_run16_eq (box5148_15_gram14_run24_eq)))

def box5148_15_gram14 : Tree 12 := .close 25 0x32a8a38782b687a3b2a3ba73b3a2b832ba70a387b0a687a3a683a283b8738263b063a031b3a783a7a38787a3a062a632a132
private theorem box5148_15_gram14_checked : box5148_15_gram14.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box5148_15_gram14_run (by decide +kernel)

private def box5148_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram13_right.bind (run row5148Orientation.signs 3 0xb3a7b3a2ba32))).map Grid.toRows)
private def box5148_15_gram15_run0 : Option (Grid 12) := box5148_15_gram15_run0Rows.map Grid.ofRows
private theorem box5148_15_gram15_run0_eq : (box5148_15_gram13_right.bind (run row5148Orientation.signs 3 0xb3a7b3a2ba32)) = box5148_15_gram15_run0 := by decide +kernel

private theorem box5148_15_gram15_run : box5148_15_gram13_right.bind (run row5148Orientation.signs 3 0xb3a7b3a2ba32) = box5148_15_gram15_run0 :=
  box5148_15_gram15_run0_eq

def box5148_15_gram15 : Tree 12 := .close 3 0xb3a7b3a2ba32
private theorem box5148_15_gram15_checked : box5148_15_gram15.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box5148_15_gram15_run (by decide +kernel)

def box5148_15_gram13 : Tree 12 := .split 14 0xba703261a0316130ba732163b063b362a062a632a132603232612130 3 10 (-112421498256568) box5148_15_gram14 box5148_15_gram15
private theorem box5148_15_gram13_checked : box5148_15_gram13.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box5148_15_gram13_run box5148_15_gram13_left_eq box5148_15_gram13_right_eq box5148_15_gram14_checked box5148_15_gram15_checked

private def box5148_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram12_right.bind (run row5148Orientation.signs 8 0x21304210321042a8826365a26032403143212130321042a8826372302130321042612130))).map Grid.toRows)
private def box5148_15_gram16_run0 : Option (Grid 12) := box5148_15_gram16_run0Rows.map Grid.ofRows
private theorem box5148_15_gram16_run0_eq : (box5148_15_gram12_right.bind (run row5148Orientation.signs 8 0x21304210321042a8826365a26032403143212130321042a8826372302130321042612130)) = box5148_15_gram16_run0 := by decide +kernel

private def box5148_15_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram16_run0.bind (run row5148Orientation.signs 8 0x21304210321042a8826365a26032403143212130))).map Grid.toRows)
private def box5148_15_gram16_run8 : Option (Grid 12) := box5148_15_gram16_run8Rows.map Grid.ofRows
private theorem box5148_15_gram16_run8_eq : (box5148_15_gram16_run0.bind (run row5148Orientation.signs 8 0x21304210321042a8826365a26032403143212130)) = box5148_15_gram16_run8 := by decide +kernel

private def box5148_15_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram16_run8.bind (run row5148Orientation.signs 2 0x21304210))).map Grid.toRows)
private def box5148_15_gram16_run16 : Option (Grid 12) := box5148_15_gram16_run16Rows.map Grid.ofRows
private theorem box5148_15_gram16_run16_eq : (box5148_15_gram16_run8.bind (run row5148Orientation.signs 2 0x21304210)) = box5148_15_gram16_run16 := by decide +kernel

private theorem box5148_15_gram16_run : box5148_15_gram12_right.bind (run row5148Orientation.signs 18 0x21304210321042a8826365a26032403143212130321042a8826372302130321042612130) = box5148_15_gram16_run16 :=
  run_from_eq row5148Orientation.signs 8 10 0x21304210321042a8826365a26032403143212130321042a8826372302130321042612130 box5148_15_gram16_run0_eq (run_from_eq row5148Orientation.signs 8 2 0x21304210321042a8826365a26032403143212130 box5148_15_gram16_run8_eq (box5148_15_gram16_run16_eq))

private def box5148_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram16_run16 0 0 3 10 (-112421498256568) false).map Grid.toRows)
private def box5148_15_gram16_left : Option (Grid 12) := box5148_15_gram16_leftRows.map Grid.ofRows
private theorem box5148_15_gram16_left_eq : splitChild? row5148Orientation.signs box5148_15_gram16_run16 0 0 3 10 (-112421498256568) false = box5148_15_gram16_left := by decide +kernel

private def box5148_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram16_run16 0 0 3 10 (-112421498256568) true).map Grid.toRows)
private def box5148_15_gram16_right : Option (Grid 12) := box5148_15_gram16_rightRows.map Grid.ofRows
private theorem box5148_15_gram16_right_eq : splitChild? row5148Orientation.signs box5148_15_gram16_run16 0 0 3 10 (-112421498256568) true = box5148_15_gram16_right := by decide +kernel

private def box5148_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram16_left.bind (run row5148Orientation.signs 8 0x328482a3a2438243a43243214230a38787a342a3a483403143214230a38787a34283826340314321423042a883a7a38787a3a48340314321))).map Grid.toRows)
private def box5148_15_gram17_run0 : Option (Grid 12) := box5148_15_gram17_run0Rows.map Grid.ofRows
private theorem box5148_15_gram17_run0_eq : (box5148_15_gram16_left.bind (run row5148Orientation.signs 8 0x328482a3a2438243a43243214230a38787a342a3a483403143214230a38787a34283826340314321423042a883a7a38787a3a48340314321)) = box5148_15_gram17_run0 := by decide +kernel

private def box5148_15_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram17_run0.bind (run row5148Orientation.signs 8 0x328482a3a2438243a43243214230a38787a342a3a483403143214230a38787a34283826340314321))).map Grid.toRows)
private def box5148_15_gram17_run8 : Option (Grid 12) := box5148_15_gram17_run8Rows.map Grid.ofRows
private theorem box5148_15_gram17_run8_eq : (box5148_15_gram17_run0.bind (run row5148Orientation.signs 8 0x328482a3a2438243a43243214230a38787a342a3a483403143214230a38787a34283826340314321)) = box5148_15_gram17_run8 := by decide +kernel

private def box5148_15_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram17_run8.bind (run row5148Orientation.signs 8 0x328482a3a2438243a43243214230a38787a342a3a4834031))).map Grid.toRows)
private def box5148_15_gram17_run16 : Option (Grid 12) := box5148_15_gram17_run16Rows.map Grid.ofRows
private theorem box5148_15_gram17_run16_eq : (box5148_15_gram17_run8.bind (run row5148Orientation.signs 8 0x328482a3a2438243a43243214230a38787a342a3a4834031)) = box5148_15_gram17_run16 := by decide +kernel

private def box5148_15_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram17_run16.bind (run row5148Orientation.signs 4 0x328482a3a2438243))).map Grid.toRows)
private def box5148_15_gram17_run24 : Option (Grid 12) := box5148_15_gram17_run24Rows.map Grid.ofRows
private theorem box5148_15_gram17_run24_eq : (box5148_15_gram17_run16.bind (run row5148Orientation.signs 4 0x328482a3a2438243)) = box5148_15_gram17_run24 := by decide +kernel

private theorem box5148_15_gram17_run : box5148_15_gram16_left.bind (run row5148Orientation.signs 28 0x328482a3a2438243a43243214230a38787a342a3a483403143214230a38787a34283826340314321423042a883a7a38787a3a48340314321) = box5148_15_gram17_run24 :=
  run_from_eq row5148Orientation.signs 8 20 0x328482a3a2438243a43243214230a38787a342a3a483403143214230a38787a34283826340314321423042a883a7a38787a3a48340314321 box5148_15_gram17_run0_eq (run_from_eq row5148Orientation.signs 8 12 0x328482a3a2438243a43243214230a38787a342a3a483403143214230a38787a34283826340314321 box5148_15_gram17_run8_eq (run_from_eq row5148Orientation.signs 8 4 0x328482a3a2438243a43243214230a38787a342a3a4834031 box5148_15_gram17_run16_eq (box5148_15_gram17_run24_eq)))

def box5148_15_gram17 : Tree 12 := .close 28 0x328482a3a2438243a43243214230a38787a342a3a483403143214230a38787a34283826340314321423042a883a7a38787a3a48340314321
private theorem box5148_15_gram17_checked : box5148_15_gram17.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box5148_15_gram17_run (by decide +kernel)

private def box5148_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram16_right.bind (run row5148Orientation.signs 8 0x50625142423040314321ba704230ba73b063b3724031432142a872a3a4317231a03187a371a3a062a132))).map Grid.toRows)
private def box5148_15_gram18_run0 : Option (Grid 12) := box5148_15_gram18_run0Rows.map Grid.ofRows
private theorem box5148_15_gram18_run0_eq : (box5148_15_gram16_right.bind (run row5148Orientation.signs 8 0x50625142423040314321ba704230ba73b063b3724031432142a872a3a4317231a03187a371a3a062a132)) = box5148_15_gram18_run0 := by decide +kernel

private def box5148_15_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram18_run0.bind (run row5148Orientation.signs 8 0x50625142423040314321ba704230ba73b063b3724031432142a8))).map Grid.toRows)
private def box5148_15_gram18_run8 : Option (Grid 12) := box5148_15_gram18_run8Rows.map Grid.ofRows
private theorem box5148_15_gram18_run8_eq : (box5148_15_gram18_run0.bind (run row5148Orientation.signs 8 0x50625142423040314321ba704230ba73b063b3724031432142a8)) = box5148_15_gram18_run8 := by decide +kernel

private def box5148_15_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram18_run8.bind (run row5148Orientation.signs 5 0x50625142423040314321))).map Grid.toRows)
private def box5148_15_gram18_run16 : Option (Grid 12) := box5148_15_gram18_run16Rows.map Grid.ofRows
private theorem box5148_15_gram18_run16_eq : (box5148_15_gram18_run8.bind (run row5148Orientation.signs 5 0x50625142423040314321)) = box5148_15_gram18_run16 := by decide +kernel

private theorem box5148_15_gram18_run : box5148_15_gram16_right.bind (run row5148Orientation.signs 21 0x50625142423040314321ba704230ba73b063b3724031432142a872a3a4317231a03187a371a3a062a132) = box5148_15_gram18_run16 :=
  run_from_eq row5148Orientation.signs 8 13 0x50625142423040314321ba704230ba73b063b3724031432142a872a3a4317231a03187a371a3a062a132 box5148_15_gram18_run0_eq (run_from_eq row5148Orientation.signs 8 5 0x50625142423040314321ba704230ba73b063b3724031432142a8 box5148_15_gram18_run8_eq (box5148_15_gram18_run16_eq))

private def box5148_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram18_run16 0 0 2 10 (142265425513499) false).map Grid.toRows)
private def box5148_15_gram18_left : Option (Grid 12) := box5148_15_gram18_leftRows.map Grid.ofRows
private theorem box5148_15_gram18_left_eq : splitChild? row5148Orientation.signs box5148_15_gram18_run16 0 0 2 10 (142265425513499) false = box5148_15_gram18_left := by decide +kernel

private def box5148_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram18_run16 0 0 2 10 (142265425513499) true).map Grid.toRows)
private def box5148_15_gram18_right : Option (Grid 12) := box5148_15_gram18_rightRows.map Grid.ofRows
private theorem box5148_15_gram18_right_eq : splitChild? row5148Orientation.signs box5148_15_gram18_run16 0 0 2 10 (142265425513499) true = box5148_15_gram18_right := by decide +kernel

private def box5148_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram18_left.bind (run row5148Orientation.signs 4 0xb2a3ba73b3a2ba32))).map Grid.toRows)
private def box5148_15_gram19_run0 : Option (Grid 12) := box5148_15_gram19_run0Rows.map Grid.ofRows
private theorem box5148_15_gram19_run0_eq : (box5148_15_gram18_left.bind (run row5148Orientation.signs 4 0xb2a3ba73b3a2ba32)) = box5148_15_gram19_run0 := by decide +kernel

private theorem box5148_15_gram19_run : box5148_15_gram18_left.bind (run row5148Orientation.signs 4 0xb2a3ba73b3a2ba32) = box5148_15_gram19_run0 :=
  box5148_15_gram19_run0_eq

def box5148_15_gram19 : Tree 12 := .close 4 0xb2a3ba73b3a2ba32
private theorem box5148_15_gram19_checked : box5148_15_gram19.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box5148_15_gram19_run (by decide +kernel)

private def box5148_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram18_right.bind (run row5148Orientation.signs 8 0x312032a772a57543432174a054a342a340a3a4837483a43240314321423074a842a853a7824375324031432142a872a353a25362a03265215120))).map Grid.toRows)
private def box5148_15_gram20_run0 : Option (Grid 12) := box5148_15_gram20_run0Rows.map Grid.ofRows
private theorem box5148_15_gram20_run0_eq : (box5148_15_gram18_right.bind (run row5148Orientation.signs 8 0x312032a772a57543432174a054a342a340a3a4837483a43240314321423074a842a853a7824375324031432142a872a353a25362a03265215120)) = box5148_15_gram20_run0 := by decide +kernel

private def box5148_15_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram20_run0.bind (run row5148Orientation.signs 8 0x312032a772a57543432174a054a342a340a3a4837483a43240314321423074a842a853a7824375324031))).map Grid.toRows)
private def box5148_15_gram20_run8 : Option (Grid 12) := box5148_15_gram20_run8Rows.map Grid.ofRows
private theorem box5148_15_gram20_run8_eq : (box5148_15_gram20_run0.bind (run row5148Orientation.signs 8 0x312032a772a57543432174a054a342a340a3a4837483a43240314321423074a842a853a7824375324031)) = box5148_15_gram20_run8 := by decide +kernel

private def box5148_15_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram20_run8.bind (run row5148Orientation.signs 8 0x312032a772a57543432174a054a342a340a3a4837483a4324031))).map Grid.toRows)
private def box5148_15_gram20_run16 : Option (Grid 12) := box5148_15_gram20_run16Rows.map Grid.ofRows
private theorem box5148_15_gram20_run16_eq : (box5148_15_gram20_run8.bind (run row5148Orientation.signs 8 0x312032a772a57543432174a054a342a340a3a4837483a4324031)) = box5148_15_gram20_run16 := by decide +kernel

private def box5148_15_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram20_run16.bind (run row5148Orientation.signs 5 0x312032a772a575434321))).map Grid.toRows)
private def box5148_15_gram20_run24 : Option (Grid 12) := box5148_15_gram20_run24Rows.map Grid.ofRows
private theorem box5148_15_gram20_run24_eq : (box5148_15_gram20_run16.bind (run row5148Orientation.signs 5 0x312032a772a575434321)) = box5148_15_gram20_run24 := by decide +kernel

private theorem box5148_15_gram20_run : box5148_15_gram18_right.bind (run row5148Orientation.signs 29 0x312032a772a57543432174a054a342a340a3a4837483a43240314321423074a842a853a7824375324031432142a872a353a25362a03265215120) = box5148_15_gram20_run24 :=
  run_from_eq row5148Orientation.signs 8 21 0x312032a772a57543432174a054a342a340a3a4837483a43240314321423074a842a853a7824375324031432142a872a353a25362a03265215120 box5148_15_gram20_run0_eq (run_from_eq row5148Orientation.signs 8 13 0x312032a772a57543432174a054a342a340a3a4837483a43240314321423074a842a853a7824375324031 box5148_15_gram20_run8_eq (run_from_eq row5148Orientation.signs 8 5 0x312032a772a57543432174a054a342a340a3a4837483a4324031 box5148_15_gram20_run16_eq (box5148_15_gram20_run24_eq)))

def box5148_15_gram20 : Tree 12 := .close 29 0x312032a772a57543432174a054a342a340a3a4837483a43240314321423074a842a853a7824375324031432142a872a353a25362a03265215120
private theorem box5148_15_gram20_checked : box5148_15_gram20.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box5148_15_gram20_run (by decide +kernel)

def box5148_15_gram18 : Tree 12 := .split 21 0x50625142423040314321ba704230ba73b063b3724031432142a872a3a4317231a03187a371a3a062a132 2 10 (142265425513499) box5148_15_gram19 box5148_15_gram20
private theorem box5148_15_gram18_checked : box5148_15_gram18.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box5148_15_gram18_run box5148_15_gram18_left_eq box5148_15_gram18_right_eq box5148_15_gram19_checked box5148_15_gram20_checked

def box5148_15_gram16 : Tree 12 := .split 18 0x21304210321042a8826365a26032403143212130321042a8826372302130321042612130 3 10 (-112421498256568) box5148_15_gram17 box5148_15_gram18
private theorem box5148_15_gram16_checked : box5148_15_gram16.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box5148_15_gram16_run box5148_15_gram16_left_eq box5148_15_gram16_right_eq box5148_15_gram17_checked box5148_15_gram18_checked

def box5148_15_gram12 : Tree 12 := .split 1 0xa162 2 3 (88202709884782) box5148_15_gram13 box5148_15_gram16
private theorem box5148_15_gram12_checked : box5148_15_gram12.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box5148_15_gram12_run box5148_15_gram12_left_eq box5148_15_gram12_right_eq box5148_15_gram13_checked box5148_15_gram16_checked

private def box5148_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram11_right.bind (run row5148Orientation.signs 1 0xa652))).map Grid.toRows)
private def box5148_15_gram21_run0 : Option (Grid 12) := box5148_15_gram21_run0Rows.map Grid.ofRows
private theorem box5148_15_gram21_run0_eq : (box5148_15_gram11_right.bind (run row5148Orientation.signs 1 0xa652)) = box5148_15_gram21_run0 := by decide +kernel

private theorem box5148_15_gram21_run : box5148_15_gram11_right.bind (run row5148Orientation.signs 1 0xa652) = box5148_15_gram21_run0 :=
  box5148_15_gram21_run0_eq

private def box5148_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram21_run0 0 0 2 3 (88202709884782) false).map Grid.toRows)
private def box5148_15_gram21_left : Option (Grid 12) := box5148_15_gram21_leftRows.map Grid.ofRows
private theorem box5148_15_gram21_left_eq : splitChild? row5148Orientation.signs box5148_15_gram21_run0 0 0 2 3 (88202709884782) false = box5148_15_gram21_left := by decide +kernel

private def box5148_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram21_run0 0 0 2 3 (88202709884782) true).map Grid.toRows)
private def box5148_15_gram21_right : Option (Grid 12) := box5148_15_gram21_rightRows.map Grid.ofRows
private theorem box5148_15_gram21_right_eq : splitChild? row5148Orientation.signs box5148_15_gram21_run0 0 0 2 3 (88202709884782) true = box5148_15_gram21_right := by decide +kernel

private def box5148_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram21_left.bind (run row5148Orientation.signs 6 0x826332616130216360327230))).map Grid.toRows)
private def box5148_15_gram22_run0 : Option (Grid 12) := box5148_15_gram22_run0Rows.map Grid.ofRows
private theorem box5148_15_gram22_run0_eq : (box5148_15_gram21_left.bind (run row5148Orientation.signs 6 0x826332616130216360327230)) = box5148_15_gram22_run0 := by decide +kernel

private theorem box5148_15_gram22_run : box5148_15_gram21_left.bind (run row5148Orientation.signs 6 0x826332616130216360327230) = box5148_15_gram22_run0 :=
  box5148_15_gram22_run0_eq

private def box5148_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram22_run0 0 0 3 10 (-112421498256568) false).map Grid.toRows)
private def box5148_15_gram22_left : Option (Grid 12) := box5148_15_gram22_leftRows.map Grid.ofRows
private theorem box5148_15_gram22_left_eq : splitChild? row5148Orientation.signs box5148_15_gram22_run0 0 0 3 10 (-112421498256568) false = box5148_15_gram22_left := by decide +kernel

private def box5148_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram22_run0 0 0 3 10 (-112421498256568) true).map Grid.toRows)
private def box5148_15_gram22_right : Option (Grid 12) := box5148_15_gram22_rightRows.map Grid.ofRows
private theorem box5148_15_gram22_right_eq : splitChild? row5148Orientation.signs box5148_15_gram22_run0 0 0 3 10 (-112421498256568) true = box5148_15_gram22_right := by decide +kernel

private def box5148_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram22_left.bind (run row5148Orientation.signs 8 0x835253a785a375835362853253a7a387758087a3708385a280625062a38787a3826365a283a7a38787a3a683))).map Grid.toRows)
private def box5148_15_gram23_run0 : Option (Grid 12) := box5148_15_gram23_run0Rows.map Grid.ofRows
private theorem box5148_15_gram23_run0_eq : (box5148_15_gram22_left.bind (run row5148Orientation.signs 8 0x835253a785a375835362853253a7a387758087a3708385a280625062a38787a3826365a283a7a38787a3a683)) = box5148_15_gram23_run0 := by decide +kernel

private def box5148_15_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram23_run0.bind (run row5148Orientation.signs 8 0x835253a785a375835362853253a7a387758087a3708385a280625062))).map Grid.toRows)
private def box5148_15_gram23_run8 : Option (Grid 12) := box5148_15_gram23_run8Rows.map Grid.ofRows
private theorem box5148_15_gram23_run8_eq : (box5148_15_gram23_run0.bind (run row5148Orientation.signs 8 0x835253a785a375835362853253a7a387758087a3708385a280625062)) = box5148_15_gram23_run8 := by decide +kernel

private def box5148_15_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram23_run8.bind (run row5148Orientation.signs 6 0x835253a785a3758353628532))).map Grid.toRows)
private def box5148_15_gram23_run16 : Option (Grid 12) := box5148_15_gram23_run16Rows.map Grid.ofRows
private theorem box5148_15_gram23_run16_eq : (box5148_15_gram23_run8.bind (run row5148Orientation.signs 6 0x835253a785a3758353628532)) = box5148_15_gram23_run16 := by decide +kernel

private theorem box5148_15_gram23_run : box5148_15_gram22_left.bind (run row5148Orientation.signs 22 0x835253a785a375835362853253a7a387758087a3708385a280625062a38787a3826365a283a7a38787a3a683) = box5148_15_gram23_run16 :=
  run_from_eq row5148Orientation.signs 8 14 0x835253a785a375835362853253a7a387758087a3708385a280625062a38787a3826365a283a7a38787a3a683 box5148_15_gram23_run0_eq (run_from_eq row5148Orientation.signs 8 6 0x835253a785a375835362853253a7a387758087a3708385a280625062 box5148_15_gram23_run8_eq (box5148_15_gram23_run16_eq))

def box5148_15_gram23 : Tree 12 := .close 22 0x835253a785a375835362853253a7a387758087a3708385a280625062a38787a3826365a283a7a38787a3a683
private theorem box5148_15_gram23_checked : box5148_15_gram23.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box5148_15_gram23_run (by decide +kernel)

private def box5148_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram22_right.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_15_gram24_run0 : Option (Grid 12) := box5148_15_gram24_run0Rows.map Grid.ofRows
private theorem box5148_15_gram24_run0_eq : (box5148_15_gram22_right.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_15_gram24_run0 := by decide +kernel

private theorem box5148_15_gram24_run : box5148_15_gram22_right.bind (run row5148Orientation.signs 1 0x87a3) = box5148_15_gram24_run0 :=
  box5148_15_gram24_run0_eq

private def box5148_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram24_run0 0 0 2 10 (187221046937459) false).map Grid.toRows)
private def box5148_15_gram24_left : Option (Grid 12) := box5148_15_gram24_leftRows.map Grid.ofRows
private theorem box5148_15_gram24_left_eq : splitChild? row5148Orientation.signs box5148_15_gram24_run0 0 0 2 10 (187221046937459) false = box5148_15_gram24_left := by decide +kernel

private def box5148_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram24_run0 0 0 2 10 (187221046937459) true).map Grid.toRows)
private def box5148_15_gram24_right : Option (Grid 12) := box5148_15_gram24_rightRows.map Grid.ofRows
private theorem box5148_15_gram24_right_eq : splitChild? row5148Orientation.signs box5148_15_gram24_run0 0 0 2 10 (187221046937459) true = box5148_15_gram24_right := by decide +kernel

private def box5148_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram24_left.bind (run row5148Orientation.signs 4 0x536265a2a162a632))).map Grid.toRows)
private def box5148_15_gram25_run0 : Option (Grid 12) := box5148_15_gram25_run0Rows.map Grid.ofRows
private theorem box5148_15_gram25_run0_eq : (box5148_15_gram24_left.bind (run row5148Orientation.signs 4 0x536265a2a162a632)) = box5148_15_gram25_run0 := by decide +kernel

private theorem box5148_15_gram25_run : box5148_15_gram24_left.bind (run row5148Orientation.signs 4 0x536265a2a162a632) = box5148_15_gram25_run0 :=
  box5148_15_gram25_run0_eq

private def box5148_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram25_run0 0 0 2 3 (73048676686453) false).map Grid.toRows)
private def box5148_15_gram25_left : Option (Grid 12) := box5148_15_gram25_leftRows.map Grid.ofRows
private theorem box5148_15_gram25_left_eq : splitChild? row5148Orientation.signs box5148_15_gram25_run0 0 0 2 3 (73048676686453) false = box5148_15_gram25_left := by decide +kernel

private def box5148_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram25_run0 0 0 2 3 (73048676686453) true).map Grid.toRows)
private def box5148_15_gram25_right : Option (Grid 12) := box5148_15_gram25_rightRows.map Grid.ofRows
private theorem box5148_15_gram25_right_eq : splitChild? row5148Orientation.signs box5148_15_gram25_run0 0 0 2 3 (73048676686453) true = box5148_15_gram25_right := by decide +kernel

private def box5148_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram25_left.bind (run row5148Orientation.signs 2 0x32102163))).map Grid.toRows)
private def box5148_15_gram26_run0 : Option (Grid 12) := box5148_15_gram26_run0Rows.map Grid.ofRows
private theorem box5148_15_gram26_run0_eq : (box5148_15_gram25_left.bind (run row5148Orientation.signs 2 0x32102163)) = box5148_15_gram26_run0 := by decide +kernel

private theorem box5148_15_gram26_run : box5148_15_gram25_left.bind (run row5148Orientation.signs 2 0x32102163) = box5148_15_gram26_run0 :=
  box5148_15_gram26_run0_eq

def box5148_15_gram26 : Tree 12 := .close 2 0x32102163
private theorem box5148_15_gram26_checked : box5148_15_gram26.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box5148_15_gram26_run (by decide +kernel)

private def box5148_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram25_right.bind (run row5148Orientation.signs 8 0xa53253a7753272a3723171a353a2a1322130))).map Grid.toRows)
private def box5148_15_gram27_run0 : Option (Grid 12) := box5148_15_gram27_run0Rows.map Grid.ofRows
private theorem box5148_15_gram27_run0_eq : (box5148_15_gram25_right.bind (run row5148Orientation.signs 8 0xa53253a7753272a3723171a353a2a1322130)) = box5148_15_gram27_run0 := by decide +kernel

private def box5148_15_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram27_run0.bind (run row5148Orientation.signs 1 0xa532))).map Grid.toRows)
private def box5148_15_gram27_run8 : Option (Grid 12) := box5148_15_gram27_run8Rows.map Grid.ofRows
private theorem box5148_15_gram27_run8_eq : (box5148_15_gram27_run0.bind (run row5148Orientation.signs 1 0xa532)) = box5148_15_gram27_run8 := by decide +kernel

private theorem box5148_15_gram27_run : box5148_15_gram25_right.bind (run row5148Orientation.signs 9 0xa53253a7753272a3723171a353a2a1322130) = box5148_15_gram27_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0xa53253a7753272a3723171a353a2a1322130 box5148_15_gram27_run0_eq (box5148_15_gram27_run8_eq)

def box5148_15_gram27 : Tree 12 := .close 9 0xa53253a7753272a3723171a353a2a1322130
private theorem box5148_15_gram27_checked : box5148_15_gram27.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box5148_15_gram27_run (by decide +kernel)

def box5148_15_gram25 : Tree 12 := .split 4 0x536265a2a162a632 2 3 (73048676686453) box5148_15_gram26 box5148_15_gram27
private theorem box5148_15_gram25_checked : box5148_15_gram25.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box5148_15_gram25_run box5148_15_gram25_left_eq box5148_15_gram25_right_eq box5148_15_gram26_checked box5148_15_gram27_checked

private def box5148_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram24_right.bind (run row5148Orientation.signs 4 0x85a265a2a652a632))).map Grid.toRows)
private def box5148_15_gram28_run0 : Option (Grid 12) := box5148_15_gram28_run0Rows.map Grid.ofRows
private theorem box5148_15_gram28_run0_eq : (box5148_15_gram24_right.bind (run row5148Orientation.signs 4 0x85a265a2a652a632)) = box5148_15_gram28_run0 := by decide +kernel

private theorem box5148_15_gram28_run : box5148_15_gram24_right.bind (run row5148Orientation.signs 4 0x85a265a2a652a632) = box5148_15_gram28_run0 :=
  box5148_15_gram28_run0_eq

private def box5148_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram28_run0 0 0 2 3 (73048676686453) false).map Grid.toRows)
private def box5148_15_gram28_left : Option (Grid 12) := box5148_15_gram28_leftRows.map Grid.ofRows
private theorem box5148_15_gram28_left_eq : splitChild? row5148Orientation.signs box5148_15_gram28_run0 0 0 2 3 (73048676686453) false = box5148_15_gram28_left := by decide +kernel

private def box5148_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram28_run0 0 0 2 3 (73048676686453) true).map Grid.toRows)
private def box5148_15_gram28_right : Option (Grid 12) := box5148_15_gram28_rightRows.map Grid.ofRows
private theorem box5148_15_gram28_right_eq : splitChild? row5148Orientation.signs box5148_15_gram28_run0 0 0 2 3 (73048676686453) true = box5148_15_gram28_right := by decide +kernel

private def box5148_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram28_left.bind (run row5148Orientation.signs 2 0x32102163))).map Grid.toRows)
private def box5148_15_gram29_run0 : Option (Grid 12) := box5148_15_gram29_run0Rows.map Grid.ofRows
private theorem box5148_15_gram29_run0_eq : (box5148_15_gram28_left.bind (run row5148Orientation.signs 2 0x32102163)) = box5148_15_gram29_run0 := by decide +kernel

private theorem box5148_15_gram29_run : box5148_15_gram28_left.bind (run row5148Orientation.signs 2 0x32102163) = box5148_15_gram29_run0 :=
  box5148_15_gram29_run0_eq

def box5148_15_gram29 : Tree 12 := .close 2 0x32102163
private theorem box5148_15_gram29_checked : box5148_15_gram29.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box5148_15_gram29_run (by decide +kernel)

private def box5148_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram28_right.bind (run row5148Orientation.signs 8 0x2163615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a753626532758053625062653253a785a25362806275808263806365a280625062a63260322130))).map Grid.toRows)
private def box5148_15_gram30_run0 : Option (Grid 12) := box5148_15_gram30_run0Rows.map Grid.ofRows
private theorem box5148_15_gram30_run0_eq : (box5148_15_gram28_right.bind (run row5148Orientation.signs 8 0x2163615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a753626532758053625062653253a785a25362806275808263806365a280625062a63260322130)) = box5148_15_gram30_run0 := by decide +kernel

private def box5148_15_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram30_run0.bind (run row5148Orientation.signs 8 0x2163615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a753626532758053625062653253a785a2536280627580))).map Grid.toRows)
private def box5148_15_gram30_run8 : Option (Grid 12) := box5148_15_gram30_run8Rows.map Grid.ofRows
private theorem box5148_15_gram30_run8_eq : (box5148_15_gram30_run0.bind (run row5148Orientation.signs 8 0x2163615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a753626532758053625062653253a785a2536280627580)) = box5148_15_gram30_run8 := by decide +kernel

private def box5148_15_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram30_run8.bind (run row5148Orientation.signs 8 0x2163615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a7536265327580))).map Grid.toRows)
private def box5148_15_gram30_run16 : Option (Grid 12) := box5148_15_gram30_run16Rows.map Grid.ofRows
private theorem box5148_15_gram30_run16_eq : (box5148_15_gram30_run8.bind (run row5148Orientation.signs 8 0x2163615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a7536265327580)) = box5148_15_gram30_run16 := by decide +kernel

private def box5148_15_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram30_run16.bind (run row5148Orientation.signs 8 0x2163615251325320512053a75063536250626532758053a785a253628062506265327580))).map Grid.toRows)
private def box5148_15_gram30_run24 : Option (Grid 12) := box5148_15_gram30_run24Rows.map Grid.ofRows
private theorem box5148_15_gram30_run24_eq : (box5148_15_gram30_run16.bind (run row5148Orientation.signs 8 0x2163615251325320512053a75063536250626532758053a785a253628062506265327580)) = box5148_15_gram30_run24 := by decide +kernel

private def box5148_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram30_run24.bind (run row5148Orientation.signs 8 0x2163615251325320512053a75063536250626532))).map Grid.toRows)
private def box5148_15_gram30_run32 : Option (Grid 12) := box5148_15_gram30_run32Rows.map Grid.ofRows
private theorem box5148_15_gram30_run32_eq : (box5148_15_gram30_run24.bind (run row5148Orientation.signs 8 0x2163615251325320512053a75063536250626532)) = box5148_15_gram30_run32 := by decide +kernel

private def box5148_15_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram30_run32.bind (run row5148Orientation.signs 2 0x21636152))).map Grid.toRows)
private def box5148_15_gram30_run40 : Option (Grid 12) := box5148_15_gram30_run40Rows.map Grid.ofRows
private theorem box5148_15_gram30_run40_eq : (box5148_15_gram30_run32.bind (run row5148Orientation.signs 2 0x21636152)) = box5148_15_gram30_run40 := by decide +kernel

private theorem box5148_15_gram30_run : box5148_15_gram28_right.bind (run row5148Orientation.signs 42 0x2163615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a753626532758053625062653253a785a25362806275808263806365a280625062a63260322130) = box5148_15_gram30_run40 :=
  run_from_eq row5148Orientation.signs 8 34 0x2163615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a753626532758053625062653253a785a25362806275808263806365a280625062a63260322130 box5148_15_gram30_run0_eq (run_from_eq row5148Orientation.signs 8 26 0x2163615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a753626532758053625062653253a785a2536280627580 box5148_15_gram30_run8_eq (run_from_eq row5148Orientation.signs 8 18 0x2163615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a7536265327580 box5148_15_gram30_run16_eq (run_from_eq row5148Orientation.signs 8 10 0x2163615251325320512053a75063536250626532758053a785a253628062506265327580 box5148_15_gram30_run24_eq (run_from_eq row5148Orientation.signs 8 2 0x2163615251325320512053a75063536250626532 box5148_15_gram30_run32_eq (box5148_15_gram30_run40_eq)))))

def box5148_15_gram30 : Tree 12 := .close 42 0x2163615251325320512053a75063536250626532758053a785a253628062506265327580825353625062653253a753626532758053625062653253a785a25362806275808263806365a280625062a63260322130
private theorem box5148_15_gram30_checked : box5148_15_gram30.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box5148_15_gram30_run (by decide +kernel)

def box5148_15_gram28 : Tree 12 := .split 4 0x85a265a2a652a632 2 3 (73048676686453) box5148_15_gram29 box5148_15_gram30
private theorem box5148_15_gram28_checked : box5148_15_gram28.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box5148_15_gram28_run box5148_15_gram28_left_eq box5148_15_gram28_right_eq box5148_15_gram29_checked box5148_15_gram30_checked

def box5148_15_gram24 : Tree 12 := .split 1 0x87a3 2 10 (187221046937459) box5148_15_gram25 box5148_15_gram28
private theorem box5148_15_gram24_checked : box5148_15_gram24.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box5148_15_gram24_run box5148_15_gram24_left_eq box5148_15_gram24_right_eq box5148_15_gram25_checked box5148_15_gram28_checked

def box5148_15_gram22 : Tree 12 := .split 6 0x826332616130216360327230 3 10 (-112421498256568) box5148_15_gram23 box5148_15_gram24
private theorem box5148_15_gram22_checked : box5148_15_gram22.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box5148_15_gram22_run box5148_15_gram22_left_eq box5148_15_gram22_right_eq box5148_15_gram23_checked box5148_15_gram24_checked

private def box5148_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram21_right.bind (run row5148Orientation.signs 8 0x603242103210403121303210213032102130321082a32130))).map Grid.toRows)
private def box5148_15_gram31_run0 : Option (Grid 12) := box5148_15_gram31_run0Rows.map Grid.ofRows
private theorem box5148_15_gram31_run0_eq : (box5148_15_gram21_right.bind (run row5148Orientation.signs 8 0x603242103210403121303210213032102130321082a32130)) = box5148_15_gram31_run0 := by decide +kernel

private def box5148_15_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram31_run0.bind (run row5148Orientation.signs 4 0x6032421032104031))).map Grid.toRows)
private def box5148_15_gram31_run8 : Option (Grid 12) := box5148_15_gram31_run8Rows.map Grid.ofRows
private theorem box5148_15_gram31_run8_eq : (box5148_15_gram31_run0.bind (run row5148Orientation.signs 4 0x6032421032104031)) = box5148_15_gram31_run8 := by decide +kernel

private theorem box5148_15_gram31_run : box5148_15_gram21_right.bind (run row5148Orientation.signs 12 0x603242103210403121303210213032102130321082a32130) = box5148_15_gram31_run8 :=
  run_from_eq row5148Orientation.signs 8 4 0x603242103210403121303210213032102130321082a32130 box5148_15_gram31_run0_eq (box5148_15_gram31_run8_eq)

private def box5148_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram31_run8 0 0 3 10 (-112421498256568) false).map Grid.toRows)
private def box5148_15_gram31_left : Option (Grid 12) := box5148_15_gram31_leftRows.map Grid.ofRows
private theorem box5148_15_gram31_left_eq : splitChild? row5148Orientation.signs box5148_15_gram31_run8 0 0 3 10 (-112421498256568) false = box5148_15_gram31_left := by decide +kernel

private def box5148_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram31_run8 0 0 3 10 (-112421498256568) true).map Grid.toRows)
private def box5148_15_gram31_right : Option (Grid 12) := box5148_15_gram31_rightRows.map Grid.ofRows
private theorem box5148_15_gram31_right_eq : splitChild? row5148Orientation.signs box5148_15_gram31_run8 0 0 3 10 (-112421498256568) true = box5148_15_gram31_right := by decide +kernel

private def box5148_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram31_left.bind (run row5148Orientation.signs 8 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7a38775a487a385a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a28062403143214230421042a8a38787a3a68382634031432142a883a7a38787a382a3a483))).map Grid.toRows)
private def box5148_15_gram32_run0 : Option (Grid 12) := box5148_15_gram32_run0Rows.map Grid.ofRows
private theorem box5148_15_gram32_run0_eq : (box5148_15_gram31_left.bind (run row5148Orientation.signs 8 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7a38775a487a385a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a28062403143214230421042a8a38787a3a68382634031432142a883a7a38787a382a3a483)) = box5148_15_gram32_run0 := by decide +kernel

private def box5148_15_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram32_run0.bind (run row5148Orientation.signs 8 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7a38775a487a385a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a28062403143214230421042a8a38787a3a6838263))).map Grid.toRows)
private def box5148_15_gram32_run8 : Option (Grid 12) := box5148_15_gram32_run8Rows.map Grid.ofRows
private theorem box5148_15_gram32_run8_eq : (box5148_15_gram32_run0.bind (run row5148Orientation.signs 8 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7a38775a487a385a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a28062403143214230421042a8a38787a3a6838263)) = box5148_15_gram32_run8 := by decide +kernel

private def box5148_15_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram32_run8.bind (run row5148Orientation.signs 8 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7a38775a487a385a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a280624031))).map Grid.toRows)
private def box5148_15_gram32_run16 : Option (Grid 12) := box5148_15_gram32_run16Rows.map Grid.ofRows
private theorem box5148_15_gram32_run16_eq : (box5148_15_gram32_run8.bind (run row5148Orientation.signs 8 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7a38775a487a385a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a280624031)) = box5148_15_gram32_run16 := by decide +kernel

private def box5148_15_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram32_run16.bind (run row5148Orientation.signs 8 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7a38775a487a385a374a354a3a4837483428380435362506253425142a0324031))).map Grid.toRows)
private def box5148_15_gram32_run24 : Option (Grid 12) := box5148_15_gram32_run24Rows.map Grid.ofRows
private theorem box5148_15_gram32_run24_eq : (box5148_15_gram32_run16.bind (run row5148Orientation.signs 8 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7a38775a487a385a374a354a3a4837483428380435362506253425142a0324031)) = box5148_15_gram32_run24 := by decide +kernel

private def box5148_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram32_run24.bind (run row5148Orientation.signs 8 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7a38775a487a385a374a354a3a4837483))).map Grid.toRows)
private def box5148_15_gram32_run32 : Option (Grid 12) := box5148_15_gram32_run32Rows.map Grid.ofRows
private theorem box5148_15_gram32_run32_eq : (box5148_15_gram32_run24.bind (run row5148Orientation.signs 8 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7a38775a487a385a374a354a3a4837483)) = box5148_15_gram32_run32 := by decide +kernel

private def box5148_15_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram32_run32.bind (run row5148Orientation.signs 8 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7))).map Grid.toRows)
private def box5148_15_gram32_run40 : Option (Grid 12) := box5148_15_gram32_run40Rows.map Grid.ofRows
private theorem box5148_15_gram32_run40_eq : (box5148_15_gram32_run32.bind (run row5148Orientation.signs 8 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7)) = box5148_15_gram32_run40 := by decide +kernel

private def box5148_15_gram32_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram32_run40.bind (run row5148Orientation.signs 8 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362))).map Grid.toRows)
private def box5148_15_gram32_run48 : Option (Grid 12) := box5148_15_gram32_run48Rows.map Grid.ofRows
private theorem box5148_15_gram32_run48_eq : (box5148_15_gram32_run40.bind (run row5148Orientation.signs 8 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362)) = box5148_15_gram32_run48 := by decide +kernel

private def box5148_15_gram32_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram32_run48.bind (run row5148Orientation.signs 8 0x83404083806260525032403143218230423053a750a7))).map Grid.toRows)
private def box5148_15_gram32_run56 : Option (Grid 12) := box5148_15_gram32_run56Rows.map Grid.ofRows
private theorem box5148_15_gram32_run56_eq : (box5148_15_gram32_run48.bind (run row5148Orientation.signs 8 0x83404083806260525032403143218230423053a750a7)) = box5148_15_gram32_run56 := by decide +kernel

private def box5148_15_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram32_run56.bind (run row5148Orientation.signs 3 0x834040838062))).map Grid.toRows)
private def box5148_15_gram32_run64 : Option (Grid 12) := box5148_15_gram32_run64Rows.map Grid.ofRows
private theorem box5148_15_gram32_run64_eq : (box5148_15_gram32_run56.bind (run row5148Orientation.signs 3 0x834040838062)) = box5148_15_gram32_run64 := by decide +kernel

private theorem box5148_15_gram32_run : box5148_15_gram31_left.bind (run row5148Orientation.signs 67 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7a38775a487a385a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a28062403143214230421042a8a38787a3a68382634031432142a883a7a38787a382a3a483) = box5148_15_gram32_run64 :=
  run_from_eq row5148Orientation.signs 8 59 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7a38775a487a385a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a28062403143214230421042a8a38787a3a68382634031432142a883a7a38787a382a3a483 box5148_15_gram32_run0_eq (run_from_eq row5148Orientation.signs 8 51 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7a38775a487a385a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a28062403143214230421042a8a38787a3a6838263 box5148_15_gram32_run8_eq (run_from_eq row5148Orientation.signs 8 43 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7a38775a487a385a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a280624031 box5148_15_gram32_run16_eq (run_from_eq row5148Orientation.signs 8 35 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7a38775a487a385a374a354a3a4837483428380435362506253425142a0324031 box5148_15_gram32_run24_eq (run_from_eq row5148Orientation.signs 8 27 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7a38775a487a385a374a354a3a4837483 box5148_15_gram32_run32_eq (run_from_eq row5148Orientation.signs 8 19 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7 box5148_15_gram32_run40_eq (run_from_eq row5148Orientation.signs 8 11 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362 box5148_15_gram32_run48_eq (run_from_eq row5148Orientation.signs 8 3 0x83404083806260525032403143218230423053a750a7 box5148_15_gram32_run56_eq (box5148_15_gram32_run64_eq))))))))

def box5148_15_gram32 : Tree 12 := .close 67 0x83404083806260525032403143218230423053a750a775834283a08370838543824380435362803240316521432182304230512053a7a38775a487a385a374a354a3a4837483428380435362506253425142a032403143214230a38787a3428365a28062403143214230421042a8a38787a3a68382634031432142a883a7a38787a382a3a483
private theorem box5148_15_gram32_checked : box5148_15_gram32.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box5148_15_gram32_run (by decide +kernel)

private def box5148_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram31_right.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_15_gram33_run0 : Option (Grid 12) := box5148_15_gram33_run0Rows.map Grid.ofRows
private theorem box5148_15_gram33_run0_eq : (box5148_15_gram31_right.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_15_gram33_run0 := by decide +kernel

private theorem box5148_15_gram33_run : box5148_15_gram31_right.bind (run row5148Orientation.signs 1 0x87a3) = box5148_15_gram33_run0 :=
  box5148_15_gram33_run0_eq

private def box5148_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram33_run0 0 0 2 10 (187221046937459) false).map Grid.toRows)
private def box5148_15_gram33_left : Option (Grid 12) := box5148_15_gram33_leftRows.map Grid.ofRows
private theorem box5148_15_gram33_left_eq : splitChild? row5148Orientation.signs box5148_15_gram33_run0 0 0 2 10 (187221046937459) false = box5148_15_gram33_left := by decide +kernel

private def box5148_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram33_run0 0 0 2 10 (187221046937459) true).map Grid.toRows)
private def box5148_15_gram33_right : Option (Grid 12) := box5148_15_gram33_rightRows.map Grid.ofRows
private theorem box5148_15_gram33_right_eq : splitChild? row5148Orientation.signs box5148_15_gram33_run0 0 0 2 10 (187221046937459) true = box5148_15_gram33_right := by decide +kernel

private def box5148_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram33_left.bind (run row5148Orientation.signs 8 0x403143214230432142304031432142304031432142a865a2a162))).map Grid.toRows)
private def box5148_15_gram34_run0 : Option (Grid 12) := box5148_15_gram34_run0Rows.map Grid.ofRows
private theorem box5148_15_gram34_run0_eq : (box5148_15_gram33_left.bind (run row5148Orientation.signs 8 0x403143214230432142304031432142304031432142a865a2a162)) = box5148_15_gram34_run0 := by decide +kernel

private def box5148_15_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram34_run0.bind (run row5148Orientation.signs 5 0x40314321423043214230))).map Grid.toRows)
private def box5148_15_gram34_run8 : Option (Grid 12) := box5148_15_gram34_run8Rows.map Grid.ofRows
private theorem box5148_15_gram34_run8_eq : (box5148_15_gram34_run0.bind (run row5148Orientation.signs 5 0x40314321423043214230)) = box5148_15_gram34_run8 := by decide +kernel

private theorem box5148_15_gram34_run : box5148_15_gram33_left.bind (run row5148Orientation.signs 13 0x403143214230432142304031432142304031432142a865a2a162) = box5148_15_gram34_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0x403143214230432142304031432142304031432142a865a2a162 box5148_15_gram34_run0_eq (box5148_15_gram34_run8_eq)

private def box5148_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram34_run8 0 0 3 10 (-100068816658213) false).map Grid.toRows)
private def box5148_15_gram34_left : Option (Grid 12) := box5148_15_gram34_leftRows.map Grid.ofRows
private theorem box5148_15_gram34_left_eq : splitChild? row5148Orientation.signs box5148_15_gram34_run8 0 0 3 10 (-100068816658213) false = box5148_15_gram34_left := by decide +kernel

private def box5148_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram34_run8 0 0 3 10 (-100068816658213) true).map Grid.toRows)
private def box5148_15_gram34_right : Option (Grid 12) := box5148_15_gram34_rightRows.map Grid.ofRows
private theorem box5148_15_gram34_right_eq : splitChild? row5148Orientation.signs box5148_15_gram34_run8 0 0 3 10 (-100068816658213) true = box5148_15_gram34_right := by decide +kernel

private def box5148_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram34_left.bind (run row5148Orientation.signs 8 0x31505130516350626152513250326521532053a7758350838532513253a7758385a25362806251426521423053a74283824351424031432175804230512042a8807487a374a3a4837483824385a2806250624031432142a883a787a382a3a48365a2a6324230))).map Grid.toRows)
private def box5148_15_gram35_run0 : Option (Grid 12) := box5148_15_gram35_run0Rows.map Grid.ofRows
private theorem box5148_15_gram35_run0_eq : (box5148_15_gram34_left.bind (run row5148Orientation.signs 8 0x31505130516350626152513250326521532053a7758350838532513253a7758385a25362806251426521423053a74283824351424031432175804230512042a8807487a374a3a4837483824385a2806250624031432142a883a787a382a3a48365a2a6324230)) = box5148_15_gram35_run0 := by decide +kernel

private def box5148_15_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram35_run0.bind (run row5148Orientation.signs 8 0x31505130516350626152513250326521532053a7758350838532513253a7758385a25362806251426521423053a74283824351424031432175804230512042a8807487a374a3a4837483824385a28062506240314321))).map Grid.toRows)
private def box5148_15_gram35_run8 : Option (Grid 12) := box5148_15_gram35_run8Rows.map Grid.ofRows
private theorem box5148_15_gram35_run8_eq : (box5148_15_gram35_run0.bind (run row5148Orientation.signs 8 0x31505130516350626152513250326521532053a7758350838532513253a7758385a25362806251426521423053a74283824351424031432175804230512042a8807487a374a3a4837483824385a28062506240314321)) = box5148_15_gram35_run8 := by decide +kernel

private def box5148_15_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram35_run8.bind (run row5148Orientation.signs 8 0x31505130516350626152513250326521532053a7758350838532513253a7758385a25362806251426521423053a74283824351424031432175804230512042a8807487a374a3))).map Grid.toRows)
private def box5148_15_gram35_run16 : Option (Grid 12) := box5148_15_gram35_run16Rows.map Grid.ofRows
private theorem box5148_15_gram35_run16_eq : (box5148_15_gram35_run8.bind (run row5148Orientation.signs 8 0x31505130516350626152513250326521532053a7758350838532513253a7758385a25362806251426521423053a74283824351424031432175804230512042a8807487a374a3)) = box5148_15_gram35_run16 := by decide +kernel

private def box5148_15_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram35_run16.bind (run row5148Orientation.signs 8 0x31505130516350626152513250326521532053a7758350838532513253a7758385a25362806251426521423053a74283824351424031))).map Grid.toRows)
private def box5148_15_gram35_run24 : Option (Grid 12) := box5148_15_gram35_run24Rows.map Grid.ofRows
private theorem box5148_15_gram35_run24_eq : (box5148_15_gram35_run16.bind (run row5148Orientation.signs 8 0x31505130516350626152513250326521532053a7758350838532513253a7758385a25362806251426521423053a74283824351424031)) = box5148_15_gram35_run24 := by decide +kernel

private def box5148_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram35_run24.bind (run row5148Orientation.signs 8 0x31505130516350626152513250326521532053a7758350838532513253a7758385a253628062))).map Grid.toRows)
private def box5148_15_gram35_run32 : Option (Grid 12) := box5148_15_gram35_run32Rows.map Grid.ofRows
private theorem box5148_15_gram35_run32_eq : (box5148_15_gram35_run24.bind (run row5148Orientation.signs 8 0x31505130516350626152513250326521532053a7758350838532513253a7758385a253628062)) = box5148_15_gram35_run32 := by decide +kernel

private def box5148_15_gram35_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram35_run32.bind (run row5148Orientation.signs 8 0x31505130516350626152513250326521532053a77583))).map Grid.toRows)
private def box5148_15_gram35_run40 : Option (Grid 12) := box5148_15_gram35_run40Rows.map Grid.ofRows
private theorem box5148_15_gram35_run40_eq : (box5148_15_gram35_run32.bind (run row5148Orientation.signs 8 0x31505130516350626152513250326521532053a77583)) = box5148_15_gram35_run40 := by decide +kernel

private def box5148_15_gram35_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram35_run40.bind (run row5148Orientation.signs 3 0x315051305163))).map Grid.toRows)
private def box5148_15_gram35_run48 : Option (Grid 12) := box5148_15_gram35_run48Rows.map Grid.ofRows
private theorem box5148_15_gram35_run48_eq : (box5148_15_gram35_run40.bind (run row5148Orientation.signs 3 0x315051305163)) = box5148_15_gram35_run48 := by decide +kernel

private theorem box5148_15_gram35_run : box5148_15_gram34_left.bind (run row5148Orientation.signs 51 0x31505130516350626152513250326521532053a7758350838532513253a7758385a25362806251426521423053a74283824351424031432175804230512042a8807487a374a3a4837483824385a2806250624031432142a883a787a382a3a48365a2a6324230) = box5148_15_gram35_run48 :=
  run_from_eq row5148Orientation.signs 8 43 0x31505130516350626152513250326521532053a7758350838532513253a7758385a25362806251426521423053a74283824351424031432175804230512042a8807487a374a3a4837483824385a2806250624031432142a883a787a382a3a48365a2a6324230 box5148_15_gram35_run0_eq (run_from_eq row5148Orientation.signs 8 35 0x31505130516350626152513250326521532053a7758350838532513253a7758385a25362806251426521423053a74283824351424031432175804230512042a8807487a374a3a4837483824385a28062506240314321 box5148_15_gram35_run8_eq (run_from_eq row5148Orientation.signs 8 27 0x31505130516350626152513250326521532053a7758350838532513253a7758385a25362806251426521423053a74283824351424031432175804230512042a8807487a374a3 box5148_15_gram35_run16_eq (run_from_eq row5148Orientation.signs 8 19 0x31505130516350626152513250326521532053a7758350838532513253a7758385a25362806251426521423053a74283824351424031 box5148_15_gram35_run24_eq (run_from_eq row5148Orientation.signs 8 11 0x31505130516350626152513250326521532053a7758350838532513253a7758385a253628062 box5148_15_gram35_run32_eq (run_from_eq row5148Orientation.signs 8 3 0x31505130516350626152513250326521532053a77583 box5148_15_gram35_run40_eq (box5148_15_gram35_run48_eq))))))

def box5148_15_gram35 : Tree 12 := .close 51 0x31505130516350626152513250326521532053a7758350838532513253a7758385a25362806251426521423053a74283824351424031432175804230512042a8807487a374a3a4837483824385a2806250624031432142a883a787a382a3a48365a2a6324230
private theorem box5148_15_gram35_checked : box5148_15_gram35.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box5148_15_gram35_run (by decide +kernel)

private def box5148_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram34_right.bind (run row5148Orientation.signs 8 0xa53253a775437580854353a25362806250625342652143214230512042a8807474a354a3a483748382435362806250625142a43140314321423042a8a48382434031432142a8a431743153a787a371a3a1324230))).map Grid.toRows)
private def box5148_15_gram36_run0 : Option (Grid 12) := box5148_15_gram36_run0Rows.map Grid.ofRows
private theorem box5148_15_gram36_run0_eq : (box5148_15_gram34_right.bind (run row5148Orientation.signs 8 0xa53253a775437580854353a25362806250625342652143214230512042a8807474a354a3a483748382435362806250625142a43140314321423042a8a48382434031432142a8a431743153a787a371a3a1324230)) = box5148_15_gram36_run0 := by decide +kernel

private def box5148_15_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram36_run0.bind (run row5148Orientation.signs 8 0xa53253a775437580854353a25362806250625342652143214230512042a8807474a354a3a483748382435362806250625142a43140314321423042a8a483824340314321))).map Grid.toRows)
private def box5148_15_gram36_run8 : Option (Grid 12) := box5148_15_gram36_run8Rows.map Grid.ofRows
private theorem box5148_15_gram36_run8_eq : (box5148_15_gram36_run0.bind (run row5148Orientation.signs 8 0xa53253a775437580854353a25362806250625342652143214230512042a8807474a354a3a483748382435362806250625142a43140314321423042a8a483824340314321)) = box5148_15_gram36_run8 := by decide +kernel

private def box5148_15_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram36_run8.bind (run row5148Orientation.signs 8 0xa53253a775437580854353a25362806250625342652143214230512042a8807474a354a3a483748382435362806250625142a431))).map Grid.toRows)
private def box5148_15_gram36_run16 : Option (Grid 12) := box5148_15_gram36_run16Rows.map Grid.ofRows
private theorem box5148_15_gram36_run16_eq : (box5148_15_gram36_run8.bind (run row5148Orientation.signs 8 0xa53253a775437580854353a25362806250625342652143214230512042a8807474a354a3a483748382435362806250625142a431)) = box5148_15_gram36_run16 := by decide +kernel

private def box5148_15_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram36_run16.bind (run row5148Orientation.signs 8 0xa53253a775437580854353a25362806250625342652143214230512042a8807474a354a3))).map Grid.toRows)
private def box5148_15_gram36_run24 : Option (Grid 12) := box5148_15_gram36_run24Rows.map Grid.ofRows
private theorem box5148_15_gram36_run24_eq : (box5148_15_gram36_run16.bind (run row5148Orientation.signs 8 0xa53253a775437580854353a25362806250625342652143214230512042a8807474a354a3)) = box5148_15_gram36_run24 := by decide +kernel

private def box5148_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram36_run24.bind (run row5148Orientation.signs 8 0xa53253a775437580854353a25362806250625342))).map Grid.toRows)
private def box5148_15_gram36_run32 : Option (Grid 12) := box5148_15_gram36_run32Rows.map Grid.ofRows
private theorem box5148_15_gram36_run32_eq : (box5148_15_gram36_run24.bind (run row5148Orientation.signs 8 0xa53253a775437580854353a25362806250625342)) = box5148_15_gram36_run32 := by decide +kernel

private def box5148_15_gram36_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram36_run32.bind (run row5148Orientation.signs 2 0xa53253a7))).map Grid.toRows)
private def box5148_15_gram36_run40 : Option (Grid 12) := box5148_15_gram36_run40Rows.map Grid.ofRows
private theorem box5148_15_gram36_run40_eq : (box5148_15_gram36_run32.bind (run row5148Orientation.signs 2 0xa53253a7)) = box5148_15_gram36_run40 := by decide +kernel

private theorem box5148_15_gram36_run : box5148_15_gram34_right.bind (run row5148Orientation.signs 42 0xa53253a775437580854353a25362806250625342652143214230512042a8807474a354a3a483748382435362806250625142a43140314321423042a8a48382434031432142a8a431743153a787a371a3a1324230) = box5148_15_gram36_run40 :=
  run_from_eq row5148Orientation.signs 8 34 0xa53253a775437580854353a25362806250625342652143214230512042a8807474a354a3a483748382435362806250625142a43140314321423042a8a48382434031432142a8a431743153a787a371a3a1324230 box5148_15_gram36_run0_eq (run_from_eq row5148Orientation.signs 8 26 0xa53253a775437580854353a25362806250625342652143214230512042a8807474a354a3a483748382435362806250625142a43140314321423042a8a483824340314321 box5148_15_gram36_run8_eq (run_from_eq row5148Orientation.signs 8 18 0xa53253a775437580854353a25362806250625342652143214230512042a8807474a354a3a483748382435362806250625142a431 box5148_15_gram36_run16_eq (run_from_eq row5148Orientation.signs 8 10 0xa53253a775437580854353a25362806250625342652143214230512042a8807474a354a3 box5148_15_gram36_run24_eq (run_from_eq row5148Orientation.signs 8 2 0xa53253a775437580854353a25362806250625342 box5148_15_gram36_run32_eq (box5148_15_gram36_run40_eq)))))

def box5148_15_gram36 : Tree 12 := .close 42 0xa53253a775437580854353a25362806250625342652143214230512042a8807474a354a3a483748382435362806250625142a43140314321423042a8a48382434031432142a8a431743153a787a371a3a1324230
private theorem box5148_15_gram36_checked : box5148_15_gram36.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box5148_15_gram36_run (by decide +kernel)

def box5148_15_gram34 : Tree 12 := .split 13 0x403143214230432142304031432142304031432142a865a2a162 3 10 (-100068816658213) box5148_15_gram35 box5148_15_gram36
private theorem box5148_15_gram34_checked : box5148_15_gram34.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box5148_15_gram34_run box5148_15_gram34_left_eq box5148_15_gram34_right_eq box5148_15_gram35_checked box5148_15_gram36_checked

private def box5148_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram33_right.bind (run row5148Orientation.signs 8 0x758085a253628062506282a365a2a652a632))).map Grid.toRows)
private def box5148_15_gram37_run0 : Option (Grid 12) := box5148_15_gram37_run0Rows.map Grid.ofRows
private theorem box5148_15_gram37_run0_eq : (box5148_15_gram33_right.bind (run row5148Orientation.signs 8 0x758085a253628062506282a365a2a652a632)) = box5148_15_gram37_run0 := by decide +kernel

private def box5148_15_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram37_run0.bind (run row5148Orientation.signs 1 0x7580))).map Grid.toRows)
private def box5148_15_gram37_run8 : Option (Grid 12) := box5148_15_gram37_run8Rows.map Grid.ofRows
private theorem box5148_15_gram37_run8_eq : (box5148_15_gram37_run0.bind (run row5148Orientation.signs 1 0x7580)) = box5148_15_gram37_run8 := by decide +kernel

private theorem box5148_15_gram37_run : box5148_15_gram33_right.bind (run row5148Orientation.signs 9 0x758085a253628062506282a365a2a652a632) = box5148_15_gram37_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0x758085a253628062506282a365a2a652a632 box5148_15_gram37_run0_eq (box5148_15_gram37_run8_eq)

private def box5148_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram37_run8 0 0 3 10 (-100068816658213) false).map Grid.toRows)
private def box5148_15_gram37_left : Option (Grid 12) := box5148_15_gram37_leftRows.map Grid.ofRows
private theorem box5148_15_gram37_left_eq : splitChild? row5148Orientation.signs box5148_15_gram37_run8 0 0 3 10 (-100068816658213) false = box5148_15_gram37_left := by decide +kernel

private def box5148_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram37_run8 0 0 3 10 (-100068816658213) true).map Grid.toRows)
private def box5148_15_gram37_right : Option (Grid 12) := box5148_15_gram37_rightRows.map Grid.ofRows
private theorem box5148_15_gram37_right_eq : splitChild? row5148Orientation.signs box5148_15_gram37_run8 0 0 3 10 (-100068816658213) true = box5148_15_gram37_right := by decide +kernel

private def box5148_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram37_left.bind (run row5148Orientation.signs 8 0x315051305163506261526532513250325320512053a7758350638532653253a787a3758385a283a753a787a382a3))).map Grid.toRows)
private def box5148_15_gram38_run0 : Option (Grid 12) := box5148_15_gram38_run0Rows.map Grid.ofRows
private theorem box5148_15_gram38_run0_eq : (box5148_15_gram37_left.bind (run row5148Orientation.signs 8 0x315051305163506261526532513250325320512053a7758350638532653253a787a3758385a283a753a787a382a3)) = box5148_15_gram38_run0 := by decide +kernel

private def box5148_15_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram38_run0.bind (run row5148Orientation.signs 8 0x315051305163506261526532513250325320512053a77583506385326532))).map Grid.toRows)
private def box5148_15_gram38_run8 : Option (Grid 12) := box5148_15_gram38_run8Rows.map Grid.ofRows
private theorem box5148_15_gram38_run8_eq : (box5148_15_gram38_run0.bind (run row5148Orientation.signs 8 0x315051305163506261526532513250325320512053a77583506385326532)) = box5148_15_gram38_run8 := by decide +kernel

private def box5148_15_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram38_run8.bind (run row5148Orientation.signs 7 0x3150513051635062615265325132))).map Grid.toRows)
private def box5148_15_gram38_run16 : Option (Grid 12) := box5148_15_gram38_run16Rows.map Grid.ofRows
private theorem box5148_15_gram38_run16_eq : (box5148_15_gram38_run8.bind (run row5148Orientation.signs 7 0x3150513051635062615265325132)) = box5148_15_gram38_run16 := by decide +kernel

private theorem box5148_15_gram38_run : box5148_15_gram37_left.bind (run row5148Orientation.signs 23 0x315051305163506261526532513250325320512053a7758350638532653253a787a3758385a283a753a787a382a3) = box5148_15_gram38_run16 :=
  run_from_eq row5148Orientation.signs 8 15 0x315051305163506261526532513250325320512053a7758350638532653253a787a3758385a283a753a787a382a3 box5148_15_gram38_run0_eq (run_from_eq row5148Orientation.signs 8 7 0x315051305163506261526532513250325320512053a77583506385326532 box5148_15_gram38_run8_eq (box5148_15_gram38_run16_eq))

def box5148_15_gram38 : Tree 12 := .close 23 0x315051305163506261526532513250325320512053a7758350638532653253a787a3758385a283a753a787a382a3
private theorem box5148_15_gram38_checked : box5148_15_gram38.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box5148_15_gram38_run (by decide +kernel)

private def box5148_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram37_right.bind (run row5148Orientation.signs 8 0x205353625062603250326521516032506130532053a775a35062615260526532513250325320512053a7758350636532532053a785a3758350635362653253a7758353a787a3))).map Grid.toRows)
private def box5148_15_gram39_run0 : Option (Grid 12) := box5148_15_gram39_run0Rows.map Grid.ofRows
private theorem box5148_15_gram39_run0_eq : (box5148_15_gram37_right.bind (run row5148Orientation.signs 8 0x205353625062603250326521516032506130532053a775a35062615260526532513250325320512053a7758350636532532053a785a3758350635362653253a7758353a787a3)) = box5148_15_gram39_run0 := by decide +kernel

private def box5148_15_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram39_run0.bind (run row5148Orientation.signs 8 0x205353625062603250326521516032506130532053a775a35062615260526532513250325320512053a7758350636532532053a785a3))).map Grid.toRows)
private def box5148_15_gram39_run8 : Option (Grid 12) := box5148_15_gram39_run8Rows.map Grid.ofRows
private theorem box5148_15_gram39_run8_eq : (box5148_15_gram39_run0.bind (run row5148Orientation.signs 8 0x205353625062603250326521516032506130532053a775a35062615260526532513250325320512053a7758350636532532053a785a3)) = box5148_15_gram39_run8 := by decide +kernel

private def box5148_15_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram39_run8.bind (run row5148Orientation.signs 8 0x205353625062603250326521516032506130532053a775a35062615260526532513250325320))).map Grid.toRows)
private def box5148_15_gram39_run16 : Option (Grid 12) := box5148_15_gram39_run16Rows.map Grid.ofRows
private theorem box5148_15_gram39_run16_eq : (box5148_15_gram39_run8.bind (run row5148Orientation.signs 8 0x205353625062603250326521516032506130532053a775a35062615260526532513250325320)) = box5148_15_gram39_run16 := by decide +kernel

private def box5148_15_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram39_run16.bind (run row5148Orientation.signs 8 0x205353625062603250326521516032506130532053a7))).map Grid.toRows)
private def box5148_15_gram39_run24 : Option (Grid 12) := box5148_15_gram39_run24Rows.map Grid.ofRows
private theorem box5148_15_gram39_run24_eq : (box5148_15_gram39_run16.bind (run row5148Orientation.signs 8 0x205353625062603250326521516032506130532053a7)) = box5148_15_gram39_run24 := by decide +kernel

private def box5148_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram39_run24.bind (run row5148Orientation.signs 3 0x205353625062))).map Grid.toRows)
private def box5148_15_gram39_run32 : Option (Grid 12) := box5148_15_gram39_run32Rows.map Grid.ofRows
private theorem box5148_15_gram39_run32_eq : (box5148_15_gram39_run24.bind (run row5148Orientation.signs 3 0x205353625062)) = box5148_15_gram39_run32 := by decide +kernel

private theorem box5148_15_gram39_run : box5148_15_gram37_right.bind (run row5148Orientation.signs 35 0x205353625062603250326521516032506130532053a775a35062615260526532513250325320512053a7758350636532532053a785a3758350635362653253a7758353a787a3) = box5148_15_gram39_run32 :=
  run_from_eq row5148Orientation.signs 8 27 0x205353625062603250326521516032506130532053a775a35062615260526532513250325320512053a7758350636532532053a785a3758350635362653253a7758353a787a3 box5148_15_gram39_run0_eq (run_from_eq row5148Orientation.signs 8 19 0x205353625062603250326521516032506130532053a775a35062615260526532513250325320512053a7758350636532532053a785a3 box5148_15_gram39_run8_eq (run_from_eq row5148Orientation.signs 8 11 0x205353625062603250326521516032506130532053a775a35062615260526532513250325320 box5148_15_gram39_run16_eq (run_from_eq row5148Orientation.signs 8 3 0x205353625062603250326521516032506130532053a7 box5148_15_gram39_run24_eq (box5148_15_gram39_run32_eq))))

def box5148_15_gram39 : Tree 12 := .close 35 0x205353625062603250326521516032506130532053a775a35062615260526532513250325320512053a7758350636532532053a785a3758350635362653253a7758353a787a3
private theorem box5148_15_gram39_checked : box5148_15_gram39.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box5148_15_gram39_run (by decide +kernel)

def box5148_15_gram37 : Tree 12 := .split 9 0x758085a253628062506282a365a2a652a632 3 10 (-100068816658213) box5148_15_gram38 box5148_15_gram39
private theorem box5148_15_gram37_checked : box5148_15_gram37.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box5148_15_gram37_run box5148_15_gram37_left_eq box5148_15_gram37_right_eq box5148_15_gram38_checked box5148_15_gram39_checked

def box5148_15_gram33 : Tree 12 := .split 1 0x87a3 2 10 (187221046937459) box5148_15_gram34 box5148_15_gram37
private theorem box5148_15_gram33_checked : box5148_15_gram33.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box5148_15_gram33_run box5148_15_gram33_left_eq box5148_15_gram33_right_eq box5148_15_gram34_checked box5148_15_gram37_checked

def box5148_15_gram31 : Tree 12 := .split 12 0x603242103210403121303210213032102130321082a32130 3 10 (-112421498256568) box5148_15_gram32 box5148_15_gram33
private theorem box5148_15_gram31_checked : box5148_15_gram31.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box5148_15_gram31_run box5148_15_gram31_left_eq box5148_15_gram31_right_eq box5148_15_gram32_checked box5148_15_gram33_checked

def box5148_15_gram21 : Tree 12 := .split 1 0xa652 2 3 (88202709884782) box5148_15_gram22 box5148_15_gram31
private theorem box5148_15_gram21_checked : box5148_15_gram21.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box5148_15_gram21_run box5148_15_gram21_left_eq box5148_15_gram21_right_eq box5148_15_gram22_checked box5148_15_gram31_checked

def box5148_15_gram11 : Tree 12 := .split 5 0xa38787a3a683a387a483 2 10 (164743236225479) box5148_15_gram12 box5148_15_gram21
theorem box5148_15_gram11_checked : box5148_15_gram11.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box5148_15_gram11_run box5148_15_gram11_left_eq box5148_15_gram11_right_eq box5148_15_gram12_checked box5148_15_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
