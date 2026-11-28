module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box13.Bounds

/-! # Gram checks for row 5148 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5148_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram10_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a483))).map Grid.toRows)
private def box5148_13_gram11_run0 : Option (Grid 12) := box5148_13_gram11_run0Rows.map Grid.ofRows
private theorem box5148_13_gram11_run0_eq : (box5148_13_gram10_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a483)) = box5148_13_gram11_run0 := by decide +kernel

private theorem box5148_13_gram11_run : box5148_13_gram10_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a483) = box5148_13_gram11_run0 :=
  box5148_13_gram11_run0_eq

private def box5148_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram11_run0 0 0 2 10 (163640562402261) false).map Grid.toRows)
private def box5148_13_gram11_left : Option (Grid 12) := box5148_13_gram11_leftRows.map Grid.ofRows
private theorem box5148_13_gram11_left_eq : splitChild? row5148Orientation.signs box5148_13_gram11_run0 0 0 2 10 (163640562402261) false = box5148_13_gram11_left := by decide +kernel

private def box5148_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram11_run0 0 0 2 10 (163640562402261) true).map Grid.toRows)
private def box5148_13_gram11_right : Option (Grid 12) := box5148_13_gram11_rightRows.map Grid.ofRows
private theorem box5148_13_gram11_right_eq : splitChild? row5148Orientation.signs box5148_13_gram11_run0 0 0 2 10 (163640562402261) true = box5148_13_gram11_right := by decide +kernel

private def box5148_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram11_left.bind (run row5148Orientation.signs 1 0xa162))).map Grid.toRows)
private def box5148_13_gram12_run0 : Option (Grid 12) := box5148_13_gram12_run0Rows.map Grid.ofRows
private theorem box5148_13_gram12_run0_eq : (box5148_13_gram11_left.bind (run row5148Orientation.signs 1 0xa162)) = box5148_13_gram12_run0 := by decide +kernel

private theorem box5148_13_gram12_run : box5148_13_gram11_left.bind (run row5148Orientation.signs 1 0xa162) = box5148_13_gram12_run0 :=
  box5148_13_gram12_run0_eq

private def box5148_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram12_run0 0 0 2 3 (86627610960889) false).map Grid.toRows)
private def box5148_13_gram12_left : Option (Grid 12) := box5148_13_gram12_leftRows.map Grid.ofRows
private theorem box5148_13_gram12_left_eq : splitChild? row5148Orientation.signs box5148_13_gram12_run0 0 0 2 3 (86627610960889) false = box5148_13_gram12_left := by decide +kernel

private def box5148_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram12_run0 0 0 2 3 (86627610960889) true).map Grid.toRows)
private def box5148_13_gram12_right : Option (Grid 12) := box5148_13_gram12_rightRows.map Grid.ofRows
private theorem box5148_13_gram12_right_eq : splitChild? row5148Orientation.signs box5148_13_gram12_run0 0 0 2 3 (86627610960889) true = box5148_13_gram12_right := by decide +kernel

private def box5148_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram12_left.bind (run row5148Orientation.signs 8 0xb0633261ba706130a062a13260323261a0316130ba7382632163b063b362603232612130))).map Grid.toRows)
private def box5148_13_gram13_run0 : Option (Grid 12) := box5148_13_gram13_run0Rows.map Grid.ofRows
private theorem box5148_13_gram13_run0_eq : (box5148_13_gram12_left.bind (run row5148Orientation.signs 8 0xb0633261ba706130a062a13260323261a0316130ba7382632163b063b362603232612130)) = box5148_13_gram13_run0 := by decide +kernel

private def box5148_13_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram13_run0.bind (run row5148Orientation.signs 8 0xb0633261ba706130a062a13260323261a0316130))).map Grid.toRows)
private def box5148_13_gram13_run8 : Option (Grid 12) := box5148_13_gram13_run8Rows.map Grid.ofRows
private theorem box5148_13_gram13_run8_eq : (box5148_13_gram13_run0.bind (run row5148Orientation.signs 8 0xb0633261ba706130a062a13260323261a0316130)) = box5148_13_gram13_run8 := by decide +kernel

private def box5148_13_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram13_run8.bind (run row5148Orientation.signs 2 0xb0633261))).map Grid.toRows)
private def box5148_13_gram13_run16 : Option (Grid 12) := box5148_13_gram13_run16Rows.map Grid.ofRows
private theorem box5148_13_gram13_run16_eq : (box5148_13_gram13_run8.bind (run row5148Orientation.signs 2 0xb0633261)) = box5148_13_gram13_run16 := by decide +kernel

private theorem box5148_13_gram13_run : box5148_13_gram12_left.bind (run row5148Orientation.signs 18 0xb0633261ba706130a062a13260323261a0316130ba7382632163b063b362603232612130) = box5148_13_gram13_run16 :=
  run_from_eq row5148Orientation.signs 8 10 0xb0633261ba706130a062a13260323261a0316130ba7382632163b063b362603232612130 box5148_13_gram13_run0_eq (run_from_eq row5148Orientation.signs 8 2 0xb0633261ba706130a062a13260323261a0316130 box5148_13_gram13_run8_eq (box5148_13_gram13_run16_eq))

private def box5148_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram13_run16 0 0 3 10 (-112154747085334) false).map Grid.toRows)
private def box5148_13_gram13_left : Option (Grid 12) := box5148_13_gram13_leftRows.map Grid.ofRows
private theorem box5148_13_gram13_left_eq : splitChild? row5148Orientation.signs box5148_13_gram13_run16 0 0 3 10 (-112154747085334) false = box5148_13_gram13_left := by decide +kernel

private def box5148_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram13_run16 0 0 3 10 (-112154747085334) true).map Grid.toRows)
private def box5148_13_gram13_right : Option (Grid 12) := box5148_13_gram13_rightRows.map Grid.ofRows
private theorem box5148_13_gram13_right_eq : splitChild? row5148Orientation.signs box5148_13_gram13_run16 0 0 3 10 (-112154747085334) true = box5148_13_gram13_right := by decide +kernel

private def box5148_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram13_left.bind (run row5148Orientation.signs 8 0xb286b2a3ba73b3a2b832ba70a387b28687a3a283b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632a132a031))).map Grid.toRows)
private def box5148_13_gram14_run0 : Option (Grid 12) := box5148_13_gram14_run0Rows.map Grid.ofRows
private theorem box5148_13_gram14_run0_eq : (box5148_13_gram13_left.bind (run row5148Orientation.signs 8 0xb286b2a3ba73b3a2b832ba70a387b28687a3a283b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632a132a031)) = box5148_13_gram14_run0 := by decide +kernel

private def box5148_13_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram14_run0.bind (run row5148Orientation.signs 8 0xb286b2a3ba73b3a2b832ba70a387b28687a3a283b8738263b063b3a2b832a031ba70))).map Grid.toRows)
private def box5148_13_gram14_run8 : Option (Grid 12) := box5148_13_gram14_run8Rows.map Grid.ofRows
private theorem box5148_13_gram14_run8_eq : (box5148_13_gram14_run0.bind (run row5148Orientation.signs 8 0xb286b2a3ba73b3a2b832ba70a387b28687a3a283b8738263b063b3a2b832a031ba70)) = box5148_13_gram14_run8 := by decide +kernel

private def box5148_13_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram14_run8.bind (run row5148Orientation.signs 8 0xb286b2a3ba73b3a2b832ba70a387b28687a3))).map Grid.toRows)
private def box5148_13_gram14_run16 : Option (Grid 12) := box5148_13_gram14_run16Rows.map Grid.ofRows
private theorem box5148_13_gram14_run16_eq : (box5148_13_gram14_run8.bind (run row5148Orientation.signs 8 0xb286b2a3ba73b3a2b832ba70a387b28687a3)) = box5148_13_gram14_run16 := by decide +kernel

private def box5148_13_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram14_run16.bind (run row5148Orientation.signs 1 0xb286))).map Grid.toRows)
private def box5148_13_gram14_run24 : Option (Grid 12) := box5148_13_gram14_run24Rows.map Grid.ofRows
private theorem box5148_13_gram14_run24_eq : (box5148_13_gram14_run16.bind (run row5148Orientation.signs 1 0xb286)) = box5148_13_gram14_run24 := by decide +kernel

private theorem box5148_13_gram14_run : box5148_13_gram13_left.bind (run row5148Orientation.signs 25 0xb286b2a3ba73b3a2b832ba70a387b28687a3a283b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632a132a031) = box5148_13_gram14_run24 :=
  run_from_eq row5148Orientation.signs 8 17 0xb286b2a3ba73b3a2b832ba70a387b28687a3a283b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632a132a031 box5148_13_gram14_run0_eq (run_from_eq row5148Orientation.signs 8 9 0xb286b2a3ba73b3a2b832ba70a387b28687a3a283b8738263b063b3a2b832a031ba70 box5148_13_gram14_run8_eq (run_from_eq row5148Orientation.signs 8 1 0xb286b2a3ba73b3a2b832ba70a387b28687a3 box5148_13_gram14_run16_eq (box5148_13_gram14_run24_eq)))

def box5148_13_gram14 : Tree 12 := .close 25 0xb286b2a3ba73b3a2b832ba70a387b28687a3a283b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632a132a031
private theorem box5148_13_gram14_checked : box5148_13_gram14.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box5148_13_gram14_run (by decide +kernel)

private def box5148_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram13_right.bind (run row5148Orientation.signs 3 0xb3a7b3a2ba32))).map Grid.toRows)
private def box5148_13_gram15_run0 : Option (Grid 12) := box5148_13_gram15_run0Rows.map Grid.ofRows
private theorem box5148_13_gram15_run0_eq : (box5148_13_gram13_right.bind (run row5148Orientation.signs 3 0xb3a7b3a2ba32)) = box5148_13_gram15_run0 := by decide +kernel

private theorem box5148_13_gram15_run : box5148_13_gram13_right.bind (run row5148Orientation.signs 3 0xb3a7b3a2ba32) = box5148_13_gram15_run0 :=
  box5148_13_gram15_run0_eq

def box5148_13_gram15 : Tree 12 := .close 3 0xb3a7b3a2ba32
private theorem box5148_13_gram15_checked : box5148_13_gram15.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box5148_13_gram15_run (by decide +kernel)

def box5148_13_gram13 : Tree 12 := .split 18 0xb0633261ba706130a062a13260323261a0316130ba7382632163b063b362603232612130 3 10 (-112154747085334) box5148_13_gram14 box5148_13_gram15
private theorem box5148_13_gram13_checked : box5148_13_gram13.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box5148_13_gram13_run box5148_13_gram13_left_eq box5148_13_gram13_right_eq box5148_13_gram14_checked box5148_13_gram15_checked

private def box5148_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram12_right.bind (run row5148Orientation.signs 8 0x4031432142302130321042a882634321423021304210321065a260324031432121304210321042a88263403121303210a1622130))).map Grid.toRows)
private def box5148_13_gram16_run0 : Option (Grid 12) := box5148_13_gram16_run0Rows.map Grid.ofRows
private theorem box5148_13_gram16_run0_eq : (box5148_13_gram12_right.bind (run row5148Orientation.signs 8 0x4031432142302130321042a882634321423021304210321065a260324031432121304210321042a88263403121303210a1622130)) = box5148_13_gram16_run0 := by decide +kernel

private def box5148_13_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram16_run0.bind (run row5148Orientation.signs 8 0x4031432142302130321042a882634321423021304210321065a260324031432121304210))).map Grid.toRows)
private def box5148_13_gram16_run8 : Option (Grid 12) := box5148_13_gram16_run8Rows.map Grid.ofRows
private theorem box5148_13_gram16_run8_eq : (box5148_13_gram16_run0.bind (run row5148Orientation.signs 8 0x4031432142302130321042a882634321423021304210321065a260324031432121304210)) = box5148_13_gram16_run8 := by decide +kernel

private def box5148_13_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram16_run8.bind (run row5148Orientation.signs 8 0x4031432142302130321042a88263432142302130))).map Grid.toRows)
private def box5148_13_gram16_run16 : Option (Grid 12) := box5148_13_gram16_run16Rows.map Grid.ofRows
private theorem box5148_13_gram16_run16_eq : (box5148_13_gram16_run8.bind (run row5148Orientation.signs 8 0x4031432142302130321042a88263432142302130)) = box5148_13_gram16_run16 := by decide +kernel

private def box5148_13_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram16_run16.bind (run row5148Orientation.signs 2 0x40314321))).map Grid.toRows)
private def box5148_13_gram16_run24 : Option (Grid 12) := box5148_13_gram16_run24Rows.map Grid.ofRows
private theorem box5148_13_gram16_run24_eq : (box5148_13_gram16_run16.bind (run row5148Orientation.signs 2 0x40314321)) = box5148_13_gram16_run24 := by decide +kernel

private theorem box5148_13_gram16_run : box5148_13_gram12_right.bind (run row5148Orientation.signs 26 0x4031432142302130321042a882634321423021304210321065a260324031432121304210321042a88263403121303210a1622130) = box5148_13_gram16_run24 :=
  run_from_eq row5148Orientation.signs 8 18 0x4031432142302130321042a882634321423021304210321065a260324031432121304210321042a88263403121303210a1622130 box5148_13_gram16_run0_eq (run_from_eq row5148Orientation.signs 8 10 0x4031432142302130321042a882634321423021304210321065a260324031432121304210 box5148_13_gram16_run8_eq (run_from_eq row5148Orientation.signs 8 2 0x4031432142302130321042a88263432142302130 box5148_13_gram16_run16_eq (box5148_13_gram16_run24_eq)))

private def box5148_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram16_run24 0 0 3 10 (-112154747085334) false).map Grid.toRows)
private def box5148_13_gram16_left : Option (Grid 12) := box5148_13_gram16_leftRows.map Grid.ofRows
private theorem box5148_13_gram16_left_eq : splitChild? row5148Orientation.signs box5148_13_gram16_run24 0 0 3 10 (-112154747085334) false = box5148_13_gram16_left := by decide +kernel

private def box5148_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram16_run24 0 0 3 10 (-112154747085334) true).map Grid.toRows)
private def box5148_13_gram16_right : Option (Grid 12) := box5148_13_gram16_rightRows.map Grid.ofRows
private theorem box5148_13_gram16_right_eq : splitChild? row5148Orientation.signs box5148_13_gram16_run24 0 0 3 10 (-112154747085334) true = box5148_13_gram16_right := by decide +kernel

private def box5148_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram16_left.bind (run row5148Orientation.signs 8 0xa452a43254323241a2314321423053a7a38775a487a374a354a342a3a4837483a183814353625342a432a13240316521432142305120a38787a3428382635062514240314321423042a883a7a38787a3a483403143214230))).map Grid.toRows)
private def box5148_13_gram17_run0 : Option (Grid 12) := box5148_13_gram17_run0Rows.map Grid.ofRows
private theorem box5148_13_gram17_run0_eq : (box5148_13_gram16_left.bind (run row5148Orientation.signs 8 0xa452a43254323241a2314321423053a7a38775a487a374a354a342a3a4837483a183814353625342a432a13240316521432142305120a38787a3428382635062514240314321423042a883a7a38787a3a483403143214230)) = box5148_13_gram17_run0 := by decide +kernel

private def box5148_13_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram17_run0.bind (run row5148Orientation.signs 8 0xa452a43254323241a2314321423053a7a38775a487a374a354a342a3a4837483a183814353625342a432a13240316521432142305120a38787a34283826350625142403143214230))).map Grid.toRows)
private def box5148_13_gram17_run8 : Option (Grid 12) := box5148_13_gram17_run8Rows.map Grid.ofRows
private theorem box5148_13_gram17_run8_eq : (box5148_13_gram17_run0.bind (run row5148Orientation.signs 8 0xa452a43254323241a2314321423053a7a38775a487a374a354a342a3a4837483a183814353625342a432a13240316521432142305120a38787a34283826350625142403143214230)) = box5148_13_gram17_run8 := by decide +kernel

private def box5148_13_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram17_run8.bind (run row5148Orientation.signs 8 0xa452a43254323241a2314321423053a7a38775a487a374a354a342a3a4837483a183814353625342a432a13240316521432142305120a387))).map Grid.toRows)
private def box5148_13_gram17_run16 : Option (Grid 12) := box5148_13_gram17_run16Rows.map Grid.ofRows
private theorem box5148_13_gram17_run16_eq : (box5148_13_gram17_run8.bind (run row5148Orientation.signs 8 0xa452a43254323241a2314321423053a7a38775a487a374a354a342a3a4837483a183814353625342a432a13240316521432142305120a387)) = box5148_13_gram17_run16 := by decide +kernel

private def box5148_13_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram17_run16.bind (run row5148Orientation.signs 8 0xa452a43254323241a2314321423053a7a38775a487a374a354a342a3a4837483a183814353625342))).map Grid.toRows)
private def box5148_13_gram17_run24 : Option (Grid 12) := box5148_13_gram17_run24Rows.map Grid.ofRows
private theorem box5148_13_gram17_run24_eq : (box5148_13_gram17_run16.bind (run row5148Orientation.signs 8 0xa452a43254323241a2314321423053a7a38775a487a374a354a342a3a4837483a183814353625342)) = box5148_13_gram17_run24 := by decide +kernel

private def box5148_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram17_run24.bind (run row5148Orientation.signs 8 0xa452a43254323241a2314321423053a7a38775a487a374a3))).map Grid.toRows)
private def box5148_13_gram17_run32 : Option (Grid 12) := box5148_13_gram17_run32Rows.map Grid.ofRows
private theorem box5148_13_gram17_run32_eq : (box5148_13_gram17_run24.bind (run row5148Orientation.signs 8 0xa452a43254323241a2314321423053a7a38775a487a374a3)) = box5148_13_gram17_run32 := by decide +kernel

private def box5148_13_gram17_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram17_run32.bind (run row5148Orientation.signs 4 0xa452a43254323241))).map Grid.toRows)
private def box5148_13_gram17_run40 : Option (Grid 12) := box5148_13_gram17_run40Rows.map Grid.ofRows
private theorem box5148_13_gram17_run40_eq : (box5148_13_gram17_run32.bind (run row5148Orientation.signs 4 0xa452a43254323241)) = box5148_13_gram17_run40 := by decide +kernel

private theorem box5148_13_gram17_run : box5148_13_gram16_left.bind (run row5148Orientation.signs 44 0xa452a43254323241a2314321423053a7a38775a487a374a354a342a3a4837483a183814353625342a432a13240316521432142305120a38787a3428382635062514240314321423042a883a7a38787a3a483403143214230) = box5148_13_gram17_run40 :=
  run_from_eq row5148Orientation.signs 8 36 0xa452a43254323241a2314321423053a7a38775a487a374a354a342a3a4837483a183814353625342a432a13240316521432142305120a38787a3428382635062514240314321423042a883a7a38787a3a483403143214230 box5148_13_gram17_run0_eq (run_from_eq row5148Orientation.signs 8 28 0xa452a43254323241a2314321423053a7a38775a487a374a354a342a3a4837483a183814353625342a432a13240316521432142305120a38787a34283826350625142403143214230 box5148_13_gram17_run8_eq (run_from_eq row5148Orientation.signs 8 20 0xa452a43254323241a2314321423053a7a38775a487a374a354a342a3a4837483a183814353625342a432a13240316521432142305120a387 box5148_13_gram17_run16_eq (run_from_eq row5148Orientation.signs 8 12 0xa452a43254323241a2314321423053a7a38775a487a374a354a342a3a4837483a183814353625342 box5148_13_gram17_run24_eq (run_from_eq row5148Orientation.signs 8 4 0xa452a43254323241a2314321423053a7a38775a487a374a3 box5148_13_gram17_run32_eq (box5148_13_gram17_run40_eq)))))

def box5148_13_gram17 : Tree 12 := .close 44 0xa452a43254323241a2314321423053a7a38775a487a374a354a342a3a4837483a183814353625342a432a13240316521432142305120a38787a3428382635062514240314321423042a883a7a38787a3a483403143214230
private theorem box5148_13_gram17_checked : box5148_13_gram17.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box5148_13_gram17_run (by decide +kernel)

private def box5148_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram16_right.bind (run row5148Orientation.signs 8 0x72a57543a243724354a2a43243215340423074a872a574a354a342a3a4837483536250625342a43240324031432142a3a48342838243432142a882434321423042a8824340314321423042a8a43140314321423087a3a132403143214230))).map Grid.toRows)
private def box5148_13_gram18_run0 : Option (Grid 12) := box5148_13_gram18_run0Rows.map Grid.ofRows
private theorem box5148_13_gram18_run0_eq : (box5148_13_gram16_right.bind (run row5148Orientation.signs 8 0x72a57543a243724354a2a43243215340423074a872a574a354a342a3a4837483536250625342a43240324031432142a3a48342838243432142a882434321423042a8824340314321423042a8a43140314321423087a3a132403143214230)) = box5148_13_gram18_run0 := by decide +kernel

private def box5148_13_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram18_run0.bind (run row5148Orientation.signs 8 0x72a57543a243724354a2a43243215340423074a872a574a354a342a3a4837483536250625342a43240324031432142a3a48342838243432142a882434321423042a8824340314321423042a8a431))).map Grid.toRows)
private def box5148_13_gram18_run8 : Option (Grid 12) := box5148_13_gram18_run8Rows.map Grid.ofRows
private theorem box5148_13_gram18_run8_eq : (box5148_13_gram18_run0.bind (run row5148Orientation.signs 8 0x72a57543a243724354a2a43243215340423074a872a574a354a342a3a4837483536250625342a43240324031432142a3a48342838243432142a882434321423042a8824340314321423042a8a431)) = box5148_13_gram18_run8 := by decide +kernel

private def box5148_13_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram18_run8.bind (run row5148Orientation.signs 8 0x72a57543a243724354a2a43243215340423074a872a574a354a342a3a4837483536250625342a43240324031432142a3a48342838243432142a882434321))).map Grid.toRows)
private def box5148_13_gram18_run16 : Option (Grid 12) := box5148_13_gram18_run16Rows.map Grid.ofRows
private theorem box5148_13_gram18_run16_eq : (box5148_13_gram18_run8.bind (run row5148Orientation.signs 8 0x72a57543a243724354a2a43243215340423074a872a574a354a342a3a4837483536250625342a43240324031432142a3a48342838243432142a882434321)) = box5148_13_gram18_run16 := by decide +kernel

private def box5148_13_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram18_run16.bind (run row5148Orientation.signs 8 0x72a57543a243724354a2a43243215340423074a872a574a354a342a3a4837483536250625342a432403240314321))).map Grid.toRows)
private def box5148_13_gram18_run24 : Option (Grid 12) := box5148_13_gram18_run24Rows.map Grid.ofRows
private theorem box5148_13_gram18_run24_eq : (box5148_13_gram18_run16.bind (run row5148Orientation.signs 8 0x72a57543a243724354a2a43243215340423074a872a574a354a342a3a4837483536250625342a432403240314321)) = box5148_13_gram18_run24 := by decide +kernel

private def box5148_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram18_run24.bind (run row5148Orientation.signs 8 0x72a57543a243724354a2a43243215340423074a872a574a354a342a3a483))).map Grid.toRows)
private def box5148_13_gram18_run32 : Option (Grid 12) := box5148_13_gram18_run32Rows.map Grid.ofRows
private theorem box5148_13_gram18_run32_eq : (box5148_13_gram18_run24.bind (run row5148Orientation.signs 8 0x72a57543a243724354a2a43243215340423074a872a574a354a342a3a483)) = box5148_13_gram18_run32 := by decide +kernel

private def box5148_13_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram18_run32.bind (run row5148Orientation.signs 7 0x72a57543a243724354a2a4324321))).map Grid.toRows)
private def box5148_13_gram18_run40 : Option (Grid 12) := box5148_13_gram18_run40Rows.map Grid.ofRows
private theorem box5148_13_gram18_run40_eq : (box5148_13_gram18_run32.bind (run row5148Orientation.signs 7 0x72a57543a243724354a2a4324321)) = box5148_13_gram18_run40 := by decide +kernel

private theorem box5148_13_gram18_run : box5148_13_gram16_right.bind (run row5148Orientation.signs 47 0x72a57543a243724354a2a43243215340423074a872a574a354a342a3a4837483536250625342a43240324031432142a3a48342838243432142a882434321423042a8824340314321423042a8a43140314321423087a3a132403143214230) = box5148_13_gram18_run40 :=
  run_from_eq row5148Orientation.signs 8 39 0x72a57543a243724354a2a43243215340423074a872a574a354a342a3a4837483536250625342a43240324031432142a3a48342838243432142a882434321423042a8824340314321423042a8a43140314321423087a3a132403143214230 box5148_13_gram18_run0_eq (run_from_eq row5148Orientation.signs 8 31 0x72a57543a243724354a2a43243215340423074a872a574a354a342a3a4837483536250625342a43240324031432142a3a48342838243432142a882434321423042a8824340314321423042a8a431 box5148_13_gram18_run8_eq (run_from_eq row5148Orientation.signs 8 23 0x72a57543a243724354a2a43243215340423074a872a574a354a342a3a4837483536250625342a43240324031432142a3a48342838243432142a882434321 box5148_13_gram18_run16_eq (run_from_eq row5148Orientation.signs 8 15 0x72a57543a243724354a2a43243215340423074a872a574a354a342a3a4837483536250625342a432403240314321 box5148_13_gram18_run24_eq (run_from_eq row5148Orientation.signs 8 7 0x72a57543a243724354a2a43243215340423074a872a574a354a342a3a483 box5148_13_gram18_run32_eq (box5148_13_gram18_run40_eq)))))

def box5148_13_gram18 : Tree 12 := .close 47 0x72a57543a243724354a2a43243215340423074a872a574a354a342a3a4837483536250625342a43240324031432142a3a48342838243432142a882434321423042a8824340314321423042a8a43140314321423087a3a132403143214230
private theorem box5148_13_gram18_checked : box5148_13_gram18.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box5148_13_gram18_run (by decide +kernel)

def box5148_13_gram16 : Tree 12 := .split 26 0x4031432142302130321042a882634321423021304210321065a260324031432121304210321042a88263403121303210a1622130 3 10 (-112154747085334) box5148_13_gram17 box5148_13_gram18
private theorem box5148_13_gram16_checked : box5148_13_gram16.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box5148_13_gram16_run box5148_13_gram16_left_eq box5148_13_gram16_right_eq box5148_13_gram17_checked box5148_13_gram18_checked

def box5148_13_gram12 : Tree 12 := .split 1 0xa162 2 3 (86627610960889) box5148_13_gram13 box5148_13_gram16
private theorem box5148_13_gram12_checked : box5148_13_gram12.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box5148_13_gram12_run box5148_13_gram12_left_eq box5148_13_gram12_right_eq box5148_13_gram13_checked box5148_13_gram16_checked

private def box5148_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram11_right.bind (run row5148Orientation.signs 1 0xa652))).map Grid.toRows)
private def box5148_13_gram19_run0 : Option (Grid 12) := box5148_13_gram19_run0Rows.map Grid.ofRows
private theorem box5148_13_gram19_run0_eq : (box5148_13_gram11_right.bind (run row5148Orientation.signs 1 0xa652)) = box5148_13_gram19_run0 := by decide +kernel

private theorem box5148_13_gram19_run : box5148_13_gram11_right.bind (run row5148Orientation.signs 1 0xa652) = box5148_13_gram19_run0 :=
  box5148_13_gram19_run0_eq

private def box5148_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram19_run0 0 0 2 3 (86627610960889) false).map Grid.toRows)
private def box5148_13_gram19_left : Option (Grid 12) := box5148_13_gram19_leftRows.map Grid.ofRows
private theorem box5148_13_gram19_left_eq : splitChild? row5148Orientation.signs box5148_13_gram19_run0 0 0 2 3 (86627610960889) false = box5148_13_gram19_left := by decide +kernel

private def box5148_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram19_run0 0 0 2 3 (86627610960889) true).map Grid.toRows)
private def box5148_13_gram19_right : Option (Grid 12) := box5148_13_gram19_rightRows.map Grid.ofRows
private theorem box5148_13_gram19_right_eq : splitChild? row5148Orientation.signs box5148_13_gram19_run0 0 0 2 3 (86627610960889) true = box5148_13_gram19_right := by decide +kernel

private def box5148_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram19_left.bind (run row5148Orientation.signs 8 0x8062603232612130826332616130213060323261613021636032))).map Grid.toRows)
private def box5148_13_gram20_run0 : Option (Grid 12) := box5148_13_gram20_run0Rows.map Grid.ofRows
private theorem box5148_13_gram20_run0_eq : (box5148_13_gram19_left.bind (run row5148Orientation.signs 8 0x8062603232612130826332616130213060323261613021636032)) = box5148_13_gram20_run0 := by decide +kernel

private def box5148_13_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram20_run0.bind (run row5148Orientation.signs 5 0x80626032326121308263))).map Grid.toRows)
private def box5148_13_gram20_run8 : Option (Grid 12) := box5148_13_gram20_run8Rows.map Grid.ofRows
private theorem box5148_13_gram20_run8_eq : (box5148_13_gram20_run0.bind (run row5148Orientation.signs 5 0x80626032326121308263)) = box5148_13_gram20_run8 := by decide +kernel

private theorem box5148_13_gram20_run : box5148_13_gram19_left.bind (run row5148Orientation.signs 13 0x8062603232612130826332616130213060323261613021636032) = box5148_13_gram20_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0x8062603232612130826332616130213060323261613021636032 box5148_13_gram20_run0_eq (box5148_13_gram20_run8_eq)

private def box5148_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram20_run8 0 0 3 10 (-112154747085334) false).map Grid.toRows)
private def box5148_13_gram20_left : Option (Grid 12) := box5148_13_gram20_leftRows.map Grid.ofRows
private theorem box5148_13_gram20_left_eq : splitChild? row5148Orientation.signs box5148_13_gram20_run8 0 0 3 10 (-112154747085334) false = box5148_13_gram20_left := by decide +kernel

private def box5148_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram20_run8 0 0 3 10 (-112154747085334) true).map Grid.toRows)
private def box5148_13_gram20_right : Option (Grid 12) := box5148_13_gram20_rightRows.map Grid.ofRows
private theorem box5148_13_gram20_right_eq : splitChild? row5148Orientation.signs box5148_13_gram20_run8 0 0 3 10 (-112154747085334) true = box5148_13_gram20_right := by decide +kernel

private def box5148_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram20_left.bind (run row5148Orientation.signs 8 0x8532325053a853a7a38787a385a3758350838043506285324031432153a7a38742834321758087a34283708385a265a2536280625062432142a8a38787a3a683826383a7a38787a3a48365a2a632))).map Grid.toRows)
private def box5148_13_gram21_run0 : Option (Grid 12) := box5148_13_gram21_run0Rows.map Grid.ofRows
private theorem box5148_13_gram21_run0_eq : (box5148_13_gram20_left.bind (run row5148Orientation.signs 8 0x8532325053a853a7a38787a385a3758350838043506285324031432153a7a38742834321758087a34283708385a265a2536280625062432142a8a38787a3a683826383a7a38787a3a48365a2a632)) = box5148_13_gram21_run0 := by decide +kernel

private def box5148_13_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram21_run0.bind (run row5148Orientation.signs 8 0x8532325053a853a7a38787a385a3758350838043506285324031432153a7a38742834321758087a34283708385a265a2536280625062432142a8a38787a3))).map Grid.toRows)
private def box5148_13_gram21_run8 : Option (Grid 12) := box5148_13_gram21_run8Rows.map Grid.ofRows
private theorem box5148_13_gram21_run8_eq : (box5148_13_gram21_run0.bind (run row5148Orientation.signs 8 0x8532325053a853a7a38787a385a3758350838043506285324031432153a7a38742834321758087a34283708385a265a2536280625062432142a8a38787a3)) = box5148_13_gram21_run8 := by decide +kernel

private def box5148_13_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram21_run8.bind (run row5148Orientation.signs 8 0x8532325053a853a7a38787a385a3758350838043506285324031432153a7a38742834321758087a34283708385a2))).map Grid.toRows)
private def box5148_13_gram21_run16 : Option (Grid 12) := box5148_13_gram21_run16Rows.map Grid.ofRows
private theorem box5148_13_gram21_run16_eq : (box5148_13_gram21_run8.bind (run row5148Orientation.signs 8 0x8532325053a853a7a38787a385a3758350838043506285324031432153a7a38742834321758087a34283708385a2)) = box5148_13_gram21_run16 := by decide +kernel

private def box5148_13_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram21_run16.bind (run row5148Orientation.signs 8 0x8532325053a853a7a38787a385a3758350838043506285324031432153a7))).map Grid.toRows)
private def box5148_13_gram21_run24 : Option (Grid 12) := box5148_13_gram21_run24Rows.map Grid.ofRows
private theorem box5148_13_gram21_run24_eq : (box5148_13_gram21_run16.bind (run row5148Orientation.signs 8 0x8532325053a853a7a38787a385a3758350838043506285324031432153a7)) = box5148_13_gram21_run24 := by decide +kernel

private def box5148_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram21_run24.bind (run row5148Orientation.signs 7 0x8532325053a853a7a38787a385a3))).map Grid.toRows)
private def box5148_13_gram21_run32 : Option (Grid 12) := box5148_13_gram21_run32Rows.map Grid.ofRows
private theorem box5148_13_gram21_run32_eq : (box5148_13_gram21_run24.bind (run row5148Orientation.signs 7 0x8532325053a853a7a38787a385a3)) = box5148_13_gram21_run32 := by decide +kernel

private theorem box5148_13_gram21_run : box5148_13_gram20_left.bind (run row5148Orientation.signs 39 0x8532325053a853a7a38787a385a3758350838043506285324031432153a7a38742834321758087a34283708385a265a2536280625062432142a8a38787a3a683826383a7a38787a3a48365a2a632) = box5148_13_gram21_run32 :=
  run_from_eq row5148Orientation.signs 8 31 0x8532325053a853a7a38787a385a3758350838043506285324031432153a7a38742834321758087a34283708385a265a2536280625062432142a8a38787a3a683826383a7a38787a3a48365a2a632 box5148_13_gram21_run0_eq (run_from_eq row5148Orientation.signs 8 23 0x8532325053a853a7a38787a385a3758350838043506285324031432153a7a38742834321758087a34283708385a265a2536280625062432142a8a38787a3 box5148_13_gram21_run8_eq (run_from_eq row5148Orientation.signs 8 15 0x8532325053a853a7a38787a385a3758350838043506285324031432153a7a38742834321758087a34283708385a2 box5148_13_gram21_run16_eq (run_from_eq row5148Orientation.signs 8 7 0x8532325053a853a7a38787a385a3758350838043506285324031432153a7 box5148_13_gram21_run24_eq (box5148_13_gram21_run32_eq))))

def box5148_13_gram21 : Tree 12 := .close 39 0x8532325053a853a7a38787a385a3758350838043506285324031432153a7a38742834321758087a34283708385a265a2536280625062432142a8a38787a3a683826383a7a38787a3a48365a2a632
private theorem box5148_13_gram21_checked : box5148_13_gram21.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box5148_13_gram21_run (by decide +kernel)

private def box5148_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram20_right.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_13_gram22_run0 : Option (Grid 12) := box5148_13_gram22_run0Rows.map Grid.ofRows
private theorem box5148_13_gram22_run0_eq : (box5148_13_gram20_right.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_13_gram22_run0 := by decide +kernel

private theorem box5148_13_gram22_run : box5148_13_gram20_right.bind (run row5148Orientation.signs 1 0x87a3) = box5148_13_gram22_run0 :=
  box5148_13_gram22_run0_eq

private def box5148_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram22_run0 0 0 2 10 (186300274118917) false).map Grid.toRows)
private def box5148_13_gram22_left : Option (Grid 12) := box5148_13_gram22_leftRows.map Grid.ofRows
private theorem box5148_13_gram22_left_eq : splitChild? row5148Orientation.signs box5148_13_gram22_run0 0 0 2 10 (186300274118917) false = box5148_13_gram22_left := by decide +kernel

private def box5148_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram22_run0 0 0 2 10 (186300274118917) true).map Grid.toRows)
private def box5148_13_gram22_right : Option (Grid 12) := box5148_13_gram22_rightRows.map Grid.ofRows
private theorem box5148_13_gram22_right_eq : splitChild? row5148Orientation.signs box5148_13_gram22_run0 0 0 2 10 (186300274118917) true = box5148_13_gram22_right := by decide +kernel

private def box5148_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram22_left.bind (run row5148Orientation.signs 8 0xa53253a732a5758085a353a7758053a25362506285a265a2a632))).map Grid.toRows)
private def box5148_13_gram23_run0 : Option (Grid 12) := box5148_13_gram23_run0Rows.map Grid.ofRows
private theorem box5148_13_gram23_run0_eq : (box5148_13_gram22_left.bind (run row5148Orientation.signs 8 0xa53253a732a5758085a353a7758053a25362506285a265a2a632)) = box5148_13_gram23_run0 := by decide +kernel

private def box5148_13_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram23_run0.bind (run row5148Orientation.signs 5 0xa53253a732a5758085a3))).map Grid.toRows)
private def box5148_13_gram23_run8 : Option (Grid 12) := box5148_13_gram23_run8Rows.map Grid.ofRows
private theorem box5148_13_gram23_run8_eq : (box5148_13_gram23_run0.bind (run row5148Orientation.signs 5 0xa53253a732a5758085a3)) = box5148_13_gram23_run8 := by decide +kernel

private theorem box5148_13_gram23_run : box5148_13_gram22_left.bind (run row5148Orientation.signs 13 0xa53253a732a5758085a353a7758053a25362506285a265a2a632) = box5148_13_gram23_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0xa53253a732a5758085a353a7758053a25362506285a265a2a632 box5148_13_gram23_run0_eq (box5148_13_gram23_run8_eq)

def box5148_13_gram23 : Tree 12 := .close 13 0xa53253a732a5758085a353a7758053a25362506285a265a2a632
private theorem box5148_13_gram23_checked : box5148_13_gram23.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box5148_13_gram23_run (by decide +kernel)

private def box5148_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram22_right.bind (run row5148Orientation.signs 8 0x615251326530512053a7508380625062853265327580532053a7758350838253853253a77583825385a2758053a785a3825385a28062758053a785a3825385a28062758053a7825385a280627580825385a28062825353a775805362506285a265a2a652a632))).map Grid.toRows)
private def box5148_13_gram24_run0 : Option (Grid 12) := box5148_13_gram24_run0Rows.map Grid.ofRows
private theorem box5148_13_gram24_run0_eq : (box5148_13_gram22_right.bind (run row5148Orientation.signs 8 0x615251326530512053a7508380625062853265327580532053a7758350838253853253a77583825385a2758053a785a3825385a28062758053a785a3825385a28062758053a7825385a280627580825385a28062825353a775805362506285a265a2a652a632)) = box5148_13_gram24_run0 := by decide +kernel

private def box5148_13_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram24_run0.bind (run row5148Orientation.signs 8 0x615251326530512053a7508380625062853265327580532053a7758350838253853253a77583825385a2758053a785a3825385a28062758053a785a3825385a28062758053a7825385a280627580825385a280628253))).map Grid.toRows)
private def box5148_13_gram24_run8 : Option (Grid 12) := box5148_13_gram24_run8Rows.map Grid.ofRows
private theorem box5148_13_gram24_run8_eq : (box5148_13_gram24_run0.bind (run row5148Orientation.signs 8 0x615251326530512053a7508380625062853265327580532053a7758350838253853253a77583825385a2758053a785a3825385a28062758053a785a3825385a28062758053a7825385a280627580825385a280628253)) = box5148_13_gram24_run8 := by decide +kernel

private def box5148_13_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram24_run8.bind (run row5148Orientation.signs 8 0x615251326530512053a7508380625062853265327580532053a7758350838253853253a77583825385a2758053a785a3825385a28062758053a785a3825385a28062758053a7))).map Grid.toRows)
private def box5148_13_gram24_run16 : Option (Grid 12) := box5148_13_gram24_run16Rows.map Grid.ofRows
private theorem box5148_13_gram24_run16_eq : (box5148_13_gram24_run8.bind (run row5148Orientation.signs 8 0x615251326530512053a7508380625062853265327580532053a7758350838253853253a77583825385a2758053a785a3825385a28062758053a785a3825385a28062758053a7)) = box5148_13_gram24_run16 := by decide +kernel

private def box5148_13_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram24_run16.bind (run row5148Orientation.signs 8 0x615251326530512053a7508380625062853265327580532053a7758350838253853253a77583825385a2758053a785a3825385a28062))).map Grid.toRows)
private def box5148_13_gram24_run24 : Option (Grid 12) := box5148_13_gram24_run24Rows.map Grid.ofRows
private theorem box5148_13_gram24_run24_eq : (box5148_13_gram24_run16.bind (run row5148Orientation.signs 8 0x615251326530512053a7508380625062853265327580532053a7758350838253853253a77583825385a2758053a785a3825385a28062)) = box5148_13_gram24_run24 := by decide +kernel

private def box5148_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram24_run24.bind (run row5148Orientation.signs 8 0x615251326530512053a7508380625062853265327580532053a7758350838253853253a77583))).map Grid.toRows)
private def box5148_13_gram24_run32 : Option (Grid 12) := box5148_13_gram24_run32Rows.map Grid.ofRows
private theorem box5148_13_gram24_run32_eq : (box5148_13_gram24_run24.bind (run row5148Orientation.signs 8 0x615251326530512053a7508380625062853265327580532053a7758350838253853253a77583)) = box5148_13_gram24_run32 := by decide +kernel

private def box5148_13_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram24_run32.bind (run row5148Orientation.signs 8 0x615251326530512053a7508380625062853265327580))).map Grid.toRows)
private def box5148_13_gram24_run40 : Option (Grid 12) := box5148_13_gram24_run40Rows.map Grid.ofRows
private theorem box5148_13_gram24_run40_eq : (box5148_13_gram24_run32.bind (run row5148Orientation.signs 8 0x615251326530512053a7508380625062853265327580)) = box5148_13_gram24_run40 := by decide +kernel

private def box5148_13_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram24_run40.bind (run row5148Orientation.signs 3 0x615251326530))).map Grid.toRows)
private def box5148_13_gram24_run48 : Option (Grid 12) := box5148_13_gram24_run48Rows.map Grid.ofRows
private theorem box5148_13_gram24_run48_eq : (box5148_13_gram24_run40.bind (run row5148Orientation.signs 3 0x615251326530)) = box5148_13_gram24_run48 := by decide +kernel

private theorem box5148_13_gram24_run : box5148_13_gram22_right.bind (run row5148Orientation.signs 51 0x615251326530512053a7508380625062853265327580532053a7758350838253853253a77583825385a2758053a785a3825385a28062758053a785a3825385a28062758053a7825385a280627580825385a28062825353a775805362506285a265a2a652a632) = box5148_13_gram24_run48 :=
  run_from_eq row5148Orientation.signs 8 43 0x615251326530512053a7508380625062853265327580532053a7758350838253853253a77583825385a2758053a785a3825385a28062758053a785a3825385a28062758053a7825385a280627580825385a28062825353a775805362506285a265a2a652a632 box5148_13_gram24_run0_eq (run_from_eq row5148Orientation.signs 8 35 0x615251326530512053a7508380625062853265327580532053a7758350838253853253a77583825385a2758053a785a3825385a28062758053a785a3825385a28062758053a7825385a280627580825385a280628253 box5148_13_gram24_run8_eq (run_from_eq row5148Orientation.signs 8 27 0x615251326530512053a7508380625062853265327580532053a7758350838253853253a77583825385a2758053a785a3825385a28062758053a785a3825385a28062758053a7 box5148_13_gram24_run16_eq (run_from_eq row5148Orientation.signs 8 19 0x615251326530512053a7508380625062853265327580532053a7758350838253853253a77583825385a2758053a785a3825385a28062 box5148_13_gram24_run24_eq (run_from_eq row5148Orientation.signs 8 11 0x615251326530512053a7508380625062853265327580532053a7758350838253853253a77583 box5148_13_gram24_run32_eq (run_from_eq row5148Orientation.signs 8 3 0x615251326530512053a7508380625062853265327580 box5148_13_gram24_run40_eq (box5148_13_gram24_run48_eq))))))

def box5148_13_gram24 : Tree 12 := .close 51 0x615251326530512053a7508380625062853265327580532053a7758350838253853253a77583825385a2758053a785a3825385a28062758053a785a3825385a28062758053a7825385a280627580825385a28062825353a775805362506285a265a2a652a632
private theorem box5148_13_gram24_checked : box5148_13_gram24.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box5148_13_gram24_run (by decide +kernel)

def box5148_13_gram22 : Tree 12 := .split 1 0x87a3 2 10 (186300274118917) box5148_13_gram23 box5148_13_gram24
private theorem box5148_13_gram22_checked : box5148_13_gram22.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box5148_13_gram22_run box5148_13_gram22_left_eq box5148_13_gram22_right_eq box5148_13_gram23_checked box5148_13_gram24_checked

def box5148_13_gram20 : Tree 12 := .split 13 0x8062603232612130826332616130213060323261613021636032 3 10 (-112154747085334) box5148_13_gram21 box5148_13_gram22
private theorem box5148_13_gram20_checked : box5148_13_gram20.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box5148_13_gram20_run box5148_13_gram20_left_eq box5148_13_gram20_right_eq box5148_13_gram21_checked box5148_13_gram22_checked

private def box5148_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram19_right.bind (run row5148Orientation.signs 8 0x6132603232108263213032102130321021303210213032102130))).map Grid.toRows)
private def box5148_13_gram25_run0 : Option (Grid 12) := box5148_13_gram25_run0Rows.map Grid.ofRows
private theorem box5148_13_gram25_run0_eq : (box5148_13_gram19_right.bind (run row5148Orientation.signs 8 0x6132603232108263213032102130321021303210213032102130)) = box5148_13_gram25_run0 := by decide +kernel

private def box5148_13_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram25_run0.bind (run row5148Orientation.signs 5 0x61326032321082632130))).map Grid.toRows)
private def box5148_13_gram25_run8 : Option (Grid 12) := box5148_13_gram25_run8Rows.map Grid.ofRows
private theorem box5148_13_gram25_run8_eq : (box5148_13_gram25_run0.bind (run row5148Orientation.signs 5 0x61326032321082632130)) = box5148_13_gram25_run8 := by decide +kernel

private theorem box5148_13_gram25_run : box5148_13_gram19_right.bind (run row5148Orientation.signs 13 0x6132603232108263213032102130321021303210213032102130) = box5148_13_gram25_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0x6132603232108263213032102130321021303210213032102130 box5148_13_gram25_run0_eq (box5148_13_gram25_run8_eq)

private def box5148_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram25_run8 0 0 3 10 (-112154747085334) false).map Grid.toRows)
private def box5148_13_gram25_left : Option (Grid 12) := box5148_13_gram25_leftRows.map Grid.ofRows
private theorem box5148_13_gram25_left_eq : splitChild? row5148Orientation.signs box5148_13_gram25_run8 0 0 3 10 (-112154747085334) false = box5148_13_gram25_left := by decide +kernel

private def box5148_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram25_run8 0 0 3 10 (-112154747085334) true).map Grid.toRows)
private def box5148_13_gram25_right : Option (Grid 12) := box5148_13_gram25_rightRows.map Grid.ofRows
private theorem box5148_13_gram25_right_eq : splitChild? row5148Orientation.signs box5148_13_gram25_run8 0 0 3 10 (-112154747085334) true = box5148_13_gram25_right := by decide +kernel

private def box5148_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram25_left.bind (run row5148Orientation.signs 8 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748380435362506253425142a032403143214230428365a2806240314321423042a8a38787a3a683826340314321421042a883a7a38787a382a3a4834031))).map Grid.toRows)
private def box5148_13_gram26_run0 : Option (Grid 12) := box5148_13_gram26_run0Rows.map Grid.ofRows
private theorem box5148_13_gram26_run0_eq : (box5148_13_gram25_left.bind (run row5148Orientation.signs 8 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748380435362506253425142a032403143214230428365a2806240314321423042a8a38787a3a683826340314321421042a883a7a38787a382a3a4834031)) = box5148_13_gram26_run0 := by decide +kernel

private def box5148_13_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram26_run0.bind (run row5148Orientation.signs 8 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748380435362506253425142a032403143214230428365a2806240314321423042a8a38787a3a683826340314321))).map Grid.toRows)
private def box5148_13_gram26_run8 : Option (Grid 12) := box5148_13_gram26_run8Rows.map Grid.ofRows
private theorem box5148_13_gram26_run8_eq : (box5148_13_gram26_run0.bind (run row5148Orientation.signs 8 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748380435362506253425142a032403143214230428365a2806240314321423042a8a38787a3a683826340314321)) = box5148_13_gram26_run8 := by decide +kernel

private def box5148_13_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram26_run8.bind (run row5148Orientation.signs 8 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748380435362506253425142a032403143214230428365a2806240314321))).map Grid.toRows)
private def box5148_13_gram26_run16 : Option (Grid 12) := box5148_13_gram26_run16Rows.map Grid.ofRows
private theorem box5148_13_gram26_run16_eq : (box5148_13_gram26_run8.bind (run row5148Orientation.signs 8 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748380435362506253425142a032403143214230428365a2806240314321)) = box5148_13_gram26_run16 := by decide +kernel

private def box5148_13_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram26_run16.bind (run row5148Orientation.signs 8 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748380435362506253425142a032))).map Grid.toRows)
private def box5148_13_gram26_run24 : Option (Grid 12) := box5148_13_gram26_run24Rows.map Grid.ofRows
private theorem box5148_13_gram26_run24_eq : (box5148_13_gram26_run16.bind (run row5148Orientation.signs 8 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748380435362506253425142a032)) = box5148_13_gram26_run24 := by decide +kernel

private def box5148_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram26_run24.bind (run row5148Orientation.signs 8 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a28562536240316521432182304230512053a7a38775a487a374a354a3))).map Grid.toRows)
private def box5148_13_gram26_run32 : Option (Grid 12) := box5148_13_gram26_run32Rows.map Grid.ofRows
private theorem box5148_13_gram26_run32_eq : (box5148_13_gram26_run24.bind (run row5148Orientation.signs 8 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a28562536240316521432182304230512053a7a38775a487a374a354a3)) = box5148_13_gram26_run32 := by decide +kernel

private def box5148_13_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram26_run32.bind (run row5148Orientation.signs 8 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a2856253624031652143218230))).map Grid.toRows)
private def box5148_13_gram26_run40 : Option (Grid 12) := box5148_13_gram26_run40Rows.map Grid.ofRows
private theorem box5148_13_gram26_run40_eq : (box5148_13_gram26_run32.bind (run row5148Orientation.signs 8 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a2856253624031652143218230)) = box5148_13_gram26_run40 := by decide +kernel

private def box5148_13_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram26_run40.bind (run row5148Orientation.signs 8 0x8053804380625062853265325032403143214230532053a750a775834283a083))).map Grid.toRows)
private def box5148_13_gram26_run48 : Option (Grid 12) := box5148_13_gram26_run48Rows.map Grid.ofRows
private theorem box5148_13_gram26_run48_eq : (box5148_13_gram26_run40.bind (run row5148Orientation.signs 8 0x8053804380625062853265325032403143214230532053a750a775834283a083)) = box5148_13_gram26_run48 := by decide +kernel

private def box5148_13_gram26_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram26_run48.bind (run row5148Orientation.signs 8 0x80538043806250628532653250324031))).map Grid.toRows)
private def box5148_13_gram26_run56 : Option (Grid 12) := box5148_13_gram26_run56Rows.map Grid.ofRows
private theorem box5148_13_gram26_run56_eq : (box5148_13_gram26_run48.bind (run row5148Orientation.signs 8 0x80538043806250628532653250324031)) = box5148_13_gram26_run56 := by decide +kernel

private theorem box5148_13_gram26_run : box5148_13_gram25_left.bind (run row5148Orientation.signs 64 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748380435362506253425142a032403143214230428365a2806240314321423042a8a38787a3a683826340314321421042a883a7a38787a382a3a4834031) = box5148_13_gram26_run56 :=
  run_from_eq row5148Orientation.signs 8 56 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748380435362506253425142a032403143214230428365a2806240314321423042a8a38787a3a683826340314321421042a883a7a38787a382a3a4834031 box5148_13_gram26_run0_eq (run_from_eq row5148Orientation.signs 8 48 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748380435362506253425142a032403143214230428365a2806240314321423042a8a38787a3a683826340314321 box5148_13_gram26_run8_eq (run_from_eq row5148Orientation.signs 8 40 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748380435362506253425142a032403143214230428365a2806240314321 box5148_13_gram26_run16_eq (run_from_eq row5148Orientation.signs 8 32 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748380435362506253425142a032 box5148_13_gram26_run24_eq (run_from_eq row5148Orientation.signs 8 24 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a28562536240316521432182304230512053a7a38775a487a374a354a3 box5148_13_gram26_run32_eq (run_from_eq row5148Orientation.signs 8 16 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a2856253624031652143218230 box5148_13_gram26_run40_eq (run_from_eq row5148Orientation.signs 8 8 0x8053804380625062853265325032403143214230532053a750a775834283a083 box5148_13_gram26_run48_eq (box5148_13_gram26_run56_eq)))))))

def box5148_13_gram26 : Tree 12 := .close 64 0x8053804380625062853265325032403143214230532053a750a775834283a083708385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748380435362506253425142a032403143214230428365a2806240314321423042a8a38787a3a683826340314321421042a883a7a38787a382a3a4834031
private theorem box5148_13_gram26_checked : box5148_13_gram26.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box5148_13_gram26_run (by decide +kernel)

private def box5148_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram25_right.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_13_gram27_run0 : Option (Grid 12) := box5148_13_gram27_run0Rows.map Grid.ofRows
private theorem box5148_13_gram27_run0_eq : (box5148_13_gram25_right.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_13_gram27_run0 := by decide +kernel

private theorem box5148_13_gram27_run : box5148_13_gram25_right.bind (run row5148Orientation.signs 1 0x87a3) = box5148_13_gram27_run0 :=
  box5148_13_gram27_run0_eq

private def box5148_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram27_run0 0 0 2 10 (186300274118917) false).map Grid.toRows)
private def box5148_13_gram27_left : Option (Grid 12) := box5148_13_gram27_leftRows.map Grid.ofRows
private theorem box5148_13_gram27_left_eq : splitChild? row5148Orientation.signs box5148_13_gram27_run0 0 0 2 10 (186300274118917) false = box5148_13_gram27_left := by decide +kernel

private def box5148_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram27_run0 0 0 2 10 (186300274118917) true).map Grid.toRows)
private def box5148_13_gram27_right : Option (Grid 12) := box5148_13_gram27_rightRows.map Grid.ofRows
private theorem box5148_13_gram27_right_eq : splitChild? row5148Orientation.signs box5148_13_gram27_run0 0 0 2 10 (186300274118917) true = box5148_13_gram27_right := by decide +kernel

private def box5148_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram27_left.bind (run row5148Orientation.signs 8 0x514242304031432142305062403143214230403143214230403143214230403143214230403143214210a132403142a865a2a162a632))).map Grid.toRows)
private def box5148_13_gram28_run0 : Option (Grid 12) := box5148_13_gram28_run0Rows.map Grid.ofRows
private theorem box5148_13_gram28_run0_eq : (box5148_13_gram27_left.bind (run row5148Orientation.signs 8 0x514242304031432142305062403143214230403143214230403143214230403143214230403143214210a132403142a865a2a162a632)) = box5148_13_gram28_run0 := by decide +kernel

private def box5148_13_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram28_run0.bind (run row5148Orientation.signs 8 0x5142423040314321423050624031432142304031432142304031432142304031432142304031))).map Grid.toRows)
private def box5148_13_gram28_run8 : Option (Grid 12) := box5148_13_gram28_run8Rows.map Grid.ofRows
private theorem box5148_13_gram28_run8_eq : (box5148_13_gram28_run0.bind (run row5148Orientation.signs 8 0x5142423040314321423050624031432142304031432142304031432142304031432142304031)) = box5148_13_gram28_run8 := by decide +kernel

private def box5148_13_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram28_run8.bind (run row5148Orientation.signs 8 0x51424230403143214230506240314321423040314321))).map Grid.toRows)
private def box5148_13_gram28_run16 : Option (Grid 12) := box5148_13_gram28_run16Rows.map Grid.ofRows
private theorem box5148_13_gram28_run16_eq : (box5148_13_gram28_run8.bind (run row5148Orientation.signs 8 0x51424230403143214230506240314321423040314321)) = box5148_13_gram28_run16 := by decide +kernel

private def box5148_13_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram28_run16.bind (run row5148Orientation.signs 3 0x514242304031))).map Grid.toRows)
private def box5148_13_gram28_run24 : Option (Grid 12) := box5148_13_gram28_run24Rows.map Grid.ofRows
private theorem box5148_13_gram28_run24_eq : (box5148_13_gram28_run16.bind (run row5148Orientation.signs 3 0x514242304031)) = box5148_13_gram28_run24 := by decide +kernel

private theorem box5148_13_gram28_run : box5148_13_gram27_left.bind (run row5148Orientation.signs 27 0x514242304031432142305062403143214230403143214230403143214230403143214230403143214210a132403142a865a2a162a632) = box5148_13_gram28_run24 :=
  run_from_eq row5148Orientation.signs 8 19 0x514242304031432142305062403143214230403143214230403143214230403143214230403143214210a132403142a865a2a162a632 box5148_13_gram28_run0_eq (run_from_eq row5148Orientation.signs 8 11 0x5142423040314321423050624031432142304031432142304031432142304031432142304031 box5148_13_gram28_run8_eq (run_from_eq row5148Orientation.signs 8 3 0x51424230403143214230506240314321423040314321 box5148_13_gram28_run16_eq (box5148_13_gram28_run24_eq)))

private def box5148_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram28_run24 0 0 3 10 (-99360185795851) false).map Grid.toRows)
private def box5148_13_gram28_left : Option (Grid 12) := box5148_13_gram28_leftRows.map Grid.ofRows
private theorem box5148_13_gram28_left_eq : splitChild? row5148Orientation.signs box5148_13_gram28_run24 0 0 3 10 (-99360185795851) false = box5148_13_gram28_left := by decide +kernel

private def box5148_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram28_run24 0 0 3 10 (-99360185795851) true).map Grid.toRows)
private def box5148_13_gram28_right : Option (Grid 12) := box5148_13_gram28_rightRows.map Grid.ofRows
private theorem box5148_13_gram28_right_eq : splitChild? row5148Orientation.signs box5148_13_gram28_run24 0 0 3 10 (-99360185795851) true = box5148_13_gram28_right := by decide +kernel

private def box5148_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram28_left.bind (run row5148Orientation.signs 8 0x31505130532053a732a575a350835163804353a25362806250626152853265325132403242a853a77583824385a2536251426521423053a751424031432175804230512042a8807487a374a3a4837483824385a280624031432142a883a787a382a3a483))).map Grid.toRows)
private def box5148_13_gram29_run0 : Option (Grid 12) := box5148_13_gram29_run0Rows.map Grid.ofRows
private theorem box5148_13_gram29_run0_eq : (box5148_13_gram28_left.bind (run row5148Orientation.signs 8 0x31505130532053a732a575a350835163804353a25362806250626152853265325132403242a853a77583824385a2536251426521423053a751424031432175804230512042a8807487a374a3a4837483824385a280624031432142a883a787a382a3a483)) = box5148_13_gram29_run0 := by decide +kernel

private def box5148_13_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram29_run0.bind (run row5148Orientation.signs 8 0x31505130532053a732a575a350835163804353a25362806250626152853265325132403242a853a77583824385a2536251426521423053a751424031432175804230512042a8807487a374a3a4837483824385a2))).map Grid.toRows)
private def box5148_13_gram29_run8 : Option (Grid 12) := box5148_13_gram29_run8Rows.map Grid.ofRows
private theorem box5148_13_gram29_run8_eq : (box5148_13_gram29_run0.bind (run row5148Orientation.signs 8 0x31505130532053a732a575a350835163804353a25362806250626152853265325132403242a853a77583824385a2536251426521423053a751424031432175804230512042a8807487a374a3a4837483824385a2)) = box5148_13_gram29_run8 := by decide +kernel

private def box5148_13_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram29_run8.bind (run row5148Orientation.signs 8 0x31505130532053a732a575a350835163804353a25362806250626152853265325132403242a853a77583824385a2536251426521423053a7514240314321758042305120))).map Grid.toRows)
private def box5148_13_gram29_run16 : Option (Grid 12) := box5148_13_gram29_run16Rows.map Grid.ofRows
private theorem box5148_13_gram29_run16_eq : (box5148_13_gram29_run8.bind (run row5148Orientation.signs 8 0x31505130532053a732a575a350835163804353a25362806250626152853265325132403242a853a77583824385a2536251426521423053a7514240314321758042305120)) = box5148_13_gram29_run16 := by decide +kernel

private def box5148_13_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram29_run16.bind (run row5148Orientation.signs 8 0x31505130532053a732a575a350835163804353a25362806250626152853265325132403242a853a77583824385a2536251426521))).map Grid.toRows)
private def box5148_13_gram29_run24 : Option (Grid 12) := box5148_13_gram29_run24Rows.map Grid.ofRows
private theorem box5148_13_gram29_run24_eq : (box5148_13_gram29_run16.bind (run row5148Orientation.signs 8 0x31505130532053a732a575a350835163804353a25362806250626152853265325132403242a853a77583824385a2536251426521)) = box5148_13_gram29_run24 := by decide +kernel

private def box5148_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram29_run24.bind (run row5148Orientation.signs 8 0x31505130532053a732a575a350835163804353a253628062506261528532653251324032))).map Grid.toRows)
private def box5148_13_gram29_run32 : Option (Grid 12) := box5148_13_gram29_run32Rows.map Grid.ofRows
private theorem box5148_13_gram29_run32_eq : (box5148_13_gram29_run24.bind (run row5148Orientation.signs 8 0x31505130532053a732a575a350835163804353a253628062506261528532653251324032)) = box5148_13_gram29_run32 := by decide +kernel

private def box5148_13_gram29_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram29_run32.bind (run row5148Orientation.signs 8 0x31505130532053a732a575a350835163804353a2))).map Grid.toRows)
private def box5148_13_gram29_run40 : Option (Grid 12) := box5148_13_gram29_run40Rows.map Grid.ofRows
private theorem box5148_13_gram29_run40_eq : (box5148_13_gram29_run32.bind (run row5148Orientation.signs 8 0x31505130532053a732a575a350835163804353a2)) = box5148_13_gram29_run40 := by decide +kernel

private def box5148_13_gram29_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram29_run40.bind (run row5148Orientation.signs 2 0x31505130))).map Grid.toRows)
private def box5148_13_gram29_run48 : Option (Grid 12) := box5148_13_gram29_run48Rows.map Grid.ofRows
private theorem box5148_13_gram29_run48_eq : (box5148_13_gram29_run40.bind (run row5148Orientation.signs 2 0x31505130)) = box5148_13_gram29_run48 := by decide +kernel

private theorem box5148_13_gram29_run : box5148_13_gram28_left.bind (run row5148Orientation.signs 50 0x31505130532053a732a575a350835163804353a25362806250626152853265325132403242a853a77583824385a2536251426521423053a751424031432175804230512042a8807487a374a3a4837483824385a280624031432142a883a787a382a3a483) = box5148_13_gram29_run48 :=
  run_from_eq row5148Orientation.signs 8 42 0x31505130532053a732a575a350835163804353a25362806250626152853265325132403242a853a77583824385a2536251426521423053a751424031432175804230512042a8807487a374a3a4837483824385a280624031432142a883a787a382a3a483 box5148_13_gram29_run0_eq (run_from_eq row5148Orientation.signs 8 34 0x31505130532053a732a575a350835163804353a25362806250626152853265325132403242a853a77583824385a2536251426521423053a751424031432175804230512042a8807487a374a3a4837483824385a2 box5148_13_gram29_run8_eq (run_from_eq row5148Orientation.signs 8 26 0x31505130532053a732a575a350835163804353a25362806250626152853265325132403242a853a77583824385a2536251426521423053a7514240314321758042305120 box5148_13_gram29_run16_eq (run_from_eq row5148Orientation.signs 8 18 0x31505130532053a732a575a350835163804353a25362806250626152853265325132403242a853a77583824385a2536251426521 box5148_13_gram29_run24_eq (run_from_eq row5148Orientation.signs 8 10 0x31505130532053a732a575a350835163804353a253628062506261528532653251324032 box5148_13_gram29_run32_eq (run_from_eq row5148Orientation.signs 8 2 0x31505130532053a732a575a350835163804353a2 box5148_13_gram29_run40_eq (box5148_13_gram29_run48_eq))))))

def box5148_13_gram29 : Tree 12 := .close 50 0x31505130532053a732a575a350835163804353a25362806250626152853265325132403242a853a77583824385a2536251426521423053a751424031432175804230512042a8807487a374a3a4837483824385a280624031432142a883a787a382a3a483
private theorem box5148_13_gram29_checked : box5148_13_gram29.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box5148_13_gram29_run (by decide +kernel)

private def box5148_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram28_right.bind (run row5148Orientation.signs 8 0xa53253a7754343217540423042a874a354a3a48374838243a4314031432142a853a787a3a48353a25362a132a43165215120))).map Grid.toRows)
private def box5148_13_gram30_run0 : Option (Grid 12) := box5148_13_gram30_run0Rows.map Grid.ofRows
private theorem box5148_13_gram30_run0_eq : (box5148_13_gram28_right.bind (run row5148Orientation.signs 8 0xa53253a7754343217540423042a874a354a3a48374838243a4314031432142a853a787a3a48353a25362a132a43165215120)) = box5148_13_gram30_run0 := by decide +kernel

private def box5148_13_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram30_run0.bind (run row5148Orientation.signs 8 0xa53253a7754343217540423042a874a354a3a48374838243a4314031432142a853a7))).map Grid.toRows)
private def box5148_13_gram30_run8 : Option (Grid 12) := box5148_13_gram30_run8Rows.map Grid.ofRows
private theorem box5148_13_gram30_run8_eq : (box5148_13_gram30_run0.bind (run row5148Orientation.signs 8 0xa53253a7754343217540423042a874a354a3a48374838243a4314031432142a853a7)) = box5148_13_gram30_run8 := by decide +kernel

private def box5148_13_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram30_run8.bind (run row5148Orientation.signs 8 0xa53253a7754343217540423042a874a354a3))).map Grid.toRows)
private def box5148_13_gram30_run16 : Option (Grid 12) := box5148_13_gram30_run16Rows.map Grid.ofRows
private theorem box5148_13_gram30_run16_eq : (box5148_13_gram30_run8.bind (run row5148Orientation.signs 8 0xa53253a7754343217540423042a874a354a3)) = box5148_13_gram30_run16 := by decide +kernel

private def box5148_13_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram30_run16.bind (run row5148Orientation.signs 1 0xa532))).map Grid.toRows)
private def box5148_13_gram30_run24 : Option (Grid 12) := box5148_13_gram30_run24Rows.map Grid.ofRows
private theorem box5148_13_gram30_run24_eq : (box5148_13_gram30_run16.bind (run row5148Orientation.signs 1 0xa532)) = box5148_13_gram30_run24 := by decide +kernel

private theorem box5148_13_gram30_run : box5148_13_gram28_right.bind (run row5148Orientation.signs 25 0xa53253a7754343217540423042a874a354a3a48374838243a4314031432142a853a787a3a48353a25362a132a43165215120) = box5148_13_gram30_run24 :=
  run_from_eq row5148Orientation.signs 8 17 0xa53253a7754343217540423042a874a354a3a48374838243a4314031432142a853a787a3a48353a25362a132a43165215120 box5148_13_gram30_run0_eq (run_from_eq row5148Orientation.signs 8 9 0xa53253a7754343217540423042a874a354a3a48374838243a4314031432142a853a7 box5148_13_gram30_run8_eq (run_from_eq row5148Orientation.signs 8 1 0xa53253a7754343217540423042a874a354a3 box5148_13_gram30_run16_eq (box5148_13_gram30_run24_eq)))

def box5148_13_gram30 : Tree 12 := .close 25 0xa53253a7754343217540423042a874a354a3a48374838243a4314031432142a853a787a3a48353a25362a132a43165215120
private theorem box5148_13_gram30_checked : box5148_13_gram30.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box5148_13_gram30_run (by decide +kernel)

def box5148_13_gram28 : Tree 12 := .split 27 0x514242304031432142305062403143214230403143214230403143214230403143214230403143214210a132403142a865a2a162a632 3 10 (-99360185795851) box5148_13_gram29 box5148_13_gram30
private theorem box5148_13_gram28_checked : box5148_13_gram28.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box5148_13_gram28_run box5148_13_gram28_left_eq box5148_13_gram28_right_eq box5148_13_gram29_checked box5148_13_gram30_checked

private def box5148_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram27_right.bind (run row5148Orientation.signs 8 0x53a7758085a28062506282a365a2a652a632))).map Grid.toRows)
private def box5148_13_gram31_run0 : Option (Grid 12) := box5148_13_gram31_run0Rows.map Grid.ofRows
private theorem box5148_13_gram31_run0_eq : (box5148_13_gram27_right.bind (run row5148Orientation.signs 8 0x53a7758085a28062506282a365a2a652a632)) = box5148_13_gram31_run0 := by decide +kernel

private def box5148_13_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram31_run0.bind (run row5148Orientation.signs 1 0x53a7))).map Grid.toRows)
private def box5148_13_gram31_run8 : Option (Grid 12) := box5148_13_gram31_run8Rows.map Grid.ofRows
private theorem box5148_13_gram31_run8_eq : (box5148_13_gram31_run0.bind (run row5148Orientation.signs 1 0x53a7)) = box5148_13_gram31_run8 := by decide +kernel

private theorem box5148_13_gram31_run : box5148_13_gram27_right.bind (run row5148Orientation.signs 9 0x53a7758085a28062506282a365a2a652a632) = box5148_13_gram31_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0x53a7758085a28062506282a365a2a652a632 box5148_13_gram31_run0_eq (box5148_13_gram31_run8_eq)

private def box5148_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram31_run8 0 0 3 10 (-99360185795851) false).map Grid.toRows)
private def box5148_13_gram31_left : Option (Grid 12) := box5148_13_gram31_leftRows.map Grid.ofRows
private theorem box5148_13_gram31_left_eq : splitChild? row5148Orientation.signs box5148_13_gram31_run8 0 0 3 10 (-99360185795851) false = box5148_13_gram31_left := by decide +kernel

private def box5148_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_13_gram31_run8 0 0 3 10 (-99360185795851) true).map Grid.toRows)
private def box5148_13_gram31_right : Option (Grid 12) := box5148_13_gram31_rightRows.map Grid.ofRows
private theorem box5148_13_gram31_right_eq : splitChild? row5148Orientation.signs box5148_13_gram31_run8 0 0 3 10 (-99360185795851) true = box5148_13_gram31_right := by decide +kernel

private def box5148_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram31_left.bind (run row5148Orientation.signs 8 0x2053506265325032532053a775a350635062653253a7758385a2536283a753a787a385a382a365a2a632))).map Grid.toRows)
private def box5148_13_gram32_run0 : Option (Grid 12) := box5148_13_gram32_run0Rows.map Grid.ofRows
private theorem box5148_13_gram32_run0_eq : (box5148_13_gram31_left.bind (run row5148Orientation.signs 8 0x2053506265325032532053a775a350635062653253a7758385a2536283a753a787a385a382a365a2a632)) = box5148_13_gram32_run0 := by decide +kernel

private def box5148_13_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram32_run0.bind (run row5148Orientation.signs 8 0x2053506265325032532053a775a350635062653253a7758385a2))).map Grid.toRows)
private def box5148_13_gram32_run8 : Option (Grid 12) := box5148_13_gram32_run8Rows.map Grid.ofRows
private theorem box5148_13_gram32_run8_eq : (box5148_13_gram32_run0.bind (run row5148Orientation.signs 8 0x2053506265325032532053a775a350635062653253a7758385a2)) = box5148_13_gram32_run8 := by decide +kernel

private def box5148_13_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram32_run8.bind (run row5148Orientation.signs 5 0x20535062653250325320))).map Grid.toRows)
private def box5148_13_gram32_run16 : Option (Grid 12) := box5148_13_gram32_run16Rows.map Grid.ofRows
private theorem box5148_13_gram32_run16_eq : (box5148_13_gram32_run8.bind (run row5148Orientation.signs 5 0x20535062653250325320)) = box5148_13_gram32_run16 := by decide +kernel

private theorem box5148_13_gram32_run : box5148_13_gram31_left.bind (run row5148Orientation.signs 21 0x2053506265325032532053a775a350635062653253a7758385a2536283a753a787a385a382a365a2a632) = box5148_13_gram32_run16 :=
  run_from_eq row5148Orientation.signs 8 13 0x2053506265325032532053a775a350635062653253a7758385a2536283a753a787a385a382a365a2a632 box5148_13_gram32_run0_eq (run_from_eq row5148Orientation.signs 8 5 0x2053506265325032532053a775a350635062653253a7758385a2 box5148_13_gram32_run8_eq (box5148_13_gram32_run16_eq))

def box5148_13_gram32 : Tree 12 := .close 21 0x2053506265325032532053a775a350635062653253a7758385a2536283a753a787a385a382a365a2a632
private theorem box5148_13_gram32_checked : box5148_13_gram32.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box5148_13_gram32_run (by decide +kernel)

private def box5148_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram31_right.bind (run row5148Orientation.signs 8 0x3150513053a775a3516350626152513250325320512053a7758350635362653253a77583536287a3))).map Grid.toRows)
private def box5148_13_gram33_run0 : Option (Grid 12) := box5148_13_gram33_run0Rows.map Grid.ofRows
private theorem box5148_13_gram33_run0_eq : (box5148_13_gram31_right.bind (run row5148Orientation.signs 8 0x3150513053a775a3516350626152513250325320512053a7758350635362653253a77583536287a3)) = box5148_13_gram33_run0 := by decide +kernel

private def box5148_13_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram33_run0.bind (run row5148Orientation.signs 8 0x3150513053a775a3516350626152513250325320512053a7))).map Grid.toRows)
private def box5148_13_gram33_run8 : Option (Grid 12) := box5148_13_gram33_run8Rows.map Grid.ofRows
private theorem box5148_13_gram33_run8_eq : (box5148_13_gram33_run0.bind (run row5148Orientation.signs 8 0x3150513053a775a3516350626152513250325320512053a7)) = box5148_13_gram33_run8 := by decide +kernel

private def box5148_13_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_13_gram33_run8.bind (run row5148Orientation.signs 4 0x3150513053a775a3))).map Grid.toRows)
private def box5148_13_gram33_run16 : Option (Grid 12) := box5148_13_gram33_run16Rows.map Grid.ofRows
private theorem box5148_13_gram33_run16_eq : (box5148_13_gram33_run8.bind (run row5148Orientation.signs 4 0x3150513053a775a3)) = box5148_13_gram33_run16 := by decide +kernel

private theorem box5148_13_gram33_run : box5148_13_gram31_right.bind (run row5148Orientation.signs 20 0x3150513053a775a3516350626152513250325320512053a7758350635362653253a77583536287a3) = box5148_13_gram33_run16 :=
  run_from_eq row5148Orientation.signs 8 12 0x3150513053a775a3516350626152513250325320512053a7758350635362653253a77583536287a3 box5148_13_gram33_run0_eq (run_from_eq row5148Orientation.signs 8 4 0x3150513053a775a3516350626152513250325320512053a7 box5148_13_gram33_run8_eq (box5148_13_gram33_run16_eq))

def box5148_13_gram33 : Tree 12 := .close 20 0x3150513053a775a3516350626152513250325320512053a7758350635362653253a77583536287a3
private theorem box5148_13_gram33_checked : box5148_13_gram33.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box5148_13_gram33_run (by decide +kernel)

def box5148_13_gram31 : Tree 12 := .split 9 0x53a7758085a28062506282a365a2a652a632 3 10 (-99360185795851) box5148_13_gram32 box5148_13_gram33
private theorem box5148_13_gram31_checked : box5148_13_gram31.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box5148_13_gram31_run box5148_13_gram31_left_eq box5148_13_gram31_right_eq box5148_13_gram32_checked box5148_13_gram33_checked

def box5148_13_gram27 : Tree 12 := .split 1 0x87a3 2 10 (186300274118917) box5148_13_gram28 box5148_13_gram31
private theorem box5148_13_gram27_checked : box5148_13_gram27.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box5148_13_gram27_run box5148_13_gram27_left_eq box5148_13_gram27_right_eq box5148_13_gram28_checked box5148_13_gram31_checked

def box5148_13_gram25 : Tree 12 := .split 13 0x6132603232108263213032102130321021303210213032102130 3 10 (-112154747085334) box5148_13_gram26 box5148_13_gram27
private theorem box5148_13_gram25_checked : box5148_13_gram25.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box5148_13_gram25_run box5148_13_gram25_left_eq box5148_13_gram25_right_eq box5148_13_gram26_checked box5148_13_gram27_checked

def box5148_13_gram19 : Tree 12 := .split 1 0xa652 2 3 (86627610960889) box5148_13_gram20 box5148_13_gram25
private theorem box5148_13_gram19_checked : box5148_13_gram19.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box5148_13_gram19_run box5148_13_gram19_left_eq box5148_13_gram19_right_eq box5148_13_gram20_checked box5148_13_gram25_checked

def box5148_13_gram11 : Tree 12 := .split 7 0xa38787a3a683a38787a3a387a483 2 10 (163640562402261) box5148_13_gram12 box5148_13_gram19
theorem box5148_13_gram11_checked : box5148_13_gram11.checkToFrom row5148Orientation.signs (fun _ => false) box5148_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box5148_13_gram11_run box5148_13_gram11_left_eq box5148_13_gram11_right_eq box5148_13_gram12_checked box5148_13_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
