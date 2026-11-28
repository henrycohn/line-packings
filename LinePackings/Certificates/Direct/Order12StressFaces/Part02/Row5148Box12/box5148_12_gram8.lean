module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box12.Bounds

/-! # Gram checks for row 5148 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5148_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram0_right.bind (run row5148Orientation.signs 3 0x321021303210))).map Grid.toRows)
private def box5148_12_gram8_run0 : Option (Grid 12) := box5148_12_gram8_run0Rows.map Grid.ofRows
private theorem box5148_12_gram8_run0_eq : (box5148_12_gram0_right.bind (run row5148Orientation.signs 3 0x321021303210)) = box5148_12_gram8_run0 := by decide +kernel

private theorem box5148_12_gram8_run : box5148_12_gram0_right.bind (run row5148Orientation.signs 3 0x321021303210) = box5148_12_gram8_run0 :=
  box5148_12_gram8_run0_eq

private def box5148_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram8_run0 0 0 3 10 (-85982480814152) false).map Grid.toRows)
private def box5148_12_gram8_left : Option (Grid 12) := box5148_12_gram8_leftRows.map Grid.ofRows
private theorem box5148_12_gram8_left_eq : splitChild? row5148Orientation.signs box5148_12_gram8_run0 0 0 3 10 (-85982480814152) false = box5148_12_gram8_left := by decide +kernel

private def box5148_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram8_run0 0 0 3 10 (-85982480814152) true).map Grid.toRows)
private def box5148_12_gram8_right : Option (Grid 12) := box5148_12_gram8_rightRows.map Grid.ofRows
private theorem box5148_12_gram8_right_eq : splitChild? row5148Orientation.signs box5148_12_gram8_run0 0 0 3 10 (-85982480814152) true = box5148_12_gram8_right := by decide +kernel

private def box5148_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram8_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a483))).map Grid.toRows)
private def box5148_12_gram9_run0 : Option (Grid 12) := box5148_12_gram9_run0Rows.map Grid.ofRows
private theorem box5148_12_gram9_run0_eq : (box5148_12_gram8_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a483)) = box5148_12_gram9_run0 := by decide +kernel

private theorem box5148_12_gram9_run : box5148_12_gram8_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a483) = box5148_12_gram9_run0 :=
  box5148_12_gram9_run0_eq

private def box5148_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram9_run0 0 0 2 10 (163089952817594) false).map Grid.toRows)
private def box5148_12_gram9_left : Option (Grid 12) := box5148_12_gram9_leftRows.map Grid.ofRows
private theorem box5148_12_gram9_left_eq : splitChild? row5148Orientation.signs box5148_12_gram9_run0 0 0 2 10 (163089952817594) false = box5148_12_gram9_left := by decide +kernel

private def box5148_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram9_run0 0 0 2 10 (163089952817594) true).map Grid.toRows)
private def box5148_12_gram9_right : Option (Grid 12) := box5148_12_gram9_rightRows.map Grid.ofRows
private theorem box5148_12_gram9_right_eq : splitChild? row5148Orientation.signs box5148_12_gram9_run0 0 0 2 10 (163089952817594) true = box5148_12_gram9_right := by decide +kernel

private def box5148_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram9_left.bind (run row5148Orientation.signs 1 0xa162))).map Grid.toRows)
private def box5148_12_gram10_run0 : Option (Grid 12) := box5148_12_gram10_run0Rows.map Grid.ofRows
private theorem box5148_12_gram10_run0_eq : (box5148_12_gram9_left.bind (run row5148Orientation.signs 1 0xa162)) = box5148_12_gram10_run0 := by decide +kernel

private theorem box5148_12_gram10_run : box5148_12_gram9_left.bind (run row5148Orientation.signs 1 0xa162) = box5148_12_gram10_run0 :=
  box5148_12_gram10_run0_eq

private def box5148_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram10_run0 0 0 2 3 (85844007664289) false).map Grid.toRows)
private def box5148_12_gram10_left : Option (Grid 12) := box5148_12_gram10_leftRows.map Grid.ofRows
private theorem box5148_12_gram10_left_eq : splitChild? row5148Orientation.signs box5148_12_gram10_run0 0 0 2 3 (85844007664289) false = box5148_12_gram10_left := by decide +kernel

private def box5148_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram10_run0 0 0 2 3 (85844007664289) true).map Grid.toRows)
private def box5148_12_gram10_right : Option (Grid 12) := box5148_12_gram10_rightRows.map Grid.ofRows
private theorem box5148_12_gram10_right_eq : splitChild? row5148Orientation.signs box5148_12_gram10_run0 0 0 2 3 (85844007664289) true = box5148_12_gram10_right := by decide +kernel

private def box5148_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram10_left.bind (run row5148Orientation.signs 8 0xb362a062a63260323261ba70613021308263b063b362a062a63260323261a0316130a1326032ba732163b36232612130))).map Grid.toRows)
private def box5148_12_gram11_run0 : Option (Grid 12) := box5148_12_gram11_run0Rows.map Grid.ofRows
private theorem box5148_12_gram11_run0_eq : (box5148_12_gram10_left.bind (run row5148Orientation.signs 8 0xb362a062a63260323261ba70613021308263b063b362a062a63260323261a0316130a1326032ba732163b36232612130)) = box5148_12_gram11_run0 := by decide +kernel

private def box5148_12_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram11_run0.bind (run row5148Orientation.signs 8 0xb362a062a63260323261ba70613021308263b063b362a062a63260323261a031))).map Grid.toRows)
private def box5148_12_gram11_run8 : Option (Grid 12) := box5148_12_gram11_run8Rows.map Grid.ofRows
private theorem box5148_12_gram11_run8_eq : (box5148_12_gram11_run0.bind (run row5148Orientation.signs 8 0xb362a062a63260323261ba70613021308263b063b362a062a63260323261a031)) = box5148_12_gram11_run8 := by decide +kernel

private def box5148_12_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram11_run8.bind (run row5148Orientation.signs 8 0xb362a062a63260323261ba7061302130))).map Grid.toRows)
private def box5148_12_gram11_run16 : Option (Grid 12) := box5148_12_gram11_run16Rows.map Grid.ofRows
private theorem box5148_12_gram11_run16_eq : (box5148_12_gram11_run8.bind (run row5148Orientation.signs 8 0xb362a062a63260323261ba7061302130)) = box5148_12_gram11_run16 := by decide +kernel

private theorem box5148_12_gram11_run : box5148_12_gram10_left.bind (run row5148Orientation.signs 24 0xb362a062a63260323261ba70613021308263b063b362a062a63260323261a0316130a1326032ba732163b36232612130) = box5148_12_gram11_run16 :=
  run_from_eq row5148Orientation.signs 8 16 0xb362a062a63260323261ba70613021308263b063b362a062a63260323261a0316130a1326032ba732163b36232612130 box5148_12_gram11_run0_eq (run_from_eq row5148Orientation.signs 8 8 0xb362a062a63260323261ba70613021308263b063b362a062a63260323261a031 box5148_12_gram11_run8_eq (box5148_12_gram11_run16_eq))

private def box5148_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram11_run16 0 0 3 10 (-112005209142664) false).map Grid.toRows)
private def box5148_12_gram11_left : Option (Grid 12) := box5148_12_gram11_leftRows.map Grid.ofRows
private theorem box5148_12_gram11_left_eq : splitChild? row5148Orientation.signs box5148_12_gram11_run16 0 0 3 10 (-112005209142664) false = box5148_12_gram11_left := by decide +kernel

private def box5148_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram11_run16 0 0 3 10 (-112005209142664) true).map Grid.toRows)
private def box5148_12_gram11_right : Option (Grid 12) := box5148_12_gram11_rightRows.map Grid.ofRows
private theorem box5148_12_gram11_right_eq : splitChild? row5148Orientation.signs box5148_12_gram11_run16 0 0 3 10 (-112005209142664) true = box5148_12_gram11_right := by decide +kernel

private def box5148_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram11_left.bind (run row5148Orientation.signs 8 0x32b6b2a3ba73b3a2ba70a387b28687a3b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632a132))).map Grid.toRows)
private def box5148_12_gram12_run0 : Option (Grid 12) := box5148_12_gram12_run0Rows.map Grid.ofRows
private theorem box5148_12_gram12_run0_eq : (box5148_12_gram11_left.bind (run row5148Orientation.signs 8 0x32b6b2a3ba73b3a2ba70a387b28687a3b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632a132)) = box5148_12_gram12_run0 := by decide +kernel

private def box5148_12_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram12_run0.bind (run row5148Orientation.signs 8 0x32b6b2a3ba73b3a2ba70a387b28687a3b8738263b063b3a2b832a031))).map Grid.toRows)
private def box5148_12_gram12_run8 : Option (Grid 12) := box5148_12_gram12_run8Rows.map Grid.ofRows
private theorem box5148_12_gram12_run8_eq : (box5148_12_gram12_run0.bind (run row5148Orientation.signs 8 0x32b6b2a3ba73b3a2ba70a387b28687a3b8738263b063b3a2b832a031)) = box5148_12_gram12_run8 := by decide +kernel

private def box5148_12_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram12_run8.bind (run row5148Orientation.signs 6 0x32b6b2a3ba73b3a2ba70a387))).map Grid.toRows)
private def box5148_12_gram12_run16 : Option (Grid 12) := box5148_12_gram12_run16Rows.map Grid.ofRows
private theorem box5148_12_gram12_run16_eq : (box5148_12_gram12_run8.bind (run row5148Orientation.signs 6 0x32b6b2a3ba73b3a2ba70a387)) = box5148_12_gram12_run16 := by decide +kernel

private theorem box5148_12_gram12_run : box5148_12_gram11_left.bind (run row5148Orientation.signs 22 0x32b6b2a3ba73b3a2ba70a387b28687a3b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632a132) = box5148_12_gram12_run16 :=
  run_from_eq row5148Orientation.signs 8 14 0x32b6b2a3ba73b3a2ba70a387b28687a3b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632a132 box5148_12_gram12_run0_eq (run_from_eq row5148Orientation.signs 8 6 0x32b6b2a3ba73b3a2ba70a387b28687a3b8738263b063b3a2b832a031 box5148_12_gram12_run8_eq (box5148_12_gram12_run16_eq))

def box5148_12_gram12 : Tree 12 := .close 22 0x32b6b2a3ba73b3a2ba70a387b28687a3b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632a132
private theorem box5148_12_gram12_checked : box5148_12_gram12.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box5148_12_gram12_run (by decide +kernel)

private def box5148_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram11_right.bind (run row5148Orientation.signs 4 0xb0a7b063b3a2ba32))).map Grid.toRows)
private def box5148_12_gram13_run0 : Option (Grid 12) := box5148_12_gram13_run0Rows.map Grid.ofRows
private theorem box5148_12_gram13_run0_eq : (box5148_12_gram11_right.bind (run row5148Orientation.signs 4 0xb0a7b063b3a2ba32)) = box5148_12_gram13_run0 := by decide +kernel

private theorem box5148_12_gram13_run : box5148_12_gram11_right.bind (run row5148Orientation.signs 4 0xb0a7b063b3a2ba32) = box5148_12_gram13_run0 :=
  box5148_12_gram13_run0_eq

def box5148_12_gram13 : Tree 12 := .close 4 0xb0a7b063b3a2ba32
private theorem box5148_12_gram13_checked : box5148_12_gram13.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box5148_12_gram13_run (by decide +kernel)

def box5148_12_gram11 : Tree 12 := .split 24 0xb362a062a63260323261ba70613021308263b063b362a062a63260323261a0316130a1326032ba732163b36232612130 3 10 (-112005209142664) box5148_12_gram12 box5148_12_gram13
private theorem box5148_12_gram11_checked : box5148_12_gram11.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box5148_12_gram11_run box5148_12_gram11_left_eq box5148_12_gram11_right_eq box5148_12_gram12_checked box5148_12_gram13_checked

private def box5148_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram10_right.bind (run row5148Orientation.signs 8 0x82634031432142302130321042a882634031432142302130321042a88263603240314321423021304210321042a8826365a24031432121304210321042a82130321082632130))).map Grid.toRows)
private def box5148_12_gram14_run0 : Option (Grid 12) := box5148_12_gram14_run0Rows.map Grid.ofRows
private theorem box5148_12_gram14_run0_eq : (box5148_12_gram10_right.bind (run row5148Orientation.signs 8 0x82634031432142302130321042a882634031432142302130321042a88263603240314321423021304210321042a8826365a24031432121304210321042a82130321082632130)) = box5148_12_gram14_run0 := by decide +kernel

private def box5148_12_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram14_run0.bind (run row5148Orientation.signs 8 0x82634031432142302130321042a882634031432142302130321042a88263603240314321423021304210321042a8826365a240314321))).map Grid.toRows)
private def box5148_12_gram14_run8 : Option (Grid 12) := box5148_12_gram14_run8Rows.map Grid.ofRows
private theorem box5148_12_gram14_run8_eq : (box5148_12_gram14_run0.bind (run row5148Orientation.signs 8 0x82634031432142302130321042a882634031432142302130321042a88263603240314321423021304210321042a8826365a240314321)) = box5148_12_gram14_run8 := by decide +kernel

private def box5148_12_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram14_run8.bind (run row5148Orientation.signs 8 0x82634031432142302130321042a882634031432142302130321042a882636032403143214230))).map Grid.toRows)
private def box5148_12_gram14_run16 : Option (Grid 12) := box5148_12_gram14_run16Rows.map Grid.ofRows
private theorem box5148_12_gram14_run16_eq : (box5148_12_gram14_run8.bind (run row5148Orientation.signs 8 0x82634031432142302130321042a882634031432142302130321042a882636032403143214230)) = box5148_12_gram14_run16 := by decide +kernel

private def box5148_12_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram14_run16.bind (run row5148Orientation.signs 8 0x82634031432142302130321042a88263403143214230))).map Grid.toRows)
private def box5148_12_gram14_run24 : Option (Grid 12) := box5148_12_gram14_run24Rows.map Grid.ofRows
private theorem box5148_12_gram14_run24_eq : (box5148_12_gram14_run16.bind (run row5148Orientation.signs 8 0x82634031432142302130321042a88263403143214230)) = box5148_12_gram14_run24 := by decide +kernel

private def box5148_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram14_run24.bind (run row5148Orientation.signs 3 0x826340314321))).map Grid.toRows)
private def box5148_12_gram14_run32 : Option (Grid 12) := box5148_12_gram14_run32Rows.map Grid.ofRows
private theorem box5148_12_gram14_run32_eq : (box5148_12_gram14_run24.bind (run row5148Orientation.signs 3 0x826340314321)) = box5148_12_gram14_run32 := by decide +kernel

private theorem box5148_12_gram14_run : box5148_12_gram10_right.bind (run row5148Orientation.signs 35 0x82634031432142302130321042a882634031432142302130321042a88263603240314321423021304210321042a8826365a24031432121304210321042a82130321082632130) = box5148_12_gram14_run32 :=
  run_from_eq row5148Orientation.signs 8 27 0x82634031432142302130321042a882634031432142302130321042a88263603240314321423021304210321042a8826365a24031432121304210321042a82130321082632130 box5148_12_gram14_run0_eq (run_from_eq row5148Orientation.signs 8 19 0x82634031432142302130321042a882634031432142302130321042a88263603240314321423021304210321042a8826365a240314321 box5148_12_gram14_run8_eq (run_from_eq row5148Orientation.signs 8 11 0x82634031432142302130321042a882634031432142302130321042a882636032403143214230 box5148_12_gram14_run16_eq (run_from_eq row5148Orientation.signs 8 3 0x82634031432142302130321042a88263403143214230 box5148_12_gram14_run24_eq (box5148_12_gram14_run32_eq))))

private def box5148_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram14_run32 0 0 3 10 (-112005209142664) false).map Grid.toRows)
private def box5148_12_gram14_left : Option (Grid 12) := box5148_12_gram14_leftRows.map Grid.ofRows
private theorem box5148_12_gram14_left_eq : splitChild? row5148Orientation.signs box5148_12_gram14_run32 0 0 3 10 (-112005209142664) false = box5148_12_gram14_left := by decide +kernel

private def box5148_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram14_run32 0 0 3 10 (-112005209142664) true).map Grid.toRows)
private def box5148_12_gram14_right : Option (Grid 12) := box5148_12_gram14_rightRows.map Grid.ofRows
private theorem box5148_12_gram14_right_eq : splitChild? row5148Orientation.signs box5148_12_gram14_run32 0 0 3 10 (-112005209142664) true = box5148_12_gram14_right := by decide +kernel

private def box5148_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram14_left.bind (run row5148Orientation.signs 8 0x7432324143213240423074a872a575a474a354a342a3a48374834083536280625342a43240316521432142305120a38787a342838263506251424031652143214230512042a883a7a38787a3a48350625142403143214230))).map Grid.toRows)
private def box5148_12_gram15_run0 : Option (Grid 12) := box5148_12_gram15_run0Rows.map Grid.ofRows
private theorem box5148_12_gram15_run0_eq : (box5148_12_gram14_left.bind (run row5148Orientation.signs 8 0x7432324143213240423074a872a575a474a354a342a3a48374834083536280625342a43240316521432142305120a38787a342838263506251424031652143214230512042a883a7a38787a3a48350625142403143214230)) = box5148_12_gram15_run0 := by decide +kernel

private def box5148_12_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram15_run0.bind (run row5148Orientation.signs 8 0x7432324143213240423074a872a575a474a354a342a3a48374834083536280625342a43240316521432142305120a38787a342838263506251424031652143214230512042a883a7))).map Grid.toRows)
private def box5148_12_gram15_run8 : Option (Grid 12) := box5148_12_gram15_run8Rows.map Grid.ofRows
private theorem box5148_12_gram15_run8_eq : (box5148_12_gram15_run0.bind (run row5148Orientation.signs 8 0x7432324143213240423074a872a575a474a354a342a3a48374834083536280625342a43240316521432142305120a38787a342838263506251424031652143214230512042a883a7)) = box5148_12_gram15_run8 := by decide +kernel

private def box5148_12_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram15_run8.bind (run row5148Orientation.signs 8 0x7432324143213240423074a872a575a474a354a342a3a48374834083536280625342a43240316521432142305120a38787a3428382635062))).map Grid.toRows)
private def box5148_12_gram15_run16 : Option (Grid 12) := box5148_12_gram15_run16Rows.map Grid.ofRows
private theorem box5148_12_gram15_run16_eq : (box5148_12_gram15_run8.bind (run row5148Orientation.signs 8 0x7432324143213240423074a872a575a474a354a342a3a48374834083536280625342a43240316521432142305120a38787a3428382635062)) = box5148_12_gram15_run16 := by decide +kernel

private def box5148_12_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram15_run16.bind (run row5148Orientation.signs 8 0x7432324143213240423074a872a575a474a354a342a3a48374834083536280625342a43240316521))).map Grid.toRows)
private def box5148_12_gram15_run24 : Option (Grid 12) := box5148_12_gram15_run24Rows.map Grid.ofRows
private theorem box5148_12_gram15_run24_eq : (box5148_12_gram15_run16.bind (run row5148Orientation.signs 8 0x7432324143213240423074a872a575a474a354a342a3a48374834083536280625342a43240316521)) = box5148_12_gram15_run24 := by decide +kernel

private def box5148_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram15_run24.bind (run row5148Orientation.signs 8 0x7432324143213240423074a872a575a474a354a342a3a483))).map Grid.toRows)
private def box5148_12_gram15_run32 : Option (Grid 12) := box5148_12_gram15_run32Rows.map Grid.ofRows
private theorem box5148_12_gram15_run32_eq : (box5148_12_gram15_run24.bind (run row5148Orientation.signs 8 0x7432324143213240423074a872a575a474a354a342a3a483)) = box5148_12_gram15_run32 := by decide +kernel

private def box5148_12_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram15_run32.bind (run row5148Orientation.signs 4 0x7432324143213240))).map Grid.toRows)
private def box5148_12_gram15_run40 : Option (Grid 12) := box5148_12_gram15_run40Rows.map Grid.ofRows
private theorem box5148_12_gram15_run40_eq : (box5148_12_gram15_run32.bind (run row5148Orientation.signs 4 0x7432324143213240)) = box5148_12_gram15_run40 := by decide +kernel

private theorem box5148_12_gram15_run : box5148_12_gram14_left.bind (run row5148Orientation.signs 44 0x7432324143213240423074a872a575a474a354a342a3a48374834083536280625342a43240316521432142305120a38787a342838263506251424031652143214230512042a883a7a38787a3a48350625142403143214230) = box5148_12_gram15_run40 :=
  run_from_eq row5148Orientation.signs 8 36 0x7432324143213240423074a872a575a474a354a342a3a48374834083536280625342a43240316521432142305120a38787a342838263506251424031652143214230512042a883a7a38787a3a48350625142403143214230 box5148_12_gram15_run0_eq (run_from_eq row5148Orientation.signs 8 28 0x7432324143213240423074a872a575a474a354a342a3a48374834083536280625342a43240316521432142305120a38787a342838263506251424031652143214230512042a883a7 box5148_12_gram15_run8_eq (run_from_eq row5148Orientation.signs 8 20 0x7432324143213240423074a872a575a474a354a342a3a48374834083536280625342a43240316521432142305120a38787a3428382635062 box5148_12_gram15_run16_eq (run_from_eq row5148Orientation.signs 8 12 0x7432324143213240423074a872a575a474a354a342a3a48374834083536280625342a43240316521 box5148_12_gram15_run24_eq (run_from_eq row5148Orientation.signs 8 4 0x7432324143213240423074a872a575a474a354a342a3a483 box5148_12_gram15_run32_eq (box5148_12_gram15_run40_eq)))))

def box5148_12_gram15 : Tree 12 := .close 44 0x7432324143213240423074a872a575a474a354a342a3a48374834083536280625342a43240316521432142305120a38787a342838263506251424031652143214230512042a883a7a38787a3a48350625142403143214230
private theorem box5148_12_gram15_checked : box5148_12_gram15.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box5148_12_gram15_run (by decide +kernel)

private def box5148_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram14_right.bind (run row5148Orientation.signs 8 0x743232414321423074a872a575a474a354a342a3a483748353625342a4324031652143214230512042a3a48342838243506240314321423042a8a483824351424031432142a8a43187a3a132))).map Grid.toRows)
private def box5148_12_gram16_run0 : Option (Grid 12) := box5148_12_gram16_run0Rows.map Grid.ofRows
private theorem box5148_12_gram16_run0_eq : (box5148_12_gram14_right.bind (run row5148Orientation.signs 8 0x743232414321423074a872a575a474a354a342a3a483748353625342a4324031652143214230512042a3a48342838243506240314321423042a8a483824351424031432142a8a43187a3a132)) = box5148_12_gram16_run0 := by decide +kernel

private def box5148_12_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram16_run0.bind (run row5148Orientation.signs 8 0x743232414321423074a872a575a474a354a342a3a483748353625342a4324031652143214230512042a3a48342838243506240314321423042a8a483))).map Grid.toRows)
private def box5148_12_gram16_run8 : Option (Grid 12) := box5148_12_gram16_run8Rows.map Grid.ofRows
private theorem box5148_12_gram16_run8_eq : (box5148_12_gram16_run0.bind (run row5148Orientation.signs 8 0x743232414321423074a872a575a474a354a342a3a483748353625342a4324031652143214230512042a3a48342838243506240314321423042a8a483)) = box5148_12_gram16_run8 := by decide +kernel

private def box5148_12_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram16_run8.bind (run row5148Orientation.signs 8 0x743232414321423074a872a575a474a354a342a3a483748353625342a4324031652143214230512042a3a483))).map Grid.toRows)
private def box5148_12_gram16_run16 : Option (Grid 12) := box5148_12_gram16_run16Rows.map Grid.ofRows
private theorem box5148_12_gram16_run16_eq : (box5148_12_gram16_run8.bind (run row5148Orientation.signs 8 0x743232414321423074a872a575a474a354a342a3a483748353625342a4324031652143214230512042a3a483)) = box5148_12_gram16_run16 := by decide +kernel

private def box5148_12_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram16_run16.bind (run row5148Orientation.signs 8 0x743232414321423074a872a575a474a354a342a3a483748353625342))).map Grid.toRows)
private def box5148_12_gram16_run24 : Option (Grid 12) := box5148_12_gram16_run24Rows.map Grid.ofRows
private theorem box5148_12_gram16_run24_eq : (box5148_12_gram16_run16.bind (run row5148Orientation.signs 8 0x743232414321423074a872a575a474a354a342a3a483748353625342)) = box5148_12_gram16_run24 := by decide +kernel

private def box5148_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram16_run24.bind (run row5148Orientation.signs 6 0x743232414321423074a872a5))).map Grid.toRows)
private def box5148_12_gram16_run32 : Option (Grid 12) := box5148_12_gram16_run32Rows.map Grid.ofRows
private theorem box5148_12_gram16_run32_eq : (box5148_12_gram16_run24.bind (run row5148Orientation.signs 6 0x743232414321423074a872a5)) = box5148_12_gram16_run32 := by decide +kernel

private theorem box5148_12_gram16_run : box5148_12_gram14_right.bind (run row5148Orientation.signs 38 0x743232414321423074a872a575a474a354a342a3a483748353625342a4324031652143214230512042a3a48342838243506240314321423042a8a483824351424031432142a8a43187a3a132) = box5148_12_gram16_run32 :=
  run_from_eq row5148Orientation.signs 8 30 0x743232414321423074a872a575a474a354a342a3a483748353625342a4324031652143214230512042a3a48342838243506240314321423042a8a483824351424031432142a8a43187a3a132 box5148_12_gram16_run0_eq (run_from_eq row5148Orientation.signs 8 22 0x743232414321423074a872a575a474a354a342a3a483748353625342a4324031652143214230512042a3a48342838243506240314321423042a8a483 box5148_12_gram16_run8_eq (run_from_eq row5148Orientation.signs 8 14 0x743232414321423074a872a575a474a354a342a3a483748353625342a4324031652143214230512042a3a483 box5148_12_gram16_run16_eq (run_from_eq row5148Orientation.signs 8 6 0x743232414321423074a872a575a474a354a342a3a483748353625342 box5148_12_gram16_run24_eq (box5148_12_gram16_run32_eq))))

def box5148_12_gram16 : Tree 12 := .close 38 0x743232414321423074a872a575a474a354a342a3a483748353625342a4324031652143214230512042a3a48342838243506240314321423042a8a483824351424031432142a8a43187a3a132
private theorem box5148_12_gram16_checked : box5148_12_gram16.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box5148_12_gram16_run (by decide +kernel)

def box5148_12_gram14 : Tree 12 := .split 35 0x82634031432142302130321042a882634031432142302130321042a88263603240314321423021304210321042a8826365a24031432121304210321042a82130321082632130 3 10 (-112005209142664) box5148_12_gram15 box5148_12_gram16
private theorem box5148_12_gram14_checked : box5148_12_gram14.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box5148_12_gram14_run box5148_12_gram14_left_eq box5148_12_gram14_right_eq box5148_12_gram15_checked box5148_12_gram16_checked

def box5148_12_gram10 : Tree 12 := .split 1 0xa162 2 3 (85844007664289) box5148_12_gram11 box5148_12_gram14
private theorem box5148_12_gram10_checked : box5148_12_gram10.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box5148_12_gram10_run box5148_12_gram10_left_eq box5148_12_gram10_right_eq box5148_12_gram11_checked box5148_12_gram14_checked

private def box5148_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram9_right.bind (run row5148Orientation.signs 1 0xa652))).map Grid.toRows)
private def box5148_12_gram17_run0 : Option (Grid 12) := box5148_12_gram17_run0Rows.map Grid.ofRows
private theorem box5148_12_gram17_run0_eq : (box5148_12_gram9_right.bind (run row5148Orientation.signs 1 0xa652)) = box5148_12_gram17_run0 := by decide +kernel

private theorem box5148_12_gram17_run : box5148_12_gram9_right.bind (run row5148Orientation.signs 1 0xa652) = box5148_12_gram17_run0 :=
  box5148_12_gram17_run0_eq

private def box5148_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram17_run0 0 0 2 3 (85844007664289) false).map Grid.toRows)
private def box5148_12_gram17_left : Option (Grid 12) := box5148_12_gram17_leftRows.map Grid.ofRows
private theorem box5148_12_gram17_left_eq : splitChild? row5148Orientation.signs box5148_12_gram17_run0 0 0 2 3 (85844007664289) false = box5148_12_gram17_left := by decide +kernel

private def box5148_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram17_run0 0 0 2 3 (85844007664289) true).map Grid.toRows)
private def box5148_12_gram17_right : Option (Grid 12) := box5148_12_gram17_rightRows.map Grid.ofRows
private theorem box5148_12_gram17_right_eq : splitChild? row5148Orientation.signs box5148_12_gram17_run0 0 0 2 3 (85844007664289) true = box5148_12_gram17_right := by decide +kernel

private def box5148_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram17_left.bind (run row5148Orientation.signs 8 0x3261213080626032326161302130826360323261613021306032))).map Grid.toRows)
private def box5148_12_gram18_run0 : Option (Grid 12) := box5148_12_gram18_run0Rows.map Grid.ofRows
private theorem box5148_12_gram18_run0_eq : (box5148_12_gram17_left.bind (run row5148Orientation.signs 8 0x3261213080626032326161302130826360323261613021306032)) = box5148_12_gram18_run0 := by decide +kernel

private def box5148_12_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram18_run0.bind (run row5148Orientation.signs 5 0x32612130806260323261))).map Grid.toRows)
private def box5148_12_gram18_run8 : Option (Grid 12) := box5148_12_gram18_run8Rows.map Grid.ofRows
private theorem box5148_12_gram18_run8_eq : (box5148_12_gram18_run0.bind (run row5148Orientation.signs 5 0x32612130806260323261)) = box5148_12_gram18_run8 := by decide +kernel

private theorem box5148_12_gram18_run : box5148_12_gram17_left.bind (run row5148Orientation.signs 13 0x3261213080626032326161302130826360323261613021306032) = box5148_12_gram18_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0x3261213080626032326161302130826360323261613021306032 box5148_12_gram18_run0_eq (box5148_12_gram18_run8_eq)

private def box5148_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram18_run8 0 0 3 10 (-112005209142664) false).map Grid.toRows)
private def box5148_12_gram18_left : Option (Grid 12) := box5148_12_gram18_leftRows.map Grid.ofRows
private theorem box5148_12_gram18_left_eq : splitChild? row5148Orientation.signs box5148_12_gram18_run8 0 0 3 10 (-112005209142664) false = box5148_12_gram18_left := by decide +kernel

private def box5148_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram18_run8 0 0 3 10 (-112005209142664) true).map Grid.toRows)
private def box5148_12_gram18_right : Option (Grid 12) := box5148_12_gram18_rightRows.map Grid.ofRows
private theorem box5148_12_gram18_right_eq : splitChild? row5148Orientation.signs box5148_12_gram18_run8 0 0 3 10 (-112005209142664) true = box5148_12_gram18_right := by decide +kernel

private def box5148_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram18_left.bind (run row5148Orientation.signs 8 0x853283503250853053a853a7a38787a375835083804353625062853240314321423053a7a3874283408365a240314321758087a3a683428385a280625062432142a8826383a7a38787a3a48365a2a632))).map Grid.toRows)
private def box5148_12_gram19_run0 : Option (Grid 12) := box5148_12_gram19_run0Rows.map Grid.ofRows
private theorem box5148_12_gram19_run0_eq : (box5148_12_gram18_left.bind (run row5148Orientation.signs 8 0x853283503250853053a853a7a38787a375835083804353625062853240314321423053a7a3874283408365a240314321758087a3a683428385a280625062432142a8826383a7a38787a3a48365a2a632)) = box5148_12_gram19_run0 := by decide +kernel

private def box5148_12_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram19_run0.bind (run row5148Orientation.signs 8 0x853283503250853053a853a7a38787a375835083804353625062853240314321423053a7a3874283408365a240314321758087a3a683428385a2806250624321))).map Grid.toRows)
private def box5148_12_gram19_run8 : Option (Grid 12) := box5148_12_gram19_run8Rows.map Grid.ofRows
private theorem box5148_12_gram19_run8_eq : (box5148_12_gram19_run0.bind (run row5148Orientation.signs 8 0x853283503250853053a853a7a38787a375835083804353625062853240314321423053a7a3874283408365a240314321758087a3a683428385a2806250624321)) = box5148_12_gram19_run8 := by decide +kernel

private def box5148_12_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram19_run8.bind (run row5148Orientation.signs 8 0x853283503250853053a853a7a38787a375835083804353625062853240314321423053a7a3874283408365a240314321))).map Grid.toRows)
private def box5148_12_gram19_run16 : Option (Grid 12) := box5148_12_gram19_run16Rows.map Grid.ofRows
private theorem box5148_12_gram19_run16_eq : (box5148_12_gram19_run8.bind (run row5148Orientation.signs 8 0x853283503250853053a853a7a38787a375835083804353625062853240314321423053a7a3874283408365a240314321)) = box5148_12_gram19_run16 := by decide +kernel

private def box5148_12_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram19_run16.bind (run row5148Orientation.signs 8 0x853283503250853053a853a7a38787a375835083804353625062853240314321))).map Grid.toRows)
private def box5148_12_gram19_run24 : Option (Grid 12) := box5148_12_gram19_run24Rows.map Grid.ofRows
private theorem box5148_12_gram19_run24_eq : (box5148_12_gram19_run16.bind (run row5148Orientation.signs 8 0x853283503250853053a853a7a38787a375835083804353625062853240314321)) = box5148_12_gram19_run24 := by decide +kernel

private def box5148_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram19_run24.bind (run row5148Orientation.signs 8 0x853283503250853053a853a7a38787a3))).map Grid.toRows)
private def box5148_12_gram19_run32 : Option (Grid 12) := box5148_12_gram19_run32Rows.map Grid.ofRows
private theorem box5148_12_gram19_run32_eq : (box5148_12_gram19_run24.bind (run row5148Orientation.signs 8 0x853283503250853053a853a7a38787a3)) = box5148_12_gram19_run32 := by decide +kernel

private theorem box5148_12_gram19_run : box5148_12_gram18_left.bind (run row5148Orientation.signs 40 0x853283503250853053a853a7a38787a375835083804353625062853240314321423053a7a3874283408365a240314321758087a3a683428385a280625062432142a8826383a7a38787a3a48365a2a632) = box5148_12_gram19_run32 :=
  run_from_eq row5148Orientation.signs 8 32 0x853283503250853053a853a7a38787a375835083804353625062853240314321423053a7a3874283408365a240314321758087a3a683428385a280625062432142a8826383a7a38787a3a48365a2a632 box5148_12_gram19_run0_eq (run_from_eq row5148Orientation.signs 8 24 0x853283503250853053a853a7a38787a375835083804353625062853240314321423053a7a3874283408365a240314321758087a3a683428385a2806250624321 box5148_12_gram19_run8_eq (run_from_eq row5148Orientation.signs 8 16 0x853283503250853053a853a7a38787a375835083804353625062853240314321423053a7a3874283408365a240314321 box5148_12_gram19_run16_eq (run_from_eq row5148Orientation.signs 8 8 0x853283503250853053a853a7a38787a375835083804353625062853240314321 box5148_12_gram19_run24_eq (box5148_12_gram19_run32_eq))))

def box5148_12_gram19 : Tree 12 := .close 40 0x853283503250853053a853a7a38787a375835083804353625062853240314321423053a7a3874283408365a240314321758087a3a683428385a280625062432142a8826383a7a38787a3a48365a2a632
private theorem box5148_12_gram19_checked : box5148_12_gram19.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box5148_12_gram19_run (by decide +kernel)

private def box5148_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram18_right.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_12_gram20_run0 : Option (Grid 12) := box5148_12_gram20_run0Rows.map Grid.ofRows
private theorem box5148_12_gram20_run0_eq : (box5148_12_gram18_right.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_12_gram20_run0 := by decide +kernel

private theorem box5148_12_gram20_run : box5148_12_gram18_right.bind (run row5148Orientation.signs 1 0x87a3) = box5148_12_gram20_run0 :=
  box5148_12_gram20_run0_eq

private def box5148_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram20_run0 0 0 2 10 (185840251373117) false).map Grid.toRows)
private def box5148_12_gram20_left : Option (Grid 12) := box5148_12_gram20_leftRows.map Grid.ofRows
private theorem box5148_12_gram20_left_eq : splitChild? row5148Orientation.signs box5148_12_gram20_run0 0 0 2 10 (185840251373117) false = box5148_12_gram20_left := by decide +kernel

private def box5148_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram20_run0 0 0 2 10 (185840251373117) true).map Grid.toRows)
private def box5148_12_gram20_right : Option (Grid 12) := box5148_12_gram20_rightRows.map Grid.ofRows
private theorem box5148_12_gram20_right_eq : splitChild? row5148Orientation.signs box5148_12_gram20_run0 0 0 2 10 (185840251373117) true = box5148_12_gram20_right := by decide +kernel

private def box5148_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram20_left.bind (run row5148Orientation.signs 8 0xa53232a553a253a775805362506285a265a2a632))).map Grid.toRows)
private def box5148_12_gram21_run0 : Option (Grid 12) := box5148_12_gram21_run0Rows.map Grid.ofRows
private theorem box5148_12_gram21_run0_eq : (box5148_12_gram20_left.bind (run row5148Orientation.signs 8 0xa53232a553a253a775805362506285a265a2a632)) = box5148_12_gram21_run0 := by decide +kernel

private def box5148_12_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram21_run0.bind (run row5148Orientation.signs 2 0xa53232a5))).map Grid.toRows)
private def box5148_12_gram21_run8 : Option (Grid 12) := box5148_12_gram21_run8Rows.map Grid.ofRows
private theorem box5148_12_gram21_run8_eq : (box5148_12_gram21_run0.bind (run row5148Orientation.signs 2 0xa53232a5)) = box5148_12_gram21_run8 := by decide +kernel

private theorem box5148_12_gram21_run : box5148_12_gram20_left.bind (run row5148Orientation.signs 10 0xa53232a553a253a775805362506285a265a2a632) = box5148_12_gram21_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0xa53232a553a253a775805362506285a265a2a632 box5148_12_gram21_run0_eq (box5148_12_gram21_run8_eq)

def box5148_12_gram21 : Tree 12 := .close 10 0xa53232a553a253a775805362506285a265a2a632
private theorem box5148_12_gram21_checked : box5148_12_gram21.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box5148_12_gram21_run (by decide +kernel)

private def box5148_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram20_right.bind (run row5148Orientation.signs 8 0x6152513265305320512053a7758350838062506285326532532053a785a37583506382535362653253a7758385a27580825385a28062825353a775805362506285a265a2a652a632))).map Grid.toRows)
private def box5148_12_gram22_run0 : Option (Grid 12) := box5148_12_gram22_run0Rows.map Grid.ofRows
private theorem box5148_12_gram22_run0_eq : (box5148_12_gram20_right.bind (run row5148Orientation.signs 8 0x6152513265305320512053a7758350838062506285326532532053a785a37583506382535362653253a7758385a27580825385a28062825353a775805362506285a265a2a652a632)) = box5148_12_gram22_run0 := by decide +kernel

private def box5148_12_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram22_run0.bind (run row5148Orientation.signs 8 0x6152513265305320512053a7758350838062506285326532532053a785a37583506382535362653253a7758385a27580825385a280628253))).map Grid.toRows)
private def box5148_12_gram22_run8 : Option (Grid 12) := box5148_12_gram22_run8Rows.map Grid.ofRows
private theorem box5148_12_gram22_run8_eq : (box5148_12_gram22_run0.bind (run row5148Orientation.signs 8 0x6152513265305320512053a7758350838062506285326532532053a785a37583506382535362653253a7758385a27580825385a280628253)) = box5148_12_gram22_run8 := by decide +kernel

private def box5148_12_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram22_run8.bind (run row5148Orientation.signs 8 0x6152513265305320512053a7758350838062506285326532532053a785a375835063825353626532))).map Grid.toRows)
private def box5148_12_gram22_run16 : Option (Grid 12) := box5148_12_gram22_run16Rows.map Grid.ofRows
private theorem box5148_12_gram22_run16_eq : (box5148_12_gram22_run8.bind (run row5148Orientation.signs 8 0x6152513265305320512053a7758350838062506285326532532053a785a375835063825353626532)) = box5148_12_gram22_run16 := by decide +kernel

private def box5148_12_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram22_run16.bind (run row5148Orientation.signs 8 0x6152513265305320512053a7758350838062506285326532))).map Grid.toRows)
private def box5148_12_gram22_run24 : Option (Grid 12) := box5148_12_gram22_run24Rows.map Grid.ofRows
private theorem box5148_12_gram22_run24_eq : (box5148_12_gram22_run16.bind (run row5148Orientation.signs 8 0x6152513265305320512053a7758350838062506285326532)) = box5148_12_gram22_run24 := by decide +kernel

private def box5148_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram22_run24.bind (run row5148Orientation.signs 4 0x6152513265305320))).map Grid.toRows)
private def box5148_12_gram22_run32 : Option (Grid 12) := box5148_12_gram22_run32Rows.map Grid.ofRows
private theorem box5148_12_gram22_run32_eq : (box5148_12_gram22_run24.bind (run row5148Orientation.signs 4 0x6152513265305320)) = box5148_12_gram22_run32 := by decide +kernel

private theorem box5148_12_gram22_run : box5148_12_gram20_right.bind (run row5148Orientation.signs 36 0x6152513265305320512053a7758350838062506285326532532053a785a37583506382535362653253a7758385a27580825385a28062825353a775805362506285a265a2a652a632) = box5148_12_gram22_run32 :=
  run_from_eq row5148Orientation.signs 8 28 0x6152513265305320512053a7758350838062506285326532532053a785a37583506382535362653253a7758385a27580825385a28062825353a775805362506285a265a2a652a632 box5148_12_gram22_run0_eq (run_from_eq row5148Orientation.signs 8 20 0x6152513265305320512053a7758350838062506285326532532053a785a37583506382535362653253a7758385a27580825385a280628253 box5148_12_gram22_run8_eq (run_from_eq row5148Orientation.signs 8 12 0x6152513265305320512053a7758350838062506285326532532053a785a375835063825353626532 box5148_12_gram22_run16_eq (run_from_eq row5148Orientation.signs 8 4 0x6152513265305320512053a7758350838062506285326532 box5148_12_gram22_run24_eq (box5148_12_gram22_run32_eq))))

def box5148_12_gram22 : Tree 12 := .close 36 0x6152513265305320512053a7758350838062506285326532532053a785a37583506382535362653253a7758385a27580825385a28062825353a775805362506285a265a2a652a632
private theorem box5148_12_gram22_checked : box5148_12_gram22.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box5148_12_gram22_run (by decide +kernel)

def box5148_12_gram20 : Tree 12 := .split 1 0x87a3 2 10 (185840251373117) box5148_12_gram21 box5148_12_gram22
private theorem box5148_12_gram20_checked : box5148_12_gram20.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box5148_12_gram20_run box5148_12_gram20_left_eq box5148_12_gram20_right_eq box5148_12_gram21_checked box5148_12_gram22_checked

def box5148_12_gram18 : Tree 12 := .split 13 0x3261213080626032326161302130826360323261613021306032 3 10 (-112005209142664) box5148_12_gram19 box5148_12_gram20
private theorem box5148_12_gram18_checked : box5148_12_gram18.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box5148_12_gram18_run box5148_12_gram18_left_eq box5148_12_gram18_right_eq box5148_12_gram19_checked box5148_12_gram20_checked

private def box5148_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram17_right.bind (run row5148Orientation.signs 8 0x6032321082632130321021303210213032102130))).map Grid.toRows)
private def box5148_12_gram23_run0 : Option (Grid 12) := box5148_12_gram23_run0Rows.map Grid.ofRows
private theorem box5148_12_gram23_run0_eq : (box5148_12_gram17_right.bind (run row5148Orientation.signs 8 0x6032321082632130321021303210213032102130)) = box5148_12_gram23_run0 := by decide +kernel

private def box5148_12_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram23_run0.bind (run row5148Orientation.signs 2 0x60323210))).map Grid.toRows)
private def box5148_12_gram23_run8 : Option (Grid 12) := box5148_12_gram23_run8Rows.map Grid.ofRows
private theorem box5148_12_gram23_run8_eq : (box5148_12_gram23_run0.bind (run row5148Orientation.signs 2 0x60323210)) = box5148_12_gram23_run8 := by decide +kernel

private theorem box5148_12_gram23_run : box5148_12_gram17_right.bind (run row5148Orientation.signs 10 0x6032321082632130321021303210213032102130) = box5148_12_gram23_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0x6032321082632130321021303210213032102130 box5148_12_gram23_run0_eq (box5148_12_gram23_run8_eq)

private def box5148_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram23_run8 0 0 3 10 (-112005209142664) false).map Grid.toRows)
private def box5148_12_gram23_left : Option (Grid 12) := box5148_12_gram23_leftRows.map Grid.ofRows
private theorem box5148_12_gram23_left_eq : splitChild? row5148Orientation.signs box5148_12_gram23_run8 0 0 3 10 (-112005209142664) false = box5148_12_gram23_left := by decide +kernel

private def box5148_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram23_run8 0 0 3 10 (-112005209142664) true).map Grid.toRows)
private def box5148_12_gram23_right : Option (Grid 12) := box5148_12_gram23_rightRows.map Grid.ofRows
private theorem box5148_12_gram23_right_eq : splitChild? row5148Orientation.signs box5148_12_gram23_run8 0 0 3 10 (-112005209142664) true = box5148_12_gram23_right := by decide +kernel

private def box5148_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram23_left.bind (run row5148Orientation.signs 8 0x8043806260525032403143218230423053a750a775834283a0837083804385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748342838043536250625142a032403143214230a38787a3428365a2806240314321423042a8826340314321421042a883a782a3a483))).map Grid.toRows)
private def box5148_12_gram24_run0 : Option (Grid 12) := box5148_12_gram24_run0Rows.map Grid.ofRows
private theorem box5148_12_gram24_run0_eq : (box5148_12_gram23_left.bind (run row5148Orientation.signs 8 0x8043806260525032403143218230423053a750a775834283a0837083804385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748342838043536250625142a032403143214230a38787a3428365a2806240314321423042a8826340314321421042a883a782a3a483)) = box5148_12_gram24_run0 := by decide +kernel

private def box5148_12_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram24_run0.bind (run row5148Orientation.signs 8 0x8043806260525032403143218230423053a750a775834283a0837083804385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748342838043536250625142a032403143214230a38787a3428365a2806240314321423042a8))).map Grid.toRows)
private def box5148_12_gram24_run8 : Option (Grid 12) := box5148_12_gram24_run8Rows.map Grid.ofRows
private theorem box5148_12_gram24_run8_eq : (box5148_12_gram24_run0.bind (run row5148Orientation.signs 8 0x8043806260525032403143218230423053a750a775834283a0837083804385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748342838043536250625142a032403143214230a38787a3428365a2806240314321423042a8)) = box5148_12_gram24_run8 := by decide +kernel

private def box5148_12_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram24_run8.bind (run row5148Orientation.signs 8 0x8043806260525032403143218230423053a750a775834283a0837083804385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748342838043536250625142a032403143214230a387))).map Grid.toRows)
private def box5148_12_gram24_run16 : Option (Grid 12) := box5148_12_gram24_run16Rows.map Grid.ofRows
private theorem box5148_12_gram24_run16_eq : (box5148_12_gram24_run8.bind (run row5148Orientation.signs 8 0x8043806260525032403143218230423053a750a775834283a0837083804385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748342838043536250625142a032403143214230a387)) = box5148_12_gram24_run16 := by decide +kernel

private def box5148_12_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram24_run16.bind (run row5148Orientation.signs 8 0x8043806260525032403143218230423053a750a775834283a0837083804385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748342838043))).map Grid.toRows)
private def box5148_12_gram24_run24 : Option (Grid 12) := box5148_12_gram24_run24Rows.map Grid.ofRows
private theorem box5148_12_gram24_run24_eq : (box5148_12_gram24_run16.bind (run row5148Orientation.signs 8 0x8043806260525032403143218230423053a750a775834283a0837083804385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748342838043)) = box5148_12_gram24_run24 := by decide +kernel

private def box5148_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram24_run24.bind (run row5148Orientation.signs 8 0x8043806260525032403143218230423053a750a775834283a0837083804385a28562536240316521432182304230512053a7a387))).map Grid.toRows)
private def box5148_12_gram24_run32 : Option (Grid 12) := box5148_12_gram24_run32Rows.map Grid.ofRows
private theorem box5148_12_gram24_run32_eq : (box5148_12_gram24_run24.bind (run row5148Orientation.signs 8 0x8043806260525032403143218230423053a750a775834283a0837083804385a28562536240316521432182304230512053a7a387)) = box5148_12_gram24_run32 := by decide +kernel

private def box5148_12_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram24_run32.bind (run row5148Orientation.signs 8 0x8043806260525032403143218230423053a750a775834283a0837083804385a285625362))).map Grid.toRows)
private def box5148_12_gram24_run40 : Option (Grid 12) := box5148_12_gram24_run40Rows.map Grid.ofRows
private theorem box5148_12_gram24_run40_eq : (box5148_12_gram24_run32.bind (run row5148Orientation.signs 8 0x8043806260525032403143218230423053a750a775834283a0837083804385a285625362)) = box5148_12_gram24_run40 := by decide +kernel

private def box5148_12_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram24_run40.bind (run row5148Orientation.signs 8 0x8043806260525032403143218230423053a750a7))).map Grid.toRows)
private def box5148_12_gram24_run48 : Option (Grid 12) := box5148_12_gram24_run48Rows.map Grid.ofRows
private theorem box5148_12_gram24_run48_eq : (box5148_12_gram24_run40.bind (run row5148Orientation.signs 8 0x8043806260525032403143218230423053a750a7)) = box5148_12_gram24_run48 := by decide +kernel

private def box5148_12_gram24_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram24_run48.bind (run row5148Orientation.signs 2 0x80438062))).map Grid.toRows)
private def box5148_12_gram24_run56 : Option (Grid 12) := box5148_12_gram24_run56Rows.map Grid.ofRows
private theorem box5148_12_gram24_run56_eq : (box5148_12_gram24_run48.bind (run row5148Orientation.signs 2 0x80438062)) = box5148_12_gram24_run56 := by decide +kernel

private theorem box5148_12_gram24_run : box5148_12_gram23_left.bind (run row5148Orientation.signs 58 0x8043806260525032403143218230423053a750a775834283a0837083804385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748342838043536250625142a032403143214230a38787a3428365a2806240314321423042a8826340314321421042a883a782a3a483) = box5148_12_gram24_run56 :=
  run_from_eq row5148Orientation.signs 8 50 0x8043806260525032403143218230423053a750a775834283a0837083804385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748342838043536250625142a032403143214230a38787a3428365a2806240314321423042a8826340314321421042a883a782a3a483 box5148_12_gram24_run0_eq (run_from_eq row5148Orientation.signs 8 42 0x8043806260525032403143218230423053a750a775834283a0837083804385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748342838043536250625142a032403143214230a38787a3428365a2806240314321423042a8 box5148_12_gram24_run8_eq (run_from_eq row5148Orientation.signs 8 34 0x8043806260525032403143218230423053a750a775834283a0837083804385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748342838043536250625142a032403143214230a387 box5148_12_gram24_run16_eq (run_from_eq row5148Orientation.signs 8 26 0x8043806260525032403143218230423053a750a775834283a0837083804385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748342838043 box5148_12_gram24_run24_eq (run_from_eq row5148Orientation.signs 8 18 0x8043806260525032403143218230423053a750a775834283a0837083804385a28562536240316521432182304230512053a7a387 box5148_12_gram24_run32_eq (run_from_eq row5148Orientation.signs 8 10 0x8043806260525032403143218230423053a750a775834283a0837083804385a285625362 box5148_12_gram24_run40_eq (run_from_eq row5148Orientation.signs 8 2 0x8043806260525032403143218230423053a750a7 box5148_12_gram24_run48_eq (box5148_12_gram24_run56_eq)))))))

def box5148_12_gram24 : Tree 12 := .close 58 0x8043806260525032403143218230423053a750a775834283a0837083804385a28562536240316521432182304230512053a7a38775a487a374a354a3a483748342838043536250625142a032403143214230a38787a3428365a2806240314321423042a8826340314321421042a883a782a3a483
private theorem box5148_12_gram24_checked : box5148_12_gram24.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box5148_12_gram24_run (by decide +kernel)

private def box5148_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram23_right.bind (run row5148Orientation.signs 2 0x87a372a3))).map Grid.toRows)
private def box5148_12_gram25_run0 : Option (Grid 12) := box5148_12_gram25_run0Rows.map Grid.ofRows
private theorem box5148_12_gram25_run0_eq : (box5148_12_gram23_right.bind (run row5148Orientation.signs 2 0x87a372a3)) = box5148_12_gram25_run0 := by decide +kernel

private theorem box5148_12_gram25_run : box5148_12_gram23_right.bind (run row5148Orientation.signs 2 0x87a372a3) = box5148_12_gram25_run0 :=
  box5148_12_gram25_run0_eq

private def box5148_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram25_run0 0 0 2 10 (185840251373117) false).map Grid.toRows)
private def box5148_12_gram25_left : Option (Grid 12) := box5148_12_gram25_leftRows.map Grid.ofRows
private theorem box5148_12_gram25_left_eq : splitChild? row5148Orientation.signs box5148_12_gram25_run0 0 0 2 10 (185840251373117) false = box5148_12_gram25_left := by decide +kernel

private def box5148_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram25_run0 0 0 2 10 (185840251373117) true).map Grid.toRows)
private def box5148_12_gram25_right : Option (Grid 12) := box5148_12_gram25_rightRows.map Grid.ofRows
private theorem box5148_12_gram25_right_eq : splitChild? row5148Orientation.signs box5148_12_gram25_run0 0 0 2 10 (185840251373117) true = box5148_12_gram25_right := by decide +kernel

private def box5148_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram25_left.bind (run row5148Orientation.signs 8 0x4031432142304031432142304031432142a8a4314210a13265a2a162a632))).map Grid.toRows)
private def box5148_12_gram26_run0 : Option (Grid 12) := box5148_12_gram26_run0Rows.map Grid.ofRows
private theorem box5148_12_gram26_run0_eq : (box5148_12_gram25_left.bind (run row5148Orientation.signs 8 0x4031432142304031432142304031432142a8a4314210a13265a2a162a632)) = box5148_12_gram26_run0 := by decide +kernel

private def box5148_12_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram26_run0.bind (run row5148Orientation.signs 7 0x4031432142304031432142304031))).map Grid.toRows)
private def box5148_12_gram26_run8 : Option (Grid 12) := box5148_12_gram26_run8Rows.map Grid.ofRows
private theorem box5148_12_gram26_run8_eq : (box5148_12_gram26_run0.bind (run row5148Orientation.signs 7 0x4031432142304031432142304031)) = box5148_12_gram26_run8 := by decide +kernel

private theorem box5148_12_gram26_run : box5148_12_gram25_left.bind (run row5148Orientation.signs 15 0x4031432142304031432142304031432142a8a4314210a13265a2a162a632) = box5148_12_gram26_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0x4031432142304031432142304031432142a8a4314210a13265a2a162a632 box5148_12_gram26_run0_eq (box5148_12_gram26_run8_eq)

private def box5148_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram26_run8 0 0 3 10 (-98993844978408) false).map Grid.toRows)
private def box5148_12_gram26_left : Option (Grid 12) := box5148_12_gram26_leftRows.map Grid.ofRows
private theorem box5148_12_gram26_left_eq : splitChild? row5148Orientation.signs box5148_12_gram26_run8 0 0 3 10 (-98993844978408) false = box5148_12_gram26_left := by decide +kernel

private def box5148_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram26_run8 0 0 3 10 (-98993844978408) true).map Grid.toRows)
private def box5148_12_gram26_right : Option (Grid 12) := box5148_12_gram26_rightRows.map Grid.ofRows
private theorem box5148_12_gram26_right_eq : splitChild? row5148Orientation.signs box5148_12_gram26_run8 0 0 3 10 (-98993844978408) true = box5148_12_gram26_right := by decide +kernel

private def box5148_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram26_left.bind (run row5148Orientation.signs 8 0x21636152513253a7758385a2536251426521512042a853a7a4838243514243217580423042a8807487a374a3a4837483824385a280625062a4314031432142a883a782a3a48365a2a632a132))).map Grid.toRows)
private def box5148_12_gram27_run0 : Option (Grid 12) := box5148_12_gram27_run0Rows.map Grid.ofRows
private theorem box5148_12_gram27_run0_eq : (box5148_12_gram26_left.bind (run row5148Orientation.signs 8 0x21636152513253a7758385a2536251426521512042a853a7a4838243514243217580423042a8807487a374a3a4837483824385a280625062a4314031432142a883a782a3a48365a2a632a132)) = box5148_12_gram27_run0 := by decide +kernel

private def box5148_12_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram27_run0.bind (run row5148Orientation.signs 8 0x21636152513253a7758385a2536251426521512042a853a7a4838243514243217580423042a8807487a374a3a4837483824385a280625062a4314031))).map Grid.toRows)
private def box5148_12_gram27_run8 : Option (Grid 12) := box5148_12_gram27_run8Rows.map Grid.ofRows
private theorem box5148_12_gram27_run8_eq : (box5148_12_gram27_run0.bind (run row5148Orientation.signs 8 0x21636152513253a7758385a2536251426521512042a853a7a4838243514243217580423042a8807487a374a3a4837483824385a280625062a4314031)) = box5148_12_gram27_run8 := by decide +kernel

private def box5148_12_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram27_run8.bind (run row5148Orientation.signs 8 0x21636152513253a7758385a2536251426521512042a853a7a4838243514243217580423042a8807487a374a3))).map Grid.toRows)
private def box5148_12_gram27_run16 : Option (Grid 12) := box5148_12_gram27_run16Rows.map Grid.ofRows
private theorem box5148_12_gram27_run16_eq : (box5148_12_gram27_run8.bind (run row5148Orientation.signs 8 0x21636152513253a7758385a2536251426521512042a853a7a4838243514243217580423042a8807487a374a3)) = box5148_12_gram27_run16 := by decide +kernel

private def box5148_12_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram27_run16.bind (run row5148Orientation.signs 8 0x21636152513253a7758385a2536251426521512042a853a7a4838243))).map Grid.toRows)
private def box5148_12_gram27_run24 : Option (Grid 12) := box5148_12_gram27_run24Rows.map Grid.ofRows
private theorem box5148_12_gram27_run24_eq : (box5148_12_gram27_run16.bind (run row5148Orientation.signs 8 0x21636152513253a7758385a2536251426521512042a853a7a4838243)) = box5148_12_gram27_run24 := by decide +kernel

private def box5148_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram27_run24.bind (run row5148Orientation.signs 6 0x21636152513253a7758385a2))).map Grid.toRows)
private def box5148_12_gram27_run32 : Option (Grid 12) := box5148_12_gram27_run32Rows.map Grid.ofRows
private theorem box5148_12_gram27_run32_eq : (box5148_12_gram27_run24.bind (run row5148Orientation.signs 6 0x21636152513253a7758385a2)) = box5148_12_gram27_run32 := by decide +kernel

private theorem box5148_12_gram27_run : box5148_12_gram26_left.bind (run row5148Orientation.signs 38 0x21636152513253a7758385a2536251426521512042a853a7a4838243514243217580423042a8807487a374a3a4837483824385a280625062a4314031432142a883a782a3a48365a2a632a132) = box5148_12_gram27_run32 :=
  run_from_eq row5148Orientation.signs 8 30 0x21636152513253a7758385a2536251426521512042a853a7a4838243514243217580423042a8807487a374a3a4837483824385a280625062a4314031432142a883a782a3a48365a2a632a132 box5148_12_gram27_run0_eq (run_from_eq row5148Orientation.signs 8 22 0x21636152513253a7758385a2536251426521512042a853a7a4838243514243217580423042a8807487a374a3a4837483824385a280625062a4314031 box5148_12_gram27_run8_eq (run_from_eq row5148Orientation.signs 8 14 0x21636152513253a7758385a2536251426521512042a853a7a4838243514243217580423042a8807487a374a3 box5148_12_gram27_run16_eq (run_from_eq row5148Orientation.signs 8 6 0x21636152513253a7758385a2536251426521512042a853a7a4838243 box5148_12_gram27_run24_eq (box5148_12_gram27_run32_eq))))

def box5148_12_gram27 : Tree 12 := .close 38 0x21636152513253a7758385a2536251426521512042a853a7a4838243514243217580423042a8807487a374a3a4837483824385a280625062a4314031432142a883a782a3a48365a2a632a132
private theorem box5148_12_gram27_checked : box5148_12_gram27.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box5148_12_gram27_run (by decide +kernel)

private def box5148_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram26_right.bind (run row5148Orientation.signs 8 0x50323241213053a732a750a772a542a3a4837543a043506253424261652164214321423064a874a354a372a342a3a4837483a43174317231a0314031432142a853a771a351a3a48353a253625142a632a132a43143214230))).map Grid.toRows)
private def box5148_12_gram28_run0 : Option (Grid 12) := box5148_12_gram28_run0Rows.map Grid.ofRows
private theorem box5148_12_gram28_run0_eq : (box5148_12_gram26_right.bind (run row5148Orientation.signs 8 0x50323241213053a732a750a772a542a3a4837543a043506253424261652164214321423064a874a354a372a342a3a4837483a43174317231a0314031432142a853a771a351a3a48353a253625142a632a132a43143214230)) = box5148_12_gram28_run0 := by decide +kernel

private def box5148_12_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram28_run0.bind (run row5148Orientation.signs 8 0x50323241213053a732a750a772a542a3a4837543a043506253424261652164214321423064a874a354a372a342a3a4837483a43174317231a0314031432142a853a771a351a3a483))).map Grid.toRows)
private def box5148_12_gram28_run8 : Option (Grid 12) := box5148_12_gram28_run8Rows.map Grid.ofRows
private theorem box5148_12_gram28_run8_eq : (box5148_12_gram28_run0.bind (run row5148Orientation.signs 8 0x50323241213053a732a750a772a542a3a4837543a043506253424261652164214321423064a874a354a372a342a3a4837483a43174317231a0314031432142a853a771a351a3a483)) = box5148_12_gram28_run8 := by decide +kernel

private def box5148_12_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram28_run8.bind (run row5148Orientation.signs 8 0x50323241213053a732a750a772a542a3a4837543a043506253424261652164214321423064a874a354a372a342a3a4837483a43174317231))).map Grid.toRows)
private def box5148_12_gram28_run16 : Option (Grid 12) := box5148_12_gram28_run16Rows.map Grid.ofRows
private theorem box5148_12_gram28_run16_eq : (box5148_12_gram28_run8.bind (run row5148Orientation.signs 8 0x50323241213053a732a750a772a542a3a4837543a043506253424261652164214321423064a874a354a372a342a3a4837483a43174317231)) = box5148_12_gram28_run16 := by decide +kernel

private def box5148_12_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram28_run16.bind (run row5148Orientation.signs 8 0x50323241213053a732a750a772a542a3a4837543a043506253424261652164214321423064a874a3))).map Grid.toRows)
private def box5148_12_gram28_run24 : Option (Grid 12) := box5148_12_gram28_run24Rows.map Grid.ofRows
private theorem box5148_12_gram28_run24_eq : (box5148_12_gram28_run16.bind (run row5148Orientation.signs 8 0x50323241213053a732a750a772a542a3a4837543a043506253424261652164214321423064a874a3)) = box5148_12_gram28_run24 := by decide +kernel

private def box5148_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram28_run24.bind (run row5148Orientation.signs 8 0x50323241213053a732a750a772a542a3a4837543a0435062))).map Grid.toRows)
private def box5148_12_gram28_run32 : Option (Grid 12) := box5148_12_gram28_run32Rows.map Grid.ofRows
private theorem box5148_12_gram28_run32_eq : (box5148_12_gram28_run24.bind (run row5148Orientation.signs 8 0x50323241213053a732a750a772a542a3a4837543a0435062)) = box5148_12_gram28_run32 := by decide +kernel

private def box5148_12_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram28_run32.bind (run row5148Orientation.signs 4 0x50323241213053a7))).map Grid.toRows)
private def box5148_12_gram28_run40 : Option (Grid 12) := box5148_12_gram28_run40Rows.map Grid.ofRows
private theorem box5148_12_gram28_run40_eq : (box5148_12_gram28_run32.bind (run row5148Orientation.signs 4 0x50323241213053a7)) = box5148_12_gram28_run40 := by decide +kernel

private theorem box5148_12_gram28_run : box5148_12_gram26_right.bind (run row5148Orientation.signs 44 0x50323241213053a732a750a772a542a3a4837543a043506253424261652164214321423064a874a354a372a342a3a4837483a43174317231a0314031432142a853a771a351a3a48353a253625142a632a132a43143214230) = box5148_12_gram28_run40 :=
  run_from_eq row5148Orientation.signs 8 36 0x50323241213053a732a750a772a542a3a4837543a043506253424261652164214321423064a874a354a372a342a3a4837483a43174317231a0314031432142a853a771a351a3a48353a253625142a632a132a43143214230 box5148_12_gram28_run0_eq (run_from_eq row5148Orientation.signs 8 28 0x50323241213053a732a750a772a542a3a4837543a043506253424261652164214321423064a874a354a372a342a3a4837483a43174317231a0314031432142a853a771a351a3a483 box5148_12_gram28_run8_eq (run_from_eq row5148Orientation.signs 8 20 0x50323241213053a732a750a772a542a3a4837543a043506253424261652164214321423064a874a354a372a342a3a4837483a43174317231 box5148_12_gram28_run16_eq (run_from_eq row5148Orientation.signs 8 12 0x50323241213053a732a750a772a542a3a4837543a043506253424261652164214321423064a874a3 box5148_12_gram28_run24_eq (run_from_eq row5148Orientation.signs 8 4 0x50323241213053a732a750a772a542a3a4837543a0435062 box5148_12_gram28_run32_eq (box5148_12_gram28_run40_eq)))))

def box5148_12_gram28 : Tree 12 := .close 44 0x50323241213053a732a750a772a542a3a4837543a043506253424261652164214321423064a874a354a372a342a3a4837483a43174317231a0314031432142a853a771a351a3a48353a253625142a632a132a43143214230
private theorem box5148_12_gram28_checked : box5148_12_gram28.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box5148_12_gram28_run (by decide +kernel)

def box5148_12_gram26 : Tree 12 := .split 15 0x4031432142304031432142304031432142a8a4314210a13265a2a162a632 3 10 (-98993844978408) box5148_12_gram27 box5148_12_gram28
private theorem box5148_12_gram26_checked : box5148_12_gram26.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box5148_12_gram26_run box5148_12_gram26_left_eq box5148_12_gram26_right_eq box5148_12_gram27_checked box5148_12_gram28_checked

private def box5148_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram25_right.bind (run row5148Orientation.signs 8 0x53a7758085a253628062506282a365a2a652a632))).map Grid.toRows)
private def box5148_12_gram29_run0 : Option (Grid 12) := box5148_12_gram29_run0Rows.map Grid.ofRows
private theorem box5148_12_gram29_run0_eq : (box5148_12_gram25_right.bind (run row5148Orientation.signs 8 0x53a7758085a253628062506282a365a2a652a632)) = box5148_12_gram29_run0 := by decide +kernel

private def box5148_12_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram29_run0.bind (run row5148Orientation.signs 2 0x53a77580))).map Grid.toRows)
private def box5148_12_gram29_run8 : Option (Grid 12) := box5148_12_gram29_run8Rows.map Grid.ofRows
private theorem box5148_12_gram29_run8_eq : (box5148_12_gram29_run0.bind (run row5148Orientation.signs 2 0x53a77580)) = box5148_12_gram29_run8 := by decide +kernel

private theorem box5148_12_gram29_run : box5148_12_gram25_right.bind (run row5148Orientation.signs 10 0x53a7758085a253628062506282a365a2a652a632) = box5148_12_gram29_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0x53a7758085a253628062506282a365a2a652a632 box5148_12_gram29_run0_eq (box5148_12_gram29_run8_eq)

private def box5148_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram29_run8 0 0 3 10 (-98993844978408) false).map Grid.toRows)
private def box5148_12_gram29_left : Option (Grid 12) := box5148_12_gram29_leftRows.map Grid.ofRows
private theorem box5148_12_gram29_left_eq : splitChild? row5148Orientation.signs box5148_12_gram29_run8 0 0 3 10 (-98993844978408) false = box5148_12_gram29_left := by decide +kernel

private def box5148_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram29_run8 0 0 3 10 (-98993844978408) true).map Grid.toRows)
private def box5148_12_gram29_right : Option (Grid 12) := box5148_12_gram29_rightRows.map Grid.ofRows
private theorem box5148_12_gram29_right_eq : splitChild? row5148Orientation.signs box5148_12_gram29_run8 0 0 3 10 (-98993844978408) true = box5148_12_gram29_right := by decide +kernel

private def box5148_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram29_left.bind (run row5148Orientation.signs 8 0x3062605250323250532053a775a3506350626532532053a77583506385a2536283a753a787a385a382a365a2a632))).map Grid.toRows)
private def box5148_12_gram30_run0 : Option (Grid 12) := box5148_12_gram30_run0Rows.map Grid.ofRows
private theorem box5148_12_gram30_run0_eq : (box5148_12_gram29_left.bind (run row5148Orientation.signs 8 0x3062605250323250532053a775a3506350626532532053a77583506385a2536283a753a787a385a382a365a2a632)) = box5148_12_gram30_run0 := by decide +kernel

private def box5148_12_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram30_run0.bind (run row5148Orientation.signs 8 0x3062605250323250532053a775a3506350626532532053a77583506385a2))).map Grid.toRows)
private def box5148_12_gram30_run8 : Option (Grid 12) := box5148_12_gram30_run8Rows.map Grid.ofRows
private theorem box5148_12_gram30_run8_eq : (box5148_12_gram30_run0.bind (run row5148Orientation.signs 8 0x3062605250323250532053a775a3506350626532532053a77583506385a2)) = box5148_12_gram30_run8 := by decide +kernel

private def box5148_12_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram30_run8.bind (run row5148Orientation.signs 7 0x3062605250323250532053a775a3))).map Grid.toRows)
private def box5148_12_gram30_run16 : Option (Grid 12) := box5148_12_gram30_run16Rows.map Grid.ofRows
private theorem box5148_12_gram30_run16_eq : (box5148_12_gram30_run8.bind (run row5148Orientation.signs 7 0x3062605250323250532053a775a3)) = box5148_12_gram30_run16 := by decide +kernel

private theorem box5148_12_gram30_run : box5148_12_gram29_left.bind (run row5148Orientation.signs 23 0x3062605250323250532053a775a3506350626532532053a77583506385a2536283a753a787a385a382a365a2a632) = box5148_12_gram30_run16 :=
  run_from_eq row5148Orientation.signs 8 15 0x3062605250323250532053a775a3506350626532532053a77583506385a2536283a753a787a385a382a365a2a632 box5148_12_gram30_run0_eq (run_from_eq row5148Orientation.signs 8 7 0x3062605250323250532053a775a3506350626532532053a77583506385a2 box5148_12_gram30_run8_eq (box5148_12_gram30_run16_eq))

def box5148_12_gram30 : Tree 12 := .close 23 0x3062605250323250532053a775a3506350626532532053a77583506385a2536283a753a787a385a382a365a2a632
private theorem box5148_12_gram30_checked : box5148_12_gram30.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box5148_12_gram30_run (by decide +kernel)

private def box5148_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram29_right.bind (run row5148Orientation.signs 8 0x2053506265325032532053a775a375835063536250626532532053a7758350635362653253a787a3))).map Grid.toRows)
private def box5148_12_gram31_run0 : Option (Grid 12) := box5148_12_gram31_run0Rows.map Grid.ofRows
private theorem box5148_12_gram31_run0_eq : (box5148_12_gram29_right.bind (run row5148Orientation.signs 8 0x2053506265325032532053a775a375835063536250626532532053a7758350635362653253a787a3)) = box5148_12_gram31_run0 := by decide +kernel

private def box5148_12_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram31_run0.bind (run row5148Orientation.signs 8 0x2053506265325032532053a775a375835063536250626532))).map Grid.toRows)
private def box5148_12_gram31_run8 : Option (Grid 12) := box5148_12_gram31_run8Rows.map Grid.ofRows
private theorem box5148_12_gram31_run8_eq : (box5148_12_gram31_run0.bind (run row5148Orientation.signs 8 0x2053506265325032532053a775a375835063536250626532)) = box5148_12_gram31_run8 := by decide +kernel

private def box5148_12_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram31_run8.bind (run row5148Orientation.signs 4 0x2053506265325032))).map Grid.toRows)
private def box5148_12_gram31_run16 : Option (Grid 12) := box5148_12_gram31_run16Rows.map Grid.ofRows
private theorem box5148_12_gram31_run16_eq : (box5148_12_gram31_run8.bind (run row5148Orientation.signs 4 0x2053506265325032)) = box5148_12_gram31_run16 := by decide +kernel

private theorem box5148_12_gram31_run : box5148_12_gram29_right.bind (run row5148Orientation.signs 20 0x2053506265325032532053a775a375835063536250626532532053a7758350635362653253a787a3) = box5148_12_gram31_run16 :=
  run_from_eq row5148Orientation.signs 8 12 0x2053506265325032532053a775a375835063536250626532532053a7758350635362653253a787a3 box5148_12_gram31_run0_eq (run_from_eq row5148Orientation.signs 8 4 0x2053506265325032532053a775a375835063536250626532 box5148_12_gram31_run8_eq (box5148_12_gram31_run16_eq))

def box5148_12_gram31 : Tree 12 := .close 20 0x2053506265325032532053a775a375835063536250626532532053a7758350635362653253a787a3
private theorem box5148_12_gram31_checked : box5148_12_gram31.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box5148_12_gram31_run (by decide +kernel)

def box5148_12_gram29 : Tree 12 := .split 10 0x53a7758085a253628062506282a365a2a652a632 3 10 (-98993844978408) box5148_12_gram30 box5148_12_gram31
private theorem box5148_12_gram29_checked : box5148_12_gram29.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box5148_12_gram29_run box5148_12_gram29_left_eq box5148_12_gram29_right_eq box5148_12_gram30_checked box5148_12_gram31_checked

def box5148_12_gram25 : Tree 12 := .split 2 0x87a372a3 2 10 (185840251373117) box5148_12_gram26 box5148_12_gram29
private theorem box5148_12_gram25_checked : box5148_12_gram25.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box5148_12_gram25_run box5148_12_gram25_left_eq box5148_12_gram25_right_eq box5148_12_gram26_checked box5148_12_gram29_checked

def box5148_12_gram23 : Tree 12 := .split 10 0x6032321082632130321021303210213032102130 3 10 (-112005209142664) box5148_12_gram24 box5148_12_gram25
private theorem box5148_12_gram23_checked : box5148_12_gram23.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box5148_12_gram23_run box5148_12_gram23_left_eq box5148_12_gram23_right_eq box5148_12_gram24_checked box5148_12_gram25_checked

def box5148_12_gram17 : Tree 12 := .split 1 0xa652 2 3 (85844007664289) box5148_12_gram18 box5148_12_gram23
private theorem box5148_12_gram17_checked : box5148_12_gram17.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box5148_12_gram17_run box5148_12_gram17_left_eq box5148_12_gram17_right_eq box5148_12_gram18_checked box5148_12_gram23_checked

def box5148_12_gram9 : Tree 12 := .split 7 0xa38787a3a683a38787a3a387a483 2 10 (163089952817594) box5148_12_gram10 box5148_12_gram17
private theorem box5148_12_gram9_checked : box5148_12_gram9.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box5148_12_gram9_run box5148_12_gram9_left_eq box5148_12_gram9_right_eq box5148_12_gram10_checked box5148_12_gram17_checked

private def box5148_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073))).map Grid.toRows)
private def box5148_12_gram32_run0 : Option (Grid 12) := box5148_12_gram32_run0Rows.map Grid.ofRows
private theorem box5148_12_gram32_run0_eq : (box5148_12_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073)) = box5148_12_gram32_run0 := by decide +kernel

private theorem box5148_12_gram32_run : box5148_12_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073) = box5148_12_gram32_run0 :=
  box5148_12_gram32_run0_eq

private def box5148_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram32_run0 0 0 2 10 (163089952817594) false).map Grid.toRows)
private def box5148_12_gram32_left : Option (Grid 12) := box5148_12_gram32_leftRows.map Grid.ofRows
private theorem box5148_12_gram32_left_eq : splitChild? row5148Orientation.signs box5148_12_gram32_run0 0 0 2 10 (163089952817594) false = box5148_12_gram32_left := by decide +kernel

private def box5148_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram32_run0 0 0 2 10 (163089952817594) true).map Grid.toRows)
private def box5148_12_gram32_right : Option (Grid 12) := box5148_12_gram32_rightRows.map Grid.ofRows
private theorem box5148_12_gram32_right_eq : splitChild? row5148Orientation.signs box5148_12_gram32_run0 0 0 2 10 (163089952817594) true = box5148_12_gram32_right := by decide +kernel

private def box5148_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram32_left.bind (run row5148Orientation.signs 3 0x71a3a162a6b2))).map Grid.toRows)
private def box5148_12_gram33_run0 : Option (Grid 12) := box5148_12_gram33_run0Rows.map Grid.ofRows
private theorem box5148_12_gram33_run0_eq : (box5148_12_gram32_left.bind (run row5148Orientation.signs 3 0x71a3a162a6b2)) = box5148_12_gram33_run0 := by decide +kernel

private theorem box5148_12_gram33_run : box5148_12_gram32_left.bind (run row5148Orientation.signs 3 0x71a3a162a6b2) = box5148_12_gram33_run0 :=
  box5148_12_gram33_run0_eq

private def box5148_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram33_run0 0 0 2 3 (85844007664289) false).map Grid.toRows)
private def box5148_12_gram33_left : Option (Grid 12) := box5148_12_gram33_leftRows.map Grid.ofRows
private theorem box5148_12_gram33_left_eq : splitChild? row5148Orientation.signs box5148_12_gram33_run0 0 0 2 3 (85844007664289) false = box5148_12_gram33_left := by decide +kernel

private def box5148_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram33_run0 0 0 2 3 (85844007664289) true).map Grid.toRows)
private def box5148_12_gram33_right : Option (Grid 12) := box5148_12_gram33_rightRows.map Grid.ofRows
private theorem box5148_12_gram33_right_eq : splitChild? row5148Orientation.signs box5148_12_gram33_run0 0 0 2 3 (85844007664289) true = box5148_12_gram33_right := by decide +kernel

private def box5148_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram33_left.bind (run row5148Orientation.signs 8 0xb0a7b0a6b063b362a062a6b1a6306130a0b7ba86b1a3b063a062ba32b832b132a13260323261b17382632163a6b2b362ba32))).map Grid.toRows)
private def box5148_12_gram34_run0 : Option (Grid 12) := box5148_12_gram34_run0Rows.map Grid.ofRows
private theorem box5148_12_gram34_run0_eq : (box5148_12_gram33_left.bind (run row5148Orientation.signs 8 0xb0a7b0a6b063b362a062a6b1a6306130a0b7ba86b1a3b063a062ba32b832b132a13260323261b17382632163a6b2b362ba32)) = box5148_12_gram34_run0 := by decide +kernel

private def box5148_12_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram34_run0.bind (run row5148Orientation.signs 8 0xb0a7b0a6b063b362a062a6b1a6306130a0b7ba86b1a3b063a062ba32b832b132a132))).map Grid.toRows)
private def box5148_12_gram34_run8 : Option (Grid 12) := box5148_12_gram34_run8Rows.map Grid.ofRows
private theorem box5148_12_gram34_run8_eq : (box5148_12_gram34_run0.bind (run row5148Orientation.signs 8 0xb0a7b0a6b063b362a062a6b1a6306130a0b7ba86b1a3b063a062ba32b832b132a132)) = box5148_12_gram34_run8 := by decide +kernel

private def box5148_12_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram34_run8.bind (run row5148Orientation.signs 8 0xb0a7b0a6b063b362a062a6b1a6306130a0b7))).map Grid.toRows)
private def box5148_12_gram34_run16 : Option (Grid 12) := box5148_12_gram34_run16Rows.map Grid.ofRows
private theorem box5148_12_gram34_run16_eq : (box5148_12_gram34_run8.bind (run row5148Orientation.signs 8 0xb0a7b0a6b063b362a062a6b1a6306130a0b7)) = box5148_12_gram34_run16 := by decide +kernel

private def box5148_12_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram34_run16.bind (run row5148Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box5148_12_gram34_run24 : Option (Grid 12) := box5148_12_gram34_run24Rows.map Grid.ofRows
private theorem box5148_12_gram34_run24_eq : (box5148_12_gram34_run16.bind (run row5148Orientation.signs 1 0xb0a7)) = box5148_12_gram34_run24 := by decide +kernel

private theorem box5148_12_gram34_run : box5148_12_gram33_left.bind (run row5148Orientation.signs 25 0xb0a7b0a6b063b362a062a6b1a6306130a0b7ba86b1a3b063a062ba32b832b132a13260323261b17382632163a6b2b362ba32) = box5148_12_gram34_run24 :=
  run_from_eq row5148Orientation.signs 8 17 0xb0a7b0a6b063b362a062a6b1a6306130a0b7ba86b1a3b063a062ba32b832b132a13260323261b17382632163a6b2b362ba32 box5148_12_gram34_run0_eq (run_from_eq row5148Orientation.signs 8 9 0xb0a7b0a6b063b362a062a6b1a6306130a0b7ba86b1a3b063a062ba32b832b132a132 box5148_12_gram34_run8_eq (run_from_eq row5148Orientation.signs 8 1 0xb0a7b0a6b063b362a062a6b1a6306130a0b7 box5148_12_gram34_run16_eq (box5148_12_gram34_run24_eq)))

def box5148_12_gram34 : Tree 12 := .close 25 0xb0a7b0a6b063b362a062a6b1a6306130a0b7ba86b1a3b063a062ba32b832b132a13260323261b17382632163a6b2b362ba32
private theorem box5148_12_gram34_checked : box5148_12_gram34.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box5148_12_gram34_run (by decide +kernel)

private def box5148_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram33_right.bind (run row5148Orientation.signs 8 0x42a3a483a4324321423042a8a483403143214230421042a8a4314031432121304210321042a88263a132a43121303210a1322130))).map Grid.toRows)
private def box5148_12_gram35_run0 : Option (Grid 12) := box5148_12_gram35_run0Rows.map Grid.ofRows
private theorem box5148_12_gram35_run0_eq : (box5148_12_gram33_right.bind (run row5148Orientation.signs 8 0x42a3a483a4324321423042a8a483403143214230421042a8a4314031432121304210321042a88263a132a43121303210a1322130)) = box5148_12_gram35_run0 := by decide +kernel

private def box5148_12_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram35_run0.bind (run row5148Orientation.signs 8 0x42a3a483a4324321423042a8a483403143214230421042a8a43140314321213042103210))).map Grid.toRows)
private def box5148_12_gram35_run8 : Option (Grid 12) := box5148_12_gram35_run8Rows.map Grid.ofRows
private theorem box5148_12_gram35_run8_eq : (box5148_12_gram35_run0.bind (run row5148Orientation.signs 8 0x42a3a483a4324321423042a8a483403143214230421042a8a43140314321213042103210)) = box5148_12_gram35_run8 := by decide +kernel

private def box5148_12_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram35_run8.bind (run row5148Orientation.signs 8 0x42a3a483a4324321423042a8a483403143214230))).map Grid.toRows)
private def box5148_12_gram35_run16 : Option (Grid 12) := box5148_12_gram35_run16Rows.map Grid.ofRows
private theorem box5148_12_gram35_run16_eq : (box5148_12_gram35_run8.bind (run row5148Orientation.signs 8 0x42a3a483a4324321423042a8a483403143214230)) = box5148_12_gram35_run16 := by decide +kernel

private def box5148_12_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram35_run16.bind (run row5148Orientation.signs 2 0x42a3a483))).map Grid.toRows)
private def box5148_12_gram35_run24 : Option (Grid 12) := box5148_12_gram35_run24Rows.map Grid.ofRows
private theorem box5148_12_gram35_run24_eq : (box5148_12_gram35_run16.bind (run row5148Orientation.signs 2 0x42a3a483)) = box5148_12_gram35_run24 := by decide +kernel

private theorem box5148_12_gram35_run : box5148_12_gram33_right.bind (run row5148Orientation.signs 26 0x42a3a483a4324321423042a8a483403143214230421042a8a4314031432121304210321042a88263a132a43121303210a1322130) = box5148_12_gram35_run24 :=
  run_from_eq row5148Orientation.signs 8 18 0x42a3a483a4324321423042a8a483403143214230421042a8a4314031432121304210321042a88263a132a43121303210a1322130 box5148_12_gram35_run0_eq (run_from_eq row5148Orientation.signs 8 10 0x42a3a483a4324321423042a8a483403143214230421042a8a43140314321213042103210 box5148_12_gram35_run8_eq (run_from_eq row5148Orientation.signs 8 2 0x42a3a483a4324321423042a8a483403143214230 box5148_12_gram35_run16_eq (box5148_12_gram35_run24_eq)))

def box5148_12_gram35 : Tree 12 := .close 26 0x42a3a483a4324321423042a8a483403143214230421042a8a4314031432121304210321042a88263a132a43121303210a1322130
private theorem box5148_12_gram35_checked : box5148_12_gram35.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box5148_12_gram35_run (by decide +kernel)

def box5148_12_gram33 : Tree 12 := .split 3 0x71a3a162a6b2 2 3 (85844007664289) box5148_12_gram34 box5148_12_gram35
private theorem box5148_12_gram33_checked : box5148_12_gram33.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box5148_12_gram33_run box5148_12_gram33_left_eq box5148_12_gram33_right_eq box5148_12_gram34_checked box5148_12_gram35_checked

private theorem box5148_12_gram36_run : box5148_12_gram32_right.bind (run row5148Orientation.signs 0 0x0) = box5148_12_gram32_right :=
  run_from_zero row5148Orientation.signs 0 box5148_12_gram32_right

private def box5148_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram32_right 0 0 2 3 (85844007664289) false).map Grid.toRows)
private def box5148_12_gram36_left : Option (Grid 12) := box5148_12_gram36_leftRows.map Grid.ofRows
private theorem box5148_12_gram36_left_eq : splitChild? row5148Orientation.signs box5148_12_gram32_right 0 0 2 3 (85844007664289) false = box5148_12_gram36_left := by decide +kernel

private def box5148_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram32_right 0 0 2 3 (85844007664289) true).map Grid.toRows)
private def box5148_12_gram36_right : Option (Grid 12) := box5148_12_gram36_rightRows.map Grid.ofRows
private theorem box5148_12_gram36_right_eq : splitChild? row5148Orientation.signs box5148_12_gram32_right 0 0 2 3 (85844007664289) true = box5148_12_gram36_right := by decide +kernel

private def box5148_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram36_left.bind (run row5148Orientation.signs 8 0xb36232616130213080626032326121308263))).map Grid.toRows)
private def box5148_12_gram37_run0 : Option (Grid 12) := box5148_12_gram37_run0Rows.map Grid.ofRows
private theorem box5148_12_gram37_run0_eq : (box5148_12_gram36_left.bind (run row5148Orientation.signs 8 0xb36232616130213080626032326121308263)) = box5148_12_gram37_run0 := by decide +kernel

private def box5148_12_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram37_run0.bind (run row5148Orientation.signs 1 0xb362))).map Grid.toRows)
private def box5148_12_gram37_run8 : Option (Grid 12) := box5148_12_gram37_run8Rows.map Grid.ofRows
private theorem box5148_12_gram37_run8_eq : (box5148_12_gram37_run0.bind (run row5148Orientation.signs 1 0xb362)) = box5148_12_gram37_run8 := by decide +kernel

private theorem box5148_12_gram37_run : box5148_12_gram36_left.bind (run row5148Orientation.signs 9 0xb36232616130213080626032326121308263) = box5148_12_gram37_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0xb36232616130213080626032326121308263 box5148_12_gram37_run0_eq (box5148_12_gram37_run8_eq)

private def box5148_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram37_run8 0 0 3 10 (-56285321149305) false).map Grid.toRows)
private def box5148_12_gram37_left : Option (Grid 12) := box5148_12_gram37_leftRows.map Grid.ofRows
private theorem box5148_12_gram37_left_eq : splitChild? row5148Orientation.signs box5148_12_gram37_run8 0 0 3 10 (-56285321149305) false = box5148_12_gram37_left := by decide +kernel

private def box5148_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram37_run8 0 0 3 10 (-56285321149305) true).map Grid.toRows)
private def box5148_12_gram37_right : Option (Grid 12) := box5148_12_gram37_rightRows.map Grid.ofRows
private theorem box5148_12_gram37_right_eq : splitChild? row5148Orientation.signs box5148_12_gram37_run8 0 0 3 10 (-56285321149305) true = box5148_12_gram37_right := by decide +kernel

private def box5148_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram37_left.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_12_gram38_run0 : Option (Grid 12) := box5148_12_gram38_run0Rows.map Grid.ofRows
private theorem box5148_12_gram38_run0_eq : (box5148_12_gram37_left.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_12_gram38_run0 := by decide +kernel

private theorem box5148_12_gram38_run : box5148_12_gram37_left.bind (run row5148Orientation.signs 1 0x87a3) = box5148_12_gram38_run0 :=
  box5148_12_gram38_run0_eq

private def box5148_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram38_run0 0 0 2 10 (185840251373117) false).map Grid.toRows)
private def box5148_12_gram38_left : Option (Grid 12) := box5148_12_gram38_leftRows.map Grid.ofRows
private theorem box5148_12_gram38_left_eq : splitChild? row5148Orientation.signs box5148_12_gram38_run0 0 0 2 10 (185840251373117) false = box5148_12_gram38_left := by decide +kernel

private def box5148_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram38_run0 0 0 2 10 (185840251373117) true).map Grid.toRows)
private def box5148_12_gram38_right : Option (Grid 12) := box5148_12_gram38_rightRows.map Grid.ofRows
private theorem box5148_12_gram38_right_eq : splitChild? row5148Orientation.signs box5148_12_gram38_run0 0 0 2 10 (185840251373117) true = box5148_12_gram38_right := by decide +kernel

private def box5148_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram38_left.bind (run row5148Orientation.signs 5 0xb0a8ba32b832b3a7ba32))).map Grid.toRows)
private def box5148_12_gram39_run0 : Option (Grid 12) := box5148_12_gram39_run0Rows.map Grid.ofRows
private theorem box5148_12_gram39_run0_eq : (box5148_12_gram38_left.bind (run row5148Orientation.signs 5 0xb0a8ba32b832b3a7ba32)) = box5148_12_gram39_run0 := by decide +kernel

private theorem box5148_12_gram39_run : box5148_12_gram38_left.bind (run row5148Orientation.signs 5 0xb0a8ba32b832b3a7ba32) = box5148_12_gram39_run0 :=
  box5148_12_gram39_run0_eq

def box5148_12_gram39 : Tree 12 := .close 5 0xb0a8ba32b832b3a7ba32
private theorem box5148_12_gram39_checked : box5148_12_gram39.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box5148_12_gram39_run (by decide +kernel)

private def box5148_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram38_right.bind (run row5148Orientation.signs 8 0xa53253a7758085a353a25362506285a265a2a652))).map Grid.toRows)
private def box5148_12_gram40_run0 : Option (Grid 12) := box5148_12_gram40_run0Rows.map Grid.ofRows
private theorem box5148_12_gram40_run0_eq : (box5148_12_gram38_right.bind (run row5148Orientation.signs 8 0xa53253a7758085a353a25362506285a265a2a652)) = box5148_12_gram40_run0 := by decide +kernel

private def box5148_12_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram40_run0.bind (run row5148Orientation.signs 2 0xa53253a7))).map Grid.toRows)
private def box5148_12_gram40_run8 : Option (Grid 12) := box5148_12_gram40_run8Rows.map Grid.ofRows
private theorem box5148_12_gram40_run8_eq : (box5148_12_gram40_run0.bind (run row5148Orientation.signs 2 0xa53253a7)) = box5148_12_gram40_run8 := by decide +kernel

private theorem box5148_12_gram40_run : box5148_12_gram38_right.bind (run row5148Orientation.signs 10 0xa53253a7758085a353a25362506285a265a2a652) = box5148_12_gram40_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0xa53253a7758085a353a25362506285a265a2a652 box5148_12_gram40_run0_eq (box5148_12_gram40_run8_eq)

def box5148_12_gram40 : Tree 12 := .close 10 0xa53253a7758085a353a25362506285a265a2a652
private theorem box5148_12_gram40_checked : box5148_12_gram40.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box5148_12_gram40_run (by decide +kernel)

def box5148_12_gram38 : Tree 12 := .split 1 0x87a3 2 10 (185840251373117) box5148_12_gram39 box5148_12_gram40
private theorem box5148_12_gram38_checked : box5148_12_gram38.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box5148_12_gram38_run box5148_12_gram38_left_eq box5148_12_gram38_right_eq box5148_12_gram39_checked box5148_12_gram40_checked

private theorem box5148_12_gram41_run : box5148_12_gram37_right.bind (run row5148Orientation.signs 0 0x0) = box5148_12_gram37_right :=
  run_from_zero row5148Orientation.signs 0 box5148_12_gram37_right

private def box5148_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram37_right 0 0 2 10 (185840251373117) false).map Grid.toRows)
private def box5148_12_gram41_left : Option (Grid 12) := box5148_12_gram41_leftRows.map Grid.ofRows
private theorem box5148_12_gram41_left_eq : splitChild? row5148Orientation.signs box5148_12_gram37_right 0 0 2 10 (185840251373117) false = box5148_12_gram41_left := by decide +kernel

private def box5148_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram37_right 0 0 2 10 (185840251373117) true).map Grid.toRows)
private def box5148_12_gram41_right : Option (Grid 12) := box5148_12_gram41_rightRows.map Grid.ofRows
private theorem box5148_12_gram41_right_eq : splitChild? row5148Orientation.signs box5148_12_gram37_right 0 0 2 10 (185840251373117) true = box5148_12_gram41_right := by decide +kernel

private def box5148_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram41_left.bind (run row5148Orientation.signs 2 0x328682a3))).map Grid.toRows)
private def box5148_12_gram42_run0 : Option (Grid 12) := box5148_12_gram42_run0Rows.map Grid.ofRows
private theorem box5148_12_gram42_run0_eq : (box5148_12_gram41_left.bind (run row5148Orientation.signs 2 0x328682a3)) = box5148_12_gram42_run0 := by decide +kernel

private theorem box5148_12_gram42_run : box5148_12_gram41_left.bind (run row5148Orientation.signs 2 0x328682a3) = box5148_12_gram42_run0 :=
  box5148_12_gram42_run0_eq

def box5148_12_gram42 : Tree 12 := .close 2 0x328682a3
private theorem box5148_12_gram42_checked : box5148_12_gram42.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box5148_12_gram42_run (by decide +kernel)

private def box5148_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram41_right.bind (run row5148Orientation.signs 8 0x82b6b2a38263b8a2ba82b3828362ba32b832328682a3))).map Grid.toRows)
private def box5148_12_gram43_run0 : Option (Grid 12) := box5148_12_gram43_run0Rows.map Grid.ofRows
private theorem box5148_12_gram43_run0_eq : (box5148_12_gram41_right.bind (run row5148Orientation.signs 8 0x82b6b2a38263b8a2ba82b3828362ba32b832328682a3)) = box5148_12_gram43_run0 := by decide +kernel

private def box5148_12_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram43_run0.bind (run row5148Orientation.signs 3 0x82b6b2a38263))).map Grid.toRows)
private def box5148_12_gram43_run8 : Option (Grid 12) := box5148_12_gram43_run8Rows.map Grid.ofRows
private theorem box5148_12_gram43_run8_eq : (box5148_12_gram43_run0.bind (run row5148Orientation.signs 3 0x82b6b2a38263)) = box5148_12_gram43_run8 := by decide +kernel

private theorem box5148_12_gram43_run : box5148_12_gram41_right.bind (run row5148Orientation.signs 11 0x82b6b2a38263b8a2ba82b3828362ba32b832328682a3) = box5148_12_gram43_run8 :=
  run_from_eq row5148Orientation.signs 8 3 0x82b6b2a38263b8a2ba82b3828362ba32b832328682a3 box5148_12_gram43_run0_eq (box5148_12_gram43_run8_eq)

def box5148_12_gram43 : Tree 12 := .close 11 0x82b6b2a38263b8a2ba82b3828362ba32b832328682a3
private theorem box5148_12_gram43_checked : box5148_12_gram43.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box5148_12_gram43_run (by decide +kernel)

def box5148_12_gram41 : Tree 12 := .split 0 0x0 2 10 (185840251373117) box5148_12_gram42 box5148_12_gram43
private theorem box5148_12_gram41_checked : box5148_12_gram41.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box5148_12_gram41_run box5148_12_gram41_left_eq box5148_12_gram41_right_eq box5148_12_gram42_checked box5148_12_gram43_checked

def box5148_12_gram37 : Tree 12 := .split 9 0xb36232616130213080626032326121308263 3 10 (-56285321149305) box5148_12_gram38 box5148_12_gram41
private theorem box5148_12_gram37_checked : box5148_12_gram37.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box5148_12_gram37_run box5148_12_gram37_left_eq box5148_12_gram37_right_eq box5148_12_gram38_checked box5148_12_gram41_checked

private def box5148_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram36_right.bind (run row5148Orientation.signs 8 0x4381816280626132603232108263b3622130321021303210213032102130))).map Grid.toRows)
private def box5148_12_gram44_run0 : Option (Grid 12) := box5148_12_gram44_run0Rows.map Grid.ofRows
private theorem box5148_12_gram44_run0_eq : (box5148_12_gram36_right.bind (run row5148Orientation.signs 8 0x4381816280626132603232108263b3622130321021303210213032102130)) = box5148_12_gram44_run0 := by decide +kernel

private def box5148_12_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram44_run0.bind (run row5148Orientation.signs 7 0x4381816280626132603232108263))).map Grid.toRows)
private def box5148_12_gram44_run8 : Option (Grid 12) := box5148_12_gram44_run8Rows.map Grid.ofRows
private theorem box5148_12_gram44_run8_eq : (box5148_12_gram44_run0.bind (run row5148Orientation.signs 7 0x4381816280626132603232108263)) = box5148_12_gram44_run8 := by decide +kernel

private theorem box5148_12_gram44_run : box5148_12_gram36_right.bind (run row5148Orientation.signs 15 0x4381816280626132603232108263b3622130321021303210213032102130) = box5148_12_gram44_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0x4381816280626132603232108263b3622130321021303210213032102130 box5148_12_gram44_run0_eq (box5148_12_gram44_run8_eq)

private def box5148_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram44_run8 0 0 3 10 (-56285321149305) false).map Grid.toRows)
private def box5148_12_gram44_left : Option (Grid 12) := box5148_12_gram44_leftRows.map Grid.ofRows
private theorem box5148_12_gram44_left_eq : splitChild? row5148Orientation.signs box5148_12_gram44_run8 0 0 3 10 (-56285321149305) false = box5148_12_gram44_left := by decide +kernel

private def box5148_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram44_run8 0 0 3 10 (-56285321149305) true).map Grid.toRows)
private def box5148_12_gram44_right : Option (Grid 12) := box5148_12_gram44_rightRows.map Grid.ofRows
private theorem box5148_12_gram44_right_eq : splitChild? row5148Orientation.signs box5148_12_gram44_run8 0 0 3 10 (-56285321149305) true = box5148_12_gram44_right := by decide +kernel

private def box5148_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram44_left.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_12_gram45_run0 : Option (Grid 12) := box5148_12_gram45_run0Rows.map Grid.ofRows
private theorem box5148_12_gram45_run0_eq : (box5148_12_gram44_left.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_12_gram45_run0 := by decide +kernel

private theorem box5148_12_gram45_run : box5148_12_gram44_left.bind (run row5148Orientation.signs 1 0x87a3) = box5148_12_gram45_run0 :=
  box5148_12_gram45_run0_eq

private def box5148_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram45_run0 0 0 2 10 (185840251373117) false).map Grid.toRows)
private def box5148_12_gram45_left : Option (Grid 12) := box5148_12_gram45_leftRows.map Grid.ofRows
private theorem box5148_12_gram45_left_eq : splitChild? row5148Orientation.signs box5148_12_gram45_run0 0 0 2 10 (185840251373117) false = box5148_12_gram45_left := by decide +kernel

private def box5148_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram45_run0 0 0 2 10 (185840251373117) true).map Grid.toRows)
private def box5148_12_gram45_right : Option (Grid 12) := box5148_12_gram45_rightRows.map Grid.ofRows
private theorem box5148_12_gram45_right_eq : splitChild? row5148Orientation.signs box5148_12_gram45_run0 0 0 2 10 (185840251373117) true = box5148_12_gram45_right := by decide +kernel

private def box5148_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram45_left.bind (run row5148Orientation.signs 8 0xa53253a7758353a785a3758053a785a375a353a25362506285a265a2a632))).map Grid.toRows)
private def box5148_12_gram46_run0 : Option (Grid 12) := box5148_12_gram46_run0Rows.map Grid.ofRows
private theorem box5148_12_gram46_run0_eq : (box5148_12_gram45_left.bind (run row5148Orientation.signs 8 0xa53253a7758353a785a3758053a785a375a353a25362506285a265a2a632)) = box5148_12_gram46_run0 := by decide +kernel

private def box5148_12_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram46_run0.bind (run row5148Orientation.signs 7 0xa53253a7758353a785a3758053a7))).map Grid.toRows)
private def box5148_12_gram46_run8 : Option (Grid 12) := box5148_12_gram46_run8Rows.map Grid.ofRows
private theorem box5148_12_gram46_run8_eq : (box5148_12_gram46_run0.bind (run row5148Orientation.signs 7 0xa53253a7758353a785a3758053a7)) = box5148_12_gram46_run8 := by decide +kernel

private theorem box5148_12_gram46_run : box5148_12_gram45_left.bind (run row5148Orientation.signs 15 0xa53253a7758353a785a3758053a785a375a353a25362506285a265a2a632) = box5148_12_gram46_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0xa53253a7758353a785a3758053a785a375a353a25362506285a265a2a632 box5148_12_gram46_run0_eq (box5148_12_gram46_run8_eq)

def box5148_12_gram46 : Tree 12 := .close 15 0xa53253a7758353a785a3758053a785a375a353a25362506285a265a2a632
private theorem box5148_12_gram46_checked : box5148_12_gram46.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box5148_12_gram46_run (by decide +kernel)

private def box5148_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram45_right.bind (run row5148Orientation.signs 4 0x536285a265a2a652))).map Grid.toRows)
private def box5148_12_gram47_run0 : Option (Grid 12) := box5148_12_gram47_run0Rows.map Grid.ofRows
private theorem box5148_12_gram47_run0_eq : (box5148_12_gram45_right.bind (run row5148Orientation.signs 4 0x536285a265a2a652)) = box5148_12_gram47_run0 := by decide +kernel

private theorem box5148_12_gram47_run : box5148_12_gram45_right.bind (run row5148Orientation.signs 4 0x536285a265a2a652) = box5148_12_gram47_run0 :=
  box5148_12_gram47_run0_eq

private def box5148_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram47_run0 0 0 3 10 (-71133900981729) false).map Grid.toRows)
private def box5148_12_gram47_left : Option (Grid 12) := box5148_12_gram47_leftRows.map Grid.ofRows
private theorem box5148_12_gram47_left_eq : splitChild? row5148Orientation.signs box5148_12_gram47_run0 0 0 3 10 (-71133900981729) false = box5148_12_gram47_left := by decide +kernel

private def box5148_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram47_run0 0 0 3 10 (-71133900981729) true).map Grid.toRows)
private def box5148_12_gram47_right : Option (Grid 12) := box5148_12_gram47_rightRows.map Grid.ofRows
private theorem box5148_12_gram47_right_eq : splitChild? row5148Orientation.signs box5148_12_gram47_run0 0 0 3 10 (-71133900981729) true = box5148_12_gram47_right := by decide +kernel

private def box5148_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram47_left.bind (run row5148Orientation.signs 8 0x31505130516350626152653251325032512053a77583506353a25362653253a7758353a7758085a353628062506287a382a365a2a632))).map Grid.toRows)
private def box5148_12_gram48_run0 : Option (Grid 12) := box5148_12_gram48_run0Rows.map Grid.ofRows
private theorem box5148_12_gram48_run0_eq : (box5148_12_gram47_left.bind (run row5148Orientation.signs 8 0x31505130516350626152653251325032512053a77583506353a25362653253a7758353a7758085a353628062506287a382a365a2a632)) = box5148_12_gram48_run0 := by decide +kernel

private def box5148_12_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram48_run0.bind (run row5148Orientation.signs 8 0x31505130516350626152653251325032512053a77583506353a25362653253a7758353a77580))).map Grid.toRows)
private def box5148_12_gram48_run8 : Option (Grid 12) := box5148_12_gram48_run8Rows.map Grid.ofRows
private theorem box5148_12_gram48_run8_eq : (box5148_12_gram48_run0.bind (run row5148Orientation.signs 8 0x31505130516350626152653251325032512053a77583506353a25362653253a7758353a77580)) = box5148_12_gram48_run8 := by decide +kernel

private def box5148_12_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram48_run8.bind (run row5148Orientation.signs 8 0x31505130516350626152653251325032512053a77583))).map Grid.toRows)
private def box5148_12_gram48_run16 : Option (Grid 12) := box5148_12_gram48_run16Rows.map Grid.ofRows
private theorem box5148_12_gram48_run16_eq : (box5148_12_gram48_run8.bind (run row5148Orientation.signs 8 0x31505130516350626152653251325032512053a77583)) = box5148_12_gram48_run16 := by decide +kernel

private def box5148_12_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram48_run16.bind (run row5148Orientation.signs 3 0x315051305163))).map Grid.toRows)
private def box5148_12_gram48_run24 : Option (Grid 12) := box5148_12_gram48_run24Rows.map Grid.ofRows
private theorem box5148_12_gram48_run24_eq : (box5148_12_gram48_run16.bind (run row5148Orientation.signs 3 0x315051305163)) = box5148_12_gram48_run24 := by decide +kernel

private theorem box5148_12_gram48_run : box5148_12_gram47_left.bind (run row5148Orientation.signs 27 0x31505130516350626152653251325032512053a77583506353a25362653253a7758353a7758085a353628062506287a382a365a2a632) = box5148_12_gram48_run24 :=
  run_from_eq row5148Orientation.signs 8 19 0x31505130516350626152653251325032512053a77583506353a25362653253a7758353a7758085a353628062506287a382a365a2a632 box5148_12_gram48_run0_eq (run_from_eq row5148Orientation.signs 8 11 0x31505130516350626152653251325032512053a77583506353a25362653253a7758353a77580 box5148_12_gram48_run8_eq (run_from_eq row5148Orientation.signs 8 3 0x31505130516350626152653251325032512053a77583 box5148_12_gram48_run16_eq (box5148_12_gram48_run24_eq)))

def box5148_12_gram48 : Tree 12 := .close 27 0x31505130516350626152653251325032512053a77583506353a25362653253a7758353a7758085a353628062506287a382a365a2a632
private theorem box5148_12_gram48_checked : box5148_12_gram48.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box5148_12_gram48_run (by decide +kernel)

private def box5148_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram47_right.bind (run row5148Orientation.signs 6 0xa53253a775a887a385a353a2))).map Grid.toRows)
private def box5148_12_gram49_run0 : Option (Grid 12) := box5148_12_gram49_run0Rows.map Grid.ofRows
private theorem box5148_12_gram49_run0_eq : (box5148_12_gram47_right.bind (run row5148Orientation.signs 6 0xa53253a775a887a385a353a2)) = box5148_12_gram49_run0 := by decide +kernel

private theorem box5148_12_gram49_run : box5148_12_gram47_right.bind (run row5148Orientation.signs 6 0xa53253a775a887a385a353a2) = box5148_12_gram49_run0 :=
  box5148_12_gram49_run0_eq

def box5148_12_gram49 : Tree 12 := .close 6 0xa53253a775a887a385a353a2
private theorem box5148_12_gram49_checked : box5148_12_gram49.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box5148_12_gram49_run (by decide +kernel)

def box5148_12_gram47 : Tree 12 := .split 4 0x536285a265a2a652 3 10 (-71133900981729) box5148_12_gram48 box5148_12_gram49
private theorem box5148_12_gram47_checked : box5148_12_gram47.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram45_right = true :=
  Tree.checkToFrom_split_eq box5148_12_gram47_run box5148_12_gram47_left_eq box5148_12_gram47_right_eq box5148_12_gram48_checked box5148_12_gram49_checked

def box5148_12_gram45 : Tree 12 := .split 1 0x87a3 2 10 (185840251373117) box5148_12_gram46 box5148_12_gram47
private theorem box5148_12_gram45_checked : box5148_12_gram45.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box5148_12_gram45_run box5148_12_gram45_left_eq box5148_12_gram45_right_eq box5148_12_gram46_checked box5148_12_gram47_checked

private def box5148_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram44_right.bind (run row5148Orientation.signs 2 0x42104031))).map Grid.toRows)
private def box5148_12_gram50_run0 : Option (Grid 12) := box5148_12_gram50_run0Rows.map Grid.ofRows
private theorem box5148_12_gram50_run0_eq : (box5148_12_gram44_right.bind (run row5148Orientation.signs 2 0x42104031)) = box5148_12_gram50_run0 := by decide +kernel

private theorem box5148_12_gram50_run : box5148_12_gram44_right.bind (run row5148Orientation.signs 2 0x42104031) = box5148_12_gram50_run0 :=
  box5148_12_gram50_run0_eq

private def box5148_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram50_run0 0 0 2 10 (185840251373117) false).map Grid.toRows)
private def box5148_12_gram50_left : Option (Grid 12) := box5148_12_gram50_leftRows.map Grid.ofRows
private theorem box5148_12_gram50_left_eq : splitChild? row5148Orientation.signs box5148_12_gram50_run0 0 0 2 10 (185840251373117) false = box5148_12_gram50_left := by decide +kernel

private def box5148_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_12_gram50_run0 0 0 2 10 (185840251373117) true).map Grid.toRows)
private def box5148_12_gram50_right : Option (Grid 12) := box5148_12_gram50_rightRows.map Grid.ofRows
private theorem box5148_12_gram50_right_eq : splitChild? row5148Orientation.signs box5148_12_gram50_run0 0 0 2 10 (185840251373117) true = box5148_12_gram50_right := by decide +kernel

private def box5148_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram50_left.bind (run row5148Orientation.signs 8 0x40a3a483a3b283b2b8a2b3a2ba82b832a432a0324031432142a882a3a062ba32))).map Grid.toRows)
private def box5148_12_gram51_run0 : Option (Grid 12) := box5148_12_gram51_run0Rows.map Grid.ofRows
private theorem box5148_12_gram51_run0_eq : (box5148_12_gram50_left.bind (run row5148Orientation.signs 8 0x40a3a483a3b283b2b8a2b3a2ba82b832a432a0324031432142a882a3a062ba32)) = box5148_12_gram51_run0 := by decide +kernel

private def box5148_12_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram51_run0.bind (run row5148Orientation.signs 8 0x40a3a483a3b283b2b8a2b3a2ba82b832))).map Grid.toRows)
private def box5148_12_gram51_run8 : Option (Grid 12) := box5148_12_gram51_run8Rows.map Grid.ofRows
private theorem box5148_12_gram51_run8_eq : (box5148_12_gram51_run0.bind (run row5148Orientation.signs 8 0x40a3a483a3b283b2b8a2b3a2ba82b832)) = box5148_12_gram51_run8 := by decide +kernel

private theorem box5148_12_gram51_run : box5148_12_gram50_left.bind (run row5148Orientation.signs 16 0x40a3a483a3b283b2b8a2b3a2ba82b832a432a0324031432142a882a3a062ba32) = box5148_12_gram51_run8 :=
  run_from_eq row5148Orientation.signs 8 8 0x40a3a483a3b283b2b8a2b3a2ba82b832a432a0324031432142a882a3a062ba32 box5148_12_gram51_run0_eq (box5148_12_gram51_run8_eq)

def box5148_12_gram51 : Tree 12 := .close 16 0x40a3a483a3b283b2b8a2b3a2ba82b832a432a0324031432142a882a3a062ba32
private theorem box5148_12_gram51_checked : box5148_12_gram51.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box5148_12_gram51_run (by decide +kernel)

private def box5148_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram50_right.bind (run row5148Orientation.signs 8 0x8142813282413241423042a840a3a4838143a431403143214230421042a8a483a1328132a4314031432142a882a3a162a062a652a632))).map Grid.toRows)
private def box5148_12_gram52_run0 : Option (Grid 12) := box5148_12_gram52_run0Rows.map Grid.ofRows
private theorem box5148_12_gram52_run0_eq : (box5148_12_gram50_right.bind (run row5148Orientation.signs 8 0x8142813282413241423042a840a3a4838143a431403143214230421042a8a483a1328132a4314031432142a882a3a162a062a652a632)) = box5148_12_gram52_run0 := by decide +kernel

private def box5148_12_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram52_run0.bind (run row5148Orientation.signs 8 0x8142813282413241423042a840a3a4838143a431403143214230421042a8a483a1328132a431))).map Grid.toRows)
private def box5148_12_gram52_run8 : Option (Grid 12) := box5148_12_gram52_run8Rows.map Grid.ofRows
private theorem box5148_12_gram52_run8_eq : (box5148_12_gram52_run0.bind (run row5148Orientation.signs 8 0x8142813282413241423042a840a3a4838143a431403143214230421042a8a483a1328132a431)) = box5148_12_gram52_run8 := by decide +kernel

private def box5148_12_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram52_run8.bind (run row5148Orientation.signs 8 0x8142813282413241423042a840a3a4838143a4314031))).map Grid.toRows)
private def box5148_12_gram52_run16 : Option (Grid 12) := box5148_12_gram52_run16Rows.map Grid.ofRows
private theorem box5148_12_gram52_run16_eq : (box5148_12_gram52_run8.bind (run row5148Orientation.signs 8 0x8142813282413241423042a840a3a4838143a4314031)) = box5148_12_gram52_run16 := by decide +kernel

private def box5148_12_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_12_gram52_run16.bind (run row5148Orientation.signs 3 0x814281328241))).map Grid.toRows)
private def box5148_12_gram52_run24 : Option (Grid 12) := box5148_12_gram52_run24Rows.map Grid.ofRows
private theorem box5148_12_gram52_run24_eq : (box5148_12_gram52_run16.bind (run row5148Orientation.signs 3 0x814281328241)) = box5148_12_gram52_run24 := by decide +kernel

private theorem box5148_12_gram52_run : box5148_12_gram50_right.bind (run row5148Orientation.signs 27 0x8142813282413241423042a840a3a4838143a431403143214230421042a8a483a1328132a4314031432142a882a3a162a062a652a632) = box5148_12_gram52_run24 :=
  run_from_eq row5148Orientation.signs 8 19 0x8142813282413241423042a840a3a4838143a431403143214230421042a8a483a1328132a4314031432142a882a3a162a062a652a632 box5148_12_gram52_run0_eq (run_from_eq row5148Orientation.signs 8 11 0x8142813282413241423042a840a3a4838143a431403143214230421042a8a483a1328132a431 box5148_12_gram52_run8_eq (run_from_eq row5148Orientation.signs 8 3 0x8142813282413241423042a840a3a4838143a4314031 box5148_12_gram52_run16_eq (box5148_12_gram52_run24_eq)))

def box5148_12_gram52 : Tree 12 := .close 27 0x8142813282413241423042a840a3a4838143a431403143214230421042a8a483a1328132a4314031432142a882a3a162a062a652a632
private theorem box5148_12_gram52_checked : box5148_12_gram52.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box5148_12_gram52_run (by decide +kernel)

def box5148_12_gram50 : Tree 12 := .split 2 0x42104031 2 10 (185840251373117) box5148_12_gram51 box5148_12_gram52
private theorem box5148_12_gram50_checked : box5148_12_gram50.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box5148_12_gram50_run box5148_12_gram50_left_eq box5148_12_gram50_right_eq box5148_12_gram51_checked box5148_12_gram52_checked

def box5148_12_gram44 : Tree 12 := .split 15 0x4381816280626132603232108263b3622130321021303210213032102130 3 10 (-56285321149305) box5148_12_gram45 box5148_12_gram50
private theorem box5148_12_gram44_checked : box5148_12_gram44.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box5148_12_gram44_run box5148_12_gram44_left_eq box5148_12_gram44_right_eq box5148_12_gram45_checked box5148_12_gram50_checked

def box5148_12_gram36 : Tree 12 := .split 0 0x0 2 3 (85844007664289) box5148_12_gram37 box5148_12_gram44
private theorem box5148_12_gram36_checked : box5148_12_gram36.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box5148_12_gram36_run box5148_12_gram36_left_eq box5148_12_gram36_right_eq box5148_12_gram37_checked box5148_12_gram44_checked

def box5148_12_gram32 : Tree 12 := .split 2 0x53a7a073 2 10 (163089952817594) box5148_12_gram33 box5148_12_gram36
private theorem box5148_12_gram32_checked : box5148_12_gram32.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box5148_12_gram32_run box5148_12_gram32_left_eq box5148_12_gram32_right_eq box5148_12_gram33_checked box5148_12_gram36_checked

def box5148_12_gram8 : Tree 12 := .split 3 0x321021303210 3 10 (-85982480814152) box5148_12_gram9 box5148_12_gram32
theorem box5148_12_gram8_checked : box5148_12_gram8.checkToFrom row5148Orientation.signs (fun _ => false) box5148_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box5148_12_gram8_run box5148_12_gram8_left_eq box5148_12_gram8_right_eq box5148_12_gram9_checked box5148_12_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
