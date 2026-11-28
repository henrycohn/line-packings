module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram593_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_30_gram623_run0 : Option (Grid 12) := box12112_30_gram623_run0Rows.map Grid.ofRows
private theorem box12112_30_gram623_run0_eq : (box12112_30_gram593_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_30_gram623_run0 := by decide +kernel

private theorem box12112_30_gram623_run : box12112_30_gram593_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_30_gram623_run0 :=
  box12112_30_gram623_run0_eq

private def box12112_30_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram623_run0 0 0 2 3 (77102596854238) false).map Grid.toRows)
private def box12112_30_gram623_left : Option (Grid 12) := box12112_30_gram623_leftRows.map Grid.ofRows
private theorem box12112_30_gram623_left_eq : splitChild? row12112Orientation.signs box12112_30_gram623_run0 0 0 2 3 (77102596854238) false = box12112_30_gram623_left := by decide +kernel

private def box12112_30_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram623_run0 0 0 2 3 (77102596854238) true).map Grid.toRows)
private def box12112_30_gram623_right : Option (Grid 12) := box12112_30_gram623_rightRows.map Grid.ofRows
private theorem box12112_30_gram623_right_eq : splitChild? row12112Orientation.signs box12112_30_gram623_run0 0 0 2 3 (77102596854238) true = box12112_30_gram623_right := by decide +kernel

private def box12112_30_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram623_left.bind (run row12112Orientation.signs 32 0x403143b2b387b873b263b832b387b873b263b8324251b387b873b263b8325132b387549695865386b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b863b2636532b3875386b873b863b372b263b372b16286327283b26372638652653281322130))).map Grid.toRows)
private def box12112_30_gram624_run0 : Option (Grid 12) := box12112_30_gram624_run0Rows.map Grid.ofRows
private theorem box12112_30_gram624_run0_eq : (box12112_30_gram623_left.bind (run row12112Orientation.signs 32 0x403143b2b387b873b263b832b387b873b263b8324251b387b873b263b8325132b387549695865386b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b863b2636532b3875386b873b863b372b263b372b16286327283b26372638652653281322130)) = box12112_30_gram624_run0 := by decide +kernel

private def box12112_30_gram624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram624_run0.bind (run row12112Orientation.signs 24 0x403143b2b387b873b263b832b387b873b263b8324251b387b873b263b8325132b387549695865386b873b263b8326532))).map Grid.toRows)
private def box12112_30_gram624_run32 : Option (Grid 12) := box12112_30_gram624_run32Rows.map Grid.ofRows
private theorem box12112_30_gram624_run32_eq : (box12112_30_gram624_run0.bind (run row12112Orientation.signs 24 0x403143b2b387b873b263b832b387b873b263b8324251b387b873b263b8325132b387549695865386b873b263b8326532)) = box12112_30_gram624_run32 := by decide +kernel

private theorem box12112_30_gram624_run : box12112_30_gram623_left.bind (run row12112Orientation.signs 56 0x403143b2b387b873b263b832b387b873b263b8324251b387b873b263b8325132b387549695865386b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b863b2636532b3875386b873b863b372b263b372b16286327283b26372638652653281322130) = box12112_30_gram624_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x403143b2b387b873b263b832b387b873b263b8324251b387b873b263b8325132b387549695865386b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b863b2636532b3875386b873b863b372b263b372b16286327283b26372638652653281322130 box12112_30_gram624_run0_eq (box12112_30_gram624_run32_eq)

private def box12112_30_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram624_run32 0 0 3 6 (10076956707081) false).map Grid.toRows)
private def box12112_30_gram624_left : Option (Grid 12) := box12112_30_gram624_leftRows.map Grid.ofRows
private theorem box12112_30_gram624_left_eq : splitChild? row12112Orientation.signs box12112_30_gram624_run32 0 0 3 6 (10076956707081) false = box12112_30_gram624_left := by decide +kernel

private def box12112_30_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram624_run32 0 0 3 6 (10076956707081) true).map Grid.toRows)
private def box12112_30_gram624_right : Option (Grid 12) := box12112_30_gram624_rightRows.map Grid.ofRows
private theorem box12112_30_gram624_right_eq : splitChild? row12112Orientation.signs box12112_30_gram624_run32 0 0 3 6 (10076956707081) true = box12112_30_gram624_right := by decide +kernel

private def box12112_30_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram624_left.bind (run row12112Orientation.signs 7 0xb142b432b1324281843143214310))).map Grid.toRows)
private def box12112_30_gram625_run0 : Option (Grid 12) := box12112_30_gram625_run0Rows.map Grid.ofRows
private theorem box12112_30_gram625_run0_eq : (box12112_30_gram624_left.bind (run row12112Orientation.signs 7 0xb142b432b1324281843143214310)) = box12112_30_gram625_run0 := by decide +kernel

private theorem box12112_30_gram625_run : box12112_30_gram624_left.bind (run row12112Orientation.signs 7 0xb142b432b1324281843143214310) = box12112_30_gram625_run0 :=
  box12112_30_gram625_run0_eq

def box12112_30_gram625 : Tree 12 := .close 7 0xb142b432b1324281843143214310
private theorem box12112_30_gram625_checked : box12112_30_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram624_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram625_run (by decide +kernel)

private def box12112_30_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram624_right.bind (run row12112Orientation.signs 7 0xb142b432b1324281843143214310))).map Grid.toRows)
private def box12112_30_gram626_run0 : Option (Grid 12) := box12112_30_gram626_run0Rows.map Grid.ofRows
private theorem box12112_30_gram626_run0_eq : (box12112_30_gram624_right.bind (run row12112Orientation.signs 7 0xb142b432b1324281843143214310)) = box12112_30_gram626_run0 := by decide +kernel

private theorem box12112_30_gram626_run : box12112_30_gram624_right.bind (run row12112Orientation.signs 7 0xb142b432b1324281843143214310) = box12112_30_gram626_run0 :=
  box12112_30_gram626_run0_eq

def box12112_30_gram626 : Tree 12 := .close 7 0xb142b432b1324281843143214310
private theorem box12112_30_gram626_checked : box12112_30_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram624_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram626_run (by decide +kernel)

def box12112_30_gram624 : Tree 12 := .split 56 0x403143b2b387b873b263b832b387b873b263b8324251b387b873b263b8325132b387549695865386b873b263b8326532b3875386b873b263b832b387b873b263b8326532b3875386b873b863b2636532b3875386b873b863b372b263b372b16286327283b26372638652653281322130 3 6 (10076956707081) box12112_30_gram625 box12112_30_gram626
private theorem box12112_30_gram624_checked : box12112_30_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram623_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram624_run box12112_30_gram624_left_eq box12112_30_gram624_right_eq box12112_30_gram625_checked box12112_30_gram626_checked

private def box12112_30_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram623_right.bind (run row12112Orientation.signs 2 0x51322130))).map Grid.toRows)
private def box12112_30_gram627_run0 : Option (Grid 12) := box12112_30_gram627_run0Rows.map Grid.ofRows
private theorem box12112_30_gram627_run0_eq : (box12112_30_gram623_right.bind (run row12112Orientation.signs 2 0x51322130)) = box12112_30_gram627_run0 := by decide +kernel

private theorem box12112_30_gram627_run : box12112_30_gram623_right.bind (run row12112Orientation.signs 2 0x51322130) = box12112_30_gram627_run0 :=
  box12112_30_gram627_run0_eq

private def box12112_30_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram627_run0 0 0 3 6 (10076956707081) false).map Grid.toRows)
private def box12112_30_gram627_left : Option (Grid 12) := box12112_30_gram627_leftRows.map Grid.ofRows
private theorem box12112_30_gram627_left_eq : splitChild? row12112Orientation.signs box12112_30_gram627_run0 0 0 3 6 (10076956707081) false = box12112_30_gram627_left := by decide +kernel

private def box12112_30_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram627_run0 0 0 3 6 (10076956707081) true).map Grid.toRows)
private def box12112_30_gram627_right : Option (Grid 12) := box12112_30_gram627_rightRows.map Grid.ofRows
private theorem box12112_30_gram627_right_eq : splitChild? row12112Orientation.signs box12112_30_gram627_run0 0 0 3 6 (10076956707081) true = box12112_30_gram627_right := by decide +kernel

private def box12112_30_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram627_left.bind (run row12112Orientation.signs 4 0x8673763272837263))).map Grid.toRows)
private def box12112_30_gram628_run0 : Option (Grid 12) := box12112_30_gram628_run0Rows.map Grid.ofRows
private theorem box12112_30_gram628_run0_eq : (box12112_30_gram627_left.bind (run row12112Orientation.signs 4 0x8673763272837263)) = box12112_30_gram628_run0 := by decide +kernel

private theorem box12112_30_gram628_run : box12112_30_gram627_left.bind (run row12112Orientation.signs 4 0x8673763272837263) = box12112_30_gram628_run0 :=
  box12112_30_gram628_run0_eq

private def box12112_30_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram628_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram628_left : Option (Grid 12) := box12112_30_gram628_leftRows.map Grid.ofRows
private theorem box12112_30_gram628_left_eq : splitChild? row12112Orientation.signs box12112_30_gram628_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram628_left := by decide +kernel

private def box12112_30_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram628_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram628_right : Option (Grid 12) := box12112_30_gram628_rightRows.map Grid.ofRows
private theorem box12112_30_gram628_right_eq : splitChild? row12112Orientation.signs box12112_30_gram628_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram628_right := by decide +kernel

private theorem box12112_30_gram629_run : box12112_30_gram628_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram628_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram628_left

private def box12112_30_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram628_left 0 0 2 3 (84973634337677) false).map Grid.toRows)
private def box12112_30_gram629_left : Option (Grid 12) := box12112_30_gram629_leftRows.map Grid.ofRows
private theorem box12112_30_gram629_left_eq : splitChild? row12112Orientation.signs box12112_30_gram628_left 0 0 2 3 (84973634337677) false = box12112_30_gram629_left := by decide +kernel

private def box12112_30_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram628_left 0 0 2 3 (84973634337677) true).map Grid.toRows)
private def box12112_30_gram629_right : Option (Grid 12) := box12112_30_gram629_rightRows.map Grid.ofRows
private theorem box12112_30_gram629_right_eq : splitChild? row12112Orientation.signs box12112_30_gram628_left 0 0 2 3 (84973634337677) true = box12112_30_gram629_right := by decide +kernel

private def box12112_30_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram629_left.bind (run row12112Orientation.signs 9 0x619491846483918243818461863281326132))).map Grid.toRows)
private def box12112_30_gram630_run0 : Option (Grid 12) := box12112_30_gram630_run0Rows.map Grid.ofRows
private theorem box12112_30_gram630_run0_eq : (box12112_30_gram629_left.bind (run row12112Orientation.signs 9 0x619491846483918243818461863281326132)) = box12112_30_gram630_run0 := by decide +kernel

private theorem box12112_30_gram630_run : box12112_30_gram629_left.bind (run row12112Orientation.signs 9 0x619491846483918243818461863281326132) = box12112_30_gram630_run0 :=
  box12112_30_gram630_run0_eq

def box12112_30_gram630 : Tree 12 := .close 9 0x619491846483918243818461863281326132
private theorem box12112_30_gram630_checked : box12112_30_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram629_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram630_run (by decide +kernel)

private def box12112_30_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram629_right.bind (run row12112Orientation.signs 13 0x6194648384539182432143104210863281326132927140212130))).map Grid.toRows)
private def box12112_30_gram631_run0 : Option (Grid 12) := box12112_30_gram631_run0Rows.map Grid.ofRows
private theorem box12112_30_gram631_run0_eq : (box12112_30_gram629_right.bind (run row12112Orientation.signs 13 0x6194648384539182432143104210863281326132927140212130)) = box12112_30_gram631_run0 := by decide +kernel

private theorem box12112_30_gram631_run : box12112_30_gram629_right.bind (run row12112Orientation.signs 13 0x6194648384539182432143104210863281326132927140212130) = box12112_30_gram631_run0 :=
  box12112_30_gram631_run0_eq

def box12112_30_gram631 : Tree 12 := .close 13 0x6194648384539182432143104210863281326132927140212130
private theorem box12112_30_gram631_checked : box12112_30_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram629_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram631_run (by decide +kernel)

def box12112_30_gram629 : Tree 12 := .split 0 0x0 2 3 (84973634337677) box12112_30_gram630 box12112_30_gram631
private theorem box12112_30_gram629_checked : box12112_30_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram628_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram629_run box12112_30_gram629_left_eq box12112_30_gram629_right_eq box12112_30_gram630_checked box12112_30_gram631_checked

private def box12112_30_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram628_right.bind (run row12112Orientation.signs 12 0x425154969582927192864285718365829182518286328132))).map Grid.toRows)
private def box12112_30_gram632_run0 : Option (Grid 12) := box12112_30_gram632_run0Rows.map Grid.ofRows
private theorem box12112_30_gram632_run0_eq : (box12112_30_gram628_right.bind (run row12112Orientation.signs 12 0x425154969582927192864285718365829182518286328132)) = box12112_30_gram632_run0 := by decide +kernel

private theorem box12112_30_gram632_run : box12112_30_gram628_right.bind (run row12112Orientation.signs 12 0x425154969582927192864285718365829182518286328132) = box12112_30_gram632_run0 :=
  box12112_30_gram632_run0_eq

private def box12112_30_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram632_run0 0 0 2 3 (84973634337677) false).map Grid.toRows)
private def box12112_30_gram632_left : Option (Grid 12) := box12112_30_gram632_leftRows.map Grid.ofRows
private theorem box12112_30_gram632_left_eq : splitChild? row12112Orientation.signs box12112_30_gram632_run0 0 0 2 3 (84973634337677) false = box12112_30_gram632_left := by decide +kernel

private def box12112_30_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram632_run0 0 0 2 3 (84973634337677) true).map Grid.toRows)
private def box12112_30_gram632_right : Option (Grid 12) := box12112_30_gram632_rightRows.map Grid.ofRows
private theorem box12112_30_gram632_right_eq : splitChild? row12112Orientation.signs box12112_30_gram632_run0 0 0 2 3 (84973634337677) true = box12112_30_gram632_right := by decide +kernel

private def box12112_30_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram632_left.bind (run row12112Orientation.signs 4 0x8431842143212130))).map Grid.toRows)
private def box12112_30_gram633_run0 : Option (Grid 12) := box12112_30_gram633_run0Rows.map Grid.ofRows
private theorem box12112_30_gram633_run0_eq : (box12112_30_gram632_left.bind (run row12112Orientation.signs 4 0x8431842143212130)) = box12112_30_gram633_run0 := by decide +kernel

private theorem box12112_30_gram633_run : box12112_30_gram632_left.bind (run row12112Orientation.signs 4 0x8431842143212130) = box12112_30_gram633_run0 :=
  box12112_30_gram633_run0_eq

def box12112_30_gram633 : Tree 12 := .close 4 0x8431842143212130
private theorem box12112_30_gram633_checked : box12112_30_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram632_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram633_run (by decide +kernel)

private def box12112_30_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram632_right.bind (run row12112Orientation.signs 7 0x6194918464836132438184212130))).map Grid.toRows)
private def box12112_30_gram634_run0 : Option (Grid 12) := box12112_30_gram634_run0Rows.map Grid.ofRows
private theorem box12112_30_gram634_run0_eq : (box12112_30_gram632_right.bind (run row12112Orientation.signs 7 0x6194918464836132438184212130)) = box12112_30_gram634_run0 := by decide +kernel

private theorem box12112_30_gram634_run : box12112_30_gram632_right.bind (run row12112Orientation.signs 7 0x6194918464836132438184212130) = box12112_30_gram634_run0 :=
  box12112_30_gram634_run0_eq

def box12112_30_gram634 : Tree 12 := .close 7 0x6194918464836132438184212130
private theorem box12112_30_gram634_checked : box12112_30_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram632_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram634_run (by decide +kernel)

def box12112_30_gram632 : Tree 12 := .split 12 0x425154969582927192864285718365829182518286328132 2 3 (84973634337677) box12112_30_gram633 box12112_30_gram634
private theorem box12112_30_gram632_checked : box12112_30_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram628_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram632_run box12112_30_gram632_left_eq box12112_30_gram632_right_eq box12112_30_gram633_checked box12112_30_gram634_checked

def box12112_30_gram628 : Tree 12 := .split 4 0x8673763272837263 2 8 (-86013174373093) box12112_30_gram629 box12112_30_gram632
private theorem box12112_30_gram628_checked : box12112_30_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram627_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram628_run box12112_30_gram628_left_eq box12112_30_gram628_right_eq box12112_30_gram629_checked box12112_30_gram632_checked

private def box12112_30_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram627_right.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_30_gram635_run0 : Option (Grid 12) := box12112_30_gram635_run0Rows.map Grid.ofRows
private theorem box12112_30_gram635_run0_eq : (box12112_30_gram627_right.bind (run row12112Orientation.signs 1 0x6132)) = box12112_30_gram635_run0 := by decide +kernel

private theorem box12112_30_gram635_run : box12112_30_gram627_right.bind (run row12112Orientation.signs 1 0x6132) = box12112_30_gram635_run0 :=
  box12112_30_gram635_run0_eq

private def box12112_30_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram635_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram635_left : Option (Grid 12) := box12112_30_gram635_leftRows.map Grid.ofRows
private theorem box12112_30_gram635_left_eq : splitChild? row12112Orientation.signs box12112_30_gram635_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram635_left := by decide +kernel

private def box12112_30_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram635_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram635_right : Option (Grid 12) := box12112_30_gram635_rightRows.map Grid.ofRows
private theorem box12112_30_gram635_right_eq : splitChild? row12112Orientation.signs box12112_30_gram635_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram635_right := by decide +kernel

private def box12112_30_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram635_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263728372637683865265325382))).map Grid.toRows)
private def box12112_30_gram636_run0 : Option (Grid 12) := box12112_30_gram636_run0Rows.map Grid.ofRows
private theorem box12112_30_gram636_run0_eq : (box12112_30_gram635_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263728372637683865265325382)) = box12112_30_gram636_run0 := by decide +kernel

private theorem box12112_30_gram636_run : box12112_30_gram635_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263728372637683865265325382) = box12112_30_gram636_run0 :=
  box12112_30_gram636_run0_eq

private def box12112_30_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram636_run0 0 0 2 3 (84973634337677) false).map Grid.toRows)
private def box12112_30_gram636_left : Option (Grid 12) := box12112_30_gram636_leftRows.map Grid.ofRows
private theorem box12112_30_gram636_left_eq : splitChild? row12112Orientation.signs box12112_30_gram636_run0 0 0 2 3 (84973634337677) false = box12112_30_gram636_left := by decide +kernel

private def box12112_30_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram636_run0 0 0 2 3 (84973634337677) true).map Grid.toRows)
private def box12112_30_gram636_right : Option (Grid 12) := box12112_30_gram636_rightRows.map Grid.ofRows
private theorem box12112_30_gram636_right_eq : splitChild? row12112Orientation.signs box12112_30_gram636_run0 0 0 2 3 (84973634337677) true = box12112_30_gram636_right := by decide +kernel

private def box12112_30_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram636_left.bind (run row12112Orientation.signs 9 0x619491846483918243818461863281326132))).map Grid.toRows)
private def box12112_30_gram637_run0 : Option (Grid 12) := box12112_30_gram637_run0Rows.map Grid.ofRows
private theorem box12112_30_gram637_run0_eq : (box12112_30_gram636_left.bind (run row12112Orientation.signs 9 0x619491846483918243818461863281326132)) = box12112_30_gram637_run0 := by decide +kernel

private theorem box12112_30_gram637_run : box12112_30_gram636_left.bind (run row12112Orientation.signs 9 0x619491846483918243818461863281326132) = box12112_30_gram637_run0 :=
  box12112_30_gram637_run0_eq

def box12112_30_gram637 : Tree 12 := .close 9 0x619491846483918243818461863281326132
private theorem box12112_30_gram637_checked : box12112_30_gram637.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram636_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram637_run (by decide +kernel)

private def box12112_30_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram636_right.bind (run row12112Orientation.signs 19 0x42b3b463b2634263b372b432648184314321431042107283b263b37286328132613240212130))).map Grid.toRows)
private def box12112_30_gram638_run0 : Option (Grid 12) := box12112_30_gram638_run0Rows.map Grid.ofRows
private theorem box12112_30_gram638_run0_eq : (box12112_30_gram636_right.bind (run row12112Orientation.signs 19 0x42b3b463b2634263b372b432648184314321431042107283b263b37286328132613240212130)) = box12112_30_gram638_run0 := by decide +kernel

private theorem box12112_30_gram638_run : box12112_30_gram636_right.bind (run row12112Orientation.signs 19 0x42b3b463b2634263b372b432648184314321431042107283b263b37286328132613240212130) = box12112_30_gram638_run0 :=
  box12112_30_gram638_run0_eq

def box12112_30_gram638 : Tree 12 := .close 19 0x42b3b463b2634263b372b432648184314321431042107283b263b37286328132613240212130
private theorem box12112_30_gram638_checked : box12112_30_gram638.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram636_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram638_run (by decide +kernel)

def box12112_30_gram636 : Tree 12 := .split 11 0xb263b372b263b372b263728372637683865265325382 2 3 (84973634337677) box12112_30_gram637 box12112_30_gram638
private theorem box12112_30_gram636_checked : box12112_30_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram635_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram636_run box12112_30_gram636_left_eq box12112_30_gram636_right_eq box12112_30_gram637_checked box12112_30_gram638_checked

private def box12112_30_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram635_right.bind (run row12112Orientation.signs 31 0x8641843143216430431042104081403143b26082b387b873b863b263b387b873b863b387b863425154969586b37684657683658286325182865281328032))).map Grid.toRows)
private def box12112_30_gram639_run0 : Option (Grid 12) := box12112_30_gram639_run0Rows.map Grid.ofRows
private theorem box12112_30_gram639_run0_eq : (box12112_30_gram635_right.bind (run row12112Orientation.signs 31 0x8641843143216430431042104081403143b26082b387b873b863b263b387b873b863b387b863425154969586b37684657683658286325182865281328032)) = box12112_30_gram639_run0 := by decide +kernel

private theorem box12112_30_gram639_run : box12112_30_gram635_right.bind (run row12112Orientation.signs 31 0x8641843143216430431042104081403143b26082b387b873b863b263b387b873b863b387b863425154969586b37684657683658286325182865281328032) = box12112_30_gram639_run0 :=
  box12112_30_gram639_run0_eq

def box12112_30_gram639 : Tree 12 := .close 31 0x8641843143216430431042104081403143b26082b387b873b863b263b387b873b863b387b863425154969586b37684657683658286325182865281328032
private theorem box12112_30_gram639_checked : box12112_30_gram639.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram635_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram639_run (by decide +kernel)

def box12112_30_gram635 : Tree 12 := .split 1 0x6132 2 8 (-86013174373093) box12112_30_gram636 box12112_30_gram639
private theorem box12112_30_gram635_checked : box12112_30_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram627_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram635_run box12112_30_gram635_left_eq box12112_30_gram635_right_eq box12112_30_gram636_checked box12112_30_gram639_checked

def box12112_30_gram627 : Tree 12 := .split 2 0x51322130 3 6 (10076956707081) box12112_30_gram628 box12112_30_gram635
private theorem box12112_30_gram627_checked : box12112_30_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram623_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram627_run box12112_30_gram627_left_eq box12112_30_gram627_right_eq box12112_30_gram628_checked box12112_30_gram635_checked

def box12112_30_gram623 : Tree 12 := .split 1 0x4285 2 3 (77102596854238) box12112_30_gram624 box12112_30_gram627
theorem box12112_30_gram623_checked : box12112_30_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram593_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram623_run box12112_30_gram623_left_eq box12112_30_gram623_right_eq box12112_30_gram624_checked box12112_30_gram627_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
