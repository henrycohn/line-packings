module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram564_right.bind (run row12112Orientation.signs 13 0x2130321072832130321061302130321042536582603282312130))).map Grid.toRows)
private def box12112_22_gram772_run0 : Option (Grid 12) := box12112_22_gram772_run0Rows.map Grid.ofRows
private theorem box12112_22_gram772_run0_eq : (box12112_22_gram564_right.bind (run row12112Orientation.signs 13 0x2130321072832130321061302130321042536582603282312130)) = box12112_22_gram772_run0 := by decide +kernel

private theorem box12112_22_gram772_run : box12112_22_gram564_right.bind (run row12112Orientation.signs 13 0x2130321072832130321061302130321042536582603282312130) = box12112_22_gram772_run0 :=
  box12112_22_gram772_run0_eq

private def box12112_22_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram772_run0 0 0 3 6 (65826233626562) false).map Grid.toRows)
private def box12112_22_gram772_left : Option (Grid 12) := box12112_22_gram772_leftRows.map Grid.ofRows
private theorem box12112_22_gram772_left_eq : splitChild? row12112Orientation.signs box12112_22_gram772_run0 0 0 3 6 (65826233626562) false = box12112_22_gram772_left := by decide +kernel

private def box12112_22_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram772_run0 0 0 3 6 (65826233626562) true).map Grid.toRows)
private def box12112_22_gram772_right : Option (Grid 12) := box12112_22_gram772_rightRows.map Grid.ofRows
private theorem box12112_22_gram772_right_eq : splitChild? row12112Orientation.signs box12112_22_gram772_run0 0 0 3 6 (65826233626562) true = box12112_22_gram772_right := by decide +kernel

private theorem box12112_22_gram773_run : box12112_22_gram772_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram772_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram772_left

private def box12112_22_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram772_left 0 0 3 6 (42124539886282) false).map Grid.toRows)
private def box12112_22_gram773_left : Option (Grid 12) := box12112_22_gram773_leftRows.map Grid.ofRows
private theorem box12112_22_gram773_left_eq : splitChild? row12112Orientation.signs box12112_22_gram772_left 0 0 3 6 (42124539886282) false = box12112_22_gram773_left := by decide +kernel

private def box12112_22_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram772_left 0 0 3 6 (42124539886282) true).map Grid.toRows)
private def box12112_22_gram773_right : Option (Grid 12) := box12112_22_gram773_rightRows.map Grid.ofRows
private theorem box12112_22_gram773_right_eq : splitChild? row12112Orientation.signs box12112_22_gram772_left 0 0 3 6 (42124539886282) true = box12112_22_gram773_right := by decide +kernel

private def box12112_22_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram773_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032))).map Grid.toRows)
private def box12112_22_gram774_run0 : Option (Grid 12) := box12112_22_gram774_run0Rows.map Grid.ofRows
private theorem box12112_22_gram774_run0_eq : (box12112_22_gram773_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032)) = box12112_22_gram774_run0 := by decide +kernel

private theorem box12112_22_gram774_run : box12112_22_gram773_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032) = box12112_22_gram774_run0 :=
  box12112_22_gram774_run0_eq

private def box12112_22_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram774_run0 0 0 2 8 (-134062548101483) false).map Grid.toRows)
private def box12112_22_gram774_left : Option (Grid 12) := box12112_22_gram774_leftRows.map Grid.ofRows
private theorem box12112_22_gram774_left_eq : splitChild? row12112Orientation.signs box12112_22_gram774_run0 0 0 2 8 (-134062548101483) false = box12112_22_gram774_left := by decide +kernel

private def box12112_22_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram774_run0 0 0 2 8 (-134062548101483) true).map Grid.toRows)
private def box12112_22_gram774_right : Option (Grid 12) := box12112_22_gram774_rightRows.map Grid.ofRows
private theorem box12112_22_gram774_right_eq : splitChild? row12112Orientation.signs box12112_22_gram774_run0 0 0 2 8 (-134062548101483) true = box12112_22_gram774_right := by decide +kernel

private def box12112_22_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram774_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram775_run0 : Option (Grid 12) := box12112_22_gram775_run0Rows.map Grid.ofRows
private theorem box12112_22_gram775_run0_eq : (box12112_22_gram774_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram775_run0 := by decide +kernel

private theorem box12112_22_gram775_run : box12112_22_gram774_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram775_run0 :=
  box12112_22_gram775_run0_eq

def box12112_22_gram775 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram775_checked : box12112_22_gram775.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram774_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram775_run (by decide +kernel)

private def box12112_22_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram774_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_22_gram776_run0 : Option (Grid 12) := box12112_22_gram776_run0Rows.map Grid.ofRows
private theorem box12112_22_gram776_run0_eq : (box12112_22_gram774_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_22_gram776_run0 := by decide +kernel

private theorem box12112_22_gram776_run : box12112_22_gram774_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_22_gram776_run0 :=
  box12112_22_gram776_run0_eq

private def box12112_22_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram776_run0 0 0 2 3 (92042503969645) false).map Grid.toRows)
private def box12112_22_gram776_left : Option (Grid 12) := box12112_22_gram776_leftRows.map Grid.ofRows
private theorem box12112_22_gram776_left_eq : splitChild? row12112Orientation.signs box12112_22_gram776_run0 0 0 2 3 (92042503969645) false = box12112_22_gram776_left := by decide +kernel

private def box12112_22_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram776_run0 0 0 2 3 (92042503969645) true).map Grid.toRows)
private def box12112_22_gram776_right : Option (Grid 12) := box12112_22_gram776_rightRows.map Grid.ofRows
private theorem box12112_22_gram776_right_eq : splitChild? row12112Orientation.signs box12112_22_gram776_run0 0 0 2 3 (92042503969645) true = box12112_22_gram776_right := by decide +kernel

private def box12112_22_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram776_left.bind (run row12112Orientation.signs 19 0x6194643040634031432142104391403193824391927172839183936281326132603292712130))).map Grid.toRows)
private def box12112_22_gram777_run0 : Option (Grid 12) := box12112_22_gram777_run0Rows.map Grid.ofRows
private theorem box12112_22_gram777_run0_eq : (box12112_22_gram776_left.bind (run row12112Orientation.signs 19 0x6194643040634031432142104391403193824391927172839183936281326132603292712130)) = box12112_22_gram777_run0 := by decide +kernel

private theorem box12112_22_gram777_run : box12112_22_gram776_left.bind (run row12112Orientation.signs 19 0x6194643040634031432142104391403193824391927172839183936281326132603292712130) = box12112_22_gram777_run0 :=
  box12112_22_gram777_run0_eq

def box12112_22_gram777 : Tree 12 := .close 19 0x6194643040634031432142104391403193824391927172839183936281326132603292712130
private theorem box12112_22_gram777_checked : box12112_22_gram777.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram776_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram777_run (by decide +kernel)

private def box12112_22_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram776_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram778_run0 : Option (Grid 12) := box12112_22_gram778_run0Rows.map Grid.ofRows
private theorem box12112_22_gram778_run0_eq : (box12112_22_gram776_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram778_run0 := by decide +kernel

private theorem box12112_22_gram778_run : box12112_22_gram776_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram778_run0 :=
  box12112_22_gram778_run0_eq

def box12112_22_gram778 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram778_checked : box12112_22_gram778.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram776_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram778_run (by decide +kernel)

def box12112_22_gram776 : Tree 12 := .split 1 0x7285 2 3 (92042503969645) box12112_22_gram777 box12112_22_gram778
private theorem box12112_22_gram776_checked : box12112_22_gram776.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram774_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram776_run box12112_22_gram776_left_eq box12112_22_gram776_right_eq box12112_22_gram777_checked box12112_22_gram778_checked

def box12112_22_gram774 : Tree 12 := .split 6 0x752151325120506365326032 2 8 (-134062548101483) box12112_22_gram775 box12112_22_gram776
private theorem box12112_22_gram774_checked : box12112_22_gram774.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram773_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram774_run box12112_22_gram774_left_eq box12112_22_gram774_right_eq box12112_22_gram775_checked box12112_22_gram776_checked

private def box12112_22_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram773_right.bind (run row12112Orientation.signs 10 0x7521728575217285752151325120506365326032))).map Grid.toRows)
private def box12112_22_gram779_run0 : Option (Grid 12) := box12112_22_gram779_run0Rows.map Grid.ofRows
private theorem box12112_22_gram779_run0_eq : (box12112_22_gram773_right.bind (run row12112Orientation.signs 10 0x7521728575217285752151325120506365326032)) = box12112_22_gram779_run0 := by decide +kernel

private theorem box12112_22_gram779_run : box12112_22_gram773_right.bind (run row12112Orientation.signs 10 0x7521728575217285752151325120506365326032) = box12112_22_gram779_run0 :=
  box12112_22_gram779_run0_eq

private def box12112_22_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram779_run0 0 0 2 8 (-134062548101483) false).map Grid.toRows)
private def box12112_22_gram779_left : Option (Grid 12) := box12112_22_gram779_leftRows.map Grid.ofRows
private theorem box12112_22_gram779_left_eq : splitChild? row12112Orientation.signs box12112_22_gram779_run0 0 0 2 8 (-134062548101483) false = box12112_22_gram779_left := by decide +kernel

private def box12112_22_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram779_run0 0 0 2 8 (-134062548101483) true).map Grid.toRows)
private def box12112_22_gram779_right : Option (Grid 12) := box12112_22_gram779_rightRows.map Grid.ofRows
private theorem box12112_22_gram779_right_eq : splitChild? row12112Orientation.signs box12112_22_gram779_run0 0 0 2 8 (-134062548101483) true = box12112_22_gram779_right := by decide +kernel

private def box12112_22_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram779_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram780_run0 : Option (Grid 12) := box12112_22_gram780_run0Rows.map Grid.ofRows
private theorem box12112_22_gram780_run0_eq : (box12112_22_gram779_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram780_run0 := by decide +kernel

private theorem box12112_22_gram780_run : box12112_22_gram779_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram780_run0 :=
  box12112_22_gram780_run0_eq

def box12112_22_gram780 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram780_checked : box12112_22_gram780.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram779_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram780_run (by decide +kernel)

private def box12112_22_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram779_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_22_gram781_run0 : Option (Grid 12) := box12112_22_gram781_run0Rows.map Grid.ofRows
private theorem box12112_22_gram781_run0_eq : (box12112_22_gram779_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_22_gram781_run0 := by decide +kernel

private theorem box12112_22_gram781_run : box12112_22_gram779_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_22_gram781_run0 :=
  box12112_22_gram781_run0_eq

private def box12112_22_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram781_run0 0 0 2 3 (92042503969645) false).map Grid.toRows)
private def box12112_22_gram781_left : Option (Grid 12) := box12112_22_gram781_leftRows.map Grid.ofRows
private theorem box12112_22_gram781_left_eq : splitChild? row12112Orientation.signs box12112_22_gram781_run0 0 0 2 3 (92042503969645) false = box12112_22_gram781_left := by decide +kernel

private def box12112_22_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram781_run0 0 0 2 3 (92042503969645) true).map Grid.toRows)
private def box12112_22_gram781_right : Option (Grid 12) := box12112_22_gram781_rightRows.map Grid.ofRows
private theorem box12112_22_gram781_right_eq : splitChild? row12112Orientation.signs box12112_22_gram781_run0 0 0 2 3 (92042503969645) true = box12112_22_gram781_right := by decide +kernel

private def box12112_22_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram781_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b263b372936292719183b263b3727283b2639362b1628132613292712130))).map Grid.toRows)
private def box12112_22_gram782_run0 : Option (Grid 12) := box12112_22_gram782_run0Rows.map Grid.ofRows
private theorem box12112_22_gram782_run0_eq : (box12112_22_gram781_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b263b372936292719183b263b3727283b2639362b1628132613292712130)) = box12112_22_gram782_run0 := by decide +kernel

private def box12112_22_gram782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram782_run0.bind (run row12112Orientation.signs 3 0xb263b372b263))).map Grid.toRows)
private def box12112_22_gram782_run32 : Option (Grid 12) := box12112_22_gram782_run32Rows.map Grid.ofRows
private theorem box12112_22_gram782_run32_eq : (box12112_22_gram782_run0.bind (run row12112Orientation.signs 3 0xb263b372b263)) = box12112_22_gram782_run32 := by decide +kernel

private theorem box12112_22_gram782_run : box12112_22_gram781_left.bind (run row12112Orientation.signs 35 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b263b372936292719183b263b3727283b2639362b1628132613292712130) = box12112_22_gram782_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b263b372936292719183b263b3727283b2639362b1628132613292712130 box12112_22_gram782_run0_eq (box12112_22_gram782_run32_eq)

private def box12112_22_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram782_run32 0 0 3 6 (53975386756422) false).map Grid.toRows)
private def box12112_22_gram782_left : Option (Grid 12) := box12112_22_gram782_leftRows.map Grid.ofRows
private theorem box12112_22_gram782_left_eq : splitChild? row12112Orientation.signs box12112_22_gram782_run32 0 0 3 6 (53975386756422) false = box12112_22_gram782_left := by decide +kernel

private def box12112_22_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram782_run32 0 0 3 6 (53975386756422) true).map Grid.toRows)
private def box12112_22_gram782_right : Option (Grid 12) := box12112_22_gram782_rightRows.map Grid.ofRows
private theorem box12112_22_gram782_right_eq : splitChild? row12112Orientation.signs box12112_22_gram782_run32 0 0 3 6 (53975386756422) true = box12112_22_gram782_right := by decide +kernel

private def box12112_22_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram782_left.bind (run row12112Orientation.signs 10 0x6194643040634031432143919183936261326032))).map Grid.toRows)
private def box12112_22_gram783_run0 : Option (Grid 12) := box12112_22_gram783_run0Rows.map Grid.ofRows
private theorem box12112_22_gram783_run0_eq : (box12112_22_gram782_left.bind (run row12112Orientation.signs 10 0x6194643040634031432143919183936261326032)) = box12112_22_gram783_run0 := by decide +kernel

private theorem box12112_22_gram783_run : box12112_22_gram782_left.bind (run row12112Orientation.signs 10 0x6194643040634031432143919183936261326032) = box12112_22_gram783_run0 :=
  box12112_22_gram783_run0_eq

def box12112_22_gram783 : Tree 12 := .close 10 0x6194643040634031432143919183936261326032
private theorem box12112_22_gram783_checked : box12112_22_gram783.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram782_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram783_run (by decide +kernel)

private def box12112_22_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram782_right.bind (run row12112Orientation.signs 22 0xb241b42142304296b172b43240314321643042304210b263b37240314321b263b3724391b263b37293626032))).map Grid.toRows)
private def box12112_22_gram784_run0 : Option (Grid 12) := box12112_22_gram784_run0Rows.map Grid.ofRows
private theorem box12112_22_gram784_run0_eq : (box12112_22_gram782_right.bind (run row12112Orientation.signs 22 0xb241b42142304296b172b43240314321643042304210b263b37240314321b263b3724391b263b37293626032)) = box12112_22_gram784_run0 := by decide +kernel

private theorem box12112_22_gram784_run : box12112_22_gram782_right.bind (run row12112Orientation.signs 22 0xb241b42142304296b172b43240314321643042304210b263b37240314321b263b3724391b263b37293626032) = box12112_22_gram784_run0 :=
  box12112_22_gram784_run0_eq

def box12112_22_gram784 : Tree 12 := .close 22 0xb241b42142304296b172b43240314321643042304210b263b37240314321b263b3724391b263b37293626032
private theorem box12112_22_gram784_checked : box12112_22_gram784.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram782_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram784_run (by decide +kernel)

def box12112_22_gram782 : Tree 12 := .split 35 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b263b372936292719183b263b3727283b2639362b1628132613292712130 3 6 (53975386756422) box12112_22_gram783 box12112_22_gram784
private theorem box12112_22_gram782_checked : box12112_22_gram782.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram781_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram782_run box12112_22_gram782_left_eq box12112_22_gram782_right_eq box12112_22_gram783_checked box12112_22_gram784_checked

private def box12112_22_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram781_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram785_run0 : Option (Grid 12) := box12112_22_gram785_run0Rows.map Grid.ofRows
private theorem box12112_22_gram785_run0_eq : (box12112_22_gram781_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram785_run0 := by decide +kernel

private theorem box12112_22_gram785_run : box12112_22_gram781_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram785_run0 :=
  box12112_22_gram785_run0_eq

def box12112_22_gram785 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram785_checked : box12112_22_gram785.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram781_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram785_run (by decide +kernel)

def box12112_22_gram781 : Tree 12 := .split 1 0x7285 2 3 (92042503969645) box12112_22_gram782 box12112_22_gram785
private theorem box12112_22_gram781_checked : box12112_22_gram781.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram779_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram781_run box12112_22_gram781_left_eq box12112_22_gram781_right_eq box12112_22_gram782_checked box12112_22_gram785_checked

def box12112_22_gram779 : Tree 12 := .split 10 0x7521728575217285752151325120506365326032 2 8 (-134062548101483) box12112_22_gram780 box12112_22_gram781
private theorem box12112_22_gram779_checked : box12112_22_gram779.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram773_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram779_run box12112_22_gram779_left_eq box12112_22_gram779_right_eq box12112_22_gram780_checked box12112_22_gram781_checked

def box12112_22_gram773 : Tree 12 := .split 0 0x0 3 6 (42124539886282) box12112_22_gram774 box12112_22_gram779
private theorem box12112_22_gram773_checked : box12112_22_gram773.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram772_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram773_run box12112_22_gram773_left_eq box12112_22_gram773_right_eq box12112_22_gram774_checked box12112_22_gram779_checked

private theorem box12112_22_gram786_run : box12112_22_gram772_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram772_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram772_right

private def box12112_22_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram772_right 0 0 3 6 (89527927366841) false).map Grid.toRows)
private def box12112_22_gram786_left : Option (Grid 12) := box12112_22_gram786_leftRows.map Grid.ofRows
private theorem box12112_22_gram786_left_eq : splitChild? row12112Orientation.signs box12112_22_gram772_right 0 0 3 6 (89527927366841) false = box12112_22_gram786_left := by decide +kernel

private def box12112_22_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram772_right 0 0 3 6 (89527927366841) true).map Grid.toRows)
private def box12112_22_gram786_right : Option (Grid 12) := box12112_22_gram786_rightRows.map Grid.ofRows
private theorem box12112_22_gram786_right_eq : splitChild? row12112Orientation.signs box12112_22_gram772_right 0 0 3 6 (89527927366841) true = box12112_22_gram786_right := by decide +kernel

private def box12112_22_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram786_left.bind (run row12112Orientation.signs 3 0x516265326132))).map Grid.toRows)
private def box12112_22_gram787_run0 : Option (Grid 12) := box12112_22_gram787_run0Rows.map Grid.ofRows
private theorem box12112_22_gram787_run0_eq : (box12112_22_gram786_left.bind (run row12112Orientation.signs 3 0x516265326132)) = box12112_22_gram787_run0 := by decide +kernel

private theorem box12112_22_gram787_run : box12112_22_gram786_left.bind (run row12112Orientation.signs 3 0x516265326132) = box12112_22_gram787_run0 :=
  box12112_22_gram787_run0_eq

private def box12112_22_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram787_run0 0 0 2 8 (-134062548101483) false).map Grid.toRows)
private def box12112_22_gram787_left : Option (Grid 12) := box12112_22_gram787_leftRows.map Grid.ofRows
private theorem box12112_22_gram787_left_eq : splitChild? row12112Orientation.signs box12112_22_gram787_run0 0 0 2 8 (-134062548101483) false = box12112_22_gram787_left := by decide +kernel

private def box12112_22_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram787_run0 0 0 2 8 (-134062548101483) true).map Grid.toRows)
private def box12112_22_gram787_right : Option (Grid 12) := box12112_22_gram787_rightRows.map Grid.ofRows
private theorem box12112_22_gram787_right_eq : splitChild? row12112Orientation.signs box12112_22_gram787_run0 0 0 2 8 (-134062548101483) true = box12112_22_gram787_right := by decide +kernel

private def box12112_22_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram787_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram788_run0 : Option (Grid 12) := box12112_22_gram788_run0Rows.map Grid.ofRows
private theorem box12112_22_gram788_run0_eq : (box12112_22_gram787_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram788_run0 := by decide +kernel

private theorem box12112_22_gram788_run : box12112_22_gram787_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram788_run0 :=
  box12112_22_gram788_run0_eq

def box12112_22_gram788 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram788_checked : box12112_22_gram788.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram787_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram788_run (by decide +kernel)

private theorem box12112_22_gram789_run : box12112_22_gram787_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram787_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram787_right

private def box12112_22_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram787_right 0 0 2 3 (92042503969645) false).map Grid.toRows)
private def box12112_22_gram789_left : Option (Grid 12) := box12112_22_gram789_leftRows.map Grid.ofRows
private theorem box12112_22_gram789_left_eq : splitChild? row12112Orientation.signs box12112_22_gram787_right 0 0 2 3 (92042503969645) false = box12112_22_gram789_left := by decide +kernel

private def box12112_22_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram787_right 0 0 2 3 (92042503969645) true).map Grid.toRows)
private def box12112_22_gram789_right : Option (Grid 12) := box12112_22_gram789_rightRows.map Grid.ofRows
private theorem box12112_22_gram789_right_eq : splitChild? row12112Orientation.signs box12112_22_gram787_right 0 0 2 3 (92042503969645) true = box12112_22_gram789_right := by decide +kernel

private def box12112_22_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram789_left.bind (run row12112Orientation.signs 18 0xb263b3724210b263b3724031b26372854391752172839362b16291626132513292712130))).map Grid.toRows)
private def box12112_22_gram790_run0 : Option (Grid 12) := box12112_22_gram790_run0Rows.map Grid.ofRows
private theorem box12112_22_gram790_run0_eq : (box12112_22_gram789_left.bind (run row12112Orientation.signs 18 0xb263b3724210b263b3724031b26372854391752172839362b16291626132513292712130)) = box12112_22_gram790_run0 := by decide +kernel

private theorem box12112_22_gram790_run : box12112_22_gram789_left.bind (run row12112Orientation.signs 18 0xb263b3724210b263b3724031b26372854391752172839362b16291626132513292712130) = box12112_22_gram790_run0 :=
  box12112_22_gram790_run0_eq

private def box12112_22_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram790_run0 0 0 3 6 (77677080496701) false).map Grid.toRows)
private def box12112_22_gram790_left : Option (Grid 12) := box12112_22_gram790_leftRows.map Grid.ofRows
private theorem box12112_22_gram790_left_eq : splitChild? row12112Orientation.signs box12112_22_gram790_run0 0 0 3 6 (77677080496701) false = box12112_22_gram790_left := by decide +kernel

private def box12112_22_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram790_run0 0 0 3 6 (77677080496701) true).map Grid.toRows)
private def box12112_22_gram790_right : Option (Grid 12) := box12112_22_gram790_rightRows.map Grid.ofRows
private theorem box12112_22_gram790_right_eq : splitChild? row12112Orientation.signs box12112_22_gram790_run0 0 0 3 6 (77677080496701) true = box12112_22_gram790_right := by decide +kernel

private def box12112_22_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram790_left.bind (run row12112Orientation.signs 22 0xb241b42142304296b172b432432164304210b263b37240314321b263b3724391b263b3729362916261326032))).map Grid.toRows)
private def box12112_22_gram791_run0 : Option (Grid 12) := box12112_22_gram791_run0Rows.map Grid.ofRows
private theorem box12112_22_gram791_run0_eq : (box12112_22_gram790_left.bind (run row12112Orientation.signs 22 0xb241b42142304296b172b432432164304210b263b37240314321b263b3724391b263b3729362916261326032)) = box12112_22_gram791_run0 := by decide +kernel

private theorem box12112_22_gram791_run : box12112_22_gram790_left.bind (run row12112Orientation.signs 22 0xb241b42142304296b172b432432164304210b263b37240314321b263b3724391b263b3729362916261326032) = box12112_22_gram791_run0 :=
  box12112_22_gram791_run0_eq

def box12112_22_gram791 : Tree 12 := .close 22 0xb241b42142304296b172b432432164304210b263b37240314321b263b3724391b263b3729362916261326032
private theorem box12112_22_gram791_checked : box12112_22_gram791.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram790_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram791_run (by decide +kernel)

private def box12112_22_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram790_right.bind (run row12112Orientation.signs 26 0xb172b142b432b241b421432142304296b372b172b43240314321643042304210b263b372403143214391b263b372916261326032))).map Grid.toRows)
private def box12112_22_gram792_run0 : Option (Grid 12) := box12112_22_gram792_run0Rows.map Grid.ofRows
private theorem box12112_22_gram792_run0_eq : (box12112_22_gram790_right.bind (run row12112Orientation.signs 26 0xb172b142b432b241b421432142304296b372b172b43240314321643042304210b263b372403143214391b263b372916261326032)) = box12112_22_gram792_run0 := by decide +kernel

private theorem box12112_22_gram792_run : box12112_22_gram790_right.bind (run row12112Orientation.signs 26 0xb172b142b432b241b421432142304296b372b172b43240314321643042304210b263b372403143214391b263b372916261326032) = box12112_22_gram792_run0 :=
  box12112_22_gram792_run0_eq

def box12112_22_gram792 : Tree 12 := .close 26 0xb172b142b432b241b421432142304296b372b172b43240314321643042304210b263b372403143214391b263b372916261326032
private theorem box12112_22_gram792_checked : box12112_22_gram792.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram790_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram792_run (by decide +kernel)

def box12112_22_gram790 : Tree 12 := .split 18 0xb263b3724210b263b3724031b26372854391752172839362b16291626132513292712130 3 6 (77677080496701) box12112_22_gram791 box12112_22_gram792
private theorem box12112_22_gram790_checked : box12112_22_gram790.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram789_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram790_run box12112_22_gram790_left_eq box12112_22_gram790_right_eq box12112_22_gram791_checked box12112_22_gram792_checked

private def box12112_22_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram789_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram793_run0 : Option (Grid 12) := box12112_22_gram793_run0Rows.map Grid.ofRows
private theorem box12112_22_gram793_run0_eq : (box12112_22_gram789_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram793_run0 := by decide +kernel

private theorem box12112_22_gram793_run : box12112_22_gram789_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram793_run0 :=
  box12112_22_gram793_run0_eq

def box12112_22_gram793 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram793_checked : box12112_22_gram793.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram789_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram793_run (by decide +kernel)

def box12112_22_gram789 : Tree 12 := .split 0 0x0 2 3 (92042503969645) box12112_22_gram790 box12112_22_gram793
private theorem box12112_22_gram789_checked : box12112_22_gram789.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram787_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram789_run box12112_22_gram789_left_eq box12112_22_gram789_right_eq box12112_22_gram790_checked box12112_22_gram793_checked

def box12112_22_gram787 : Tree 12 := .split 3 0x516265326132 2 8 (-134062548101483) box12112_22_gram788 box12112_22_gram789
private theorem box12112_22_gram787_checked : box12112_22_gram787.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram786_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram787_run box12112_22_gram787_left_eq box12112_22_gram787_right_eq box12112_22_gram788_checked box12112_22_gram789_checked

private def box12112_22_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram786_right.bind (run row12112Orientation.signs 7 0xb12051207683b063506365326032))).map Grid.toRows)
private def box12112_22_gram794_run0 : Option (Grid 12) := box12112_22_gram794_run0Rows.map Grid.ofRows
private theorem box12112_22_gram794_run0_eq : (box12112_22_gram786_right.bind (run row12112Orientation.signs 7 0xb12051207683b063506365326032)) = box12112_22_gram794_run0 := by decide +kernel

private theorem box12112_22_gram794_run : box12112_22_gram786_right.bind (run row12112Orientation.signs 7 0xb12051207683b063506365326032) = box12112_22_gram794_run0 :=
  box12112_22_gram794_run0_eq

private def box12112_22_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram794_run0 0 0 2 8 (-134062548101483) false).map Grid.toRows)
private def box12112_22_gram794_left : Option (Grid 12) := box12112_22_gram794_leftRows.map Grid.ofRows
private theorem box12112_22_gram794_left_eq : splitChild? row12112Orientation.signs box12112_22_gram794_run0 0 0 2 8 (-134062548101483) false = box12112_22_gram794_left := by decide +kernel

private def box12112_22_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram794_run0 0 0 2 8 (-134062548101483) true).map Grid.toRows)
private def box12112_22_gram794_right : Option (Grid 12) := box12112_22_gram794_rightRows.map Grid.ofRows
private theorem box12112_22_gram794_right_eq : splitChild? row12112Orientation.signs box12112_22_gram794_run0 0 0 2 8 (-134062548101483) true = box12112_22_gram794_right := by decide +kernel

private def box12112_22_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram794_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram795_run0 : Option (Grid 12) := box12112_22_gram795_run0Rows.map Grid.ofRows
private theorem box12112_22_gram795_run0_eq : (box12112_22_gram794_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram795_run0 := by decide +kernel

private theorem box12112_22_gram795_run : box12112_22_gram794_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram795_run0 :=
  box12112_22_gram795_run0_eq

def box12112_22_gram795 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram795_checked : box12112_22_gram795.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram794_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram795_run (by decide +kernel)

private theorem box12112_22_gram796_run : box12112_22_gram794_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram794_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram794_right

private def box12112_22_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram794_right 0 0 2 3 (92042503969645) false).map Grid.toRows)
private def box12112_22_gram796_left : Option (Grid 12) := box12112_22_gram796_leftRows.map Grid.ofRows
private theorem box12112_22_gram796_left_eq : splitChild? row12112Orientation.signs box12112_22_gram794_right 0 0 2 3 (92042503969645) false = box12112_22_gram796_left := by decide +kernel

private def box12112_22_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram794_right 0 0 2 3 (92042503969645) true).map Grid.toRows)
private def box12112_22_gram796_right : Option (Grid 12) := box12112_22_gram796_rightRows.map Grid.ofRows
private theorem box12112_22_gram796_right_eq : splitChild? row12112Orientation.signs box12112_22_gram794_right 0 0 2 3 (92042503969645) true = box12112_22_gram796_right := by decide +kernel

private def box12112_22_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram796_left.bind (run row12112Orientation.signs 32 0xb241b4214296b172b241b421643042304296b263b372b172b362b43240314321643042304296b263b37240314321643042304210b263b372b362403143214210b263b3724391403172859362439192717521728572837563b2639362916261325132603292712130))).map Grid.toRows)
private def box12112_22_gram797_run0 : Option (Grid 12) := box12112_22_gram797_run0Rows.map Grid.ofRows
private theorem box12112_22_gram797_run0_eq : (box12112_22_gram796_left.bind (run row12112Orientation.signs 32 0xb241b4214296b172b241b421643042304296b263b372b172b362b43240314321643042304296b263b37240314321643042304210b263b372b362403143214210b263b3724391403172859362439192717521728572837563b2639362916261325132603292712130)) = box12112_22_gram797_run0 := by decide +kernel

private def box12112_22_gram797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram797_run0.bind (run row12112Orientation.signs 20 0xb241b4214296b172b241b421643042304296b263b372b172b362b43240314321643042304296b263))).map Grid.toRows)
private def box12112_22_gram797_run32 : Option (Grid 12) := box12112_22_gram797_run32Rows.map Grid.ofRows
private theorem box12112_22_gram797_run32_eq : (box12112_22_gram797_run0.bind (run row12112Orientation.signs 20 0xb241b4214296b172b241b421643042304296b263b372b172b362b43240314321643042304296b263)) = box12112_22_gram797_run32 := by decide +kernel

private theorem box12112_22_gram797_run : box12112_22_gram796_left.bind (run row12112Orientation.signs 52 0xb241b4214296b172b241b421643042304296b263b372b172b362b43240314321643042304296b263b37240314321643042304210b263b372b362403143214210b263b3724391403172859362439192717521728572837563b2639362916261325132603292712130) = box12112_22_gram797_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb241b4214296b172b241b421643042304296b263b372b172b362b43240314321643042304296b263b37240314321643042304210b263b372b362403143214210b263b3724391403172859362439192717521728572837563b2639362916261325132603292712130 box12112_22_gram797_run0_eq (box12112_22_gram797_run32_eq)

def box12112_22_gram797 : Tree 12 := .close 52 0xb241b4214296b172b241b421643042304296b263b372b172b362b43240314321643042304296b263b37240314321643042304210b263b372b362403143214210b263b3724391403172859362439192717521728572837563b2639362916261325132603292712130
private theorem box12112_22_gram797_checked : box12112_22_gram797.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram796_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram797_run (by decide +kernel)

private def box12112_22_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram796_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram798_run0 : Option (Grid 12) := box12112_22_gram798_run0Rows.map Grid.ofRows
private theorem box12112_22_gram798_run0_eq : (box12112_22_gram796_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram798_run0 := by decide +kernel

private theorem box12112_22_gram798_run : box12112_22_gram796_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram798_run0 :=
  box12112_22_gram798_run0_eq

def box12112_22_gram798 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram798_checked : box12112_22_gram798.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram796_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram798_run (by decide +kernel)

def box12112_22_gram796 : Tree 12 := .split 0 0x0 2 3 (92042503969645) box12112_22_gram797 box12112_22_gram798
private theorem box12112_22_gram796_checked : box12112_22_gram796.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram794_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram796_run box12112_22_gram796_left_eq box12112_22_gram796_right_eq box12112_22_gram797_checked box12112_22_gram798_checked

def box12112_22_gram794 : Tree 12 := .split 7 0xb12051207683b063506365326032 2 8 (-134062548101483) box12112_22_gram795 box12112_22_gram796
private theorem box12112_22_gram794_checked : box12112_22_gram794.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram786_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram794_run box12112_22_gram794_left_eq box12112_22_gram794_right_eq box12112_22_gram795_checked box12112_22_gram796_checked

def box12112_22_gram786 : Tree 12 := .split 0 0x0 3 6 (89527927366841) box12112_22_gram787 box12112_22_gram794
private theorem box12112_22_gram786_checked : box12112_22_gram786.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram772_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram786_run box12112_22_gram786_left_eq box12112_22_gram786_right_eq box12112_22_gram787_checked box12112_22_gram794_checked

def box12112_22_gram772 : Tree 12 := .split 13 0x2130321072832130321061302130321042536582603282312130 3 6 (65826233626562) box12112_22_gram773 box12112_22_gram786
theorem box12112_22_gram772_checked : box12112_22_gram772.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram564_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram772_run box12112_22_gram772_left_eq box12112_22_gram772_right_eq box12112_22_gram773_checked box12112_22_gram786_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
