module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_18_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram472_right.bind (run row12112Orientation.signs 14 0x32102130321072832130321061302130321042536582603282312130))).map Grid.toRows)
private def box12112_18_gram632_run0 : Option (Grid 12) := box12112_18_gram632_run0Rows.map Grid.ofRows
private theorem box12112_18_gram632_run0_eq : (box12112_18_gram472_right.bind (run row12112Orientation.signs 14 0x32102130321072832130321061302130321042536582603282312130)) = box12112_18_gram632_run0 := by decide +kernel

private theorem box12112_18_gram632_run : box12112_18_gram472_right.bind (run row12112Orientation.signs 14 0x32102130321072832130321061302130321042536582603282312130) = box12112_18_gram632_run0 :=
  box12112_18_gram632_run0_eq

private def box12112_18_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram632_run0 0 0 3 6 (64391220588719) false).map Grid.toRows)
private def box12112_18_gram632_left : Option (Grid 12) := box12112_18_gram632_leftRows.map Grid.ofRows
private theorem box12112_18_gram632_left_eq : splitChild? row12112Orientation.signs box12112_18_gram632_run0 0 0 3 6 (64391220588719) false = box12112_18_gram632_left := by decide +kernel

private def box12112_18_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram632_run0 0 0 3 6 (64391220588719) true).map Grid.toRows)
private def box12112_18_gram632_right : Option (Grid 12) := box12112_18_gram632_rightRows.map Grid.ofRows
private theorem box12112_18_gram632_right_eq : splitChild? row12112Orientation.signs box12112_18_gram632_run0 0 0 3 6 (64391220588719) true = box12112_18_gram632_right := by decide +kernel

private theorem box12112_18_gram633_run : box12112_18_gram632_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram632_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram632_left

private def box12112_18_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram632_left 0 0 3 6 (40573503311110) false).map Grid.toRows)
private def box12112_18_gram633_left : Option (Grid 12) := box12112_18_gram633_leftRows.map Grid.ofRows
private theorem box12112_18_gram633_left_eq : splitChild? row12112Orientation.signs box12112_18_gram632_left 0 0 3 6 (40573503311110) false = box12112_18_gram633_left := by decide +kernel

private def box12112_18_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram632_left 0 0 3 6 (40573503311110) true).map Grid.toRows)
private def box12112_18_gram633_right : Option (Grid 12) := box12112_18_gram633_rightRows.map Grid.ofRows
private theorem box12112_18_gram633_right_eq : splitChild? row12112Orientation.signs box12112_18_gram632_left 0 0 3 6 (40573503311110) true = box12112_18_gram633_right := by decide +kernel

private def box12112_18_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram633_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032))).map Grid.toRows)
private def box12112_18_gram634_run0 : Option (Grid 12) := box12112_18_gram634_run0Rows.map Grid.ofRows
private theorem box12112_18_gram634_run0_eq : (box12112_18_gram633_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032)) = box12112_18_gram634_run0 := by decide +kernel

private theorem box12112_18_gram634_run : box12112_18_gram633_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032) = box12112_18_gram634_run0 :=
  box12112_18_gram634_run0_eq

private def box12112_18_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram634_run0 0 0 2 8 (-133653251898785) false).map Grid.toRows)
private def box12112_18_gram634_left : Option (Grid 12) := box12112_18_gram634_leftRows.map Grid.ofRows
private theorem box12112_18_gram634_left_eq : splitChild? row12112Orientation.signs box12112_18_gram634_run0 0 0 2 8 (-133653251898785) false = box12112_18_gram634_left := by decide +kernel

private def box12112_18_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram634_run0 0 0 2 8 (-133653251898785) true).map Grid.toRows)
private def box12112_18_gram634_right : Option (Grid 12) := box12112_18_gram634_rightRows.map Grid.ofRows
private theorem box12112_18_gram634_right_eq : splitChild? row12112Orientation.signs box12112_18_gram634_run0 0 0 2 8 (-133653251898785) true = box12112_18_gram634_right := by decide +kernel

private def box12112_18_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram634_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_18_gram635_run0 : Option (Grid 12) := box12112_18_gram635_run0Rows.map Grid.ofRows
private theorem box12112_18_gram635_run0_eq : (box12112_18_gram634_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_18_gram635_run0 := by decide +kernel

private theorem box12112_18_gram635_run : box12112_18_gram634_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_18_gram635_run0 :=
  box12112_18_gram635_run0_eq

def box12112_18_gram635 : Tree 12 := .close 1 0x8032
private theorem box12112_18_gram635_checked : box12112_18_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram634_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram635_run (by decide +kernel)

private def box12112_18_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram634_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_18_gram636_run0 : Option (Grid 12) := box12112_18_gram636_run0Rows.map Grid.ofRows
private theorem box12112_18_gram636_run0_eq : (box12112_18_gram634_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_18_gram636_run0 := by decide +kernel

private theorem box12112_18_gram636_run : box12112_18_gram634_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_18_gram636_run0 :=
  box12112_18_gram636_run0_eq

private def box12112_18_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram636_run0 0 0 2 3 (91050190515800) false).map Grid.toRows)
private def box12112_18_gram636_left : Option (Grid 12) := box12112_18_gram636_leftRows.map Grid.ofRows
private theorem box12112_18_gram636_left_eq : splitChild? row12112Orientation.signs box12112_18_gram636_run0 0 0 2 3 (91050190515800) false = box12112_18_gram636_left := by decide +kernel

private def box12112_18_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram636_run0 0 0 2 3 (91050190515800) true).map Grid.toRows)
private def box12112_18_gram636_right : Option (Grid 12) := box12112_18_gram636_rightRows.map Grid.ofRows
private theorem box12112_18_gram636_right_eq : splitChild? row12112Orientation.signs box12112_18_gram636_run0 0 0 2 3 (91050190515800) true = box12112_18_gram636_right := by decide +kernel

private def box12112_18_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram636_left.bind (run row12112Orientation.signs 15 0x619464304031432143919382927142107283918393628132613292712130))).map Grid.toRows)
private def box12112_18_gram637_run0 : Option (Grid 12) := box12112_18_gram637_run0Rows.map Grid.ofRows
private theorem box12112_18_gram637_run0_eq : (box12112_18_gram636_left.bind (run row12112Orientation.signs 15 0x619464304031432143919382927142107283918393628132613292712130)) = box12112_18_gram637_run0 := by decide +kernel

private theorem box12112_18_gram637_run : box12112_18_gram636_left.bind (run row12112Orientation.signs 15 0x619464304031432143919382927142107283918393628132613292712130) = box12112_18_gram637_run0 :=
  box12112_18_gram637_run0_eq

def box12112_18_gram637 : Tree 12 := .close 15 0x619464304031432143919382927142107283918393628132613292712130
private theorem box12112_18_gram637_checked : box12112_18_gram637.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram636_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram637_run (by decide +kernel)

private def box12112_18_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram636_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_18_gram638_run0 : Option (Grid 12) := box12112_18_gram638_run0Rows.map Grid.ofRows
private theorem box12112_18_gram638_run0_eq : (box12112_18_gram636_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_18_gram638_run0 := by decide +kernel

private theorem box12112_18_gram638_run : box12112_18_gram636_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_18_gram638_run0 :=
  box12112_18_gram638_run0_eq

def box12112_18_gram638 : Tree 12 := .close 1 0x8032
private theorem box12112_18_gram638_checked : box12112_18_gram638.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram636_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram638_run (by decide +kernel)

def box12112_18_gram636 : Tree 12 := .split 1 0x7285 2 3 (91050190515800) box12112_18_gram637 box12112_18_gram638
private theorem box12112_18_gram636_checked : box12112_18_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram634_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram636_run box12112_18_gram636_left_eq box12112_18_gram636_right_eq box12112_18_gram637_checked box12112_18_gram638_checked

def box12112_18_gram634 : Tree 12 := .split 6 0x752151325120506365326032 2 8 (-133653251898785) box12112_18_gram635 box12112_18_gram636
private theorem box12112_18_gram634_checked : box12112_18_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram633_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram634_run box12112_18_gram634_left_eq box12112_18_gram634_right_eq box12112_18_gram635_checked box12112_18_gram636_checked

private def box12112_18_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram633_right.bind (run row12112Orientation.signs 6 0x752151325120506365326032))).map Grid.toRows)
private def box12112_18_gram639_run0 : Option (Grid 12) := box12112_18_gram639_run0Rows.map Grid.ofRows
private theorem box12112_18_gram639_run0_eq : (box12112_18_gram633_right.bind (run row12112Orientation.signs 6 0x752151325120506365326032)) = box12112_18_gram639_run0 := by decide +kernel

private theorem box12112_18_gram639_run : box12112_18_gram633_right.bind (run row12112Orientation.signs 6 0x752151325120506365326032) = box12112_18_gram639_run0 :=
  box12112_18_gram639_run0_eq

private def box12112_18_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram639_run0 0 0 2 8 (-133653251898785) false).map Grid.toRows)
private def box12112_18_gram639_left : Option (Grid 12) := box12112_18_gram639_leftRows.map Grid.ofRows
private theorem box12112_18_gram639_left_eq : splitChild? row12112Orientation.signs box12112_18_gram639_run0 0 0 2 8 (-133653251898785) false = box12112_18_gram639_left := by decide +kernel

private def box12112_18_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram639_run0 0 0 2 8 (-133653251898785) true).map Grid.toRows)
private def box12112_18_gram639_right : Option (Grid 12) := box12112_18_gram639_rightRows.map Grid.ofRows
private theorem box12112_18_gram639_right_eq : splitChild? row12112Orientation.signs box12112_18_gram639_run0 0 0 2 8 (-133653251898785) true = box12112_18_gram639_right := by decide +kernel

private def box12112_18_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram639_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_18_gram640_run0 : Option (Grid 12) := box12112_18_gram640_run0Rows.map Grid.ofRows
private theorem box12112_18_gram640_run0_eq : (box12112_18_gram639_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_18_gram640_run0 := by decide +kernel

private theorem box12112_18_gram640_run : box12112_18_gram639_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_18_gram640_run0 :=
  box12112_18_gram640_run0_eq

def box12112_18_gram640 : Tree 12 := .close 1 0x8032
private theorem box12112_18_gram640_checked : box12112_18_gram640.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram639_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram640_run (by decide +kernel)

private def box12112_18_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram639_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_18_gram641_run0 : Option (Grid 12) := box12112_18_gram641_run0Rows.map Grid.ofRows
private theorem box12112_18_gram641_run0_eq : (box12112_18_gram639_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_18_gram641_run0 := by decide +kernel

private theorem box12112_18_gram641_run : box12112_18_gram639_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_18_gram641_run0 :=
  box12112_18_gram641_run0_eq

private def box12112_18_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram641_run0 0 0 2 3 (91050190515800) false).map Grid.toRows)
private def box12112_18_gram641_left : Option (Grid 12) := box12112_18_gram641_leftRows.map Grid.ofRows
private theorem box12112_18_gram641_left_eq : splitChild? row12112Orientation.signs box12112_18_gram641_run0 0 0 2 3 (91050190515800) false = box12112_18_gram641_left := by decide +kernel

private def box12112_18_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram641_run0 0 0 2 3 (91050190515800) true).map Grid.toRows)
private def box12112_18_gram641_right : Option (Grid 12) := box12112_18_gram641_rightRows.map Grid.ofRows
private theorem box12112_18_gram641_right_eq : splitChild? row12112Orientation.signs box12112_18_gram641_run0 0 0 2 3 (91050190515800) true = box12112_18_gram641_right := by decide +kernel

private def box12112_18_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram641_left.bind (run row12112Orientation.signs 11 0x42104031439193629271728391839362813292712130))).map Grid.toRows)
private def box12112_18_gram642_run0 : Option (Grid 12) := box12112_18_gram642_run0Rows.map Grid.ofRows
private theorem box12112_18_gram642_run0_eq : (box12112_18_gram641_left.bind (run row12112Orientation.signs 11 0x42104031439193629271728391839362813292712130)) = box12112_18_gram642_run0 := by decide +kernel

private theorem box12112_18_gram642_run : box12112_18_gram641_left.bind (run row12112Orientation.signs 11 0x42104031439193629271728391839362813292712130) = box12112_18_gram642_run0 :=
  box12112_18_gram642_run0_eq

private def box12112_18_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram642_run0 0 0 3 6 (52482361949914) false).map Grid.toRows)
private def box12112_18_gram642_left : Option (Grid 12) := box12112_18_gram642_leftRows.map Grid.ofRows
private theorem box12112_18_gram642_left_eq : splitChild? row12112Orientation.signs box12112_18_gram642_run0 0 0 3 6 (52482361949914) false = box12112_18_gram642_left := by decide +kernel

private def box12112_18_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram642_run0 0 0 3 6 (52482361949914) true).map Grid.toRows)
private def box12112_18_gram642_right : Option (Grid 12) := box12112_18_gram642_rightRows.map Grid.ofRows
private theorem box12112_18_gram642_right_eq : splitChild? row12112Orientation.signs box12112_18_gram642_run0 0 0 3 6 (52482361949914) true = box12112_18_gram642_right := by decide +kernel

private def box12112_18_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram642_left.bind (run row12112Orientation.signs 9 0x619464304031432143919183936261326032))).map Grid.toRows)
private def box12112_18_gram643_run0 : Option (Grid 12) := box12112_18_gram643_run0Rows.map Grid.ofRows
private theorem box12112_18_gram643_run0_eq : (box12112_18_gram642_left.bind (run row12112Orientation.signs 9 0x619464304031432143919183936261326032)) = box12112_18_gram643_run0 := by decide +kernel

private theorem box12112_18_gram643_run : box12112_18_gram642_left.bind (run row12112Orientation.signs 9 0x619464304031432143919183936261326032) = box12112_18_gram643_run0 :=
  box12112_18_gram643_run0_eq

def box12112_18_gram643 : Tree 12 := .close 9 0x619464304031432143919183936261326032
private theorem box12112_18_gram643_checked : box12112_18_gram643.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram642_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram643_run (by decide +kernel)

private def box12112_18_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram642_right.bind (run row12112Orientation.signs 10 0x6031632161946430403143214391936261326032))).map Grid.toRows)
private def box12112_18_gram644_run0 : Option (Grid 12) := box12112_18_gram644_run0Rows.map Grid.ofRows
private theorem box12112_18_gram644_run0_eq : (box12112_18_gram642_right.bind (run row12112Orientation.signs 10 0x6031632161946430403143214391936261326032)) = box12112_18_gram644_run0 := by decide +kernel

private theorem box12112_18_gram644_run : box12112_18_gram642_right.bind (run row12112Orientation.signs 10 0x6031632161946430403143214391936261326032) = box12112_18_gram644_run0 :=
  box12112_18_gram644_run0_eq

def box12112_18_gram644 : Tree 12 := .close 10 0x6031632161946430403143214391936261326032
private theorem box12112_18_gram644_checked : box12112_18_gram644.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram642_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram644_run (by decide +kernel)

def box12112_18_gram642 : Tree 12 := .split 11 0x42104031439193629271728391839362813292712130 3 6 (52482361949914) box12112_18_gram643 box12112_18_gram644
private theorem box12112_18_gram642_checked : box12112_18_gram642.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram641_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram642_run box12112_18_gram642_left_eq box12112_18_gram642_right_eq box12112_18_gram643_checked box12112_18_gram644_checked

private def box12112_18_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram641_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_18_gram645_run0 : Option (Grid 12) := box12112_18_gram645_run0Rows.map Grid.ofRows
private theorem box12112_18_gram645_run0_eq : (box12112_18_gram641_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_18_gram645_run0 := by decide +kernel

private theorem box12112_18_gram645_run : box12112_18_gram641_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_18_gram645_run0 :=
  box12112_18_gram645_run0_eq

def box12112_18_gram645 : Tree 12 := .close 1 0x8032
private theorem box12112_18_gram645_checked : box12112_18_gram645.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram641_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram645_run (by decide +kernel)

def box12112_18_gram641 : Tree 12 := .split 1 0x7285 2 3 (91050190515800) box12112_18_gram642 box12112_18_gram645
private theorem box12112_18_gram641_checked : box12112_18_gram641.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram639_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram641_run box12112_18_gram641_left_eq box12112_18_gram641_right_eq box12112_18_gram642_checked box12112_18_gram645_checked

def box12112_18_gram639 : Tree 12 := .split 6 0x752151325120506365326032 2 8 (-133653251898785) box12112_18_gram640 box12112_18_gram641
private theorem box12112_18_gram639_checked : box12112_18_gram639.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram633_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram639_run box12112_18_gram639_left_eq box12112_18_gram639_right_eq box12112_18_gram640_checked box12112_18_gram641_checked

def box12112_18_gram633 : Tree 12 := .split 0 0x0 3 6 (40573503311110) box12112_18_gram634 box12112_18_gram639
private theorem box12112_18_gram633_checked : box12112_18_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram632_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram633_run box12112_18_gram633_left_eq box12112_18_gram633_right_eq box12112_18_gram634_checked box12112_18_gram639_checked

private theorem box12112_18_gram646_run : box12112_18_gram632_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram632_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram632_right

private def box12112_18_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram632_right 0 0 3 6 (88208937866328) false).map Grid.toRows)
private def box12112_18_gram646_left : Option (Grid 12) := box12112_18_gram646_leftRows.map Grid.ofRows
private theorem box12112_18_gram646_left_eq : splitChild? row12112Orientation.signs box12112_18_gram632_right 0 0 3 6 (88208937866328) false = box12112_18_gram646_left := by decide +kernel

private def box12112_18_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram632_right 0 0 3 6 (88208937866328) true).map Grid.toRows)
private def box12112_18_gram646_right : Option (Grid 12) := box12112_18_gram646_rightRows.map Grid.ofRows
private theorem box12112_18_gram646_right_eq : splitChild? row12112Orientation.signs box12112_18_gram632_right 0 0 3 6 (88208937866328) true = box12112_18_gram646_right := by decide +kernel

private def box12112_18_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram646_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032))).map Grid.toRows)
private def box12112_18_gram647_run0 : Option (Grid 12) := box12112_18_gram647_run0Rows.map Grid.ofRows
private theorem box12112_18_gram647_run0_eq : (box12112_18_gram646_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032)) = box12112_18_gram647_run0 := by decide +kernel

private theorem box12112_18_gram647_run : box12112_18_gram646_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032) = box12112_18_gram647_run0 :=
  box12112_18_gram647_run0_eq

private def box12112_18_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram647_run0 0 0 2 8 (-133653251898785) false).map Grid.toRows)
private def box12112_18_gram647_left : Option (Grid 12) := box12112_18_gram647_leftRows.map Grid.ofRows
private theorem box12112_18_gram647_left_eq : splitChild? row12112Orientation.signs box12112_18_gram647_run0 0 0 2 8 (-133653251898785) false = box12112_18_gram647_left := by decide +kernel

private def box12112_18_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram647_run0 0 0 2 8 (-133653251898785) true).map Grid.toRows)
private def box12112_18_gram647_right : Option (Grid 12) := box12112_18_gram647_rightRows.map Grid.ofRows
private theorem box12112_18_gram647_right_eq : splitChild? row12112Orientation.signs box12112_18_gram647_run0 0 0 2 8 (-133653251898785) true = box12112_18_gram647_right := by decide +kernel

private def box12112_18_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram647_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_18_gram648_run0 : Option (Grid 12) := box12112_18_gram648_run0Rows.map Grid.ofRows
private theorem box12112_18_gram648_run0_eq : (box12112_18_gram647_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_18_gram648_run0 := by decide +kernel

private theorem box12112_18_gram648_run : box12112_18_gram647_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_18_gram648_run0 :=
  box12112_18_gram648_run0_eq

def box12112_18_gram648 : Tree 12 := .close 1 0x8032
private theorem box12112_18_gram648_checked : box12112_18_gram648.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram647_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram648_run (by decide +kernel)

private def box12112_18_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram647_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_18_gram649_run0 : Option (Grid 12) := box12112_18_gram649_run0Rows.map Grid.ofRows
private theorem box12112_18_gram649_run0_eq : (box12112_18_gram647_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_18_gram649_run0 := by decide +kernel

private theorem box12112_18_gram649_run : box12112_18_gram647_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_18_gram649_run0 :=
  box12112_18_gram649_run0_eq

private def box12112_18_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram649_run0 0 0 2 3 (91050190515800) false).map Grid.toRows)
private def box12112_18_gram649_left : Option (Grid 12) := box12112_18_gram649_leftRows.map Grid.ofRows
private theorem box12112_18_gram649_left_eq : splitChild? row12112Orientation.signs box12112_18_gram649_run0 0 0 2 3 (91050190515800) false = box12112_18_gram649_left := by decide +kernel

private def box12112_18_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram649_run0 0 0 2 3 (91050190515800) true).map Grid.toRows)
private def box12112_18_gram649_right : Option (Grid 12) := box12112_18_gram649_rightRows.map Grid.ofRows
private theorem box12112_18_gram649_right_eq : splitChild? row12112Orientation.signs box12112_18_gram649_run0 0 0 2 3 (91050190515800) true = box12112_18_gram649_right := by decide +kernel

private def box12112_18_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram649_left.bind (run row12112Orientation.signs 32 0xb241b4214263b172b4326432432142304296b263b3724031432164304210b263b37240314321b263b372439142107283b2639362b16291626132603292712130))).map Grid.toRows)
private def box12112_18_gram650_run0 : Option (Grid 12) := box12112_18_gram650_run0Rows.map Grid.ofRows
private theorem box12112_18_gram650_run0_eq : (box12112_18_gram649_left.bind (run row12112Orientation.signs 32 0xb241b4214263b172b4326432432142304296b263b3724031432164304210b263b37240314321b263b372439142107283b2639362b16291626132603292712130)) = box12112_18_gram650_run0 := by decide +kernel

private theorem box12112_18_gram650_run : box12112_18_gram649_left.bind (run row12112Orientation.signs 32 0xb241b4214263b172b4326432432142304296b263b3724031432164304210b263b37240314321b263b372439142107283b2639362b16291626132603292712130) = box12112_18_gram650_run0 :=
  box12112_18_gram650_run0_eq

def box12112_18_gram650 : Tree 12 := .close 32 0xb241b4214263b172b4326432432142304296b263b3724031432164304210b263b37240314321b263b372439142107283b2639362b16291626132603292712130
private theorem box12112_18_gram650_checked : box12112_18_gram650.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram649_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram650_run (by decide +kernel)

private def box12112_18_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram649_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_18_gram651_run0 : Option (Grid 12) := box12112_18_gram651_run0Rows.map Grid.ofRows
private theorem box12112_18_gram651_run0_eq : (box12112_18_gram649_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_18_gram651_run0 := by decide +kernel

private theorem box12112_18_gram651_run : box12112_18_gram649_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_18_gram651_run0 :=
  box12112_18_gram651_run0_eq

def box12112_18_gram651 : Tree 12 := .close 1 0x8032
private theorem box12112_18_gram651_checked : box12112_18_gram651.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram649_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram651_run (by decide +kernel)

def box12112_18_gram649 : Tree 12 := .split 1 0x7285 2 3 (91050190515800) box12112_18_gram650 box12112_18_gram651
private theorem box12112_18_gram649_checked : box12112_18_gram649.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram647_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram649_run box12112_18_gram649_left_eq box12112_18_gram649_right_eq box12112_18_gram650_checked box12112_18_gram651_checked

def box12112_18_gram647 : Tree 12 := .split 6 0x752151325120506365326032 2 8 (-133653251898785) box12112_18_gram648 box12112_18_gram649
private theorem box12112_18_gram647_checked : box12112_18_gram647.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram646_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram647_run box12112_18_gram647_left_eq box12112_18_gram647_right_eq box12112_18_gram648_checked box12112_18_gram649_checked

private def box12112_18_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram646_right.bind (run row12112Orientation.signs 10 0x7521b1207285752151325120b063506365326032))).map Grid.toRows)
private def box12112_18_gram652_run0 : Option (Grid 12) := box12112_18_gram652_run0Rows.map Grid.ofRows
private theorem box12112_18_gram652_run0_eq : (box12112_18_gram646_right.bind (run row12112Orientation.signs 10 0x7521b1207285752151325120b063506365326032)) = box12112_18_gram652_run0 := by decide +kernel

private theorem box12112_18_gram652_run : box12112_18_gram646_right.bind (run row12112Orientation.signs 10 0x7521b1207285752151325120b063506365326032) = box12112_18_gram652_run0 :=
  box12112_18_gram652_run0_eq

private def box12112_18_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram652_run0 0 0 2 8 (-133653251898785) false).map Grid.toRows)
private def box12112_18_gram652_left : Option (Grid 12) := box12112_18_gram652_leftRows.map Grid.ofRows
private theorem box12112_18_gram652_left_eq : splitChild? row12112Orientation.signs box12112_18_gram652_run0 0 0 2 8 (-133653251898785) false = box12112_18_gram652_left := by decide +kernel

private def box12112_18_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram652_run0 0 0 2 8 (-133653251898785) true).map Grid.toRows)
private def box12112_18_gram652_right : Option (Grid 12) := box12112_18_gram652_rightRows.map Grid.ofRows
private theorem box12112_18_gram652_right_eq : splitChild? row12112Orientation.signs box12112_18_gram652_run0 0 0 2 8 (-133653251898785) true = box12112_18_gram652_right := by decide +kernel

private def box12112_18_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram652_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_18_gram653_run0 : Option (Grid 12) := box12112_18_gram653_run0Rows.map Grid.ofRows
private theorem box12112_18_gram653_run0_eq : (box12112_18_gram652_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_18_gram653_run0 := by decide +kernel

private theorem box12112_18_gram653_run : box12112_18_gram652_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_18_gram653_run0 :=
  box12112_18_gram653_run0_eq

def box12112_18_gram653 : Tree 12 := .close 1 0x8032
private theorem box12112_18_gram653_checked : box12112_18_gram653.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram652_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram653_run (by decide +kernel)

private def box12112_18_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram652_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_18_gram654_run0 : Option (Grid 12) := box12112_18_gram654_run0Rows.map Grid.ofRows
private theorem box12112_18_gram654_run0_eq : (box12112_18_gram652_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_18_gram654_run0 := by decide +kernel

private theorem box12112_18_gram654_run : box12112_18_gram652_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_18_gram654_run0 :=
  box12112_18_gram654_run0_eq

private def box12112_18_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram654_run0 0 0 2 3 (91050190515800) false).map Grid.toRows)
private def box12112_18_gram654_left : Option (Grid 12) := box12112_18_gram654_leftRows.map Grid.ofRows
private theorem box12112_18_gram654_left_eq : splitChild? row12112Orientation.signs box12112_18_gram654_run0 0 0 2 3 (91050190515800) false = box12112_18_gram654_left := by decide +kernel

private def box12112_18_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram654_run0 0 0 2 3 (91050190515800) true).map Grid.toRows)
private def box12112_18_gram654_right : Option (Grid 12) := box12112_18_gram654_rightRows.map Grid.ofRows
private theorem box12112_18_gram654_right_eq : splitChild? row12112Orientation.signs box12112_18_gram654_run0 0 0 2 3 (91050190515800) true = box12112_18_gram654_right := by decide +kernel

private def box12112_18_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram654_left.bind (run row12112Orientation.signs 32 0xb241b4214296b1a4b172b4326451423054bab563b263b372b362b4324031432142304210b263b372b36240314321b263b37243914210a1947283b2639362916265326132513292712130))).map Grid.toRows)
private def box12112_18_gram655_run0 : Option (Grid 12) := box12112_18_gram655_run0Rows.map Grid.ofRows
private theorem box12112_18_gram655_run0_eq : (box12112_18_gram654_left.bind (run row12112Orientation.signs 32 0xb241b4214296b1a4b172b4326451423054bab563b263b372b362b4324031432142304210b263b372b36240314321b263b37243914210a1947283b2639362916265326132513292712130)) = box12112_18_gram655_run0 := by decide +kernel

private def box12112_18_gram655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram655_run0.bind (run row12112Orientation.signs 5 0xb241b4214296b1a4b172))).map Grid.toRows)
private def box12112_18_gram655_run32 : Option (Grid 12) := box12112_18_gram655_run32Rows.map Grid.ofRows
private theorem box12112_18_gram655_run32_eq : (box12112_18_gram655_run0.bind (run row12112Orientation.signs 5 0xb241b4214296b1a4b172)) = box12112_18_gram655_run32 := by decide +kernel

private theorem box12112_18_gram655_run : box12112_18_gram654_left.bind (run row12112Orientation.signs 37 0xb241b4214296b1a4b172b4326451423054bab563b263b372b362b4324031432142304210b263b372b36240314321b263b37243914210a1947283b2639362916265326132513292712130) = box12112_18_gram655_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb241b4214296b1a4b172b4326451423054bab563b263b372b362b4324031432142304210b263b372b36240314321b263b37243914210a1947283b2639362916265326132513292712130 box12112_18_gram655_run0_eq (box12112_18_gram655_run32_eq)

def box12112_18_gram655 : Tree 12 := .close 37 0xb241b4214296b1a4b172b4326451423054bab563b263b372b362b4324031432142304210b263b372b36240314321b263b37243914210a1947283b2639362916265326132513292712130
private theorem box12112_18_gram655_checked : box12112_18_gram655.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram654_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram655_run (by decide +kernel)

private def box12112_18_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram654_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_18_gram656_run0 : Option (Grid 12) := box12112_18_gram656_run0Rows.map Grid.ofRows
private theorem box12112_18_gram656_run0_eq : (box12112_18_gram654_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_18_gram656_run0 := by decide +kernel

private theorem box12112_18_gram656_run : box12112_18_gram654_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_18_gram656_run0 :=
  box12112_18_gram656_run0_eq

def box12112_18_gram656 : Tree 12 := .close 1 0x8032
private theorem box12112_18_gram656_checked : box12112_18_gram656.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram654_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram656_run (by decide +kernel)

def box12112_18_gram654 : Tree 12 := .split 1 0x7285 2 3 (91050190515800) box12112_18_gram655 box12112_18_gram656
private theorem box12112_18_gram654_checked : box12112_18_gram654.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram652_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram654_run box12112_18_gram654_left_eq box12112_18_gram654_right_eq box12112_18_gram655_checked box12112_18_gram656_checked

def box12112_18_gram652 : Tree 12 := .split 10 0x7521b1207285752151325120b063506365326032 2 8 (-133653251898785) box12112_18_gram653 box12112_18_gram654
private theorem box12112_18_gram652_checked : box12112_18_gram652.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram646_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram652_run box12112_18_gram652_left_eq box12112_18_gram652_right_eq box12112_18_gram653_checked box12112_18_gram654_checked

def box12112_18_gram646 : Tree 12 := .split 0 0x0 3 6 (88208937866328) box12112_18_gram647 box12112_18_gram652
private theorem box12112_18_gram646_checked : box12112_18_gram646.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram632_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram646_run box12112_18_gram646_left_eq box12112_18_gram646_right_eq box12112_18_gram647_checked box12112_18_gram652_checked

def box12112_18_gram632 : Tree 12 := .split 14 0x32102130321072832130321061302130321042536582603282312130 3 6 (64391220588719) box12112_18_gram633 box12112_18_gram646
theorem box12112_18_gram632_checked : box12112_18_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram472_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram632_run box12112_18_gram632_left_eq box12112_18_gram632_right_eq box12112_18_gram633_checked box12112_18_gram646_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
