module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_27_gram631_run : box12112_27_gram630_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram630_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram630_left

private def box12112_27_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram630_left 0 0 3 6 (44084476504053) false).map Grid.toRows)
private def box12112_27_gram631_left : Option (Grid 12) := box12112_27_gram631_leftRows.map Grid.ofRows
private theorem box12112_27_gram631_left_eq : splitChild? row12112Orientation.signs box12112_27_gram630_left 0 0 3 6 (44084476504053) false = box12112_27_gram631_left := by decide +kernel

private def box12112_27_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram630_left 0 0 3 6 (44084476504053) true).map Grid.toRows)
private def box12112_27_gram631_right : Option (Grid 12) := box12112_27_gram631_rightRows.map Grid.ofRows
private theorem box12112_27_gram631_right_eq : splitChild? row12112Orientation.signs box12112_27_gram630_left 0 0 3 6 (44084476504053) true = box12112_27_gram631_right := by decide +kernel

private theorem box12112_27_gram632_run : box12112_27_gram631_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram631_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram631_left

private def box12112_27_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram631_left 0 0 2 8 (-185410387403395) false).map Grid.toRows)
private def box12112_27_gram632_left : Option (Grid 12) := box12112_27_gram632_leftRows.map Grid.ofRows
private theorem box12112_27_gram632_left_eq : splitChild? row12112Orientation.signs box12112_27_gram631_left 0 0 2 8 (-185410387403395) false = box12112_27_gram632_left := by decide +kernel

private def box12112_27_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram631_left 0 0 2 8 (-185410387403395) true).map Grid.toRows)
private def box12112_27_gram632_right : Option (Grid 12) := box12112_27_gram632_rightRows.map Grid.ofRows
private theorem box12112_27_gram632_right_eq : splitChild? row12112Orientation.signs box12112_27_gram631_left 0 0 2 8 (-185410387403395) true = box12112_27_gram632_right := by decide +kernel

private def box12112_27_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram632_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_27_gram633_run0 : Option (Grid 12) := box12112_27_gram633_run0Rows.map Grid.ofRows
private theorem box12112_27_gram633_run0_eq : (box12112_27_gram632_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_27_gram633_run0 := by decide +kernel

private theorem box12112_27_gram633_run : box12112_27_gram632_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_27_gram633_run0 :=
  box12112_27_gram633_run0_eq

def box12112_27_gram633 : Tree 12 := .close 1 0x8120
private theorem box12112_27_gram633_checked : box12112_27_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram632_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram633_run (by decide +kernel)

private def box12112_27_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram632_right.bind (run row12112Orientation.signs 4 0x5062653260323280))).map Grid.toRows)
private def box12112_27_gram634_run0 : Option (Grid 12) := box12112_27_gram634_run0Rows.map Grid.ofRows
private theorem box12112_27_gram634_run0_eq : (box12112_27_gram632_right.bind (run row12112Orientation.signs 4 0x5062653260323280)) = box12112_27_gram634_run0 := by decide +kernel

private theorem box12112_27_gram634_run : box12112_27_gram632_right.bind (run row12112Orientation.signs 4 0x5062653260323280) = box12112_27_gram634_run0 :=
  box12112_27_gram634_run0_eq

private def box12112_27_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram634_run0 0 0 3 6 (32307654408944) false).map Grid.toRows)
private def box12112_27_gram634_left : Option (Grid 12) := box12112_27_gram634_leftRows.map Grid.ofRows
private theorem box12112_27_gram634_left_eq : splitChild? row12112Orientation.signs box12112_27_gram634_run0 0 0 3 6 (32307654408944) false = box12112_27_gram634_left := by decide +kernel

private def box12112_27_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram634_run0 0 0 3 6 (32307654408944) true).map Grid.toRows)
private def box12112_27_gram634_right : Option (Grid 12) := box12112_27_gram634_rightRows.map Grid.ofRows
private theorem box12112_27_gram634_right_eq : splitChild? row12112Orientation.signs box12112_27_gram634_run0 0 0 3 6 (32307654408944) true = box12112_27_gram634_right := by decide +kernel

private def box12112_27_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram634_left.bind (run row12112Orientation.signs 1 0xb173))).map Grid.toRows)
private def box12112_27_gram635_run0 : Option (Grid 12) := box12112_27_gram635_run0Rows.map Grid.ofRows
private theorem box12112_27_gram635_run0_eq : (box12112_27_gram634_left.bind (run row12112Orientation.signs 1 0xb173)) = box12112_27_gram635_run0 := by decide +kernel

private theorem box12112_27_gram635_run : box12112_27_gram634_left.bind (run row12112Orientation.signs 1 0xb173) = box12112_27_gram635_run0 :=
  box12112_27_gram635_run0_eq

private def box12112_27_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram635_run0 0 0 2 8 (-174593948982313) false).map Grid.toRows)
private def box12112_27_gram635_left : Option (Grid 12) := box12112_27_gram635_leftRows.map Grid.ofRows
private theorem box12112_27_gram635_left_eq : splitChild? row12112Orientation.signs box12112_27_gram635_run0 0 0 2 8 (-174593948982313) false = box12112_27_gram635_left := by decide +kernel

private def box12112_27_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram635_run0 0 0 2 8 (-174593948982313) true).map Grid.toRows)
private def box12112_27_gram635_right : Option (Grid 12) := box12112_27_gram635_rightRows.map Grid.ofRows
private theorem box12112_27_gram635_right_eq : splitChild? row12112Orientation.signs box12112_27_gram635_run0 0 0 2 8 (-174593948982313) true = box12112_27_gram635_right := by decide +kernel

private def box12112_27_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram635_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_27_gram636_run0 : Option (Grid 12) := box12112_27_gram636_run0Rows.map Grid.ofRows
private theorem box12112_27_gram636_run0_eq : (box12112_27_gram635_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_27_gram636_run0 := by decide +kernel

private theorem box12112_27_gram636_run : box12112_27_gram635_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_27_gram636_run0 :=
  box12112_27_gram636_run0_eq

def box12112_27_gram636 : Tree 12 := .close 1 0x8120
private theorem box12112_27_gram636_checked : box12112_27_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram635_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram636_run (by decide +kernel)

private def box12112_27_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram635_right.bind (run row12112Orientation.signs 32 0x728572838673b26351635382b3727632613251327580328021307285b263b37280625062605265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b372806250626052763265327580328072858673b263b372806250626052763265327032603275803280728572838673b263b37280625062605276326532703275803280728572838673b263b3728062a052605276326532703275803280958672838673b263b372806250626052763265327032328072857283b26380626052653232806032867375638062605276838653b08250828632))).map Grid.toRows)
private def box12112_27_gram637_run0 : Option (Grid 12) := box12112_27_gram637_run0Rows.map Grid.ofRows
private theorem box12112_27_gram637_run0_eq : (box12112_27_gram635_right.bind (run row12112Orientation.signs 32 0x728572838673b26351635382b3727632613251327580328021307285b263b37280625062605265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b372806250626052763265327580328072858673b263b372806250626052763265327032603275803280728572838673b263b37280625062605276326532703275803280728572838673b263b3728062a052605276326532703275803280958672838673b263b372806250626052763265327032328072857283b26380626052653232806032867375638062605276838653b08250828632)) = box12112_27_gram637_run0 := by decide +kernel

private def box12112_27_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram637_run0.bind (run row12112Orientation.signs 32 0x728572838673b26351635382b3727632613251327580328021307285b263b37280625062605265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b372806250626052763265327580328072858673b263b372806250626052763265327032603275803280728572838673b263b37280625062605276326532703275803280728572838673b263b3728062a052605276326532))).map Grid.toRows)
private def box12112_27_gram637_run32 : Option (Grid 12) := box12112_27_gram637_run32Rows.map Grid.ofRows
private theorem box12112_27_gram637_run32_eq : (box12112_27_gram637_run0.bind (run row12112Orientation.signs 32 0x728572838673b26351635382b3727632613251327580328021307285b263b37280625062605265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b372806250626052763265327580328072858673b263b372806250626052763265327032603275803280728572838673b263b37280625062605276326532703275803280728572838673b263b3728062a052605276326532)) = box12112_27_gram637_run32 := by decide +kernel

private def box12112_27_gram637_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram637_run32.bind (run row12112Orientation.signs 32 0x728572838673b26351635382b3727632613251327580328021307285b263b37280625062605265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b372806250626052763265327580328072858673b263b372))).map Grid.toRows)
private def box12112_27_gram637_run64 : Option (Grid 12) := box12112_27_gram637_run64Rows.map Grid.ofRows
private theorem box12112_27_gram637_run64_eq : (box12112_27_gram637_run32.bind (run row12112Orientation.signs 32 0x728572838673b26351635382b3727632613251327580328021307285b263b37280625062605265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b372806250626052763265327580328072858673b263b372)) = box12112_27_gram637_run64 := by decide +kernel

private def box12112_27_gram637_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram637_run64.bind (run row12112Orientation.signs 22 0x728572838673b26351635382b3727632613251327580328021307285b263b372806250626052653270326032))).map Grid.toRows)
private def box12112_27_gram637_run96 : Option (Grid 12) := box12112_27_gram637_run96Rows.map Grid.ofRows
private theorem box12112_27_gram637_run96_eq : (box12112_27_gram637_run64.bind (run row12112Orientation.signs 22 0x728572838673b26351635382b3727632613251327580328021307285b263b372806250626052653270326032)) = box12112_27_gram637_run96 := by decide +kernel

private theorem box12112_27_gram637_run : box12112_27_gram635_right.bind (run row12112Orientation.signs 118 0x728572838673b26351635382b3727632613251327580328021307285b263b37280625062605265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b372806250626052763265327580328072858673b263b372806250626052763265327032603275803280728572838673b263b37280625062605276326532703275803280728572838673b263b3728062a052605276326532703275803280958672838673b263b372806250626052763265327032328072857283b26380626052653232806032867375638062605276838653b08250828632) = box12112_27_gram637_run96 :=
  run_from_eq row12112Orientation.signs 32 86 0x728572838673b26351635382b3727632613251327580328021307285b263b37280625062605265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b372806250626052763265327580328072858673b263b372806250626052763265327032603275803280728572838673b263b37280625062605276326532703275803280728572838673b263b3728062a052605276326532703275803280958672838673b263b372806250626052763265327032328072857283b26380626052653232806032867375638062605276838653b08250828632 box12112_27_gram637_run0_eq (run_from_eq row12112Orientation.signs 32 54 0x728572838673b26351635382b3727632613251327580328021307285b263b37280625062605265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b372806250626052763265327580328072858673b263b372806250626052763265327032603275803280728572838673b263b37280625062605276326532703275803280728572838673b263b3728062a052605276326532 box12112_27_gram637_run32_eq (run_from_eq row12112Orientation.signs 32 22 0x728572838673b26351635382b3727632613251327580328021307285b263b37280625062605265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b372806250626052763265327580328072858673b263b372 box12112_27_gram637_run64_eq (box12112_27_gram637_run96_eq)))

private def box12112_27_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram637_run96 0 0 2 3 (35043321503599) false).map Grid.toRows)
private def box12112_27_gram637_left : Option (Grid 12) := box12112_27_gram637_leftRows.map Grid.ofRows
private theorem box12112_27_gram637_left_eq : splitChild? row12112Orientation.signs box12112_27_gram637_run96 0 0 2 3 (35043321503599) false = box12112_27_gram637_left := by decide +kernel

private def box12112_27_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram637_run96 0 0 2 3 (35043321503599) true).map Grid.toRows)
private def box12112_27_gram637_right : Option (Grid 12) := box12112_27_gram637_rightRows.map Grid.ofRows
private theorem box12112_27_gram637_right_eq : splitChild? row12112Orientation.signs box12112_27_gram637_run96 0 0 2 3 (35043321503599) true = box12112_27_gram637_right := by decide +kernel

private def box12112_27_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram637_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b5635163b3729172b8326532b1327132a1508130a0b89286a8b57285926572838673b5637563b2635163b0635382b37280625062b83286327632653281326132513260322130))).map Grid.toRows)
private def box12112_27_gram638_run0 : Option (Grid 12) := box12112_27_gram638_run0Rows.map Grid.ofRows
private theorem box12112_27_gram638_run0_eq : (box12112_27_gram637_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b5635163b3729172b8326532b1327132a1508130a0b89286a8b57285926572838673b5637563b2635163b0635382b37280625062b83286327632653281326132513260322130)) = box12112_27_gram638_run0 := by decide +kernel

private def box12112_27_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram638_run0.bind (run row12112Orientation.signs 8 0x51baa1b8a8b5b1a5a194b5635163b372))).map Grid.toRows)
private def box12112_27_gram638_run32 : Option (Grid 12) := box12112_27_gram638_run32Rows.map Grid.ofRows
private theorem box12112_27_gram638_run32_eq : (box12112_27_gram638_run0.bind (run row12112Orientation.signs 8 0x51baa1b8a8b5b1a5a194b5635163b372)) = box12112_27_gram638_run32 := by decide +kernel

private theorem box12112_27_gram638_run : box12112_27_gram637_left.bind (run row12112Orientation.signs 40 0x51baa1b8a8b5b1a5a194b5635163b3729172b8326532b1327132a1508130a0b89286a8b57285926572838673b5637563b2635163b0635382b37280625062b83286327632653281326132513260322130) = box12112_27_gram638_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x51baa1b8a8b5b1a5a194b5635163b3729172b8326532b1327132a1508130a0b89286a8b57285926572838673b5637563b2635163b0635382b37280625062b83286327632653281326132513260322130 box12112_27_gram638_run0_eq (box12112_27_gram638_run32_eq)

def box12112_27_gram638 : Tree 12 := .close 40 0x51baa1b8a8b5b1a5a194b5635163b3729172b8326532b1327132a1508130a0b89286a8b57285926572838673b5637563b2635163b0635382b37280625062b83286327632653281326132513260322130
private theorem box12112_27_gram638_checked : box12112_27_gram638.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram637_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram638_run (by decide +kernel)

private def box12112_27_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram637_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram639_run0 : Option (Grid 12) := box12112_27_gram639_run0Rows.map Grid.ofRows
private theorem box12112_27_gram639_run0_eq : (box12112_27_gram637_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram639_run0 := by decide +kernel

private theorem box12112_27_gram639_run : box12112_27_gram637_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram639_run0 :=
  box12112_27_gram639_run0_eq

def box12112_27_gram639 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram639_checked : box12112_27_gram639.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram637_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram639_run (by decide +kernel)

def box12112_27_gram637 : Tree 12 := .split 118 0x728572838673b26351635382b3727632613251327580328021307285b263b37280625062605265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b372806250626052763265327580328072858673b263b372806250626052763265327032603275803280728572838673b263b37280625062605276326532703275803280728572838673b263b3728062a052605276326532703275803280958672838673b263b372806250626052763265327032328072857283b26380626052653232806032867375638062605276838653b08250828632 2 3 (35043321503599) box12112_27_gram638 box12112_27_gram639
private theorem box12112_27_gram637_checked : box12112_27_gram637.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram635_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram637_run box12112_27_gram637_left_eq box12112_27_gram637_right_eq box12112_27_gram638_checked box12112_27_gram639_checked

def box12112_27_gram635 : Tree 12 := .split 1 0xb173 2 8 (-174593948982313) box12112_27_gram636 box12112_27_gram637
private theorem box12112_27_gram635_checked : box12112_27_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram634_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram635_run box12112_27_gram635_left_eq box12112_27_gram635_right_eq box12112_27_gram636_checked box12112_27_gram637_checked

private def box12112_27_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram634_right.bind (run row12112Orientation.signs 4 0x7683b17386325120))).map Grid.toRows)
private def box12112_27_gram640_run0 : Option (Grid 12) := box12112_27_gram640_run0Rows.map Grid.ofRows
private theorem box12112_27_gram640_run0_eq : (box12112_27_gram634_right.bind (run row12112Orientation.signs 4 0x7683b17386325120)) = box12112_27_gram640_run0 := by decide +kernel

private theorem box12112_27_gram640_run : box12112_27_gram634_right.bind (run row12112Orientation.signs 4 0x7683b17386325120) = box12112_27_gram640_run0 :=
  box12112_27_gram640_run0_eq

private def box12112_27_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram640_run0 0 0 2 8 (-174593948982313) false).map Grid.toRows)
private def box12112_27_gram640_left : Option (Grid 12) := box12112_27_gram640_leftRows.map Grid.ofRows
private theorem box12112_27_gram640_left_eq : splitChild? row12112Orientation.signs box12112_27_gram640_run0 0 0 2 8 (-174593948982313) false = box12112_27_gram640_left := by decide +kernel

private def box12112_27_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram640_run0 0 0 2 8 (-174593948982313) true).map Grid.toRows)
private def box12112_27_gram640_right : Option (Grid 12) := box12112_27_gram640_rightRows.map Grid.ofRows
private theorem box12112_27_gram640_right_eq : splitChild? row12112Orientation.signs box12112_27_gram640_run0 0 0 2 8 (-174593948982313) true = box12112_27_gram640_right := by decide +kernel

private def box12112_27_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram640_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_27_gram641_run0 : Option (Grid 12) := box12112_27_gram641_run0Rows.map Grid.ofRows
private theorem box12112_27_gram641_run0_eq : (box12112_27_gram640_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_27_gram641_run0 := by decide +kernel

private theorem box12112_27_gram641_run : box12112_27_gram640_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_27_gram641_run0 :=
  box12112_27_gram641_run0_eq

def box12112_27_gram641 : Tree 12 := .close 1 0x8120
private theorem box12112_27_gram641_checked : box12112_27_gram641.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram640_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram641_run (by decide +kernel)

private def box12112_27_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram640_right.bind (run row12112Orientation.signs 32 0xa3b7a285b263a7b2b372a2b8a8b5b563b263b372b8327285b263b372b263b372758072857283b26351635382b37250626532613270327580328021307283b263b372806250628632653270326032328072838673b263806260527632653232807285867380626052756386535082))).map Grid.toRows)
private def box12112_27_gram642_run0 : Option (Grid 12) := box12112_27_gram642_run0Rows.map Grid.ofRows
private theorem box12112_27_gram642_run0_eq : (box12112_27_gram640_right.bind (run row12112Orientation.signs 32 0xa3b7a285b263a7b2b372a2b8a8b5b563b263b372b8327285b263b372b263b372758072857283b26351635382b37250626532613270327580328021307283b263b372806250628632653270326032328072838673b263806260527632653232807285867380626052756386535082)) = box12112_27_gram642_run0 := by decide +kernel

private def box12112_27_gram642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram642_run0.bind (run row12112Orientation.signs 23 0xa3b7a285b263a7b2b372a2b8a8b5b563b263b372b8327285b263b372b263b372758072857283b26351635382b372))).map Grid.toRows)
private def box12112_27_gram642_run32 : Option (Grid 12) := box12112_27_gram642_run32Rows.map Grid.ofRows
private theorem box12112_27_gram642_run32_eq : (box12112_27_gram642_run0.bind (run row12112Orientation.signs 23 0xa3b7a285b263a7b2b372a2b8a8b5b563b263b372b8327285b263b372b263b372758072857283b26351635382b372)) = box12112_27_gram642_run32 := by decide +kernel

private theorem box12112_27_gram642_run : box12112_27_gram640_right.bind (run row12112Orientation.signs 55 0xa3b7a285b263a7b2b372a2b8a8b5b563b263b372b8327285b263b372b263b372758072857283b26351635382b37250626532613270327580328021307283b263b372806250628632653270326032328072838673b263806260527632653232807285867380626052756386535082) = box12112_27_gram642_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0xa3b7a285b263a7b2b372a2b8a8b5b563b263b372b8327285b263b372b263b372758072857283b26351635382b37250626532613270327580328021307283b263b372806250628632653270326032328072838673b263806260527632653232807285867380626052756386535082 box12112_27_gram642_run0_eq (box12112_27_gram642_run32_eq)

private def box12112_27_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram642_run32 0 0 2 3 (35364892947422) false).map Grid.toRows)
private def box12112_27_gram642_left : Option (Grid 12) := box12112_27_gram642_leftRows.map Grid.ofRows
private theorem box12112_27_gram642_left_eq : splitChild? row12112Orientation.signs box12112_27_gram642_run32 0 0 2 3 (35364892947422) false = box12112_27_gram642_left := by decide +kernel

private def box12112_27_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram642_run32 0 0 2 3 (35364892947422) true).map Grid.toRows)
private def box12112_27_gram642_right : Option (Grid 12) := box12112_27_gram642_rightRows.map Grid.ofRows
private theorem box12112_27_gram642_right_eq : splitChild? row12112Orientation.signs box12112_27_gram642_run32 0 0 2 3 (35364892947422) true = box12112_27_gram642_right := by decide +kernel

private def box12112_27_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram642_left.bind (run row12112Orientation.signs 25 0x503151bab1a5b563b372b532b132a132a3b8a2b8a8b5a3b57283b563b26351635382b372a172b83265327132613251322130))).map Grid.toRows)
private def box12112_27_gram643_run0 : Option (Grid 12) := box12112_27_gram643_run0Rows.map Grid.ofRows
private theorem box12112_27_gram643_run0_eq : (box12112_27_gram642_left.bind (run row12112Orientation.signs 25 0x503151bab1a5b563b372b532b132a132a3b8a2b8a8b5a3b57283b563b26351635382b372a172b83265327132613251322130)) = box12112_27_gram643_run0 := by decide +kernel

private theorem box12112_27_gram643_run : box12112_27_gram642_left.bind (run row12112Orientation.signs 25 0x503151bab1a5b563b372b532b132a132a3b8a2b8a8b5a3b57283b563b26351635382b372a172b83265327132613251322130) = box12112_27_gram643_run0 :=
  box12112_27_gram643_run0_eq

def box12112_27_gram643 : Tree 12 := .close 25 0x503151bab1a5b563b372b532b132a132a3b8a2b8a8b5a3b57283b563b26351635382b372a172b83265327132613251322130
private theorem box12112_27_gram643_checked : box12112_27_gram643.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram642_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram643_run (by decide +kernel)

private def box12112_27_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram642_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram644_run0 : Option (Grid 12) := box12112_27_gram644_run0Rows.map Grid.ofRows
private theorem box12112_27_gram644_run0_eq : (box12112_27_gram642_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram644_run0 := by decide +kernel

private theorem box12112_27_gram644_run : box12112_27_gram642_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram644_run0 :=
  box12112_27_gram644_run0_eq

def box12112_27_gram644 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram644_checked : box12112_27_gram644.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram642_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram644_run (by decide +kernel)

def box12112_27_gram642 : Tree 12 := .split 55 0xa3b7a285b263a7b2b372a2b8a8b5b563b263b372b8327285b263b372b263b372758072857283b26351635382b37250626532613270327580328021307283b263b372806250628632653270326032328072838673b263806260527632653232807285867380626052756386535082 2 3 (35364892947422) box12112_27_gram643 box12112_27_gram644
private theorem box12112_27_gram642_checked : box12112_27_gram642.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram640_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram642_run box12112_27_gram642_left_eq box12112_27_gram642_right_eq box12112_27_gram643_checked box12112_27_gram644_checked

def box12112_27_gram640 : Tree 12 := .split 4 0x7683b17386325120 2 8 (-174593948982313) box12112_27_gram641 box12112_27_gram642
private theorem box12112_27_gram640_checked : box12112_27_gram640.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram634_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram640_run box12112_27_gram640_left_eq box12112_27_gram640_right_eq box12112_27_gram641_checked box12112_27_gram642_checked

def box12112_27_gram634 : Tree 12 := .split 4 0x5062653260323280 3 6 (32307654408944) box12112_27_gram635 box12112_27_gram640
private theorem box12112_27_gram634_checked : box12112_27_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram632_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram634_run box12112_27_gram634_left_eq box12112_27_gram634_right_eq box12112_27_gram635_checked box12112_27_gram640_checked

def box12112_27_gram632 : Tree 12 := .split 0 0x0 2 8 (-185410387403395) box12112_27_gram633 box12112_27_gram634
private theorem box12112_27_gram632_checked : box12112_27_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram631_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram632_run box12112_27_gram632_left_eq box12112_27_gram632_right_eq box12112_27_gram633_checked box12112_27_gram634_checked

private theorem box12112_27_gram645_run : box12112_27_gram631_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram631_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram631_right

private def box12112_27_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram631_right 0 0 2 8 (-186368748198402) false).map Grid.toRows)
private def box12112_27_gram645_left : Option (Grid 12) := box12112_27_gram645_leftRows.map Grid.ofRows
private theorem box12112_27_gram645_left_eq : splitChild? row12112Orientation.signs box12112_27_gram631_right 0 0 2 8 (-186368748198402) false = box12112_27_gram645_left := by decide +kernel

private def box12112_27_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram631_right 0 0 2 8 (-186368748198402) true).map Grid.toRows)
private def box12112_27_gram645_right : Option (Grid 12) := box12112_27_gram645_rightRows.map Grid.ofRows
private theorem box12112_27_gram645_right_eq : splitChild? row12112Orientation.signs box12112_27_gram631_right 0 0 2 8 (-186368748198402) true = box12112_27_gram645_right := by decide +kernel

private def box12112_27_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram645_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_27_gram646_run0 : Option (Grid 12) := box12112_27_gram646_run0Rows.map Grid.ofRows
private theorem box12112_27_gram646_run0_eq : (box12112_27_gram645_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_27_gram646_run0 := by decide +kernel

private theorem box12112_27_gram646_run : box12112_27_gram645_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_27_gram646_run0 :=
  box12112_27_gram646_run0_eq

def box12112_27_gram646 : Tree 12 := .close 1 0x8120
private theorem box12112_27_gram646_checked : box12112_27_gram646.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram645_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram646_run (by decide +kernel)

private theorem box12112_27_gram647_run : box12112_27_gram645_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram645_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram645_right

private def box12112_27_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram645_right 0 0 2 3 (40717340671740) false).map Grid.toRows)
private def box12112_27_gram647_left : Option (Grid 12) := box12112_27_gram647_leftRows.map Grid.ofRows
private theorem box12112_27_gram647_left_eq : splitChild? row12112Orientation.signs box12112_27_gram645_right 0 0 2 3 (40717340671740) false = box12112_27_gram647_left := by decide +kernel

private def box12112_27_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram645_right 0 0 2 3 (40717340671740) true).map Grid.toRows)
private def box12112_27_gram647_right : Option (Grid 12) := box12112_27_gram647_rightRows.map Grid.ofRows
private theorem box12112_27_gram647_right_eq : splitChild? row12112Orientation.signs box12112_27_gram645_right 0 0 2 3 (40717340671740) true = box12112_27_gram647_right := by decide +kernel

private def box12112_27_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram647_left.bind (run row12112Orientation.signs 4 0x51207283b1732130))).map Grid.toRows)
private def box12112_27_gram648_run0 : Option (Grid 12) := box12112_27_gram648_run0Rows.map Grid.ofRows
private theorem box12112_27_gram648_run0_eq : (box12112_27_gram647_left.bind (run row12112Orientation.signs 4 0x51207283b1732130)) = box12112_27_gram648_run0 := by decide +kernel

private theorem box12112_27_gram648_run : box12112_27_gram647_left.bind (run row12112Orientation.signs 4 0x51207283b1732130) = box12112_27_gram648_run0 :=
  box12112_27_gram648_run0_eq

private def box12112_27_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram648_run0 0 0 3 6 (55861298599161) false).map Grid.toRows)
private def box12112_27_gram648_left : Option (Grid 12) := box12112_27_gram648_leftRows.map Grid.ofRows
private theorem box12112_27_gram648_left_eq : splitChild? row12112Orientation.signs box12112_27_gram648_run0 0 0 3 6 (55861298599161) false = box12112_27_gram648_left := by decide +kernel

private def box12112_27_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram648_run0 0 0 3 6 (55861298599161) true).map Grid.toRows)
private def box12112_27_gram648_right : Option (Grid 12) := box12112_27_gram648_rightRows.map Grid.ofRows
private theorem box12112_27_gram648_right_eq : splitChild? row12112Orientation.signs box12112_27_gram648_run0 0 0 3 6 (55861298599161) true = box12112_27_gram648_right := by decide +kernel

private def box12112_27_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram648_left.bind (run row12112Orientation.signs 3 0x763265326132))).map Grid.toRows)
private def box12112_27_gram649_run0 : Option (Grid 12) := box12112_27_gram649_run0Rows.map Grid.ofRows
private theorem box12112_27_gram649_run0_eq : (box12112_27_gram648_left.bind (run row12112Orientation.signs 3 0x763265326132)) = box12112_27_gram649_run0 := by decide +kernel

private theorem box12112_27_gram649_run : box12112_27_gram648_left.bind (run row12112Orientation.signs 3 0x763265326132) = box12112_27_gram649_run0 :=
  box12112_27_gram649_run0_eq

private def box12112_27_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram649_run0 0 0 2 8 (-175073129379817) false).map Grid.toRows)
private def box12112_27_gram649_left : Option (Grid 12) := box12112_27_gram649_leftRows.map Grid.ofRows
private theorem box12112_27_gram649_left_eq : splitChild? row12112Orientation.signs box12112_27_gram649_run0 0 0 2 8 (-175073129379817) false = box12112_27_gram649_left := by decide +kernel

private def box12112_27_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram649_run0 0 0 2 8 (-175073129379817) true).map Grid.toRows)
private def box12112_27_gram649_right : Option (Grid 12) := box12112_27_gram649_rightRows.map Grid.ofRows
private theorem box12112_27_gram649_right_eq : splitChild? row12112Orientation.signs box12112_27_gram649_run0 0 0 2 8 (-175073129379817) true = box12112_27_gram649_right := by decide +kernel

private def box12112_27_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram649_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_27_gram650_run0 : Option (Grid 12) := box12112_27_gram650_run0Rows.map Grid.ofRows
private theorem box12112_27_gram650_run0_eq : (box12112_27_gram649_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_27_gram650_run0 := by decide +kernel

private theorem box12112_27_gram650_run : box12112_27_gram649_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_27_gram650_run0 :=
  box12112_27_gram650_run0_eq

def box12112_27_gram650 : Tree 12 := .close 1 0x8120
private theorem box12112_27_gram650_checked : box12112_27_gram650.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram649_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram650_run (by decide +kernel)

private def box12112_27_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram649_right.bind (run row12112Orientation.signs 18 0xa2b8a3b7a8b5b832a285b563b263a7b2b372b263b372b263b37272857563b26351635382))).map Grid.toRows)
private def box12112_27_gram651_run0 : Option (Grid 12) := box12112_27_gram651_run0Rows.map Grid.ofRows
private theorem box12112_27_gram651_run0_eq : (box12112_27_gram649_right.bind (run row12112Orientation.signs 18 0xa2b8a3b7a8b5b832a285b563b263a7b2b372b263b372b263b37272857563b26351635382)) = box12112_27_gram651_run0 := by decide +kernel

private theorem box12112_27_gram651_run : box12112_27_gram649_right.bind (run row12112Orientation.signs 18 0xa2b8a3b7a8b5b832a285b563b263a7b2b372b263b372b263b37272857563b26351635382) = box12112_27_gram651_run0 :=
  box12112_27_gram651_run0_eq

private def box12112_27_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram651_run0 0 0 2 3 (34473712704972) false).map Grid.toRows)
private def box12112_27_gram651_left : Option (Grid 12) := box12112_27_gram651_leftRows.map Grid.ofRows
private theorem box12112_27_gram651_left_eq : splitChild? row12112Orientation.signs box12112_27_gram651_run0 0 0 2 3 (34473712704972) false = box12112_27_gram651_left := by decide +kernel

private def box12112_27_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram651_run0 0 0 2 3 (34473712704972) true).map Grid.toRows)
private def box12112_27_gram651_right : Option (Grid 12) := box12112_27_gram651_rightRows.map Grid.ofRows
private theorem box12112_27_gram651_right_eq : splitChild? row12112Orientation.signs box12112_27_gram651_run0 0 0 2 3 (34473712704972) true = box12112_27_gram651_right := by decide +kernel

private def box12112_27_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram651_left.bind (run row12112Orientation.signs 21 0x51bab1a5b563b372b5326532b132a132a3b8a2b8a8b5a3b57285b56375635382b372a152653251322130))).map Grid.toRows)
private def box12112_27_gram652_run0 : Option (Grid 12) := box12112_27_gram652_run0Rows.map Grid.ofRows
private theorem box12112_27_gram652_run0_eq : (box12112_27_gram651_left.bind (run row12112Orientation.signs 21 0x51bab1a5b563b372b5326532b132a132a3b8a2b8a8b5a3b57285b56375635382b372a152653251322130)) = box12112_27_gram652_run0 := by decide +kernel

private theorem box12112_27_gram652_run : box12112_27_gram651_left.bind (run row12112Orientation.signs 21 0x51bab1a5b563b372b5326532b132a132a3b8a2b8a8b5a3b57285b56375635382b372a152653251322130) = box12112_27_gram652_run0 :=
  box12112_27_gram652_run0_eq

def box12112_27_gram652 : Tree 12 := .close 21 0x51bab1a5b563b372b5326532b132a132a3b8a2b8a8b5a3b57285b56375635382b372a152653251322130
private theorem box12112_27_gram652_checked : box12112_27_gram652.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram651_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram652_run (by decide +kernel)

private def box12112_27_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram651_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram653_run0 : Option (Grid 12) := box12112_27_gram653_run0Rows.map Grid.ofRows
private theorem box12112_27_gram653_run0_eq : (box12112_27_gram651_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram653_run0 := by decide +kernel

private theorem box12112_27_gram653_run : box12112_27_gram651_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram653_run0 :=
  box12112_27_gram653_run0_eq

def box12112_27_gram653 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram653_checked : box12112_27_gram653.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram651_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram653_run (by decide +kernel)

def box12112_27_gram651 : Tree 12 := .split 18 0xa2b8a3b7a8b5b832a285b563b263a7b2b372b263b372b263b37272857563b26351635382 2 3 (34473712704972) box12112_27_gram652 box12112_27_gram653
private theorem box12112_27_gram651_checked : box12112_27_gram651.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram649_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram651_run box12112_27_gram651_left_eq box12112_27_gram651_right_eq box12112_27_gram652_checked box12112_27_gram653_checked

def box12112_27_gram649 : Tree 12 := .split 3 0x763265326132 2 8 (-175073129379817) box12112_27_gram650 box12112_27_gram651
private theorem box12112_27_gram649_checked : box12112_27_gram649.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram648_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram649_run box12112_27_gram649_left_eq box12112_27_gram649_right_eq box12112_27_gram650_checked box12112_27_gram651_checked

private def box12112_27_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram648_right.bind (run row12112Orientation.signs 10 0xb263b372b263b37272857563b263763265326132))).map Grid.toRows)
private def box12112_27_gram654_run0 : Option (Grid 12) := box12112_27_gram654_run0Rows.map Grid.ofRows
private theorem box12112_27_gram654_run0_eq : (box12112_27_gram648_right.bind (run row12112Orientation.signs 10 0xb263b372b263b37272857563b263763265326132)) = box12112_27_gram654_run0 := by decide +kernel

private theorem box12112_27_gram654_run : box12112_27_gram648_right.bind (run row12112Orientation.signs 10 0xb263b372b263b37272857563b263763265326132) = box12112_27_gram654_run0 :=
  box12112_27_gram654_run0_eq

private def box12112_27_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram654_run0 0 0 2 8 (-175073129379817) false).map Grid.toRows)
private def box12112_27_gram654_left : Option (Grid 12) := box12112_27_gram654_leftRows.map Grid.ofRows
private theorem box12112_27_gram654_left_eq : splitChild? row12112Orientation.signs box12112_27_gram654_run0 0 0 2 8 (-175073129379817) false = box12112_27_gram654_left := by decide +kernel

private def box12112_27_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram654_run0 0 0 2 8 (-175073129379817) true).map Grid.toRows)
private def box12112_27_gram654_right : Option (Grid 12) := box12112_27_gram654_rightRows.map Grid.ofRows
private theorem box12112_27_gram654_right_eq : splitChild? row12112Orientation.signs box12112_27_gram654_run0 0 0 2 8 (-175073129379817) true = box12112_27_gram654_right := by decide +kernel

private def box12112_27_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram654_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_27_gram655_run0 : Option (Grid 12) := box12112_27_gram655_run0Rows.map Grid.ofRows
private theorem box12112_27_gram655_run0_eq : (box12112_27_gram654_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_27_gram655_run0 := by decide +kernel

private theorem box12112_27_gram655_run : box12112_27_gram654_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_27_gram655_run0 :=
  box12112_27_gram655_run0_eq

def box12112_27_gram655 : Tree 12 := .close 1 0x8120
private theorem box12112_27_gram655_checked : box12112_27_gram655.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram654_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram655_run (by decide +kernel)

private def box12112_27_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram654_right.bind (run row12112Orientation.signs 32 0xa3b8a3b5a352a2b8a3b7a8b5a285b563b263a7b2b372b832a2b8a8b5b263b372a172b832a2857285b5637563b26376b2b372a8b57285b5637563b26376b2b872b3726532713272857563b263516376b25382b372b832))).map Grid.toRows)
private def box12112_27_gram656_run0 : Option (Grid 12) := box12112_27_gram656_run0Rows.map Grid.ofRows
private theorem box12112_27_gram656_run0_eq : (box12112_27_gram654_right.bind (run row12112Orientation.signs 32 0xa3b8a3b5a352a2b8a3b7a8b5a285b563b263a7b2b372b832a2b8a8b5b263b372a172b832a2857285b5637563b26376b2b372a8b57285b5637563b26376b2b872b3726532713272857563b263516376b25382b372b832)) = box12112_27_gram656_run0 := by decide +kernel

private def box12112_27_gram656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram656_run0.bind (run row12112Orientation.signs 11 0xa3b8a3b5a352a2b8a3b7a8b5a285b563b263a7b2b372))).map Grid.toRows)
private def box12112_27_gram656_run32 : Option (Grid 12) := box12112_27_gram656_run32Rows.map Grid.ofRows
private theorem box12112_27_gram656_run32_eq : (box12112_27_gram656_run0.bind (run row12112Orientation.signs 11 0xa3b8a3b5a352a2b8a3b7a8b5a285b563b263a7b2b372)) = box12112_27_gram656_run32 := by decide +kernel

private theorem box12112_27_gram656_run : box12112_27_gram654_right.bind (run row12112Orientation.signs 43 0xa3b8a3b5a352a2b8a3b7a8b5a285b563b263a7b2b372b832a2b8a8b5b263b372a172b832a2857285b5637563b26376b2b372a8b57285b5637563b26376b2b872b3726532713272857563b263516376b25382b372b832) = box12112_27_gram656_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xa3b8a3b5a352a2b8a3b7a8b5a285b563b263a7b2b372b832a2b8a8b5b263b372a172b832a2857285b5637563b26376b2b372a8b57285b5637563b26376b2b872b3726532713272857563b263516376b25382b372b832 box12112_27_gram656_run0_eq (box12112_27_gram656_run32_eq)

private def box12112_27_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram656_run32 0 0 2 3 (34473712704972) false).map Grid.toRows)
private def box12112_27_gram656_left : Option (Grid 12) := box12112_27_gram656_leftRows.map Grid.ofRows
private theorem box12112_27_gram656_left_eq : splitChild? row12112Orientation.signs box12112_27_gram656_run32 0 0 2 3 (34473712704972) false = box12112_27_gram656_left := by decide +kernel

private def box12112_27_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram656_run32 0 0 2 3 (34473712704972) true).map Grid.toRows)
private def box12112_27_gram656_right : Option (Grid 12) := box12112_27_gram656_rightRows.map Grid.ofRows
private theorem box12112_27_gram656_right_eq : splitChild? row12112Orientation.signs box12112_27_gram656_run32 0 0 2 3 (34473712704972) true = box12112_27_gram656_right := by decide +kernel

private def box12112_27_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram656_left.bind (run row12112Orientation.signs 11 0x51bab1a5b563516353826532b132a132613251322130))).map Grid.toRows)
private def box12112_27_gram657_run0 : Option (Grid 12) := box12112_27_gram657_run0Rows.map Grid.ofRows
private theorem box12112_27_gram657_run0_eq : (box12112_27_gram656_left.bind (run row12112Orientation.signs 11 0x51bab1a5b563516353826532b132a132613251322130)) = box12112_27_gram657_run0 := by decide +kernel

private theorem box12112_27_gram657_run : box12112_27_gram656_left.bind (run row12112Orientation.signs 11 0x51bab1a5b563516353826532b132a132613251322130) = box12112_27_gram657_run0 :=
  box12112_27_gram657_run0_eq

def box12112_27_gram657 : Tree 12 := .close 11 0x51bab1a5b563516353826532b132a132613251322130
private theorem box12112_27_gram657_checked : box12112_27_gram657.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram656_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram657_run (by decide +kernel)

private def box12112_27_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram656_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram658_run0 : Option (Grid 12) := box12112_27_gram658_run0Rows.map Grid.ofRows
private theorem box12112_27_gram658_run0_eq : (box12112_27_gram656_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram658_run0 := by decide +kernel

private theorem box12112_27_gram658_run : box12112_27_gram656_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram658_run0 :=
  box12112_27_gram658_run0_eq

def box12112_27_gram658 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram658_checked : box12112_27_gram658.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram656_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram658_run (by decide +kernel)

def box12112_27_gram656 : Tree 12 := .split 43 0xa3b8a3b5a352a2b8a3b7a8b5a285b563b263a7b2b372b832a2b8a8b5b263b372a172b832a2857285b5637563b26376b2b372a8b57285b5637563b26376b2b872b3726532713272857563b263516376b25382b372b832 2 3 (34473712704972) box12112_27_gram657 box12112_27_gram658
private theorem box12112_27_gram656_checked : box12112_27_gram656.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram654_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram656_run box12112_27_gram656_left_eq box12112_27_gram656_right_eq box12112_27_gram657_checked box12112_27_gram658_checked

def box12112_27_gram654 : Tree 12 := .split 10 0xb263b372b263b37272857563b263763265326132 2 8 (-175073129379817) box12112_27_gram655 box12112_27_gram656
private theorem box12112_27_gram654_checked : box12112_27_gram654.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram648_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram654_run box12112_27_gram654_left_eq box12112_27_gram654_right_eq box12112_27_gram655_checked box12112_27_gram656_checked

def box12112_27_gram648 : Tree 12 := .split 4 0x51207283b1732130 3 6 (55861298599161) box12112_27_gram649 box12112_27_gram654
private theorem box12112_27_gram648_checked : box12112_27_gram648.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram647_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram648_run box12112_27_gram648_left_eq box12112_27_gram648_right_eq box12112_27_gram649_checked box12112_27_gram654_checked

private def box12112_27_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram647_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram659_run0 : Option (Grid 12) := box12112_27_gram659_run0Rows.map Grid.ofRows
private theorem box12112_27_gram659_run0_eq : (box12112_27_gram647_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram659_run0 := by decide +kernel

private theorem box12112_27_gram659_run : box12112_27_gram647_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram659_run0 :=
  box12112_27_gram659_run0_eq

def box12112_27_gram659 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram659_checked : box12112_27_gram659.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram647_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram659_run (by decide +kernel)

def box12112_27_gram647 : Tree 12 := .split 0 0x0 2 3 (40717340671740) box12112_27_gram648 box12112_27_gram659
private theorem box12112_27_gram647_checked : box12112_27_gram647.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram645_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram647_run box12112_27_gram647_left_eq box12112_27_gram647_right_eq box12112_27_gram648_checked box12112_27_gram659_checked

def box12112_27_gram645 : Tree 12 := .split 0 0x0 2 8 (-186368748198402) box12112_27_gram646 box12112_27_gram647
private theorem box12112_27_gram645_checked : box12112_27_gram645.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram631_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram645_run box12112_27_gram645_left_eq box12112_27_gram645_right_eq box12112_27_gram646_checked box12112_27_gram647_checked

def box12112_27_gram631 : Tree 12 := .split 0 0x0 3 6 (44084476504053) box12112_27_gram632 box12112_27_gram645
theorem box12112_27_gram631_checked : box12112_27_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram630_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram631_run box12112_27_gram631_left_eq box12112_27_gram631_right_eq box12112_27_gram632_checked box12112_27_gram645_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
