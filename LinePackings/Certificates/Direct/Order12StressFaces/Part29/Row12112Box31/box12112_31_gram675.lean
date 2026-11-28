module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram637_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_31_gram675_run0 : Option (Grid 12) := box12112_31_gram675_run0Rows.map Grid.ofRows
private theorem box12112_31_gram675_run0_eq : (box12112_31_gram637_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_31_gram675_run0 := by decide +kernel

private theorem box12112_31_gram675_run : box12112_31_gram637_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_31_gram675_run0 :=
  box12112_31_gram675_run0_eq

private def box12112_31_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram675_run0 0 0 2 3 (77549299592455) false).map Grid.toRows)
private def box12112_31_gram675_left : Option (Grid 12) := box12112_31_gram675_leftRows.map Grid.ofRows
private theorem box12112_31_gram675_left_eq : splitChild? row12112Orientation.signs box12112_31_gram675_run0 0 0 2 3 (77549299592455) false = box12112_31_gram675_left := by decide +kernel

private def box12112_31_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram675_run0 0 0 2 3 (77549299592455) true).map Grid.toRows)
private def box12112_31_gram675_right : Option (Grid 12) := box12112_31_gram675_rightRows.map Grid.ofRows
private theorem box12112_31_gram675_right_eq : splitChild? row12112Orientation.signs box12112_31_gram675_run0 0 0 2 3 (77549299592455) true = box12112_31_gram675_right := by decide +kernel

private def box12112_31_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram675_left.bind (run row12112Orientation.signs 32 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b3728632813281307283b263726351628652653280322130))).map Grid.toRows)
private def box12112_31_gram676_run0 : Option (Grid 12) := box12112_31_gram676_run0Rows.map Grid.ofRows
private theorem box12112_31_gram676_run0_eq : (box12112_31_gram675_left.bind (run row12112Orientation.signs 32 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b3728632813281307283b263726351628652653280322130)) = box12112_31_gram676_run0 := by decide +kernel

private def box12112_31_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram676_run0.bind (run row12112Orientation.signs 12 0xb387b873b832b3875386b873b263b8326532b3875386b873))).map Grid.toRows)
private def box12112_31_gram676_run32 : Option (Grid 12) := box12112_31_gram676_run32Rows.map Grid.ofRows
private theorem box12112_31_gram676_run32_eq : (box12112_31_gram676_run0.bind (run row12112Orientation.signs 12 0xb387b873b832b3875386b873b263b8326532b3875386b873)) = box12112_31_gram676_run32 := by decide +kernel

private theorem box12112_31_gram676_run : box12112_31_gram675_left.bind (run row12112Orientation.signs 44 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b3728632813281307283b263726351628652653280322130) = box12112_31_gram676_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b3728632813281307283b263726351628652653280322130 box12112_31_gram676_run0_eq (box12112_31_gram676_run32_eq)

private def box12112_31_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram676_run32 0 0 3 6 (10520234941155) false).map Grid.toRows)
private def box12112_31_gram676_left : Option (Grid 12) := box12112_31_gram676_leftRows.map Grid.ofRows
private theorem box12112_31_gram676_left_eq : splitChild? row12112Orientation.signs box12112_31_gram676_run32 0 0 3 6 (10520234941155) false = box12112_31_gram676_left := by decide +kernel

private def box12112_31_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram676_run32 0 0 3 6 (10520234941155) true).map Grid.toRows)
private def box12112_31_gram676_right : Option (Grid 12) := box12112_31_gram676_rightRows.map Grid.ofRows
private theorem box12112_31_gram676_right_eq : splitChild? row12112Orientation.signs box12112_31_gram676_run32 0 0 3 6 (10520234941155) true = box12112_31_gram676_right := by decide +kernel

private def box12112_31_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram676_left.bind (run row12112Orientation.signs 32 0x864184314321648043104210846565324031538643b265324251b387549695865386b873b263b83265325132b3875386b873b863b26381638063653261326032))).map Grid.toRows)
private def box12112_31_gram677_run0 : Option (Grid 12) := box12112_31_gram677_run0Rows.map Grid.ofRows
private theorem box12112_31_gram677_run0_eq : (box12112_31_gram676_left.bind (run row12112Orientation.signs 32 0x864184314321648043104210846565324031538643b265324251b387549695865386b873b263b83265325132b3875386b873b863b26381638063653261326032)) = box12112_31_gram677_run0 := by decide +kernel

private theorem box12112_31_gram677_run : box12112_31_gram676_left.bind (run row12112Orientation.signs 32 0x864184314321648043104210846565324031538643b265324251b387549695865386b873b263b83265325132b3875386b873b863b26381638063653261326032) = box12112_31_gram677_run0 :=
  box12112_31_gram677_run0_eq

def box12112_31_gram677 : Tree 12 := .close 32 0x864184314321648043104210846565324031538643b265324251b387549695865386b873b263b83265325132b3875386b873b863b26381638063653261326032
private theorem box12112_31_gram677_checked : box12112_31_gram677.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram676_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram677_run (by decide +kernel)

private def box12112_31_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram676_right.bind (run row12112Orientation.signs 12 0x431043984098936290628461928681638063863261326032))).map Grid.toRows)
private def box12112_31_gram678_run0 : Option (Grid 12) := box12112_31_gram678_run0Rows.map Grid.ofRows
private theorem box12112_31_gram678_run0_eq : (box12112_31_gram676_right.bind (run row12112Orientation.signs 12 0x431043984098936290628461928681638063863261326032)) = box12112_31_gram678_run0 := by decide +kernel

private theorem box12112_31_gram678_run : box12112_31_gram676_right.bind (run row12112Orientation.signs 12 0x431043984098936290628461928681638063863261326032) = box12112_31_gram678_run0 :=
  box12112_31_gram678_run0_eq

def box12112_31_gram678 : Tree 12 := .close 12 0x431043984098936290628461928681638063863261326032
private theorem box12112_31_gram678_checked : box12112_31_gram678.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram676_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram678_run (by decide +kernel)

def box12112_31_gram676 : Tree 12 := .split 44 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b3728632813281307283b263726351628652653280322130 3 6 (10520234941155) box12112_31_gram677 box12112_31_gram678
private theorem box12112_31_gram676_checked : box12112_31_gram676.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram675_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram676_run box12112_31_gram676_left_eq box12112_31_gram676_right_eq box12112_31_gram677_checked box12112_31_gram678_checked

private def box12112_31_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram675_right.bind (run row12112Orientation.signs 5 0x51626532613251322130))).map Grid.toRows)
private def box12112_31_gram679_run0 : Option (Grid 12) := box12112_31_gram679_run0Rows.map Grid.ofRows
private theorem box12112_31_gram679_run0_eq : (box12112_31_gram675_right.bind (run row12112Orientation.signs 5 0x51626532613251322130)) = box12112_31_gram679_run0 := by decide +kernel

private theorem box12112_31_gram679_run : box12112_31_gram675_right.bind (run row12112Orientation.signs 5 0x51626532613251322130) = box12112_31_gram679_run0 :=
  box12112_31_gram679_run0_eq

private def box12112_31_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram679_run0 0 0 3 6 (10520234941155) false).map Grid.toRows)
private def box12112_31_gram679_left : Option (Grid 12) := box12112_31_gram679_leftRows.map Grid.ofRows
private theorem box12112_31_gram679_left_eq : splitChild? row12112Orientation.signs box12112_31_gram679_run0 0 0 3 6 (10520234941155) false = box12112_31_gram679_left := by decide +kernel

private def box12112_31_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram679_run0 0 0 3 6 (10520234941155) true).map Grid.toRows)
private def box12112_31_gram679_right : Option (Grid 12) := box12112_31_gram679_rightRows.map Grid.ofRows
private theorem box12112_31_gram679_right_eq : splitChild? row12112Orientation.signs box12112_31_gram679_run0 0 0 3 6 (10520234941155) true = box12112_31_gram679_right := by decide +kernel

private theorem box12112_31_gram680_run : box12112_31_gram679_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram679_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram679_left

private def box12112_31_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram679_left 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram680_left : Option (Grid 12) := box12112_31_gram680_leftRows.map Grid.ofRows
private theorem box12112_31_gram680_left_eq : splitChild? row12112Orientation.signs box12112_31_gram679_left 0 0 2 8 (-86448839603444) false = box12112_31_gram680_left := by decide +kernel

private def box12112_31_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram679_left 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram680_right : Option (Grid 12) := box12112_31_gram680_rightRows.map Grid.ofRows
private theorem box12112_31_gram680_right_eq : splitChild? row12112Orientation.signs box12112_31_gram679_left 0 0 2 8 (-86448839603444) true = box12112_31_gram680_right := by decide +kernel

private def box12112_31_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram680_left.bind (run row12112Orientation.signs 3 0x865265325382))).map Grid.toRows)
private def box12112_31_gram681_run0 : Option (Grid 12) := box12112_31_gram681_run0Rows.map Grid.ofRows
private theorem box12112_31_gram681_run0_eq : (box12112_31_gram680_left.bind (run row12112Orientation.signs 3 0x865265325382)) = box12112_31_gram681_run0 := by decide +kernel

private theorem box12112_31_gram681_run : box12112_31_gram680_left.bind (run row12112Orientation.signs 3 0x865265325382) = box12112_31_gram681_run0 :=
  box12112_31_gram681_run0_eq

private def box12112_31_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram681_run0 0 0 2 3 (85403165503199) false).map Grid.toRows)
private def box12112_31_gram681_left : Option (Grid 12) := box12112_31_gram681_leftRows.map Grid.ofRows
private theorem box12112_31_gram681_left_eq : splitChild? row12112Orientation.signs box12112_31_gram681_run0 0 0 2 3 (85403165503199) false = box12112_31_gram681_left := by decide +kernel

private def box12112_31_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram681_run0 0 0 2 3 (85403165503199) true).map Grid.toRows)
private def box12112_31_gram681_right : Option (Grid 12) := box12112_31_gram681_rightRows.map Grid.ofRows
private theorem box12112_31_gram681_right_eq : splitChild? row12112Orientation.signs box12112_31_gram681_run0 0 0 2 3 (85403165503199) true = box12112_31_gram681_right := by decide +kernel

private def box12112_31_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram681_left.bind (run row12112Orientation.signs 11 0x61949184648384539182438184615382863281326132))).map Grid.toRows)
private def box12112_31_gram682_run0 : Option (Grid 12) := box12112_31_gram682_run0Rows.map Grid.ofRows
private theorem box12112_31_gram682_run0_eq : (box12112_31_gram681_left.bind (run row12112Orientation.signs 11 0x61949184648384539182438184615382863281326132)) = box12112_31_gram682_run0 := by decide +kernel

private theorem box12112_31_gram682_run : box12112_31_gram681_left.bind (run row12112Orientation.signs 11 0x61949184648384539182438184615382863281326132) = box12112_31_gram682_run0 :=
  box12112_31_gram682_run0_eq

def box12112_31_gram682 : Tree 12 := .close 11 0x61949184648384539182438184615382863281326132
private theorem box12112_31_gram682_checked : box12112_31_gram682.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram681_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram682_run (by decide +kernel)

private def box12112_31_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram681_right.bind (run row12112Orientation.signs 14 0x61946483918384539362432143104210928686328132613240212130))).map Grid.toRows)
private def box12112_31_gram683_run0 : Option (Grid 12) := box12112_31_gram683_run0Rows.map Grid.ofRows
private theorem box12112_31_gram683_run0_eq : (box12112_31_gram681_right.bind (run row12112Orientation.signs 14 0x61946483918384539362432143104210928686328132613240212130)) = box12112_31_gram683_run0 := by decide +kernel

private theorem box12112_31_gram683_run : box12112_31_gram681_right.bind (run row12112Orientation.signs 14 0x61946483918384539362432143104210928686328132613240212130) = box12112_31_gram683_run0 :=
  box12112_31_gram683_run0_eq

def box12112_31_gram683 : Tree 12 := .close 14 0x61946483918384539362432143104210928686328132613240212130
private theorem box12112_31_gram683_checked : box12112_31_gram683.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram681_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram683_run (by decide +kernel)

def box12112_31_gram681 : Tree 12 := .split 3 0x865265325382 2 3 (85403165503199) box12112_31_gram682 box12112_31_gram683
private theorem box12112_31_gram681_checked : box12112_31_gram681.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram680_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram681_run box12112_31_gram681_left_eq box12112_31_gram681_right_eq box12112_31_gram682_checked box12112_31_gram683_checked

private def box12112_31_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram680_right.bind (run row12112Orientation.signs 10 0x4251549695829286658286324285518286528132))).map Grid.toRows)
private def box12112_31_gram684_run0 : Option (Grid 12) := box12112_31_gram684_run0Rows.map Grid.ofRows
private theorem box12112_31_gram684_run0_eq : (box12112_31_gram680_right.bind (run row12112Orientation.signs 10 0x4251549695829286658286324285518286528132)) = box12112_31_gram684_run0 := by decide +kernel

private theorem box12112_31_gram684_run : box12112_31_gram680_right.bind (run row12112Orientation.signs 10 0x4251549695829286658286324285518286528132) = box12112_31_gram684_run0 :=
  box12112_31_gram684_run0_eq

private def box12112_31_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram684_run0 0 0 2 3 (85403165503199) false).map Grid.toRows)
private def box12112_31_gram684_left : Option (Grid 12) := box12112_31_gram684_leftRows.map Grid.ofRows
private theorem box12112_31_gram684_left_eq : splitChild? row12112Orientation.signs box12112_31_gram684_run0 0 0 2 3 (85403165503199) false = box12112_31_gram684_left := by decide +kernel

private def box12112_31_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram684_run0 0 0 2 3 (85403165503199) true).map Grid.toRows)
private def box12112_31_gram684_right : Option (Grid 12) := box12112_31_gram684_rightRows.map Grid.ofRows
private theorem box12112_31_gram684_right_eq : splitChild? row12112Orientation.signs box12112_31_gram684_run0 0 0 2 3 (85403165503199) true = box12112_31_gram684_right := by decide +kernel

private def box12112_31_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram684_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130))).map Grid.toRows)
private def box12112_31_gram685_run0 : Option (Grid 12) := box12112_31_gram685_run0Rows.map Grid.ofRows
private theorem box12112_31_gram685_run0_eq : (box12112_31_gram684_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130)) = box12112_31_gram685_run0 := by decide +kernel

private theorem box12112_31_gram685_run : box12112_31_gram684_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130) = box12112_31_gram685_run0 :=
  box12112_31_gram685_run0_eq

def box12112_31_gram685 : Tree 12 := .close 7 0x8041843140318421432140212130
private theorem box12112_31_gram685_checked : box12112_31_gram685.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram684_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram685_run (by decide +kernel)

private def box12112_31_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram684_right.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130))).map Grid.toRows)
private def box12112_31_gram686_run0 : Option (Grid 12) := box12112_31_gram686_run0Rows.map Grid.ofRows
private theorem box12112_31_gram686_run0_eq : (box12112_31_gram684_right.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130)) = box12112_31_gram686_run0 := by decide +kernel

private theorem box12112_31_gram686_run : box12112_31_gram684_right.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130) = box12112_31_gram686_run0 :=
  box12112_31_gram686_run0_eq

def box12112_31_gram686 : Tree 12 := .close 7 0x8041843140318421432140212130
private theorem box12112_31_gram686_checked : box12112_31_gram686.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram684_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram686_run (by decide +kernel)

def box12112_31_gram684 : Tree 12 := .split 10 0x4251549695829286658286324285518286528132 2 3 (85403165503199) box12112_31_gram685 box12112_31_gram686
private theorem box12112_31_gram684_checked : box12112_31_gram684.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram680_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram684_run box12112_31_gram684_left_eq box12112_31_gram684_right_eq box12112_31_gram685_checked box12112_31_gram686_checked

def box12112_31_gram680 : Tree 12 := .split 0 0x0 2 8 (-86448839603444) box12112_31_gram681 box12112_31_gram684
private theorem box12112_31_gram680_checked : box12112_31_gram680.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram679_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram680_run box12112_31_gram680_left_eq box12112_31_gram680_right_eq box12112_31_gram681_checked box12112_31_gram684_checked

private theorem box12112_31_gram687_run : box12112_31_gram679_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram679_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram679_right

private def box12112_31_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram679_right 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram687_left : Option (Grid 12) := box12112_31_gram687_leftRows.map Grid.ofRows
private theorem box12112_31_gram687_left_eq : splitChild? row12112Orientation.signs box12112_31_gram679_right 0 0 2 8 (-86448839603444) false = box12112_31_gram687_left := by decide +kernel

private def box12112_31_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram679_right 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram687_right : Option (Grid 12) := box12112_31_gram687_rightRows.map Grid.ofRows
private theorem box12112_31_gram687_right_eq : splitChild? row12112Orientation.signs box12112_31_gram679_right 0 0 2 8 (-86448839603444) true = box12112_31_gram687_right := by decide +kernel

private def box12112_31_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram687_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b2767683728372638632768386528152653251325382))).map Grid.toRows)
private def box12112_31_gram688_run0 : Option (Grid 12) := box12112_31_gram688_run0Rows.map Grid.ofRows
private theorem box12112_31_gram688_run0_eq : (box12112_31_gram687_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b2767683728372638632768386528152653251325382)) = box12112_31_gram688_run0 := by decide +kernel

private theorem box12112_31_gram688_run : box12112_31_gram687_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b2767683728372638632768386528152653251325382) = box12112_31_gram688_run0 :=
  box12112_31_gram688_run0_eq

private def box12112_31_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram688_run0 0 0 2 3 (85403165503199) false).map Grid.toRows)
private def box12112_31_gram688_left : Option (Grid 12) := box12112_31_gram688_leftRows.map Grid.ofRows
private theorem box12112_31_gram688_left_eq : splitChild? row12112Orientation.signs box12112_31_gram688_run0 0 0 2 3 (85403165503199) false = box12112_31_gram688_left := by decide +kernel

private def box12112_31_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram688_run0 0 0 2 3 (85403165503199) true).map Grid.toRows)
private def box12112_31_gram688_right : Option (Grid 12) := box12112_31_gram688_rightRows.map Grid.ofRows
private theorem box12112_31_gram688_right_eq : splitChild? row12112Orientation.signs box12112_31_gram688_run0 0 0 2 3 (85403165503199) true = box12112_31_gram688_right := by decide +kernel

private def box12112_31_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram688_left.bind (run row12112Orientation.signs 9 0x619491846483918243818461863281326132))).map Grid.toRows)
private def box12112_31_gram689_run0 : Option (Grid 12) := box12112_31_gram689_run0Rows.map Grid.ofRows
private theorem box12112_31_gram689_run0_eq : (box12112_31_gram688_left.bind (run row12112Orientation.signs 9 0x619491846483918243818461863281326132)) = box12112_31_gram689_run0 := by decide +kernel

private theorem box12112_31_gram689_run : box12112_31_gram688_left.bind (run row12112Orientation.signs 9 0x619491846483918243818461863281326132) = box12112_31_gram689_run0 :=
  box12112_31_gram689_run0_eq

def box12112_31_gram689 : Tree 12 := .close 9 0x619491846483918243818461863281326132
private theorem box12112_31_gram689_checked : box12112_31_gram689.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram688_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram689_run (by decide +kernel)

private def box12112_31_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram688_right.bind (run row12112Orientation.signs 18 0x42b3b463b2634263b372b432648184314321431042107283b263b3728132613240212130))).map Grid.toRows)
private def box12112_31_gram690_run0 : Option (Grid 12) := box12112_31_gram690_run0Rows.map Grid.ofRows
private theorem box12112_31_gram690_run0_eq : (box12112_31_gram688_right.bind (run row12112Orientation.signs 18 0x42b3b463b2634263b372b432648184314321431042107283b263b3728132613240212130)) = box12112_31_gram690_run0 := by decide +kernel

private theorem box12112_31_gram690_run : box12112_31_gram688_right.bind (run row12112Orientation.signs 18 0x42b3b463b2634263b372b432648184314321431042107283b263b3728132613240212130) = box12112_31_gram690_run0 :=
  box12112_31_gram690_run0_eq

def box12112_31_gram690 : Tree 12 := .close 18 0x42b3b463b2634263b372b432648184314321431042107283b263b3728132613240212130
private theorem box12112_31_gram690_checked : box12112_31_gram690.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram688_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram690_run (by decide +kernel)

def box12112_31_gram688 : Tree 12 := .split 17 0xb263b372b263b372b263b372b2767683728372638632768386528152653251325382 2 3 (85403165503199) box12112_31_gram689 box12112_31_gram690
private theorem box12112_31_gram688_checked : box12112_31_gram688.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram687_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram688_run box12112_31_gram688_left_eq box12112_31_gram688_right_eq box12112_31_gram689_checked box12112_31_gram690_checked

private def box12112_31_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram687_right.bind (run row12112Orientation.signs 32 0x8641843143216480431042104081403143b26082b387b873b2638063b387b873b863b3878465b873b8634251b3875496b873b86395829286b3767683658286324285518286528132))).map Grid.toRows)
private def box12112_31_gram691_run0 : Option (Grid 12) := box12112_31_gram691_run0Rows.map Grid.ofRows
private theorem box12112_31_gram691_run0_eq : (box12112_31_gram687_right.bind (run row12112Orientation.signs 32 0x8641843143216480431042104081403143b26082b387b873b2638063b387b873b863b3878465b873b8634251b3875496b873b86395829286b3767683658286324285518286528132)) = box12112_31_gram691_run0 := by decide +kernel

private def box12112_31_gram691_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram691_run0.bind (run row12112Orientation.signs 4 0x8641843143216480))).map Grid.toRows)
private def box12112_31_gram691_run32 : Option (Grid 12) := box12112_31_gram691_run32Rows.map Grid.ofRows
private theorem box12112_31_gram691_run32_eq : (box12112_31_gram691_run0.bind (run row12112Orientation.signs 4 0x8641843143216480)) = box12112_31_gram691_run32 := by decide +kernel

private theorem box12112_31_gram691_run : box12112_31_gram687_right.bind (run row12112Orientation.signs 36 0x8641843143216480431042104081403143b26082b387b873b2638063b387b873b863b3878465b873b8634251b3875496b873b86395829286b3767683658286324285518286528132) = box12112_31_gram691_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x8641843143216480431042104081403143b26082b387b873b2638063b387b873b863b3878465b873b8634251b3875496b873b86395829286b3767683658286324285518286528132 box12112_31_gram691_run0_eq (box12112_31_gram691_run32_eq)

def box12112_31_gram691 : Tree 12 := .close 36 0x8641843143216480431042104081403143b26082b387b873b2638063b387b873b863b3878465b873b8634251b3875496b873b86395829286b3767683658286324285518286528132
private theorem box12112_31_gram691_checked : box12112_31_gram691.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram687_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram691_run (by decide +kernel)

def box12112_31_gram687 : Tree 12 := .split 0 0x0 2 8 (-86448839603444) box12112_31_gram688 box12112_31_gram691
private theorem box12112_31_gram687_checked : box12112_31_gram687.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram679_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram687_run box12112_31_gram687_left_eq box12112_31_gram687_right_eq box12112_31_gram688_checked box12112_31_gram691_checked

def box12112_31_gram679 : Tree 12 := .split 5 0x51626532613251322130 3 6 (10520234941155) box12112_31_gram680 box12112_31_gram687
private theorem box12112_31_gram679_checked : box12112_31_gram679.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram675_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram679_run box12112_31_gram679_left_eq box12112_31_gram679_right_eq box12112_31_gram680_checked box12112_31_gram687_checked

def box12112_31_gram675 : Tree 12 := .split 1 0x4285 2 3 (77549299592455) box12112_31_gram676 box12112_31_gram679
theorem box12112_31_gram675_checked : box12112_31_gram675.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram637_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram675_run box12112_31_gram675_left_eq box12112_31_gram675_right_eq box12112_31_gram676_checked box12112_31_gram679_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
