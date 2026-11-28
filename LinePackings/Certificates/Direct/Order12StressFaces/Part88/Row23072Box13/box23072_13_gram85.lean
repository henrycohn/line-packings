module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.Bounds

/-! # Gram checks for row 23072 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram84_left.bind (run row23072Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box23072_13_gram85_run0 : Option (Grid 12) := box23072_13_gram85_run0Rows.map Grid.ofRows
private theorem box23072_13_gram85_run0_eq : (box23072_13_gram84_left.bind (run row23072Orientation.signs 1 0x61b5)) = box23072_13_gram85_run0 := by decide +kernel

private theorem box23072_13_gram85_run : box23072_13_gram84_left.bind (run row23072Orientation.signs 1 0x61b5) = box23072_13_gram85_run0 :=
  box23072_13_gram85_run0_eq

private def box23072_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram85_run0 0 0 0 5 (198219201960087) false).map Grid.toRows)
private def box23072_13_gram85_left : Option (Grid 12) := box23072_13_gram85_leftRows.map Grid.ofRows
private theorem box23072_13_gram85_left_eq : splitChild? row23072Orientation.signs box23072_13_gram85_run0 0 0 0 5 (198219201960087) false = box23072_13_gram85_left := by decide +kernel

private def box23072_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram85_run0 0 0 0 5 (198219201960087) true).map Grid.toRows)
private def box23072_13_gram85_right : Option (Grid 12) := box23072_13_gram85_rightRows.map Grid.ofRows
private theorem box23072_13_gram85_right_eq : splitChild? row23072Orientation.signs box23072_13_gram85_run0 0 0 0 5 (198219201960087) true = box23072_13_gram85_right := by decide +kernel

private def box23072_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram85_left.bind (run row23072Orientation.signs 18 0xb49074baa164b781406161b0b4906490b9607120705376a260527032b051325021505310))).map Grid.toRows)
private def box23072_13_gram86_run0 : Option (Grid 12) := box23072_13_gram86_run0Rows.map Grid.ofRows
private theorem box23072_13_gram86_run0_eq : (box23072_13_gram85_left.bind (run row23072Orientation.signs 18 0xb49074baa164b781406161b0b4906490b9607120705376a260527032b051325021505310)) = box23072_13_gram86_run0 := by decide +kernel

private theorem box23072_13_gram86_run : box23072_13_gram85_left.bind (run row23072Orientation.signs 18 0xb49074baa164b781406161b0b4906490b9607120705376a260527032b051325021505310) = box23072_13_gram86_run0 :=
  box23072_13_gram86_run0_eq

private def box23072_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram86_run0 0 0 1 11 (120680676879537) false).map Grid.toRows)
private def box23072_13_gram86_left : Option (Grid 12) := box23072_13_gram86_leftRows.map Grid.ofRows
private theorem box23072_13_gram86_left_eq : splitChild? row23072Orientation.signs box23072_13_gram86_run0 0 0 1 11 (120680676879537) false = box23072_13_gram86_left := by decide +kernel

private def box23072_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram86_run0 0 0 1 11 (120680676879537) true).map Grid.toRows)
private def box23072_13_gram86_right : Option (Grid 12) := box23072_13_gram86_rightRows.map Grid.ofRows
private theorem box23072_13_gram86_right_eq : splitChild? row23072Orientation.signs box23072_13_gram86_run0 0 0 1 11 (120680676879537) true = box23072_13_gram86_right := by decide +kernel

private def box23072_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram86_left.bind (run row23072Orientation.signs 32 0x76417160764074ba6471b7517051762174ba71bab7a4a164b4a1b751a1877164649074ba4061b751762161b0b490a1647164605265b1a86174614061762161b0649074ba7164605265b1867174614061762161b0b490649074ba7164605265b14061762161b0b4906490b96074ba61b57164605265b1b7817461b051))).map Grid.toRows)
private def box23072_13_gram87_run0 : Option (Grid 12) := box23072_13_gram87_run0Rows.map Grid.ofRows
private theorem box23072_13_gram87_run0_eq : (box23072_13_gram86_left.bind (run row23072Orientation.signs 32 0x76417160764074ba6471b7517051762174ba71bab7a4a164b4a1b751a1877164649074ba4061b751762161b0b490a1647164605265b1a86174614061762161b0649074ba7164605265b1867174614061762161b0b490649074ba7164605265b14061762161b0b4906490b96074ba61b57164605265b1b7817461b051)) = box23072_13_gram87_run0 := by decide +kernel

private def box23072_13_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram87_run0.bind (run row23072Orientation.signs 30 0x76417160764074ba6471b7517051762174ba71bab7a4a164b4a1b751a1877164649074ba4061b751762161b0b490a1647164605265b1a86174614061))).map Grid.toRows)
private def box23072_13_gram87_run32 : Option (Grid 12) := box23072_13_gram87_run32Rows.map Grid.ofRows
private theorem box23072_13_gram87_run32_eq : (box23072_13_gram87_run0.bind (run row23072Orientation.signs 30 0x76417160764074ba6471b7517051762174ba71bab7a4a164b4a1b751a1877164649074ba4061b751762161b0b490a1647164605265b1a86174614061)) = box23072_13_gram87_run32 := by decide +kernel

private theorem box23072_13_gram87_run : box23072_13_gram86_left.bind (run row23072Orientation.signs 62 0x76417160764074ba6471b7517051762174ba71bab7a4a164b4a1b751a1877164649074ba4061b751762161b0b490a1647164605265b1a86174614061762161b0649074ba7164605265b1867174614061762161b0b490649074ba7164605265b14061762161b0b4906490b96074ba61b57164605265b1b7817461b051) = box23072_13_gram87_run32 :=
  run_from_eq row23072Orientation.signs 32 30 0x76417160764074ba6471b7517051762174ba71bab7a4a164b4a1b751a1877164649074ba4061b751762161b0b490a1647164605265b1a86174614061762161b0649074ba7164605265b1867174614061762161b0b490649074ba7164605265b14061762161b0b4906490b96074ba61b57164605265b1b7817461b051 box23072_13_gram87_run0_eq (box23072_13_gram87_run32_eq)

def box23072_13_gram87 : Tree 12 := .close 62 0x76417160764074ba6471b7517051762174ba71bab7a4a164b4a1b751a1877164649074ba4061b751762161b0b490a1647164605265b1a86174614061762161b0649074ba7164605265b1867174614061762161b0b490649074ba7164605265b14061762161b0b4906490b96074ba61b57164605265b1b7817461b051
private theorem box23072_13_gram87_checked : box23072_13_gram87.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram87_run (by decide +kernel)

private def box23072_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram86_right.bind (run row23072Orientation.signs 32 0xb175b7a475a4a5747164a5b154b1b47164717461b751764161b0b490649074ba71bab4a7a187b7a4a1647164605265b174614061b751762161b0b4906490b46074ba7164605265b174614061b751762161b0b490649074ba7164605265b174614061762161b0b4906490b96074ba71baa18761b57164605265b1b781a861b76174614061b05161b0))).map Grid.toRows)
private def box23072_13_gram88_run0 : Option (Grid 12) := box23072_13_gram88_run0Rows.map Grid.ofRows
private theorem box23072_13_gram88_run0_eq : (box23072_13_gram86_right.bind (run row23072Orientation.signs 32 0xb175b7a475a4a5747164a5b154b1b47164717461b751764161b0b490649074ba71bab4a7a187b7a4a1647164605265b174614061b751762161b0b4906490b46074ba7164605265b174614061b751762161b0b490649074ba7164605265b174614061762161b0b4906490b96074ba71baa18761b57164605265b1b781a861b76174614061b05161b0)) = box23072_13_gram88_run0 := by decide +kernel

private def box23072_13_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram88_run0.bind (run row23072Orientation.signs 32 0xb175b7a475a4a5747164a5b154b1b47164717461b751764161b0b490649074ba71bab4a7a187b7a4a1647164605265b174614061b751762161b0b4906490b46074ba7164605265b1))).map Grid.toRows)
private def box23072_13_gram88_run32 : Option (Grid 12) := box23072_13_gram88_run32Rows.map Grid.ofRows
private theorem box23072_13_gram88_run32_eq : (box23072_13_gram88_run0.bind (run row23072Orientation.signs 32 0xb175b7a475a4a5747164a5b154b1b47164717461b751764161b0b490649074ba71bab4a7a187b7a4a1647164605265b174614061b751762161b0b4906490b46074ba7164605265b1)) = box23072_13_gram88_run32 := by decide +kernel

private def box23072_13_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram88_run32.bind (run row23072Orientation.signs 4 0xb175b7a475a4a574))).map Grid.toRows)
private def box23072_13_gram88_run64 : Option (Grid 12) := box23072_13_gram88_run64Rows.map Grid.ofRows
private theorem box23072_13_gram88_run64_eq : (box23072_13_gram88_run32.bind (run row23072Orientation.signs 4 0xb175b7a475a4a574)) = box23072_13_gram88_run64 := by decide +kernel

private theorem box23072_13_gram88_run : box23072_13_gram86_right.bind (run row23072Orientation.signs 68 0xb175b7a475a4a5747164a5b154b1b47164717461b751764161b0b490649074ba71bab4a7a187b7a4a1647164605265b174614061b751762161b0b4906490b46074ba7164605265b174614061b751762161b0b490649074ba7164605265b174614061762161b0b4906490b96074ba71baa18761b57164605265b1b781a861b76174614061b05161b0) = box23072_13_gram88_run64 :=
  run_from_eq row23072Orientation.signs 32 36 0xb175b7a475a4a5747164a5b154b1b47164717461b751764161b0b490649074ba71bab4a7a187b7a4a1647164605265b174614061b751762161b0b4906490b46074ba7164605265b174614061b751762161b0b490649074ba7164605265b174614061762161b0b4906490b96074ba71baa18761b57164605265b1b781a861b76174614061b05161b0 box23072_13_gram88_run0_eq (run_from_eq row23072Orientation.signs 32 4 0xb175b7a475a4a5747164a5b154b1b47164717461b751764161b0b490649074ba71bab4a7a187b7a4a1647164605265b174614061b751762161b0b4906490b46074ba7164605265b1 box23072_13_gram88_run32_eq (box23072_13_gram88_run64_eq))

def box23072_13_gram88 : Tree 12 := .close 68 0xb175b7a475a4a5747164a5b154b1b47164717461b751764161b0b490649074ba71bab4a7a187b7a4a1647164605265b174614061b751762161b0b4906490b46074ba7164605265b174614061b751762161b0b490649074ba7164605265b174614061762161b0b4906490b96074ba71baa18761b57164605265b1b781a861b76174614061b05161b0
private theorem box23072_13_gram88_checked : box23072_13_gram88.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box23072_13_gram88_run (by decide +kernel)

def box23072_13_gram86 : Tree 12 := .split 18 0xb49074baa164b781406161b0b4906490b9607120705376a260527032b051325021505310 1 11 (120680676879537) box23072_13_gram87 box23072_13_gram88
private theorem box23072_13_gram86_checked : box23072_13_gram86.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram86_run box23072_13_gram86_left_eq box23072_13_gram86_right_eq box23072_13_gram87_checked box23072_13_gram88_checked

private def box23072_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram85_right.bind (run row23072Orientation.signs 8 0xb960712073857032b051325021505310))).map Grid.toRows)
private def box23072_13_gram89_run0 : Option (Grid 12) := box23072_13_gram89_run0Rows.map Grid.ofRows
private theorem box23072_13_gram89_run0_eq : (box23072_13_gram85_right.bind (run row23072Orientation.signs 8 0xb960712073857032b051325021505310)) = box23072_13_gram89_run0 := by decide +kernel

private theorem box23072_13_gram89_run : box23072_13_gram85_right.bind (run row23072Orientation.signs 8 0xb960712073857032b051325021505310) = box23072_13_gram89_run0 :=
  box23072_13_gram89_run0_eq

private def box23072_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram89_run0 0 0 1 11 (120680676879537) false).map Grid.toRows)
private def box23072_13_gram89_left : Option (Grid 12) := box23072_13_gram89_leftRows.map Grid.ofRows
private theorem box23072_13_gram89_left_eq : splitChild? row23072Orientation.signs box23072_13_gram89_run0 0 0 1 11 (120680676879537) false = box23072_13_gram89_left := by decide +kernel

private def box23072_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram89_run0 0 0 1 11 (120680676879537) true).map Grid.toRows)
private def box23072_13_gram89_right : Option (Grid 12) := box23072_13_gram89_rightRows.map Grid.ofRows
private theorem box23072_13_gram89_right_eq : splitChild? row23072Orientation.signs box23072_13_gram89_run0 0 0 1 11 (120680676879537) true = box23072_13_gram89_right := by decide +kernel

private def box23072_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram89_left.bind (run row23072Orientation.signs 32 0xb490b960b460a164605265b140b161b0b4906490b960b46040b1b490b460a3b8605265b140b1a86161b0b490b460a164a064605265b140b1867161b0b490b960b46061b5a194b351b05191b0))).map Grid.toRows)
private def box23072_13_gram90_run0 : Option (Grid 12) := box23072_13_gram90_run0Rows.map Grid.ofRows
private theorem box23072_13_gram90_run0_eq : (box23072_13_gram89_left.bind (run row23072Orientation.signs 32 0xb490b960b460a164605265b140b161b0b4906490b960b46040b1b490b460a3b8605265b140b1a86161b0b490b460a164a064605265b140b1867161b0b490b960b46061b5a194b351b05191b0)) = box23072_13_gram90_run0 := by decide +kernel

private def box23072_13_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram90_run0.bind (run row23072Orientation.signs 6 0xb490b960b460a164605265b1))).map Grid.toRows)
private def box23072_13_gram90_run32 : Option (Grid 12) := box23072_13_gram90_run32Rows.map Grid.ofRows
private theorem box23072_13_gram90_run32_eq : (box23072_13_gram90_run0.bind (run row23072Orientation.signs 6 0xb490b960b460a164605265b1)) = box23072_13_gram90_run32 := by decide +kernel

private theorem box23072_13_gram90_run : box23072_13_gram89_left.bind (run row23072Orientation.signs 38 0xb490b960b460a164605265b140b161b0b4906490b960b46040b1b490b460a3b8605265b140b1a86161b0b490b460a164a064605265b140b1867161b0b490b960b46061b5a194b351b05191b0) = box23072_13_gram90_run32 :=
  run_from_eq row23072Orientation.signs 32 6 0xb490b960b460a164605265b140b161b0b4906490b960b46040b1b490b460a3b8605265b140b1a86161b0b490b460a164a064605265b140b1867161b0b490b960b46061b5a194b351b05191b0 box23072_13_gram90_run0_eq (box23072_13_gram90_run32_eq)

private def box23072_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram90_run32 0 0 0 5 (203589593897830) false).map Grid.toRows)
private def box23072_13_gram90_left : Option (Grid 12) := box23072_13_gram90_leftRows.map Grid.ofRows
private theorem box23072_13_gram90_left_eq : splitChild? row23072Orientation.signs box23072_13_gram90_run32 0 0 0 5 (203589593897830) false = box23072_13_gram90_left := by decide +kernel

private def box23072_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram90_run32 0 0 0 5 (203589593897830) true).map Grid.toRows)
private def box23072_13_gram90_right : Option (Grid 12) := box23072_13_gram90_rightRows.map Grid.ofRows
private theorem box23072_13_gram90_right_eq : splitChild? row23072Orientation.signs box23072_13_gram90_run32 0 0 0 5 (203589593897830) true = box23072_13_gram90_right := by decide +kernel

private def box23072_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram90_left.bind (run row23072Orientation.signs 32 0xb1a771b5a1b4b7a47164b47164717461b741764164b0b4a0b490649074baa087b7a440b1b4a174617061b751762174baa187a16471647461762161b0b4906490b96074ba71baa16481536052a13240b1b781a3b0b4906490b960b460b72071203210a3b885b3a2b38153805365b260527032a2b1a0b1b261b351b251b051325021505310))).map Grid.toRows)
private def box23072_13_gram91_run0 : Option (Grid 12) := box23072_13_gram91_run0Rows.map Grid.ofRows
private theorem box23072_13_gram91_run0_eq : (box23072_13_gram90_left.bind (run row23072Orientation.signs 32 0xb1a771b5a1b4b7a47164b47164717461b741764164b0b4a0b490649074baa087b7a440b1b4a174617061b751762174baa187a16471647461762161b0b4906490b96074ba71baa16481536052a13240b1b781a3b0b4906490b960b460b72071203210a3b885b3a2b38153805365b260527032a2b1a0b1b261b351b251b051325021505310)) = box23072_13_gram91_run0 := by decide +kernel

private def box23072_13_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram91_run0.bind (run row23072Orientation.signs 32 0xb1a771b5a1b4b7a47164b47164717461b741764164b0b4a0b490649074baa087b7a440b1b4a174617061b751762174baa187a16471647461762161b0b4906490b96074ba))).map Grid.toRows)
private def box23072_13_gram91_run32 : Option (Grid 12) := box23072_13_gram91_run32Rows.map Grid.ofRows
private theorem box23072_13_gram91_run32_eq : (box23072_13_gram91_run0.bind (run row23072Orientation.signs 32 0xb1a771b5a1b4b7a47164b47164717461b741764164b0b4a0b490649074baa087b7a440b1b4a174617061b751762174baa187a16471647461762161b0b4906490b96074ba)) = box23072_13_gram91_run32 := by decide +kernel

private def box23072_13_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram91_run32.bind (run row23072Orientation.signs 2 0xb1a771b5))).map Grid.toRows)
private def box23072_13_gram91_run64 : Option (Grid 12) := box23072_13_gram91_run64Rows.map Grid.ofRows
private theorem box23072_13_gram91_run64_eq : (box23072_13_gram91_run32.bind (run row23072Orientation.signs 2 0xb1a771b5)) = box23072_13_gram91_run64 := by decide +kernel

private theorem box23072_13_gram91_run : box23072_13_gram90_left.bind (run row23072Orientation.signs 66 0xb1a771b5a1b4b7a47164b47164717461b741764164b0b4a0b490649074baa087b7a440b1b4a174617061b751762174baa187a16471647461762161b0b4906490b96074ba71baa16481536052a13240b1b781a3b0b4906490b960b460b72071203210a3b885b3a2b38153805365b260527032a2b1a0b1b261b351b251b051325021505310) = box23072_13_gram91_run64 :=
  run_from_eq row23072Orientation.signs 32 34 0xb1a771b5a1b4b7a47164b47164717461b741764164b0b4a0b490649074baa087b7a440b1b4a174617061b751762174baa187a16471647461762161b0b4906490b96074ba71baa16481536052a13240b1b781a3b0b4906490b960b460b72071203210a3b885b3a2b38153805365b260527032a2b1a0b1b261b351b251b051325021505310 box23072_13_gram91_run0_eq (run_from_eq row23072Orientation.signs 32 2 0xb1a771b5a1b4b7a47164b47164717461b741764164b0b4a0b490649074baa087b7a440b1b4a174617061b751762174baa187a16471647461762161b0b4906490b96074ba box23072_13_gram91_run32_eq (box23072_13_gram91_run64_eq))

def box23072_13_gram91 : Tree 12 := .close 66 0xb1a771b5a1b4b7a47164b47164717461b741764164b0b4a0b490649074baa087b7a440b1b4a174617061b751762174baa187a16471647461762161b0b4906490b96074ba71baa16481536052a13240b1b781a3b0b4906490b960b460b72071203210a3b885b3a2b38153805365b260527032a2b1a0b1b261b351b251b051325021505310
private theorem box23072_13_gram91_checked : box23072_13_gram91.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram90_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram91_run (by decide +kernel)

private def box23072_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram90_right.bind (run row23072Orientation.signs 32 0x64b0b4906490b470b96074ba40baa087b7a4609490647064b75490a3764274b154b142b1a0b140b1a3414231a9b064b0b4a0b4906490a94074ba43baa187a087a1b4b7a471647064a354a5b154b1a0b140b174614351b721762164b0b4a0b490649074ba43baa187a087a16471647064a354a5b154b140b174614351b721762161b0b4a0b4906490b96074baa187a087a16471647064b753605254b140b17461762161b0b4a0b4906490b96074ba71ba7385a164a0b3b753a153815365b260527532a5b140b1a3b0a1b0b4a0b4906490b960b72071203210a3b8a0877385a5b385b380b3b253805365b260527532703265b1a0b140b1b351b251b05161b0325021505310))).map Grid.toRows)
private def box23072_13_gram92_run0 : Option (Grid 12) := box23072_13_gram92_run0Rows.map Grid.ofRows
private theorem box23072_13_gram92_run0_eq : (box23072_13_gram90_right.bind (run row23072Orientation.signs 32 0x64b0b4906490b470b96074ba40baa087b7a4609490647064b75490a3764274b154b142b1a0b140b1a3414231a9b064b0b4a0b4906490a94074ba43baa187a087a1b4b7a471647064a354a5b154b1a0b140b174614351b721762164b0b4a0b490649074ba43baa187a087a16471647064a354a5b154b140b174614351b721762161b0b4a0b4906490b96074baa187a087a16471647064b753605254b140b17461762161b0b4a0b4906490b96074ba71ba7385a164a0b3b753a153815365b260527532a5b140b1a3b0a1b0b4a0b4906490b960b72071203210a3b8a0877385a5b385b380b3b253805365b260527532703265b1a0b140b1b351b251b05161b0325021505310)) = box23072_13_gram92_run0 := by decide +kernel

private def box23072_13_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram92_run0.bind (run row23072Orientation.signs 32 0x64b0b4906490b470b96074ba40baa087b7a4609490647064b75490a3764274b154b142b1a0b140b1a3414231a9b064b0b4a0b4906490a94074ba43baa187a087a1b4b7a471647064a354a5b154b1a0b140b174614351b721762164b0b4a0b490649074ba43baa187a087a16471647064a354a5b154b140b174614351b721762161b0b4a0b4906490b96074baa187a087a16471647064b753605254b140b17461762161b0b4a0b4906490b96074ba71ba7385a164a0b3b753a153815365b260527532a5b1))).map Grid.toRows)
private def box23072_13_gram92_run32 : Option (Grid 12) := box23072_13_gram92_run32Rows.map Grid.ofRows
private theorem box23072_13_gram92_run32_eq : (box23072_13_gram92_run0.bind (run row23072Orientation.signs 32 0x64b0b4906490b470b96074ba40baa087b7a4609490647064b75490a3764274b154b142b1a0b140b1a3414231a9b064b0b4a0b4906490a94074ba43baa187a087a1b4b7a471647064a354a5b154b1a0b140b174614351b721762164b0b4a0b490649074ba43baa187a087a16471647064a354a5b154b140b174614351b721762161b0b4a0b4906490b96074baa187a087a16471647064b753605254b140b17461762161b0b4a0b4906490b96074ba71ba7385a164a0b3b753a153815365b260527532a5b1)) = box23072_13_gram92_run32 := by decide +kernel

private def box23072_13_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram92_run32.bind (run row23072Orientation.signs 32 0x64b0b4906490b470b96074ba40baa087b7a4609490647064b75490a3764274b154b142b1a0b140b1a3414231a9b064b0b4a0b4906490a94074ba43baa187a087a1b4b7a471647064a354a5b154b1a0b140b174614351b721762164b0b4a0b490649074ba43baa187a087a16471647064a354a5b154b140b174614351b721762161b0b4a0))).map Grid.toRows)
private def box23072_13_gram92_run64 : Option (Grid 12) := box23072_13_gram92_run64Rows.map Grid.ofRows
private theorem box23072_13_gram92_run64_eq : (box23072_13_gram92_run32.bind (run row23072Orientation.signs 32 0x64b0b4906490b470b96074ba40baa087b7a4609490647064b75490a3764274b154b142b1a0b140b1a3414231a9b064b0b4a0b4906490a94074ba43baa187a087a1b4b7a471647064a354a5b154b1a0b140b174614351b721762164b0b4a0b490649074ba43baa187a087a16471647064a354a5b154b140b174614351b721762161b0b4a0)) = box23072_13_gram92_run64 := by decide +kernel

private def box23072_13_gram92_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram92_run64.bind (run row23072Orientation.signs 32 0x64b0b4906490b470b96074ba40baa087b7a4609490647064b75490a3764274b154b142b1a0b140b1a3414231a9b064b0b4a0b4906490a94074ba43baa187a087a1b4b7a4))).map Grid.toRows)
private def box23072_13_gram92_run96 : Option (Grid 12) := box23072_13_gram92_run96Rows.map Grid.ofRows
private theorem box23072_13_gram92_run96_eq : (box23072_13_gram92_run64.bind (run row23072Orientation.signs 32 0x64b0b4906490b470b96074ba40baa087b7a4609490647064b75490a3764274b154b142b1a0b140b1a3414231a9b064b0b4a0b4906490a94074ba43baa187a087a1b4b7a4)) = box23072_13_gram92_run96 := by decide +kernel

private def box23072_13_gram92_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram92_run96.bind (run row23072Orientation.signs 2 0x64b0b490))).map Grid.toRows)
private def box23072_13_gram92_run128 : Option (Grid 12) := box23072_13_gram92_run128Rows.map Grid.ofRows
private theorem box23072_13_gram92_run128_eq : (box23072_13_gram92_run96.bind (run row23072Orientation.signs 2 0x64b0b490)) = box23072_13_gram92_run128 := by decide +kernel

private theorem box23072_13_gram92_run : box23072_13_gram90_right.bind (run row23072Orientation.signs 130 0x64b0b4906490b470b96074ba40baa087b7a4609490647064b75490a3764274b154b142b1a0b140b1a3414231a9b064b0b4a0b4906490a94074ba43baa187a087a1b4b7a471647064a354a5b154b1a0b140b174614351b721762164b0b4a0b490649074ba43baa187a087a16471647064a354a5b154b140b174614351b721762161b0b4a0b4906490b96074baa187a087a16471647064b753605254b140b17461762161b0b4a0b4906490b96074ba71ba7385a164a0b3b753a153815365b260527532a5b140b1a3b0a1b0b4a0b4906490b960b72071203210a3b8a0877385a5b385b380b3b253805365b260527532703265b1a0b140b1b351b251b05161b0325021505310) = box23072_13_gram92_run128 :=
  run_from_eq row23072Orientation.signs 32 98 0x64b0b4906490b470b96074ba40baa087b7a4609490647064b75490a3764274b154b142b1a0b140b1a3414231a9b064b0b4a0b4906490a94074ba43baa187a087a1b4b7a471647064a354a5b154b1a0b140b174614351b721762164b0b4a0b490649074ba43baa187a087a16471647064a354a5b154b140b174614351b721762161b0b4a0b4906490b96074baa187a087a16471647064b753605254b140b17461762161b0b4a0b4906490b96074ba71ba7385a164a0b3b753a153815365b260527532a5b140b1a3b0a1b0b4a0b4906490b960b72071203210a3b8a0877385a5b385b380b3b253805365b260527532703265b1a0b140b1b351b251b05161b0325021505310 box23072_13_gram92_run0_eq (run_from_eq row23072Orientation.signs 32 66 0x64b0b4906490b470b96074ba40baa087b7a4609490647064b75490a3764274b154b142b1a0b140b1a3414231a9b064b0b4a0b4906490a94074ba43baa187a087a1b4b7a471647064a354a5b154b1a0b140b174614351b721762164b0b4a0b490649074ba43baa187a087a16471647064a354a5b154b140b174614351b721762161b0b4a0b4906490b96074baa187a087a16471647064b753605254b140b17461762161b0b4a0b4906490b96074ba71ba7385a164a0b3b753a153815365b260527532a5b1 box23072_13_gram92_run32_eq (run_from_eq row23072Orientation.signs 32 34 0x64b0b4906490b470b96074ba40baa087b7a4609490647064b75490a3764274b154b142b1a0b140b1a3414231a9b064b0b4a0b4906490a94074ba43baa187a087a1b4b7a471647064a354a5b154b1a0b140b174614351b721762164b0b4a0b490649074ba43baa187a087a16471647064a354a5b154b140b174614351b721762161b0b4a0 box23072_13_gram92_run64_eq (run_from_eq row23072Orientation.signs 32 2 0x64b0b4906490b470b96074ba40baa087b7a4609490647064b75490a3764274b154b142b1a0b140b1a3414231a9b064b0b4a0b4906490a94074ba43baa187a087a1b4b7a4 box23072_13_gram92_run96_eq (box23072_13_gram92_run128_eq))))

def box23072_13_gram92 : Tree 12 := .close 130 0x64b0b4906490b470b96074ba40baa087b7a4609490647064b75490a3764274b154b142b1a0b140b1a3414231a9b064b0b4a0b4906490a94074ba43baa187a087a1b4b7a471647064a354a5b154b1a0b140b174614351b721762164b0b4a0b490649074ba43baa187a087a16471647064a354a5b154b140b174614351b721762161b0b4a0b4906490b96074baa187a087a16471647064b753605254b140b17461762161b0b4a0b4906490b96074ba71ba7385a164a0b3b753a153815365b260527532a5b140b1a3b0a1b0b4a0b4906490b960b72071203210a3b8a0877385a5b385b380b3b253805365b260527532703265b1a0b140b1b351b251b05161b0325021505310
private theorem box23072_13_gram92_checked : box23072_13_gram92.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram90_right = true :=
  Tree.checkToFrom_close_eq box23072_13_gram92_run (by decide +kernel)

def box23072_13_gram90 : Tree 12 := .split 38 0xb490b960b460a164605265b140b161b0b4906490b960b46040b1b490b460a3b8605265b140b1a86161b0b490b460a164a064605265b140b1867161b0b490b960b46061b5a194b351b05191b0 0 5 (203589593897830) box23072_13_gram91 box23072_13_gram92
private theorem box23072_13_gram90_checked : box23072_13_gram90.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram89_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram90_run box23072_13_gram90_left_eq box23072_13_gram90_right_eq box23072_13_gram91_checked box23072_13_gram92_checked

private def box23072_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram89_right.bind (run row23072Orientation.signs 12 0xb490b460a164a19465b18671406191b061b061b5a064b051))).map Grid.toRows)
private def box23072_13_gram93_run0 : Option (Grid 12) := box23072_13_gram93_run0Rows.map Grid.ofRows
private theorem box23072_13_gram93_run0_eq : (box23072_13_gram89_right.bind (run row23072Orientation.signs 12 0xb490b460a164a19465b18671406191b061b061b5a064b051)) = box23072_13_gram93_run0 := by decide +kernel

private theorem box23072_13_gram93_run : box23072_13_gram89_right.bind (run row23072Orientation.signs 12 0xb490b460a164a19465b18671406191b061b061b5a064b051) = box23072_13_gram93_run0 :=
  box23072_13_gram93_run0_eq

private def box23072_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram93_run0 0 0 0 5 (203589593897830) false).map Grid.toRows)
private def box23072_13_gram93_left : Option (Grid 12) := box23072_13_gram93_leftRows.map Grid.ofRows
private theorem box23072_13_gram93_left_eq : splitChild? row23072Orientation.signs box23072_13_gram93_run0 0 0 0 5 (203589593897830) false = box23072_13_gram93_left := by decide +kernel

private def box23072_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram93_run0 0 0 0 5 (203589593897830) true).map Grid.toRows)
private def box23072_13_gram93_right : Option (Grid 12) := box23072_13_gram93_rightRows.map Grid.ofRows
private theorem box23072_13_gram93_right_eq : splitChild? row23072Orientation.signs box23072_13_gram93_run0 0 0 0 5 (203589593897830) true = box23072_13_gram93_right := by decide +kernel

private def box23072_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram93_left.bind (run row23072Orientation.signs 32 0x764074ba40b1b751b4a0b4906490b960a0877164706490b374614061762161b06490b96074ba71baa187a16490b36052b781a861406161b0b4906490b960b72071208153805365b260527032b261b351b251b051325021505310))).map Grid.toRows)
private def box23072_13_gram94_run0 : Option (Grid 12) := box23072_13_gram94_run0Rows.map Grid.ofRows
private theorem box23072_13_gram94_run0_eq : (box23072_13_gram93_left.bind (run row23072Orientation.signs 32 0x764074ba40b1b751b4a0b4906490b960a0877164706490b374614061762161b06490b96074ba71baa187a16490b36052b781a861406161b0b4906490b960b72071208153805365b260527032b261b351b251b051325021505310)) = box23072_13_gram94_run0 := by decide +kernel

private def box23072_13_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram94_run0.bind (run row23072Orientation.signs 13 0x764074ba40b1b751b4a0b4906490b960a0877164706490b37461))).map Grid.toRows)
private def box23072_13_gram94_run32 : Option (Grid 12) := box23072_13_gram94_run32Rows.map Grid.ofRows
private theorem box23072_13_gram94_run32_eq : (box23072_13_gram94_run0.bind (run row23072Orientation.signs 13 0x764074ba40b1b751b4a0b4906490b960a0877164706490b37461)) = box23072_13_gram94_run32 := by decide +kernel

private theorem box23072_13_gram94_run : box23072_13_gram93_left.bind (run row23072Orientation.signs 45 0x764074ba40b1b751b4a0b4906490b960a0877164706490b374614061762161b06490b96074ba71baa187a16490b36052b781a861406161b0b4906490b960b72071208153805365b260527032b261b351b251b051325021505310) = box23072_13_gram94_run32 :=
  run_from_eq row23072Orientation.signs 32 13 0x764074ba40b1b751b4a0b4906490b960a0877164706490b374614061762161b06490b96074ba71baa187a16490b36052b781a861406161b0b4906490b960b72071208153805365b260527032b261b351b251b051325021505310 box23072_13_gram94_run0_eq (box23072_13_gram94_run32_eq)

def box23072_13_gram94 : Tree 12 := .close 45 0x764074ba40b1b751b4a0b4906490b960a0877164706490b374614061762161b06490b96074ba71baa187a16490b36052b781a861406161b0b4906490b960b72071208153805365b260527032b261b351b251b051325021505310
private theorem box23072_13_gram94_checked : box23072_13_gram94.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram93_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram94_run (by decide +kernel)

private def box23072_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram93_right.bind (run row23072Orientation.signs 32 0xb175b7a471646471b4a0b49064907460764074ba71baa087b7a4a164706440b17461b7517621a6b0b4a0b4906490b96074baa087716470646052a0b140b17461762161b0b4a0b4906490b96074ba71baa187a087a1647164b753815365b270526052753240b1a861746170617621b4906490b960b460b7207120321074ba71ba738585b380b3b753b253805365b26052753240b1b761b261b351b251b051325021505310))).map Grid.toRows)
private def box23072_13_gram95_run0 : Option (Grid 12) := box23072_13_gram95_run0Rows.map Grid.ofRows
private theorem box23072_13_gram95_run0_eq : (box23072_13_gram93_right.bind (run row23072Orientation.signs 32 0xb175b7a471646471b4a0b49064907460764074ba71baa087b7a4a164706440b17461b7517621a6b0b4a0b4906490b96074baa087716470646052a0b140b17461762161b0b4a0b4906490b96074ba71baa187a087a1647164b753815365b270526052753240b1a861746170617621b4906490b960b460b7207120321074ba71ba738585b380b3b753b253805365b26052753240b1b761b261b351b251b051325021505310)) = box23072_13_gram95_run0 := by decide +kernel

private def box23072_13_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram95_run0.bind (run row23072Orientation.signs 32 0xb175b7a471646471b4a0b49064907460764074ba71baa087b7a4a164706440b17461b7517621a6b0b4a0b4906490b96074baa087716470646052a0b140b17461762161b0b4a0b4906490b96074ba71baa187a087a1647164b753815365b2705260527532))).map Grid.toRows)
private def box23072_13_gram95_run32 : Option (Grid 12) := box23072_13_gram95_run32Rows.map Grid.ofRows
private theorem box23072_13_gram95_run32_eq : (box23072_13_gram95_run0.bind (run row23072Orientation.signs 32 0xb175b7a471646471b4a0b49064907460764074ba71baa087b7a4a164706440b17461b7517621a6b0b4a0b4906490b96074baa087716470646052a0b140b17461762161b0b4a0b4906490b96074ba71baa187a087a1647164b753815365b2705260527532)) = box23072_13_gram95_run32 := by decide +kernel

private def box23072_13_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram95_run32.bind (run row23072Orientation.signs 18 0xb175b7a471646471b4a0b49064907460764074ba71baa087b7a4a164706440b17461b751))).map Grid.toRows)
private def box23072_13_gram95_run64 : Option (Grid 12) := box23072_13_gram95_run64Rows.map Grid.ofRows
private theorem box23072_13_gram95_run64_eq : (box23072_13_gram95_run32.bind (run row23072Orientation.signs 18 0xb175b7a471646471b4a0b49064907460764074ba71baa087b7a4a164706440b17461b751)) = box23072_13_gram95_run64 := by decide +kernel

private theorem box23072_13_gram95_run : box23072_13_gram93_right.bind (run row23072Orientation.signs 82 0xb175b7a471646471b4a0b49064907460764074ba71baa087b7a4a164706440b17461b7517621a6b0b4a0b4906490b96074baa087716470646052a0b140b17461762161b0b4a0b4906490b96074ba71baa187a087a1647164b753815365b270526052753240b1a861746170617621b4906490b960b460b7207120321074ba71ba738585b380b3b753b253805365b26052753240b1b761b261b351b251b051325021505310) = box23072_13_gram95_run64 :=
  run_from_eq row23072Orientation.signs 32 50 0xb175b7a471646471b4a0b49064907460764074ba71baa087b7a4a164706440b17461b7517621a6b0b4a0b4906490b96074baa087716470646052a0b140b17461762161b0b4a0b4906490b96074ba71baa187a087a1647164b753815365b270526052753240b1a861746170617621b4906490b960b460b7207120321074ba71ba738585b380b3b753b253805365b26052753240b1b761b261b351b251b051325021505310 box23072_13_gram95_run0_eq (run_from_eq row23072Orientation.signs 32 18 0xb175b7a471646471b4a0b49064907460764074ba71baa087b7a4a164706440b17461b7517621a6b0b4a0b4906490b96074baa087716470646052a0b140b17461762161b0b4a0b4906490b96074ba71baa187a087a1647164b753815365b2705260527532 box23072_13_gram95_run32_eq (box23072_13_gram95_run64_eq))

def box23072_13_gram95 : Tree 12 := .close 82 0xb175b7a471646471b4a0b49064907460764074ba71baa087b7a4a164706440b17461b7517621a6b0b4a0b4906490b96074baa087716470646052a0b140b17461762161b0b4a0b4906490b96074ba71baa187a087a1647164b753815365b270526052753240b1a861746170617621b4906490b960b460b7207120321074ba71ba738585b380b3b753b253805365b26052753240b1b761b261b351b251b051325021505310
private theorem box23072_13_gram95_checked : box23072_13_gram95.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram93_right = true :=
  Tree.checkToFrom_close_eq box23072_13_gram95_run (by decide +kernel)

def box23072_13_gram93 : Tree 12 := .split 12 0xb490b460a164a19465b18671406191b061b061b5a064b051 0 5 (203589593897830) box23072_13_gram94 box23072_13_gram95
private theorem box23072_13_gram93_checked : box23072_13_gram93.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram89_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram93_run box23072_13_gram93_left_eq box23072_13_gram93_right_eq box23072_13_gram94_checked box23072_13_gram95_checked

def box23072_13_gram89 : Tree 12 := .split 8 0xb960712073857032b051325021505310 1 11 (120680676879537) box23072_13_gram90 box23072_13_gram93
private theorem box23072_13_gram89_checked : box23072_13_gram89.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram85_right = true :=
  Tree.checkToFrom_split_eq box23072_13_gram89_run box23072_13_gram89_left_eq box23072_13_gram89_right_eq box23072_13_gram90_checked box23072_13_gram93_checked

def box23072_13_gram85 : Tree 12 := .split 1 0x61b5 0 5 (198219201960087) box23072_13_gram86 box23072_13_gram89
theorem box23072_13_gram85_checked : box23072_13_gram85.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram84_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram85_run box23072_13_gram85_left_eq box23072_13_gram85_right_eq box23072_13_gram86_checked box23072_13_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
