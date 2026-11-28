module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box03.Bounds

/-! # Gram checks for row 30493 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram36_right.bind (run row30493Orientation.signs 2 0xb3613120))).map Grid.toRows)
private def box30493_3_gram62_run0 : Option (Grid 12) := box30493_3_gram62_run0Rows.map Grid.ofRows
private theorem box30493_3_gram62_run0_eq : (box30493_3_gram36_right.bind (run row30493Orientation.signs 2 0xb3613120)) = box30493_3_gram62_run0 := by decide +kernel

private theorem box30493_3_gram62_run : box30493_3_gram36_right.bind (run row30493Orientation.signs 2 0xb3613120) = box30493_3_gram62_run0 :=
  box30493_3_gram62_run0_eq

private def box30493_3_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram62_run0 0 0 3 5 (-87492275760244) false).map Grid.toRows)
private def box30493_3_gram62_left : Option (Grid 12) := box30493_3_gram62_leftRows.map Grid.ofRows
private theorem box30493_3_gram62_left_eq : splitChild? row30493Orientation.signs box30493_3_gram62_run0 0 0 3 5 (-87492275760244) false = box30493_3_gram62_left := by decide +kernel

private def box30493_3_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram62_run0 0 0 3 5 (-87492275760244) true).map Grid.toRows)
private def box30493_3_gram62_right : Option (Grid 12) := box30493_3_gram62_rightRows.map Grid.ofRows
private theorem box30493_3_gram62_right_eq : splitChild? row30493Orientation.signs box30493_3_gram62_run0 0 0 3 5 (-87492275760244) true = box30493_3_gram62_right := by decide +kernel

private def box30493_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram62_left.bind (run row30493Orientation.signs 3 0x403131202153))).map Grid.toRows)
private def box30493_3_gram63_run0 : Option (Grid 12) := box30493_3_gram63_run0Rows.map Grid.ofRows
private theorem box30493_3_gram63_run0_eq : (box30493_3_gram62_left.bind (run row30493Orientation.signs 3 0x403131202153)) = box30493_3_gram63_run0 := by decide +kernel

private theorem box30493_3_gram63_run : box30493_3_gram62_left.bind (run row30493Orientation.signs 3 0x403131202153) = box30493_3_gram63_run0 :=
  box30493_3_gram63_run0_eq

private def box30493_3_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram63_run0 0 0 2 3 (99269610860842) false).map Grid.toRows)
private def box30493_3_gram63_left : Option (Grid 12) := box30493_3_gram63_leftRows.map Grid.ofRows
private theorem box30493_3_gram63_left_eq : splitChild? row30493Orientation.signs box30493_3_gram63_run0 0 0 2 3 (99269610860842) false = box30493_3_gram63_left := by decide +kernel

private def box30493_3_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram63_run0 0 0 2 3 (99269610860842) true).map Grid.toRows)
private def box30493_3_gram63_right : Option (Grid 12) := box30493_3_gram63_rightRows.map Grid.ofRows
private theorem box30493_3_gram63_right_eq : splitChild? row30493Orientation.signs box30493_3_gram63_run0 0 0 2 3 (99269610860842) true = box30493_3_gram63_right := by decide +kernel

private def box30493_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram63_left.bind (run row30493Orientation.signs 3 0x879298327032))).map Grid.toRows)
private def box30493_3_gram64_run0 : Option (Grid 12) := box30493_3_gram64_run0Rows.map Grid.ofRows
private theorem box30493_3_gram64_run0_eq : (box30493_3_gram63_left.bind (run row30493Orientation.signs 3 0x879298327032)) = box30493_3_gram64_run0 := by decide +kernel

private theorem box30493_3_gram64_run : box30493_3_gram63_left.bind (run row30493Orientation.signs 3 0x879298327032) = box30493_3_gram64_run0 :=
  box30493_3_gram64_run0_eq

private def box30493_3_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram64_run0 0 0 3 5 (-99269610860844) false).map Grid.toRows)
private def box30493_3_gram64_left : Option (Grid 12) := box30493_3_gram64_leftRows.map Grid.ofRows
private theorem box30493_3_gram64_left_eq : splitChild? row30493Orientation.signs box30493_3_gram64_run0 0 0 3 5 (-99269610860844) false = box30493_3_gram64_left := by decide +kernel

private def box30493_3_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram64_run0 0 0 3 5 (-99269610860844) true).map Grid.toRows)
private def box30493_3_gram64_right : Option (Grid 12) := box30493_3_gram64_rightRows.map Grid.ofRows
private theorem box30493_3_gram64_right_eq : splitChild? row30493Orientation.signs box30493_3_gram64_run0 0 0 3 5 (-99269610860844) true = box30493_3_gram64_right := by decide +kernel

private def box30493_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram64_left.bind (run row30493Orientation.signs 8 0x64106072403176503120215363525032))).map Grid.toRows)
private def box30493_3_gram65_run0 : Option (Grid 12) := box30493_3_gram65_run0Rows.map Grid.ofRows
private theorem box30493_3_gram65_run0_eq : (box30493_3_gram64_left.bind (run row30493Orientation.signs 8 0x64106072403176503120215363525032)) = box30493_3_gram65_run0 := by decide +kernel

private theorem box30493_3_gram65_run : box30493_3_gram64_left.bind (run row30493Orientation.signs 8 0x64106072403176503120215363525032) = box30493_3_gram65_run0 :=
  box30493_3_gram65_run0_eq

private def box30493_3_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram65_run0 0 0 2 3 (93380943310542) false).map Grid.toRows)
private def box30493_3_gram65_left : Option (Grid 12) := box30493_3_gram65_leftRows.map Grid.ofRows
private theorem box30493_3_gram65_left_eq : splitChild? row30493Orientation.signs box30493_3_gram65_run0 0 0 2 3 (93380943310542) false = box30493_3_gram65_left := by decide +kernel

private def box30493_3_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram65_run0 0 0 2 3 (93380943310542) true).map Grid.toRows)
private def box30493_3_gram65_right : Option (Grid 12) := box30493_3_gram65_rightRows.map Grid.ofRows
private theorem box30493_3_gram65_right_eq : splitChild? row30493Orientation.signs box30493_3_gram65_run0 0 0 2 3 (93380943310542) true = box30493_3_gram65_right := by decide +kernel

private def box30493_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram65_left.bind (run row30493Orientation.signs 32 0xb0a8a086b075a061a6b0a680b860b560b075a083a041b560a3b8a185b375b075a5b3b860b5608160a3b8b375b0758173607276327532b860b56086507120b0758073875360727562635276327032503240313120))).map Grid.toRows)
private def box30493_3_gram66_run0 : Option (Grid 12) := box30493_3_gram66_run0Rows.map Grid.ofRows
private theorem box30493_3_gram66_run0_eq : (box30493_3_gram65_left.bind (run row30493Orientation.signs 32 0xb0a8a086b075a061a6b0a680b860b560b075a083a041b560a3b8a185b375b075a5b3b860b5608160a3b8b375b0758173607276327532b860b56086507120b0758073875360727562635276327032503240313120)) = box30493_3_gram66_run0 := by decide +kernel

private def box30493_3_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram66_run0.bind (run row30493Orientation.signs 10 0xb0a8a086b075a061a6b0a680b860b560b075a083))).map Grid.toRows)
private def box30493_3_gram66_run32 : Option (Grid 12) := box30493_3_gram66_run32Rows.map Grid.ofRows
private theorem box30493_3_gram66_run32_eq : (box30493_3_gram66_run0.bind (run row30493Orientation.signs 10 0xb0a8a086b075a061a6b0a680b860b560b075a083)) = box30493_3_gram66_run32 := by decide +kernel

private theorem box30493_3_gram66_run : box30493_3_gram65_left.bind (run row30493Orientation.signs 42 0xb0a8a086b075a061a6b0a680b860b560b075a083a041b560a3b8a185b375b075a5b3b860b5608160a3b8b375b0758173607276327532b860b56086507120b0758073875360727562635276327032503240313120) = box30493_3_gram66_run32 :=
  run_from_eq row30493Orientation.signs 32 10 0xb0a8a086b075a061a6b0a680b860b560b075a083a041b560a3b8a185b375b075a5b3b860b5608160a3b8b375b0758173607276327532b860b56086507120b0758073875360727562635276327032503240313120 box30493_3_gram66_run0_eq (box30493_3_gram66_run32_eq)

def box30493_3_gram66 : Tree 12 := .close 42 0xb0a8a086b075a061a6b0a680b860b560b075a083a041b560a3b8a185b375b075a5b3b860b5608160a3b8b375b0758173607276327532b860b56086507120b0758073875360727562635276327032503240313120
private theorem box30493_3_gram66_checked : box30493_3_gram66.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram65_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram66_run (by decide +kernel)

private def box30493_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram65_right.bind (run row30493Orientation.signs 32 0xb065b5a45084a583a3b140b1b371b0415480b160b41084baa3b84085b375b075b1a4a1845481b480b860b560b160816084bab0758173607275627632b860b5608650b450712031205496b075807387532153607275626352763295327032503240313120))).map Grid.toRows)
private def box30493_3_gram67_run0 : Option (Grid 12) := box30493_3_gram67_run0Rows.map Grid.ofRows
private theorem box30493_3_gram67_run0_eq : (box30493_3_gram65_right.bind (run row30493Orientation.signs 32 0xb065b5a45084a583a3b140b1b371b0415480b160b41084baa3b84085b375b075b1a4a1845481b480b860b560b160816084bab0758173607275627632b860b5608650b450712031205496b075807387532153607275626352763295327032503240313120)) = box30493_3_gram67_run0 := by decide +kernel

private def box30493_3_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram67_run0.bind (run row30493Orientation.signs 18 0xb065b5a45084a583a3b140b1b371b0415480b160b41084baa3b84085b375b075b1a4a184))).map Grid.toRows)
private def box30493_3_gram67_run32 : Option (Grid 12) := box30493_3_gram67_run32Rows.map Grid.ofRows
private theorem box30493_3_gram67_run32_eq : (box30493_3_gram67_run0.bind (run row30493Orientation.signs 18 0xb065b5a45084a583a3b140b1b371b0415480b160b41084baa3b84085b375b075b1a4a184)) = box30493_3_gram67_run32 := by decide +kernel

private theorem box30493_3_gram67_run : box30493_3_gram65_right.bind (run row30493Orientation.signs 50 0xb065b5a45084a583a3b140b1b371b0415480b160b41084baa3b84085b375b075b1a4a1845481b480b860b560b160816084bab0758173607275627632b860b5608650b450712031205496b075807387532153607275626352763295327032503240313120) = box30493_3_gram67_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0xb065b5a45084a583a3b140b1b371b0415480b160b41084baa3b84085b375b075b1a4a1845481b480b860b560b160816084bab0758173607275627632b860b5608650b450712031205496b075807387532153607275626352763295327032503240313120 box30493_3_gram67_run0_eq (box30493_3_gram67_run32_eq)

def box30493_3_gram67 : Tree 12 := .close 50 0xb065b5a45084a583a3b140b1b371b0415480b160b41084baa3b84085b375b075b1a4a1845481b480b860b560b160816084bab0758173607275627632b860b5608650b450712031205496b075807387532153607275626352763295327032503240313120
private theorem box30493_3_gram67_checked : box30493_3_gram67.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram65_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram67_run (by decide +kernel)

def box30493_3_gram65 : Tree 12 := .split 8 0x64106072403176503120215363525032 2 3 (93380943310542) box30493_3_gram66 box30493_3_gram67
private theorem box30493_3_gram65_checked : box30493_3_gram65.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram64_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram65_run box30493_3_gram65_left_eq box30493_3_gram65_right_eq box30493_3_gram66_checked box30493_3_gram67_checked

private def box30493_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram64_right.bind (run row30493Orientation.signs 3 0xb853b3757532))).map Grid.toRows)
private def box30493_3_gram68_run0 : Option (Grid 12) := box30493_3_gram68_run0Rows.map Grid.ofRows
private theorem box30493_3_gram68_run0_eq : (box30493_3_gram64_right.bind (run row30493Orientation.signs 3 0xb853b3757532)) = box30493_3_gram68_run0 := by decide +kernel

private theorem box30493_3_gram68_run : box30493_3_gram64_right.bind (run row30493Orientation.signs 3 0xb853b3757532) = box30493_3_gram68_run0 :=
  box30493_3_gram68_run0_eq

private def box30493_3_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram68_run0 0 0 2 3 (93380943310542) false).map Grid.toRows)
private def box30493_3_gram68_left : Option (Grid 12) := box30493_3_gram68_leftRows.map Grid.ofRows
private theorem box30493_3_gram68_left_eq : splitChild? row30493Orientation.signs box30493_3_gram68_run0 0 0 2 3 (93380943310542) false = box30493_3_gram68_left := by decide +kernel

private def box30493_3_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram68_run0 0 0 2 3 (93380943310542) true).map Grid.toRows)
private def box30493_3_gram68_right : Option (Grid 12) := box30493_3_gram68_rightRows.map Grid.ofRows
private theorem box30493_3_gram68_right_eq : splitChild? row30493Orientation.signs box30493_3_gram68_run0 0 0 2 3 (93380943310542) true = box30493_3_gram68_right := by decide +kernel

private def box30493_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram68_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185a5b3a3b1a581b8a0b56081baa185b175b075b1a4a5b3a1b3a083a0414031b480b560b1607120312084baa3b8b496a185a5b3b953b860816021506410a3b8b375b075807395638753865363526052753270325032))).map Grid.toRows)
private def box30493_3_gram69_run0 : Option (Grid 12) := box30493_3_gram69_run0Rows.map Grid.ofRows
private theorem box30493_3_gram69_run0_eq : (box30493_3_gram68_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185a5b3a3b1a581b8a0b56081baa185b175b075b1a4a5b3a1b3a083a0414031b480b560b1607120312084baa3b8b496a185a5b3b953b860816021506410a3b8b375b075807395638753865363526052753270325032)) = box30493_3_gram69_run0 := by decide +kernel

private def box30493_3_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram69_run0.bind (run row30493Orientation.signs 13 0x81bab1a8a185a5b3a3b1a581b8a0b56081baa185b175b075b1a4))).map Grid.toRows)
private def box30493_3_gram69_run32 : Option (Grid 12) := box30493_3_gram69_run32Rows.map Grid.ofRows
private theorem box30493_3_gram69_run32_eq : (box30493_3_gram69_run0.bind (run row30493Orientation.signs 13 0x81bab1a8a185a5b3a3b1a581b8a0b56081baa185b175b075b1a4)) = box30493_3_gram69_run32 := by decide +kernel

private theorem box30493_3_gram69_run : box30493_3_gram68_left.bind (run row30493Orientation.signs 45 0x81bab1a8a185a5b3a3b1a581b8a0b56081baa185b175b075b1a4a5b3a1b3a083a0414031b480b560b1607120312084baa3b8b496a185a5b3b953b860816021506410a3b8b375b075807395638753865363526052753270325032) = box30493_3_gram69_run32 :=
  run_from_eq row30493Orientation.signs 32 13 0x81bab1a8a185a5b3a3b1a581b8a0b56081baa185b175b075b1a4a5b3a1b3a083a0414031b480b560b1607120312084baa3b8b496a185a5b3b953b860816021506410a3b8b375b075807395638753865363526052753270325032 box30493_3_gram69_run0_eq (box30493_3_gram69_run32_eq)

def box30493_3_gram69 : Tree 12 := .close 45 0x81bab1a8a185a5b3a3b1a581b8a0b56081baa185b175b075b1a4a5b3a1b3a083a0414031b480b560b1607120312084baa3b8b496a185a5b3b953b860816021506410a3b8b375b075807395638753865363526052753270325032
private theorem box30493_3_gram69_checked : box30493_3_gram69.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram68_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram69_run (by decide +kernel)

private def box30493_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram68_right.bind (run row30493Orientation.signs 32 0x80baa086a061a6b0a680b860b075a083a0414031b5603120a3b8a185b375b075a5b3b860b560816086502150a3b8b375b0758073875321536052753270325032))).map Grid.toRows)
private def box30493_3_gram70_run0 : Option (Grid 12) := box30493_3_gram70_run0Rows.map Grid.ofRows
private theorem box30493_3_gram70_run0_eq : (box30493_3_gram68_right.bind (run row30493Orientation.signs 32 0x80baa086a061a6b0a680b860b075a083a0414031b5603120a3b8a185b375b075a5b3b860b560816086502150a3b8b375b0758073875321536052753270325032)) = box30493_3_gram70_run0 := by decide +kernel

private theorem box30493_3_gram70_run : box30493_3_gram68_right.bind (run row30493Orientation.signs 32 0x80baa086a061a6b0a680b860b075a083a0414031b5603120a3b8a185b375b075a5b3b860b560816086502150a3b8b375b0758073875321536052753270325032) = box30493_3_gram70_run0 :=
  box30493_3_gram70_run0_eq

def box30493_3_gram70 : Tree 12 := .close 32 0x80baa086a061a6b0a680b860b075a083a0414031b5603120a3b8a185b375b075a5b3b860b560816086502150a3b8b375b0758073875321536052753270325032
private theorem box30493_3_gram70_checked : box30493_3_gram70.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram68_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram70_run (by decide +kernel)

def box30493_3_gram68 : Tree 12 := .split 3 0xb853b3757532 2 3 (93380943310542) box30493_3_gram69 box30493_3_gram70
private theorem box30493_3_gram68_checked : box30493_3_gram68.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram64_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram68_run box30493_3_gram68_left_eq box30493_3_gram68_right_eq box30493_3_gram69_checked box30493_3_gram70_checked

def box30493_3_gram64 : Tree 12 := .split 3 0x879298327032 3 5 (-99269610860844) box30493_3_gram65 box30493_3_gram68
private theorem box30493_3_gram64_checked : box30493_3_gram64.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram63_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram64_run box30493_3_gram64_left_eq box30493_3_gram64_right_eq box30493_3_gram65_checked box30493_3_gram68_checked

private def box30493_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram63_right.bind (run row30493Orientation.signs 10 0x6410607240317650312021539532703250322130))).map Grid.toRows)
private def box30493_3_gram71_run0 : Option (Grid 12) := box30493_3_gram71_run0Rows.map Grid.ofRows
private theorem box30493_3_gram71_run0_eq : (box30493_3_gram63_right.bind (run row30493Orientation.signs 10 0x6410607240317650312021539532703250322130)) = box30493_3_gram71_run0 := by decide +kernel

private theorem box30493_3_gram71_run : box30493_3_gram63_right.bind (run row30493Orientation.signs 10 0x6410607240317650312021539532703250322130) = box30493_3_gram71_run0 :=
  box30493_3_gram71_run0_eq

private def box30493_3_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram71_run0 0 0 3 5 (-99269610860844) false).map Grid.toRows)
private def box30493_3_gram71_left : Option (Grid 12) := box30493_3_gram71_leftRows.map Grid.ofRows
private theorem box30493_3_gram71_left_eq : splitChild? row30493Orientation.signs box30493_3_gram71_run0 0 0 3 5 (-99269610860844) false = box30493_3_gram71_left := by decide +kernel

private def box30493_3_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram71_run0 0 0 3 5 (-99269610860844) true).map Grid.toRows)
private def box30493_3_gram71_right : Option (Grid 12) := box30493_3_gram71_rightRows.map Grid.ofRows
private theorem box30493_3_gram71_right_eq : splitChild? row30493Orientation.signs box30493_3_gram71_run0 0 0 3 5 (-99269610860844) true = box30493_3_gram71_right := by decide +kernel

private def box30493_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram71_left.bind (run row30493Orientation.signs 32 0x653263b1b371b16071b6b075b1a4a184b054607275627631b4805480b860b56081608650845084bab07580738753607275626152506176314031b8608650b450712031205496b07580738753615321536352953250328720))).map Grid.toRows)
private def box30493_3_gram72_run0 : Option (Grid 12) := box30493_3_gram72_run0Rows.map Grid.ofRows
private theorem box30493_3_gram72_run0_eq : (box30493_3_gram71_left.bind (run row30493Orientation.signs 32 0x653263b1b371b16071b6b075b1a4a184b054607275627631b4805480b860b56081608650845084bab07580738753607275626152506176314031b8608650b450712031205496b07580738753615321536352953250328720)) = box30493_3_gram72_run0 := by decide +kernel

private def box30493_3_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram72_run0.bind (run row30493Orientation.signs 12 0x653263b1b371b16071b6b075b1a4a184b054607275627631))).map Grid.toRows)
private def box30493_3_gram72_run32 : Option (Grid 12) := box30493_3_gram72_run32Rows.map Grid.ofRows
private theorem box30493_3_gram72_run32_eq : (box30493_3_gram72_run0.bind (run row30493Orientation.signs 12 0x653263b1b371b16071b6b075b1a4a184b054607275627631)) = box30493_3_gram72_run32 := by decide +kernel

private theorem box30493_3_gram72_run : box30493_3_gram71_left.bind (run row30493Orientation.signs 44 0x653263b1b371b16071b6b075b1a4a184b054607275627631b4805480b860b56081608650845084bab07580738753607275626152506176314031b8608650b450712031205496b07580738753615321536352953250328720) = box30493_3_gram72_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0x653263b1b371b16071b6b075b1a4a184b054607275627631b4805480b860b56081608650845084bab07580738753607275626152506176314031b8608650b450712031205496b07580738753615321536352953250328720 box30493_3_gram72_run0_eq (box30493_3_gram72_run32_eq)

def box30493_3_gram72 : Tree 12 := .close 44 0x653263b1b371b16071b6b075b1a4a184b054607275627631b4805480b860b56081608650845084bab07580738753607275626152506176314031b8608650b450712031205496b07580738753615321536352953250328720
private theorem box30493_3_gram72_checked : box30493_3_gram72.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram71_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram72_run (by decide +kernel)

private def box30493_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram71_right.bind (run row30493Orientation.signs 2 0x63528720))).map Grid.toRows)
private def box30493_3_gram73_run0 : Option (Grid 12) := box30493_3_gram73_run0Rows.map Grid.ofRows
private theorem box30493_3_gram73_run0_eq : (box30493_3_gram71_right.bind (run row30493Orientation.signs 2 0x63528720)) = box30493_3_gram73_run0 := by decide +kernel

private theorem box30493_3_gram73_run : box30493_3_gram71_right.bind (run row30493Orientation.signs 2 0x63528720) = box30493_3_gram73_run0 :=
  box30493_3_gram73_run0_eq

private def box30493_3_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram73_run0 0 0 2 3 (105158278411142) false).map Grid.toRows)
private def box30493_3_gram73_left : Option (Grid 12) := box30493_3_gram73_leftRows.map Grid.ofRows
private theorem box30493_3_gram73_left_eq : splitChild? row30493Orientation.signs box30493_3_gram73_run0 0 0 2 3 (105158278411142) false = box30493_3_gram73_left := by decide +kernel

private def box30493_3_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram73_run0 0 0 2 3 (105158278411142) true).map Grid.toRows)
private def box30493_3_gram73_right : Option (Grid 12) := box30493_3_gram73_rightRows.map Grid.ofRows
private theorem box30493_3_gram73_right_eq : splitChild? row30493Orientation.signs box30493_3_gram73_run0 0 0 2 3 (105158278411142) true = box30493_3_gram73_right := by decide +kernel

private def box30493_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram73_left.bind (run row30493Orientation.signs 32 0x821081ba80baa185a085b075a5b3a583a083756276b1a3b1a041b560b160a3b8a185b075b1a4a184a5b3b480b860b5608160865084baa3b8b496b0758073b9536072763250329571b8608650872071206410b375b075807350738753607263527632753270325032))).map Grid.toRows)
private def box30493_3_gram74_run0 : Option (Grid 12) := box30493_3_gram74_run0Rows.map Grid.ofRows
private theorem box30493_3_gram74_run0_eq : (box30493_3_gram73_left.bind (run row30493Orientation.signs 32 0x821081ba80baa185a085b075a5b3a583a083756276b1a3b1a041b560b160a3b8a185b075b1a4a184a5b3b480b860b5608160865084baa3b8b496b0758073b9536072763250329571b8608650872071206410b375b075807350738753607263527632753270325032)) = box30493_3_gram74_run0 := by decide +kernel

private def box30493_3_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram74_run0.bind (run row30493Orientation.signs 20 0x821081ba80baa185a085b075a5b3a583a083756276b1a3b1a041b560b160a3b8a185b075b1a4a184))).map Grid.toRows)
private def box30493_3_gram74_run32 : Option (Grid 12) := box30493_3_gram74_run32Rows.map Grid.ofRows
private theorem box30493_3_gram74_run32_eq : (box30493_3_gram74_run0.bind (run row30493Orientation.signs 20 0x821081ba80baa185a085b075a5b3a583a083756276b1a3b1a041b560b160a3b8a185b075b1a4a184)) = box30493_3_gram74_run32 := by decide +kernel

private theorem box30493_3_gram74_run : box30493_3_gram73_left.bind (run row30493Orientation.signs 52 0x821081ba80baa185a085b075a5b3a583a083756276b1a3b1a041b560b160a3b8a185b075b1a4a184a5b3b480b860b5608160865084baa3b8b496b0758073b9536072763250329571b8608650872071206410b375b075807350738753607263527632753270325032) = box30493_3_gram74_run32 :=
  run_from_eq row30493Orientation.signs 32 20 0x821081ba80baa185a085b075a5b3a583a083756276b1a3b1a041b560b160a3b8a185b075b1a4a184a5b3b480b860b5608160865084baa3b8b496b0758073b9536072763250329571b8608650872071206410b375b075807350738753607263527632753270325032 box30493_3_gram74_run0_eq (box30493_3_gram74_run32_eq)

def box30493_3_gram74 : Tree 12 := .close 52 0x821081ba80baa185a085b075a5b3a583a083756276b1a3b1a041b560b160a3b8a185b075b1a4a184a5b3b480b860b5608160865084baa3b8b496b0758073b9536072763250329571b8608650872071206410b375b075807350738753607263527632753270325032
private theorem box30493_3_gram74_checked : box30493_3_gram74.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram73_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram74_run (by decide +kernel)

private def box30493_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram73_right.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a184a5b3b860b560b1608160865084baa3b8b496b975b375b0759783807350739853875361536072756276329571b860b560865087207120b0758073507387536072756263529832763270325032))).map Grid.toRows)
private def box30493_3_gram75_run0 : Option (Grid 12) := box30493_3_gram75_run0Rows.map Grid.ofRows
private theorem box30493_3_gram75_run0_eq : (box30493_3_gram73_right.bind (run row30493Orientation.signs 32 0x821081baa185b1a4a184a5b3b860b560b1608160865084baa3b8b496b975b375b0759783807350739853875361536072756276329571b860b560865087207120b0758073507387536072756263529832763270325032)) = box30493_3_gram75_run0 := by decide +kernel

private def box30493_3_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram75_run0.bind (run row30493Orientation.signs 11 0x821081baa185b1a4a184a5b3b860b560b16081608650))).map Grid.toRows)
private def box30493_3_gram75_run32 : Option (Grid 12) := box30493_3_gram75_run32Rows.map Grid.ofRows
private theorem box30493_3_gram75_run32_eq : (box30493_3_gram75_run0.bind (run row30493Orientation.signs 11 0x821081baa185b1a4a184a5b3b860b560b16081608650)) = box30493_3_gram75_run32 := by decide +kernel

private theorem box30493_3_gram75_run : box30493_3_gram73_right.bind (run row30493Orientation.signs 43 0x821081baa185b1a4a184a5b3b860b560b1608160865084baa3b8b496b975b375b0759783807350739853875361536072756276329571b860b560865087207120b0758073507387536072756263529832763270325032) = box30493_3_gram75_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0x821081baa185b1a4a184a5b3b860b560b1608160865084baa3b8b496b975b375b0759783807350739853875361536072756276329571b860b560865087207120b0758073507387536072756263529832763270325032 box30493_3_gram75_run0_eq (box30493_3_gram75_run32_eq)

def box30493_3_gram75 : Tree 12 := .close 43 0x821081baa185b1a4a184a5b3b860b560b1608160865084baa3b8b496b975b375b0759783807350739853875361536072756276329571b860b560865087207120b0758073507387536072756263529832763270325032
private theorem box30493_3_gram75_checked : box30493_3_gram75.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram73_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram75_run (by decide +kernel)

def box30493_3_gram73 : Tree 12 := .split 2 0x63528720 2 3 (105158278411142) box30493_3_gram74 box30493_3_gram75
private theorem box30493_3_gram73_checked : box30493_3_gram73.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram71_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram73_run box30493_3_gram73_left_eq box30493_3_gram73_right_eq box30493_3_gram74_checked box30493_3_gram75_checked

def box30493_3_gram71 : Tree 12 := .split 10 0x6410607240317650312021539532703250322130 3 5 (-99269610860844) box30493_3_gram72 box30493_3_gram73
private theorem box30493_3_gram71_checked : box30493_3_gram71.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram63_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram71_run box30493_3_gram71_left_eq box30493_3_gram71_right_eq box30493_3_gram72_checked box30493_3_gram73_checked

def box30493_3_gram63 : Tree 12 := .split 3 0x403131202153 2 3 (99269610860842) box30493_3_gram64 box30493_3_gram71
private theorem box30493_3_gram63_checked : box30493_3_gram63.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram62_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram63_run box30493_3_gram63_left_eq box30493_3_gram63_right_eq box30493_3_gram64_checked box30493_3_gram71_checked

private theorem box30493_3_gram76_run : box30493_3_gram62_right.bind (run row30493Orientation.signs 0 0x0) = box30493_3_gram62_right :=
  run_from_zero row30493Orientation.signs 0 box30493_3_gram62_right

private def box30493_3_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram62_right 0 0 2 3 (99269610860842) false).map Grid.toRows)
private def box30493_3_gram76_left : Option (Grid 12) := box30493_3_gram76_leftRows.map Grid.ofRows
private theorem box30493_3_gram76_left_eq : splitChild? row30493Orientation.signs box30493_3_gram62_right 0 0 2 3 (99269610860842) false = box30493_3_gram76_left := by decide +kernel

private def box30493_3_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram62_right 0 0 2 3 (99269610860842) true).map Grid.toRows)
private def box30493_3_gram76_right : Option (Grid 12) := box30493_3_gram76_rightRows.map Grid.ofRows
private theorem box30493_3_gram76_right_eq : splitChild? row30493Orientation.signs box30493_3_gram62_right 0 0 2 3 (99269610860842) true = box30493_3_gram76_right := by decide +kernel

private def box30493_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram76_left.bind (run row30493Orientation.signs 5 0x31202153879298327032))).map Grid.toRows)
private def box30493_3_gram77_run0 : Option (Grid 12) := box30493_3_gram77_run0Rows.map Grid.ofRows
private theorem box30493_3_gram77_run0_eq : (box30493_3_gram76_left.bind (run row30493Orientation.signs 5 0x31202153879298327032)) = box30493_3_gram77_run0 := by decide +kernel

private theorem box30493_3_gram77_run : box30493_3_gram76_left.bind (run row30493Orientation.signs 5 0x31202153879298327032) = box30493_3_gram77_run0 :=
  box30493_3_gram77_run0_eq

private def box30493_3_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram77_run0 0 0 3 5 (-75714940659644) false).map Grid.toRows)
private def box30493_3_gram77_left : Option (Grid 12) := box30493_3_gram77_leftRows.map Grid.ofRows
private theorem box30493_3_gram77_left_eq : splitChild? row30493Orientation.signs box30493_3_gram77_run0 0 0 3 5 (-75714940659644) false = box30493_3_gram77_left := by decide +kernel

private def box30493_3_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram77_run0 0 0 3 5 (-75714940659644) true).map Grid.toRows)
private def box30493_3_gram77_right : Option (Grid 12) := box30493_3_gram77_rightRows.map Grid.ofRows
private theorem box30493_3_gram77_right_eq : splitChild? row30493Orientation.signs box30493_3_gram77_run0 0 0 3 5 (-75714940659644) true = box30493_3_gram77_right := by decide +kernel

private def box30493_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram77_left.bind (run row30493Orientation.signs 32 0xb81081bab1a881a681b56185b175b1a3a361a6b086b0b8a0a680b860a160a3b8a0b8b1a8b0a8a063a061a6b0b8a0a3b8a083a061a6b0b8a0a3b8a083a061a6b0b8a0a3b8a061a6b0b8a0a061a6b0a041a6807120a185a5b3a0832153403181203120a3b8b85381602150b375b075807387538653825321536352605275325032))).map Grid.toRows)
private def box30493_3_gram78_run0 : Option (Grid 12) := box30493_3_gram78_run0Rows.map Grid.ofRows
private theorem box30493_3_gram78_run0_eq : (box30493_3_gram77_left.bind (run row30493Orientation.signs 32 0xb81081bab1a881a681b56185b175b1a3a361a6b086b0b8a0a680b860a160a3b8a0b8b1a8b0a8a063a061a6b0b8a0a3b8a083a061a6b0b8a0a3b8a083a061a6b0b8a0a3b8a061a6b0b8a0a061a6b0a041a6807120a185a5b3a0832153403181203120a3b8b85381602150b375b075807387538653825321536352605275325032)) = box30493_3_gram78_run0 := by decide +kernel

private def box30493_3_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram78_run0.bind (run row30493Orientation.signs 32 0xb81081bab1a881a681b56185b175b1a3a361a6b086b0b8a0a680b860a160a3b8a0b8b1a8b0a8a063a061a6b0b8a0a3b8a083a061a6b0b8a0a3b8a083a061a6b0))).map Grid.toRows)
private def box30493_3_gram78_run32 : Option (Grid 12) := box30493_3_gram78_run32Rows.map Grid.ofRows
private theorem box30493_3_gram78_run32_eq : (box30493_3_gram78_run0.bind (run row30493Orientation.signs 32 0xb81081bab1a881a681b56185b175b1a3a361a6b086b0b8a0a680b860a160a3b8a0b8b1a8b0a8a063a061a6b0b8a0a3b8a083a061a6b0b8a0a3b8a083a061a6b0)) = box30493_3_gram78_run32 := by decide +kernel

private theorem box30493_3_gram78_run : box30493_3_gram77_left.bind (run row30493Orientation.signs 64 0xb81081bab1a881a681b56185b175b1a3a361a6b086b0b8a0a680b860a160a3b8a0b8b1a8b0a8a063a061a6b0b8a0a3b8a083a061a6b0b8a0a3b8a083a061a6b0b8a0a3b8a061a6b0b8a0a061a6b0a041a6807120a185a5b3a0832153403181203120a3b8b85381602150b375b075807387538653825321536352605275325032) = box30493_3_gram78_run32 :=
  run_from_eq row30493Orientation.signs 32 32 0xb81081bab1a881a681b56185b175b1a3a361a6b086b0b8a0a680b860a160a3b8a0b8b1a8b0a8a063a061a6b0b8a0a3b8a083a061a6b0b8a0a3b8a083a061a6b0b8a0a3b8a061a6b0b8a0a061a6b0a041a6807120a185a5b3a0832153403181203120a3b8b85381602150b375b075807387538653825321536352605275325032 box30493_3_gram78_run0_eq (box30493_3_gram78_run32_eq)

def box30493_3_gram78 : Tree 12 := .close 64 0xb81081bab1a881a681b56185b175b1a3a361a6b086b0b8a0a680b860a160a3b8a0b8b1a8b0a8a063a061a6b0b8a0a3b8a083a061a6b0b8a0a3b8a083a061a6b0b8a0a3b8a061a6b0b8a0a061a6b0a041a6807120a185a5b3a0832153403181203120a3b8b85381602150b375b075807387538653825321536352605275325032
private theorem box30493_3_gram78_checked : box30493_3_gram78.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram77_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram78_run (by decide +kernel)

private def box30493_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram77_right.bind (run row30493Orientation.signs 32 0x31966385618591a4a98286b0b8a0a280b0a8a051a580a0b8b0a8a5b7a185a5b3a2b3a083a061a6b0b8a0a760a3b8a061a6b0b8a0a2b7a076a061a6b0a076a061a6b0a051a680a5b7a185a7b3a5b3a083b072a3b8b8539853b25381608120b375b075768380739563875386537653825321536352605275325032))).map Grid.toRows)
private def box30493_3_gram79_run0 : Option (Grid 12) := box30493_3_gram79_run0Rows.map Grid.ofRows
private theorem box30493_3_gram79_run0_eq : (box30493_3_gram77_right.bind (run row30493Orientation.signs 32 0x31966385618591a4a98286b0b8a0a280b0a8a051a580a0b8b0a8a5b7a185a5b3a2b3a083a061a6b0b8a0a760a3b8a061a6b0b8a0a2b7a076a061a6b0a076a061a6b0a051a680a5b7a185a7b3a5b3a083b072a3b8b8539853b25381608120b375b075768380739563875386537653825321536352605275325032)) = box30493_3_gram79_run0 := by decide +kernel

private def box30493_3_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram79_run0.bind (run row30493Orientation.signs 29 0x31966385618591a4a98286b0b8a0a280b0a8a051a580a0b8b0a8a5b7a185a5b3a2b3a083a061a6b0b8a0a760a3b8a061a6b0b8a0a2b7a076a061))).map Grid.toRows)
private def box30493_3_gram79_run32 : Option (Grid 12) := box30493_3_gram79_run32Rows.map Grid.ofRows
private theorem box30493_3_gram79_run32_eq : (box30493_3_gram79_run0.bind (run row30493Orientation.signs 29 0x31966385618591a4a98286b0b8a0a280b0a8a051a580a0b8b0a8a5b7a185a5b3a2b3a083a061a6b0b8a0a760a3b8a061a6b0b8a0a2b7a076a061)) = box30493_3_gram79_run32 := by decide +kernel

private theorem box30493_3_gram79_run : box30493_3_gram77_right.bind (run row30493Orientation.signs 61 0x31966385618591a4a98286b0b8a0a280b0a8a051a580a0b8b0a8a5b7a185a5b3a2b3a083a061a6b0b8a0a760a3b8a061a6b0b8a0a2b7a076a061a6b0a076a061a6b0a051a680a5b7a185a7b3a5b3a083b072a3b8b8539853b25381608120b375b075768380739563875386537653825321536352605275325032) = box30493_3_gram79_run32 :=
  run_from_eq row30493Orientation.signs 32 29 0x31966385618591a4a98286b0b8a0a280b0a8a051a580a0b8b0a8a5b7a185a5b3a2b3a083a061a6b0b8a0a760a3b8a061a6b0b8a0a2b7a076a061a6b0a076a061a6b0a051a680a5b7a185a7b3a5b3a083b072a3b8b8539853b25381608120b375b075768380739563875386537653825321536352605275325032 box30493_3_gram79_run0_eq (box30493_3_gram79_run32_eq)

def box30493_3_gram79 : Tree 12 := .close 61 0x31966385618591a4a98286b0b8a0a280b0a8a051a580a0b8b0a8a5b7a185a5b3a2b3a083a061a6b0b8a0a760a3b8a061a6b0b8a0a2b7a076a061a6b0a076a061a6b0a051a680a5b7a185a7b3a5b3a083b072a3b8b8539853b25381608120b375b075768380739563875386537653825321536352605275325032
private theorem box30493_3_gram79_checked : box30493_3_gram79.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram77_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram79_run (by decide +kernel)

def box30493_3_gram77 : Tree 12 := .split 5 0x31202153879298327032 3 5 (-75714940659644) box30493_3_gram78 box30493_3_gram79
private theorem box30493_3_gram77_checked : box30493_3_gram77.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram76_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram77_run box30493_3_gram77_left_eq box30493_3_gram77_right_eq box30493_3_gram78_checked box30493_3_gram79_checked

private def box30493_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram76_right.bind (run row30493Orientation.signs 7 0x40313120b3755073215370322130))).map Grid.toRows)
private def box30493_3_gram80_run0 : Option (Grid 12) := box30493_3_gram80_run0Rows.map Grid.ofRows
private theorem box30493_3_gram80_run0_eq : (box30493_3_gram76_right.bind (run row30493Orientation.signs 7 0x40313120b3755073215370322130)) = box30493_3_gram80_run0 := by decide +kernel

private theorem box30493_3_gram80_run : box30493_3_gram76_right.bind (run row30493Orientation.signs 7 0x40313120b3755073215370322130) = box30493_3_gram80_run0 :=
  box30493_3_gram80_run0_eq

private def box30493_3_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram80_run0 0 0 3 5 (-75714940659644) false).map Grid.toRows)
private def box30493_3_gram80_left : Option (Grid 12) := box30493_3_gram80_leftRows.map Grid.ofRows
private theorem box30493_3_gram80_left_eq : splitChild? row30493Orientation.signs box30493_3_gram80_run0 0 0 3 5 (-75714940659644) false = box30493_3_gram80_left := by decide +kernel

private def box30493_3_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram80_run0 0 0 3 5 (-75714940659644) true).map Grid.toRows)
private def box30493_3_gram80_right : Option (Grid 12) := box30493_3_gram80_rightRows.map Grid.ofRows
private theorem box30493_3_gram80_right_eq : splitChild? row30493Orientation.signs box30493_3_gram80_run0 0 0 3 5 (-75714940659644) true = box30493_3_gram80_right := by decide +kernel

private def box30493_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram80_left.bind (run row30493Orientation.signs 25 0xa1b3b15321534031312021533120a3b8a185a5b3b8538153215381603120a3b8b3758073b853215360529532753250328720))).map Grid.toRows)
private def box30493_3_gram81_run0 : Option (Grid 12) := box30493_3_gram81_run0Rows.map Grid.ofRows
private theorem box30493_3_gram81_run0_eq : (box30493_3_gram80_left.bind (run row30493Orientation.signs 25 0xa1b3b15321534031312021533120a3b8a185a5b3b8538153215381603120a3b8b3758073b853215360529532753250328720)) = box30493_3_gram81_run0 := by decide +kernel

private theorem box30493_3_gram81_run : box30493_3_gram80_left.bind (run row30493Orientation.signs 25 0xa1b3b15321534031312021533120a3b8a185a5b3b8538153215381603120a3b8b3758073b853215360529532753250328720) = box30493_3_gram81_run0 :=
  box30493_3_gram81_run0_eq

private def box30493_3_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram81_run0 0 0 2 3 (105158278411142) false).map Grid.toRows)
private def box30493_3_gram81_left : Option (Grid 12) := box30493_3_gram81_leftRows.map Grid.ofRows
private theorem box30493_3_gram81_left_eq : splitChild? row30493Orientation.signs box30493_3_gram81_run0 0 0 2 3 (105158278411142) false = box30493_3_gram81_left := by decide +kernel

private def box30493_3_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram81_run0 0 0 2 3 (105158278411142) true).map Grid.toRows)
private def box30493_3_gram81_right : Option (Grid 12) := box30493_3_gram81_rightRows.map Grid.ofRows
private theorem box30493_3_gram81_right_eq : splitChild? row30493Orientation.signs box30493_3_gram81_run0 0 0 2 3 (105158278411142) true = box30493_3_gram81_right := by decide +kernel

private def box30493_3_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram81_left.bind (run row30493Orientation.signs 32 0xb0a5a085a5b3a5838073b563637276b1a3b150b1b371b361b061a0617631a6b061b0b160872071203120a3b871b5b375b075b1a4a1b3a08361532153b8a0a680b480b860b5607120312084baa3b8b496b975b375b0759783a083807398639563875386532153635260529832753270325032a04131206410))).map Grid.toRows)
private def box30493_3_gram82_run0 : Option (Grid 12) := box30493_3_gram82_run0Rows.map Grid.ofRows
private theorem box30493_3_gram82_run0_eq : (box30493_3_gram81_left.bind (run row30493Orientation.signs 32 0xb0a5a085a5b3a5838073b563637276b1a3b150b1b371b361b061a0617631a6b061b0b160872071203120a3b871b5b375b075b1a4a1b3a08361532153b8a0a680b480b860b5607120312084baa3b8b496b975b375b0759783a083807398639563875386532153635260529832753270325032a04131206410)) = box30493_3_gram82_run0 := by decide +kernel

private def box30493_3_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram82_run0.bind (run row30493Orientation.signs 28 0xb0a5a085a5b3a5838073b563637276b1a3b150b1b371b361b061a0617631a6b061b0b160872071203120a3b871b5b375b075b1a4a1b3a083))).map Grid.toRows)
private def box30493_3_gram82_run32 : Option (Grid 12) := box30493_3_gram82_run32Rows.map Grid.ofRows
private theorem box30493_3_gram82_run32_eq : (box30493_3_gram82_run0.bind (run row30493Orientation.signs 28 0xb0a5a085a5b3a5838073b563637276b1a3b150b1b371b361b061a0617631a6b061b0b160872071203120a3b871b5b375b075b1a4a1b3a083)) = box30493_3_gram82_run32 := by decide +kernel

private theorem box30493_3_gram82_run : box30493_3_gram81_left.bind (run row30493Orientation.signs 60 0xb0a5a085a5b3a5838073b563637276b1a3b150b1b371b361b061a0617631a6b061b0b160872071203120a3b871b5b375b075b1a4a1b3a08361532153b8a0a680b480b860b5607120312084baa3b8b496b975b375b0759783a083807398639563875386532153635260529832753270325032a04131206410) = box30493_3_gram82_run32 :=
  run_from_eq row30493Orientation.signs 32 28 0xb0a5a085a5b3a5838073b563637276b1a3b150b1b371b361b061a0617631a6b061b0b160872071203120a3b871b5b375b075b1a4a1b3a08361532153b8a0a680b480b860b5607120312084baa3b8b496b975b375b0759783a083807398639563875386532153635260529832753270325032a04131206410 box30493_3_gram82_run0_eq (box30493_3_gram82_run32_eq)

def box30493_3_gram82 : Tree 12 := .close 60 0xb0a5a085a5b3a5838073b563637276b1a3b150b1b371b361b061a0617631a6b061b0b160872071203120a3b871b5b375b075b1a4a1b3a08361532153b8a0a680b480b860b5607120312084baa3b8b496b975b375b0759783a083807398639563875386532153635260529832753270325032a04131206410
private theorem box30493_3_gram82_checked : box30493_3_gram82.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram81_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram82_run (by decide +kernel)

private def box30493_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram81_right.bind (run row30493Orientation.signs 32 0x60bab0a8a086b075a6b3a063a0414031a6b0a680b56086503120a3b8a1b38073b153215360727632a041b8a0b86076508720b375b075a1b3a083807387538653b15363526052753270325032a04140313120))).map Grid.toRows)
private def box30493_3_gram83_run0 : Option (Grid 12) := box30493_3_gram83_run0Rows.map Grid.ofRows
private theorem box30493_3_gram83_run0_eq : (box30493_3_gram81_right.bind (run row30493Orientation.signs 32 0x60bab0a8a086b075a6b3a063a0414031a6b0a680b56086503120a3b8a1b38073b153215360727632a041b8a0b86076508720b375b075a1b3a083807387538653b15363526052753270325032a04140313120)) = box30493_3_gram83_run0 := by decide +kernel

private def box30493_3_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram83_run0.bind (run row30493Orientation.signs 9 0x60bab0a8a086b075a6b3a063a0414031a6b0))).map Grid.toRows)
private def box30493_3_gram83_run32 : Option (Grid 12) := box30493_3_gram83_run32Rows.map Grid.ofRows
private theorem box30493_3_gram83_run32_eq : (box30493_3_gram83_run0.bind (run row30493Orientation.signs 9 0x60bab0a8a086b075a6b3a063a0414031a6b0)) = box30493_3_gram83_run32 := by decide +kernel

private theorem box30493_3_gram83_run : box30493_3_gram81_right.bind (run row30493Orientation.signs 41 0x60bab0a8a086b075a6b3a063a0414031a6b0a680b56086503120a3b8a1b38073b153215360727632a041b8a0b86076508720b375b075a1b3a083807387538653b15363526052753270325032a04140313120) = box30493_3_gram83_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x60bab0a8a086b075a6b3a063a0414031a6b0a680b56086503120a3b8a1b38073b153215360727632a041b8a0b86076508720b375b075a1b3a083807387538653b15363526052753270325032a04140313120 box30493_3_gram83_run0_eq (box30493_3_gram83_run32_eq)

def box30493_3_gram83 : Tree 12 := .close 41 0x60bab0a8a086b075a6b3a063a0414031a6b0a680b56086503120a3b8a1b38073b153215360727632a041b8a0b86076508720b375b075a1b3a083807387538653b15363526052753270325032a04140313120
private theorem box30493_3_gram83_checked : box30493_3_gram83.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram81_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram83_run (by decide +kernel)

def box30493_3_gram81 : Tree 12 := .split 25 0xa1b3b15321534031312021533120a3b8a185a5b3b8538153215381603120a3b8b3758073b853215360529532753250328720 2 3 (105158278411142) box30493_3_gram82 box30493_3_gram83
private theorem box30493_3_gram81_checked : box30493_3_gram81.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram80_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram81_run box30493_3_gram81_left_eq box30493_3_gram81_right_eq box30493_3_gram82_checked box30493_3_gram83_checked

private def box30493_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram80_right.bind (run row30493Orientation.signs 32 0x81baa185b1a4a5b3a3b1a581b8a0b48084ba81baa185b1a4a5b3a083b072a041b48084baa3b8b496a185a5b3b953b853b253b15381534051812031206410a3b8b375b07580739563b853875382536153215363526052753250328720))).map Grid.toRows)
private def box30493_3_gram84_run0 : Option (Grid 12) := box30493_3_gram84_run0Rows.map Grid.ofRows
private theorem box30493_3_gram84_run0_eq : (box30493_3_gram80_right.bind (run row30493Orientation.signs 32 0x81baa185b1a4a5b3a3b1a581b8a0b48084ba81baa185b1a4a5b3a083b072a041b48084baa3b8b496a185a5b3b953b853b253b15381534051812031206410a3b8b375b07580739563b853875382536153215363526052753250328720)) = box30493_3_gram84_run0 := by decide +kernel

private def box30493_3_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram84_run0.bind (run row30493Orientation.signs 14 0x81baa185b1a4a5b3a3b1a581b8a0b48084ba81baa185b1a4a5b3a083))).map Grid.toRows)
private def box30493_3_gram84_run32 : Option (Grid 12) := box30493_3_gram84_run32Rows.map Grid.ofRows
private theorem box30493_3_gram84_run32_eq : (box30493_3_gram84_run0.bind (run row30493Orientation.signs 14 0x81baa185b1a4a5b3a3b1a581b8a0b48084ba81baa185b1a4a5b3a083)) = box30493_3_gram84_run32 := by decide +kernel

private theorem box30493_3_gram84_run : box30493_3_gram80_right.bind (run row30493Orientation.signs 46 0x81baa185b1a4a5b3a3b1a581b8a0b48084ba81baa185b1a4a5b3a083b072a041b48084baa3b8b496a185a5b3b953b853b253b15381534051812031206410a3b8b375b07580739563b853875382536153215363526052753250328720) = box30493_3_gram84_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0x81baa185b1a4a5b3a3b1a581b8a0b48084ba81baa185b1a4a5b3a083b072a041b48084baa3b8b496a185a5b3b953b853b253b15381534051812031206410a3b8b375b07580739563b853875382536153215363526052753250328720 box30493_3_gram84_run0_eq (box30493_3_gram84_run32_eq)

def box30493_3_gram84 : Tree 12 := .close 46 0x81baa185b1a4a5b3a3b1a581b8a0b48084ba81baa185b1a4a5b3a083b072a041b48084baa3b8b496a185a5b3b953b853b253b15381534051812031206410a3b8b375b07580739563b853875382536153215363526052753250328720
private theorem box30493_3_gram84_checked : box30493_3_gram84.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram80_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram84_run (by decide +kernel)

def box30493_3_gram80 : Tree 12 := .split 7 0x40313120b3755073215370322130 3 5 (-75714940659644) box30493_3_gram81 box30493_3_gram84
private theorem box30493_3_gram80_checked : box30493_3_gram80.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram76_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram80_run box30493_3_gram80_left_eq box30493_3_gram80_right_eq box30493_3_gram81_checked box30493_3_gram84_checked

def box30493_3_gram76 : Tree 12 := .split 0 0x0 2 3 (99269610860842) box30493_3_gram77 box30493_3_gram80
private theorem box30493_3_gram76_checked : box30493_3_gram76.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram62_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram76_run box30493_3_gram76_left_eq box30493_3_gram76_right_eq box30493_3_gram77_checked box30493_3_gram80_checked

def box30493_3_gram62 : Tree 12 := .split 2 0xb3613120 3 5 (-87492275760244) box30493_3_gram63 box30493_3_gram76
theorem box30493_3_gram62_checked : box30493_3_gram62.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram36_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram62_run box30493_3_gram62_left_eq box30493_3_gram62_right_eq box30493_3_gram63_checked box30493_3_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
