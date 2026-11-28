module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26356 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26356_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26356Pattern row26356Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box26356_7_start : Option (Grid 12) := box26356_7_startRows.map Grid.ofRows
private theorem box26356_7_start_eq : (some (angleStart row26356Pattern row26356Cuts (206373934487043, 206743370393976))) = box26356_7_start := by decide +kernel

private def box26356_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_start.bind (run row26356Orientation.signs 7 0xb164549350939153904352618531))).map Grid.toRows)
private def box26356_7_gram0_run0 : Option (Grid 12) := box26356_7_gram0_run0Rows.map Grid.ofRows
private theorem box26356_7_gram0_run0_eq : (box26356_7_start.bind (run row26356Orientation.signs 7 0xb164549350939153904352618531)) = box26356_7_gram0_run0 := by decide +kernel

private theorem box26356_7_gram0_run : box26356_7_start.bind (run row26356Orientation.signs 7 0xb164549350939153904352618531) = box26356_7_gram0_run0 :=
  box26356_7_gram0_run0_eq

private def box26356_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram0_run0 0 0 0 7 (113944985933378) false).map Grid.toRows)
private def box26356_7_gram0_left : Option (Grid 12) := box26356_7_gram0_leftRows.map Grid.ofRows
private theorem box26356_7_gram0_left_eq : splitChild? row26356Orientation.signs box26356_7_gram0_run0 0 0 0 7 (113944985933378) false = box26356_7_gram0_left := by decide +kernel

private def box26356_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram0_run0 0 0 0 7 (113944985933378) true).map Grid.toRows)
private def box26356_7_gram0_right : Option (Grid 12) := box26356_7_gram0_rightRows.map Grid.ofRows
private theorem box26356_7_gram0_right_eq : splitChild? row26356Orientation.signs box26356_7_gram0_run0 0 0 0 7 (113944985933378) true = box26356_7_gram0_right := by decide +kernel

private theorem box26356_7_gram1_run : box26356_7_gram0_left.bind (run row26356Orientation.signs 0 0x0) = box26356_7_gram0_left :=
  run_from_zero row26356Orientation.signs 0 box26356_7_gram0_left

private def box26356_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram0_left 0 0 4 7 (-116139792878994) false).map Grid.toRows)
private def box26356_7_gram1_left : Option (Grid 12) := box26356_7_gram1_leftRows.map Grid.ofRows
private theorem box26356_7_gram1_left_eq : splitChild? row26356Orientation.signs box26356_7_gram0_left 0 0 4 7 (-116139792878994) false = box26356_7_gram1_left := by decide +kernel

private def box26356_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram0_left 0 0 4 7 (-116139792878994) true).map Grid.toRows)
private def box26356_7_gram1_right : Option (Grid 12) := box26356_7_gram1_rightRows.map Grid.ofRows
private theorem box26356_7_gram1_right_eq : splitChild? row26356Orientation.signs box26356_7_gram0_left 0 0 4 7 (-116139792878994) true = box26356_7_gram1_right := by decide +kernel

private def box26356_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram1_left.bind (run row26356Orientation.signs 14 0x74307310719470949154905474907430541070949053543050737340))).map Grid.toRows)
private def box26356_7_gram2_run0 : Option (Grid 12) := box26356_7_gram2_run0Rows.map Grid.ofRows
private theorem box26356_7_gram2_run0_eq : (box26356_7_gram1_left.bind (run row26356Orientation.signs 14 0x74307310719470949154905474907430541070949053543050737340)) = box26356_7_gram2_run0 := by decide +kernel

private theorem box26356_7_gram2_run : box26356_7_gram1_left.bind (run row26356Orientation.signs 14 0x74307310719470949154905474907430541070949053543050737340) = box26356_7_gram2_run0 :=
  box26356_7_gram2_run0_eq

def box26356_7_gram2 : Tree 12 := .close 14 0x74307310719470949154905474907430541070949053543050737340
private theorem box26356_7_gram2_checked : box26356_7_gram2.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box26356_7_gram2_run (by decide +kernel)

private def box26356_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram1_right.bind (run row26356Orientation.signs 4 0x5041547054975074))).map Grid.toRows)
private def box26356_7_gram3_run0 : Option (Grid 12) := box26356_7_gram3_run0Rows.map Grid.ofRows
private theorem box26356_7_gram3_run0_eq : (box26356_7_gram1_right.bind (run row26356Orientation.signs 4 0x5041547054975074)) = box26356_7_gram3_run0 := by decide +kernel

private theorem box26356_7_gram3_run : box26356_7_gram1_right.bind (run row26356Orientation.signs 4 0x5041547054975074) = box26356_7_gram3_run0 :=
  box26356_7_gram3_run0_eq

def box26356_7_gram3 : Tree 12 := .close 4 0x5041547054975074
private theorem box26356_7_gram3_checked : box26356_7_gram3.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box26356_7_gram3_run (by decide +kernel)

def box26356_7_gram1 : Tree 12 := .split 0 0x0 4 7 (-116139792878994) box26356_7_gram2 box26356_7_gram3
private theorem box26356_7_gram1_checked : box26356_7_gram1.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box26356_7_gram1_run box26356_7_gram1_left_eq box26356_7_gram1_right_eq box26356_7_gram2_checked box26356_7_gram3_checked

private theorem box26356_7_gram4_run : box26356_7_gram0_right.bind (run row26356Orientation.signs 0 0x0) = box26356_7_gram0_right :=
  run_from_zero row26356Orientation.signs 0 box26356_7_gram0_right

private def box26356_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram0_right 0 0 4 7 (-116139792878994) false).map Grid.toRows)
private def box26356_7_gram4_left : Option (Grid 12) := box26356_7_gram4_leftRows.map Grid.ofRows
private theorem box26356_7_gram4_left_eq : splitChild? row26356Orientation.signs box26356_7_gram0_right 0 0 4 7 (-116139792878994) false = box26356_7_gram4_left := by decide +kernel

private def box26356_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram0_right 0 0 4 7 (-116139792878994) true).map Grid.toRows)
private def box26356_7_gram4_right : Option (Grid 12) := box26356_7_gram4_rightRows.map Grid.ofRows
private theorem box26356_7_gram4_right_eq : splitChild? row26356Orientation.signs box26356_7_gram0_right 0 0 4 7 (-116139792878994) true = box26356_7_gram4_right := by decide +kernel

private def box26356_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram4_left.bind (run row26356Orientation.signs 1 0xb784))).map Grid.toRows)
private def box26356_7_gram5_run0 : Option (Grid 12) := box26356_7_gram5_run0Rows.map Grid.ofRows
private theorem box26356_7_gram5_run0_eq : (box26356_7_gram4_left.bind (run row26356Orientation.signs 1 0xb784)) = box26356_7_gram5_run0 := by decide +kernel

private theorem box26356_7_gram5_run : box26356_7_gram4_left.bind (run row26356Orientation.signs 1 0xb784) = box26356_7_gram5_run0 :=
  box26356_7_gram5_run0_eq

private def box26356_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram5_run0 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box26356_7_gram5_left : Option (Grid 12) := box26356_7_gram5_leftRows.map Grid.ofRows
private theorem box26356_7_gram5_left_eq : splitChild? row26356Orientation.signs box26356_7_gram5_run0 0 0 0 7 (160344178163677) false = box26356_7_gram5_left := by decide +kernel

private def box26356_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram5_run0 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box26356_7_gram5_right : Option (Grid 12) := box26356_7_gram5_rightRows.map Grid.ofRows
private theorem box26356_7_gram5_right_eq : splitChild? row26356Orientation.signs box26356_7_gram5_run0 0 0 0 7 (160344178163677) true = box26356_7_gram5_right := by decide +kernel

private def box26356_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340))).map Grid.toRows)
private def box26356_7_gram6_run0 : Option (Grid 12) := box26356_7_gram6_run0Rows.map Grid.ofRows
private theorem box26356_7_gram6_run0_eq : (box26356_7_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340)) = box26356_7_gram6_run0 := by decide +kernel

private theorem box26356_7_gram6_run : box26356_7_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340) = box26356_7_gram6_run0 :=
  box26356_7_gram6_run0_eq

private def box26356_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram6_run0 0 0 4 7 (-161441581636485) false).map Grid.toRows)
private def box26356_7_gram6_left : Option (Grid 12) := box26356_7_gram6_leftRows.map Grid.ofRows
private theorem box26356_7_gram6_left_eq : splitChild? row26356Orientation.signs box26356_7_gram6_run0 0 0 4 7 (-161441581636485) false = box26356_7_gram6_left := by decide +kernel

private def box26356_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram6_run0 0 0 4 7 (-161441581636485) true).map Grid.toRows)
private def box26356_7_gram6_right : Option (Grid 12) := box26356_7_gram6_rightRows.map Grid.ofRows
private theorem box26356_7_gram6_right_eq : splitChild? row26356Orientation.signs box26356_7_gram6_run0 0 0 4 7 (-161441581636485) true = box26356_7_gram6_right := by decide +kernel

private def box26356_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram6_left.bind (run row26356Orientation.signs 32 0xb0838073804384b1b341b041b140b187b1959140b5879073b043907292738541329085b95487b395b0847364907298416340b5878573847392739173607276947194736496406340631060727694b573913285419640213098b7b087b784b384718484739273807392536072327076407340))).map Grid.toRows)
private def box26356_7_gram7_run0 : Option (Grid 12) := box26356_7_gram7_run0Rows.map Grid.ofRows
private theorem box26356_7_gram7_run0_eq : (box26356_7_gram6_left.bind (run row26356Orientation.signs 32 0xb0838073804384b1b341b041b140b187b1959140b5879073b043907292738541329085b95487b395b0847364907298416340b5878573847392739173607276947194736496406340631060727694b573913285419640213098b7b087b784b384718484739273807392536072327076407340)) = box26356_7_gram7_run0 := by decide +kernel

private def box26356_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram7_run0.bind (run row26356Orientation.signs 25 0xb0838073804384b1b341b041b140b187b1959140b5879073b043907292738541329085b95487b395b0847364907298416340))).map Grid.toRows)
private def box26356_7_gram7_run32 : Option (Grid 12) := box26356_7_gram7_run32Rows.map Grid.ofRows
private theorem box26356_7_gram7_run32_eq : (box26356_7_gram7_run0.bind (run row26356Orientation.signs 25 0xb0838073804384b1b341b041b140b187b1959140b5879073b043907292738541329085b95487b395b0847364907298416340)) = box26356_7_gram7_run32 := by decide +kernel

private theorem box26356_7_gram7_run : box26356_7_gram6_left.bind (run row26356Orientation.signs 57 0xb0838073804384b1b341b041b140b187b1959140b5879073b043907292738541329085b95487b395b0847364907298416340b5878573847392739173607276947194736496406340631060727694b573913285419640213098b7b087b784b384718484739273807392536072327076407340) = box26356_7_gram7_run32 :=
  run_from_eq row26356Orientation.signs 32 25 0xb0838073804384b1b341b041b140b187b1959140b5879073b043907292738541329085b95487b395b0847364907298416340b5878573847392739173607276947194736496406340631060727694b573913285419640213098b7b087b784b384718484739273807392536072327076407340 box26356_7_gram7_run0_eq (box26356_7_gram7_run32_eq)

def box26356_7_gram7 : Tree 12 := .close 57 0xb0838073804384b1b341b041b140b187b1959140b5879073b043907292738541329085b95487b395b0847364907298416340b5878573847392739173607276947194736496406340631060727694b573913285419640213098b7b087b784b384718484739273807392536072327076407340
private theorem box26356_7_gram7_checked : box26356_7_gram7.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box26356_7_gram7_run (by decide +kernel)

private def box26356_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram6_right.bind (run row26356Orientation.signs 1 0x7194))).map Grid.toRows)
private def box26356_7_gram8_run0 : Option (Grid 12) := box26356_7_gram8_run0Rows.map Grid.ofRows
private theorem box26356_7_gram8_run0_eq : (box26356_7_gram6_right.bind (run row26356Orientation.signs 1 0x7194)) = box26356_7_gram8_run0 := by decide +kernel

private theorem box26356_7_gram8_run : box26356_7_gram6_right.bind (run row26356Orientation.signs 1 0x7194) = box26356_7_gram8_run0 :=
  box26356_7_gram8_run0_eq

private def box26356_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram8_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box26356_7_gram8_left : Option (Grid 12) := box26356_7_gram8_leftRows.map Grid.ofRows
private theorem box26356_7_gram8_left_eq : splitChild? row26356Orientation.signs box26356_7_gram8_run0 0 0 0 7 (137144582048527) false = box26356_7_gram8_left := by decide +kernel

private def box26356_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram8_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box26356_7_gram8_right : Option (Grid 12) := box26356_7_gram8_rightRows.map Grid.ofRows
private theorem box26356_7_gram8_right_eq : splitChild? row26356Orientation.signs box26356_7_gram8_run0 0 0 0 7 (137144582048527) true = box26356_7_gram8_right := by decide +kernel

private def box26356_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram8_left.bind (run row26356Orientation.signs 9 0x709490749054547154305073734071407130))).map Grid.toRows)
private def box26356_7_gram9_run0 : Option (Grid 12) := box26356_7_gram9_run0Rows.map Grid.ofRows
private theorem box26356_7_gram9_run0_eq : (box26356_7_gram8_left.bind (run row26356Orientation.signs 9 0x709490749054547154305073734071407130)) = box26356_7_gram9_run0 := by decide +kernel

private theorem box26356_7_gram9_run : box26356_7_gram8_left.bind (run row26356Orientation.signs 9 0x709490749054547154305073734071407130) = box26356_7_gram9_run0 :=
  box26356_7_gram9_run0_eq

def box26356_7_gram9 : Tree 12 := .close 9 0x709490749054547154305073734071407130
private theorem box26356_7_gram9_checked : box26356_7_gram9.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box26356_7_gram9_run (by decide +kernel)

private def box26356_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram8_right.bind (run row26356Orientation.signs 7 0x9273925321305273327073407130))).map Grid.toRows)
private def box26356_7_gram10_run0 : Option (Grid 12) := box26356_7_gram10_run0Rows.map Grid.ofRows
private theorem box26356_7_gram10_run0_eq : (box26356_7_gram8_right.bind (run row26356Orientation.signs 7 0x9273925321305273327073407130)) = box26356_7_gram10_run0 := by decide +kernel

private theorem box26356_7_gram10_run : box26356_7_gram8_right.bind (run row26356Orientation.signs 7 0x9273925321305273327073407130) = box26356_7_gram10_run0 :=
  box26356_7_gram10_run0_eq

private def box26356_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram10_run0 0 0 4 7 (-138790687257740) false).map Grid.toRows)
private def box26356_7_gram10_left : Option (Grid 12) := box26356_7_gram10_leftRows.map Grid.ofRows
private theorem box26356_7_gram10_left_eq : splitChild? row26356Orientation.signs box26356_7_gram10_run0 0 0 4 7 (-138790687257740) false = box26356_7_gram10_left := by decide +kernel

private def box26356_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram10_run0 0 0 4 7 (-138790687257740) true).map Grid.toRows)
private def box26356_7_gram10_right : Option (Grid 12) := box26356_7_gram10_rightRows.map Grid.ofRows
private theorem box26356_7_gram10_right_eq : splitChild? row26356Orientation.signs box26356_7_gram10_run0 0 0 4 7 (-138790687257740) true = box26356_7_gram10_right := by decide +kernel

private def box26356_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram10_left.bind (run row26356Orientation.signs 31 0x75b975b885b4b574b7545493b7818571847154717490714085b9b19598757094b5749074857154715371984193419041b187719491749132327073407140))).map Grid.toRows)
private def box26356_7_gram11_run0 : Option (Grid 12) := box26356_7_gram11_run0Rows.map Grid.ofRows
private theorem box26356_7_gram11_run0_eq : (box26356_7_gram10_left.bind (run row26356Orientation.signs 31 0x75b975b885b4b574b7545493b7818571847154717490714085b9b19598757094b5749074857154715371984193419041b187719491749132327073407140)) = box26356_7_gram11_run0 := by decide +kernel

private theorem box26356_7_gram11_run : box26356_7_gram10_left.bind (run row26356Orientation.signs 31 0x75b975b885b4b574b7545493b7818571847154717490714085b9b19598757094b5749074857154715371984193419041b187719491749132327073407140) = box26356_7_gram11_run0 :=
  box26356_7_gram11_run0_eq

def box26356_7_gram11 : Tree 12 := .close 31 0x75b975b885b4b574b7545493b7818571847154717490714085b9b19598757094b5749074857154715371984193419041b187719491749132327073407140
private theorem box26356_7_gram11_checked : box26356_7_gram11.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box26356_7_gram11_run (by decide +kernel)

private def box26356_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram10_right.bind (run row26356Orientation.signs 6 0x409770949074905454717140))).map Grid.toRows)
private def box26356_7_gram12_run0 : Option (Grid 12) := box26356_7_gram12_run0Rows.map Grid.ofRows
private theorem box26356_7_gram12_run0_eq : (box26356_7_gram10_right.bind (run row26356Orientation.signs 6 0x409770949074905454717140)) = box26356_7_gram12_run0 := by decide +kernel

private theorem box26356_7_gram12_run : box26356_7_gram10_right.bind (run row26356Orientation.signs 6 0x409770949074905454717140) = box26356_7_gram12_run0 :=
  box26356_7_gram12_run0_eq

def box26356_7_gram12 : Tree 12 := .close 6 0x409770949074905454717140
private theorem box26356_7_gram12_checked : box26356_7_gram12.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box26356_7_gram12_run (by decide +kernel)

def box26356_7_gram10 : Tree 12 := .split 7 0x9273925321305273327073407130 4 7 (-138790687257740) box26356_7_gram11 box26356_7_gram12
private theorem box26356_7_gram10_checked : box26356_7_gram10.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box26356_7_gram10_run box26356_7_gram10_left_eq box26356_7_gram10_right_eq box26356_7_gram11_checked box26356_7_gram12_checked

def box26356_7_gram8 : Tree 12 := .split 1 0x7194 0 7 (137144582048527) box26356_7_gram9 box26356_7_gram10
private theorem box26356_7_gram8_checked : box26356_7_gram8.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box26356_7_gram8_run box26356_7_gram8_left_eq box26356_7_gram8_right_eq box26356_7_gram9_checked box26356_7_gram10_checked

def box26356_7_gram6 : Tree 12 := .split 3 0x527332707340 4 7 (-161441581636485) box26356_7_gram7 box26356_7_gram8
private theorem box26356_7_gram6_checked : box26356_7_gram6.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box26356_7_gram6_run box26356_7_gram6_left_eq box26356_7_gram6_right_eq box26356_7_gram7_checked box26356_7_gram8_checked

private def box26356_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram5_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_7_gram13_run0 : Option (Grid 12) := box26356_7_gram13_run0Rows.map Grid.ofRows
private theorem box26356_7_gram13_run0_eq : (box26356_7_gram5_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_7_gram13_run0 := by decide +kernel

private theorem box26356_7_gram13_run : box26356_7_gram5_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_7_gram13_run0 :=
  box26356_7_gram13_run0_eq

private def box26356_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram13_run0 0 0 4 7 (-161441581636485) false).map Grid.toRows)
private def box26356_7_gram13_left : Option (Grid 12) := box26356_7_gram13_leftRows.map Grid.ofRows
private theorem box26356_7_gram13_left_eq : splitChild? row26356Orientation.signs box26356_7_gram13_run0 0 0 4 7 (-161441581636485) false = box26356_7_gram13_left := by decide +kernel

private def box26356_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram13_run0 0 0 4 7 (-161441581636485) true).map Grid.toRows)
private def box26356_7_gram13_right : Option (Grid 12) := box26356_7_gram13_rightRows.map Grid.ofRows
private theorem box26356_7_gram13_right_eq : splitChild? row26356Orientation.signs box26356_7_gram13_run0 0 0 4 7 (-161441581636485) true = box26356_7_gram13_right := by decide +kernel

private def box26356_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram13_left.bind (run row26356Orientation.signs 23 0xb195b584b18491548571547185417480b160b6406140843081307184b08480748473547360727062764073407140))).map Grid.toRows)
private def box26356_7_gram14_run0 : Option (Grid 12) := box26356_7_gram14_run0Rows.map Grid.ofRows
private theorem box26356_7_gram14_run0_eq : (box26356_7_gram13_left.bind (run row26356Orientation.signs 23 0xb195b584b18491548571547185417480b160b6406140843081307184b08480748473547360727062764073407140)) = box26356_7_gram14_run0 := by decide +kernel

private theorem box26356_7_gram14_run : box26356_7_gram13_left.bind (run row26356Orientation.signs 23 0xb195b584b18491548571547185417480b160b6406140843081307184b08480748473547360727062764073407140) = box26356_7_gram14_run0 :=
  box26356_7_gram14_run0_eq

def box26356_7_gram14 : Tree 12 := .close 23 0xb195b584b18491548571547185417480b160b6406140843081307184b08480748473547360727062764073407140
private theorem box26356_7_gram14_checked : box26356_7_gram14.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box26356_7_gram14_run (by decide +kernel)

private theorem box26356_7_gram15_run : box26356_7_gram13_right.bind (run row26356Orientation.signs 0 0x0) = box26356_7_gram13_right :=
  run_from_zero row26356Orientation.signs 0 box26356_7_gram13_right

private def box26356_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram13_right 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box26356_7_gram15_left : Option (Grid 12) := box26356_7_gram15_leftRows.map Grid.ofRows
private theorem box26356_7_gram15_left_eq : splitChild? row26356Orientation.signs box26356_7_gram13_right 0 0 0 7 (183543774278826) false = box26356_7_gram15_left := by decide +kernel

private def box26356_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram13_right 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box26356_7_gram15_right : Option (Grid 12) := box26356_7_gram15_rightRows.map Grid.ofRows
private theorem box26356_7_gram15_right_eq : splitChild? row26356Orientation.signs box26356_7_gram13_right 0 0 0 7 (183543774278826) true = box26356_7_gram15_right := by decide +kernel

private def box26356_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram15_left.bind (run row26356Orientation.signs 5 0x92537130527332707340))).map Grid.toRows)
private def box26356_7_gram16_run0 : Option (Grid 12) := box26356_7_gram16_run0Rows.map Grid.ofRows
private theorem box26356_7_gram16_run0_eq : (box26356_7_gram15_left.bind (run row26356Orientation.signs 5 0x92537130527332707340)) = box26356_7_gram16_run0 := by decide +kernel

private theorem box26356_7_gram16_run : box26356_7_gram15_left.bind (run row26356Orientation.signs 5 0x92537130527332707340) = box26356_7_gram16_run0 :=
  box26356_7_gram16_run0_eq

private def box26356_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram16_run0 0 0 4 7 (-138790687257740) false).map Grid.toRows)
private def box26356_7_gram16_left : Option (Grid 12) := box26356_7_gram16_leftRows.map Grid.ofRows
private theorem box26356_7_gram16_left_eq : splitChild? row26356Orientation.signs box26356_7_gram16_run0 0 0 4 7 (-138790687257740) false = box26356_7_gram16_left := by decide +kernel

private def box26356_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram16_run0 0 0 4 7 (-138790687257740) true).map Grid.toRows)
private def box26356_7_gram16_right : Option (Grid 12) := box26356_7_gram16_rightRows.map Grid.ofRows
private theorem box26356_7_gram16_right_eq : splitChild? row26356Orientation.signs box26356_7_gram16_run0 0 0 4 7 (-138790687257740) true = box26356_7_gram16_right := by decide +kernel

private def box26356_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram16_left.bind (run row26356Orientation.signs 32 0x7083804384b1b195b57171b8b195b541b195b184b573b384736484716340b18771947184b14360729132213076206310b784b3849273607284713270764073407140))).map Grid.toRows)
private def box26356_7_gram17_run0 : Option (Grid 12) := box26356_7_gram17_run0Rows.map Grid.ofRows
private theorem box26356_7_gram17_run0_eq : (box26356_7_gram16_left.bind (run row26356Orientation.signs 32 0x7083804384b1b195b57171b8b195b541b195b184b573b384736484716340b18771947184b14360729132213076206310b784b3849273607284713270764073407140)) = box26356_7_gram17_run0 := by decide +kernel

private def box26356_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram17_run0.bind (run row26356Orientation.signs 1 0x7083))).map Grid.toRows)
private def box26356_7_gram17_run32 : Option (Grid 12) := box26356_7_gram17_run32Rows.map Grid.ofRows
private theorem box26356_7_gram17_run32_eq : (box26356_7_gram17_run0.bind (run row26356Orientation.signs 1 0x7083)) = box26356_7_gram17_run32 := by decide +kernel

private theorem box26356_7_gram17_run : box26356_7_gram16_left.bind (run row26356Orientation.signs 33 0x7083804384b1b195b57171b8b195b541b195b184b573b384736484716340b18771947184b14360729132213076206310b784b3849273607284713270764073407140) = box26356_7_gram17_run32 :=
  run_from_eq row26356Orientation.signs 32 1 0x7083804384b1b195b57171b8b195b541b195b184b573b384736484716340b18771947184b14360729132213076206310b784b3849273607284713270764073407140 box26356_7_gram17_run0_eq (box26356_7_gram17_run32_eq)

def box26356_7_gram17 : Tree 12 := .close 33 0x7083804384b1b195b57171b8b195b541b195b184b573b384736484716340b18771947184b14360729132213076206310b784b3849273607284713270764073407140
private theorem box26356_7_gram17_checked : box26356_7_gram17.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box26356_7_gram17_run (by decide +kernel)

private def box26356_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram16_right.bind (run row26356Orientation.signs 14 0xb17575b471b4b174b78171b8b187b1957194b574b754915454717140))).map Grid.toRows)
private def box26356_7_gram18_run0 : Option (Grid 12) := box26356_7_gram18_run0Rows.map Grid.ofRows
private theorem box26356_7_gram18_run0_eq : (box26356_7_gram16_right.bind (run row26356Orientation.signs 14 0xb17575b471b4b174b78171b8b187b1957194b574b754915454717140)) = box26356_7_gram18_run0 := by decide +kernel

private theorem box26356_7_gram18_run : box26356_7_gram16_right.bind (run row26356Orientation.signs 14 0xb17575b471b4b174b78171b8b187b1957194b574b754915454717140) = box26356_7_gram18_run0 :=
  box26356_7_gram18_run0_eq

def box26356_7_gram18 : Tree 12 := .close 14 0xb17575b471b4b174b78171b8b187b1957194b574b754915454717140
private theorem box26356_7_gram18_checked : box26356_7_gram18.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box26356_7_gram18_run (by decide +kernel)

def box26356_7_gram16 : Tree 12 := .split 5 0x92537130527332707340 4 7 (-138790687257740) box26356_7_gram17 box26356_7_gram18
private theorem box26356_7_gram16_checked : box26356_7_gram16.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box26356_7_gram16_run box26356_7_gram16_left_eq box26356_7_gram16_right_eq box26356_7_gram17_checked box26356_7_gram18_checked

private def box26356_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram15_right.bind (run row26356Orientation.signs 16 0xb384927392536072843021307620b08752738073607284703270764073407320))).map Grid.toRows)
private def box26356_7_gram19_run0 : Option (Grid 12) := box26356_7_gram19_run0Rows.map Grid.ofRows
private theorem box26356_7_gram19_run0_eq : (box26356_7_gram15_right.bind (run row26356Orientation.signs 16 0xb384927392536072843021307620b08752738073607284703270764073407320)) = box26356_7_gram19_run0 := by decide +kernel

private theorem box26356_7_gram19_run : box26356_7_gram15_right.bind (run row26356Orientation.signs 16 0xb384927392536072843021307620b08752738073607284703270764073407320) = box26356_7_gram19_run0 :=
  box26356_7_gram19_run0_eq

private def box26356_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram19_run0 0 0 4 7 (-138790687257740) false).map Grid.toRows)
private def box26356_7_gram19_left : Option (Grid 12) := box26356_7_gram19_leftRows.map Grid.ofRows
private theorem box26356_7_gram19_left_eq : splitChild? row26356Orientation.signs box26356_7_gram19_run0 0 0 4 7 (-138790687257740) false = box26356_7_gram19_left := by decide +kernel

private def box26356_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram19_run0 0 0 4 7 (-138790687257740) true).map Grid.toRows)
private def box26356_7_gram19_right : Option (Grid 12) := box26356_7_gram19_rightRows.map Grid.ofRows
private theorem box26356_7_gram19_right_eq : splitChild? row26356Orientation.signs box26356_7_gram19_run0 0 0 4 7 (-138790687257740) true = box26356_7_gram19_right := by decide +kernel

private def box26356_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram19_left.bind (run row26356Orientation.signs 26 0xb1a6a175a165b1847143a762a261b6407340614084307620b187b084807484732173714360727032a76132707640734071407620))).map Grid.toRows)
private def box26356_7_gram20_run0 : Option (Grid 12) := box26356_7_gram20_run0Rows.map Grid.ofRows
private theorem box26356_7_gram20_run0_eq : (box26356_7_gram19_left.bind (run row26356Orientation.signs 26 0xb1a6a175a165b1847143a762a261b6407340614084307620b187b084807484732173714360727032a76132707640734071407620)) = box26356_7_gram20_run0 := by decide +kernel

private theorem box26356_7_gram20_run : box26356_7_gram19_left.bind (run row26356Orientation.signs 26 0xb1a6a175a165b1847143a762a261b6407340614084307620b187b084807484732173714360727032a76132707640734071407620) = box26356_7_gram20_run0 :=
  box26356_7_gram20_run0_eq

def box26356_7_gram20 : Tree 12 := .close 26 0xb1a6a175a165b1847143a762a261b6407340614084307620b187b084807484732173714360727032a76132707640734071407620
private theorem box26356_7_gram20_checked : box26356_7_gram20.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box26356_7_gram20_run (by decide +kernel)

private def box26356_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram19_right.bind (run row26356Orientation.signs 4 0x6072762060727620))).map Grid.toRows)
private def box26356_7_gram21_run0 : Option (Grid 12) := box26356_7_gram21_run0Rows.map Grid.ofRows
private theorem box26356_7_gram21_run0_eq : (box26356_7_gram19_right.bind (run row26356Orientation.signs 4 0x6072762060727620)) = box26356_7_gram21_run0 := by decide +kernel

private theorem box26356_7_gram21_run : box26356_7_gram19_right.bind (run row26356Orientation.signs 4 0x6072762060727620) = box26356_7_gram21_run0 :=
  box26356_7_gram21_run0_eq

private def box26356_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram21_run0 0 0 0 7 (195143572336401) false).map Grid.toRows)
private def box26356_7_gram21_left : Option (Grid 12) := box26356_7_gram21_leftRows.map Grid.ofRows
private theorem box26356_7_gram21_left_eq : splitChild? row26356Orientation.signs box26356_7_gram21_run0 0 0 0 7 (195143572336401) false = box26356_7_gram21_left := by decide +kernel

private def box26356_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram21_run0 0 0 0 7 (195143572336401) true).map Grid.toRows)
private def box26356_7_gram21_right : Option (Grid 12) := box26356_7_gram21_rightRows.map Grid.ofRows
private theorem box26356_7_gram21_right_eq : splitChild? row26356Orientation.signs box26356_7_gram21_run0 0 0 0 7 (195143572336401) true = box26356_7_gram21_right := by decide +kernel

private def box26356_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram21_left.bind (run row26356Orientation.signs 24 0xb18771b5b17575b471b4b574b174b781b195b783b571b187b395b195b5749174b7549132547153713270734071407130))).map Grid.toRows)
private def box26356_7_gram22_run0 : Option (Grid 12) := box26356_7_gram22_run0Rows.map Grid.ofRows
private theorem box26356_7_gram22_run0_eq : (box26356_7_gram21_left.bind (run row26356Orientation.signs 24 0xb18771b5b17575b471b4b574b174b781b195b783b571b187b395b195b5749174b7549132547153713270734071407130)) = box26356_7_gram22_run0 := by decide +kernel

private theorem box26356_7_gram22_run : box26356_7_gram21_left.bind (run row26356Orientation.signs 24 0xb18771b5b17575b471b4b574b174b781b195b783b571b187b395b195b5749174b7549132547153713270734071407130) = box26356_7_gram22_run0 :=
  box26356_7_gram22_run0_eq

def box26356_7_gram22 : Tree 12 := .close 24 0xb18771b5b17575b471b4b574b174b781b195b783b571b187b395b195b5749174b7549132547153713270734071407130
private theorem box26356_7_gram22_checked : box26356_7_gram22.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box26356_7_gram22_run (by decide +kernel)

private def box26356_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram21_right.bind (run row26356Orientation.signs 32 0x5064504360725481657184515041762065ba85b954b8b5879873b5738573607298325471537182719841b64084307130762085b9b384b08491748074b57392738073607298329132847153718271327076407340713076207320))).map Grid.toRows)
private def box26356_7_gram23_run0 : Option (Grid 12) := box26356_7_gram23_run0Rows.map Grid.ofRows
private theorem box26356_7_gram23_run0_eq : (box26356_7_gram21_right.bind (run row26356Orientation.signs 32 0x5064504360725481657184515041762065ba85b954b8b5879873b5738573607298325471537182719841b64084307130762085b9b384b08491748074b57392738073607298329132847153718271327076407340713076207320)) = box26356_7_gram23_run0 := by decide +kernel

private def box26356_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram23_run0.bind (run row26356Orientation.signs 13 0x5064504360725481657184515041762065ba85b954b8b5879873))).map Grid.toRows)
private def box26356_7_gram23_run32 : Option (Grid 12) := box26356_7_gram23_run32Rows.map Grid.ofRows
private theorem box26356_7_gram23_run32_eq : (box26356_7_gram23_run0.bind (run row26356Orientation.signs 13 0x5064504360725481657184515041762065ba85b954b8b5879873)) = box26356_7_gram23_run32 := by decide +kernel

private theorem box26356_7_gram23_run : box26356_7_gram21_right.bind (run row26356Orientation.signs 45 0x5064504360725481657184515041762065ba85b954b8b5879873b5738573607298325471537182719841b64084307130762085b9b384b08491748074b57392738073607298329132847153718271327076407340713076207320) = box26356_7_gram23_run32 :=
  run_from_eq row26356Orientation.signs 32 13 0x5064504360725481657184515041762065ba85b954b8b5879873b5738573607298325471537182719841b64084307130762085b9b384b08491748074b57392738073607298329132847153718271327076407340713076207320 box26356_7_gram23_run0_eq (box26356_7_gram23_run32_eq)

def box26356_7_gram23 : Tree 12 := .close 45 0x5064504360725481657184515041762065ba85b954b8b5879873b5738573607298325471537182719841b64084307130762085b9b384b08491748074b57392738073607298329132847153718271327076407340713076207320
private theorem box26356_7_gram23_checked : box26356_7_gram23.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box26356_7_gram23_run (by decide +kernel)

def box26356_7_gram21 : Tree 12 := .split 4 0x6072762060727620 0 7 (195143572336401) box26356_7_gram22 box26356_7_gram23
private theorem box26356_7_gram21_checked : box26356_7_gram21.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box26356_7_gram21_run box26356_7_gram21_left_eq box26356_7_gram21_right_eq box26356_7_gram22_checked box26356_7_gram23_checked

def box26356_7_gram19 : Tree 12 := .split 16 0xb384927392536072843021307620b08752738073607284703270764073407320 4 7 (-138790687257740) box26356_7_gram20 box26356_7_gram21
private theorem box26356_7_gram19_checked : box26356_7_gram19.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box26356_7_gram19_run box26356_7_gram19_left_eq box26356_7_gram19_right_eq box26356_7_gram20_checked box26356_7_gram21_checked

def box26356_7_gram15 : Tree 12 := .split 0 0x0 0 7 (183543774278826) box26356_7_gram16 box26356_7_gram19
private theorem box26356_7_gram15_checked : box26356_7_gram15.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box26356_7_gram15_run box26356_7_gram15_left_eq box26356_7_gram15_right_eq box26356_7_gram16_checked box26356_7_gram19_checked

def box26356_7_gram13 : Tree 12 := .split 1 0x7320 4 7 (-161441581636485) box26356_7_gram14 box26356_7_gram15
private theorem box26356_7_gram13_checked : box26356_7_gram13.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box26356_7_gram13_run box26356_7_gram13_left_eq box26356_7_gram13_right_eq box26356_7_gram14_checked box26356_7_gram15_checked

def box26356_7_gram5 : Tree 12 := .split 1 0xb784 0 7 (160344178163677) box26356_7_gram6 box26356_7_gram13
private theorem box26356_7_gram5_checked : box26356_7_gram5.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box26356_7_gram5_run box26356_7_gram5_left_eq box26356_7_gram5_right_eq box26356_7_gram6_checked box26356_7_gram13_checked

private theorem box26356_7_gram24_run : box26356_7_gram4_right.bind (run row26356Orientation.signs 0 0x0) = box26356_7_gram4_right :=
  run_from_zero row26356Orientation.signs 0 box26356_7_gram4_right

private def box26356_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram4_right 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box26356_7_gram24_left : Option (Grid 12) := box26356_7_gram24_leftRows.map Grid.ofRows
private theorem box26356_7_gram24_left_eq : splitChild? row26356Orientation.signs box26356_7_gram4_right 0 0 0 7 (160344178163677) false = box26356_7_gram24_left := by decide +kernel

private def box26356_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram4_right 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box26356_7_gram24_right : Option (Grid 12) := box26356_7_gram24_rightRows.map Grid.ofRows
private theorem box26356_7_gram24_right_eq : splitChild? row26356Orientation.signs box26356_7_gram4_right 0 0 0 7 (160344178163677) true = box26356_7_gram24_right := by decide +kernel

private def box26356_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram24_left.bind (run row26356Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box26356_7_gram25_run0 : Option (Grid 12) := box26356_7_gram25_run0Rows.map Grid.ofRows
private theorem box26356_7_gram25_run0_eq : (box26356_7_gram24_left.bind (run row26356Orientation.signs 2 0x71307340)) = box26356_7_gram25_run0 := by decide +kernel

private theorem box26356_7_gram25_run : box26356_7_gram24_left.bind (run row26356Orientation.signs 2 0x71307340) = box26356_7_gram25_run0 :=
  box26356_7_gram25_run0_eq

private def box26356_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram25_run0 0 0 4 7 (-70838004121503) false).map Grid.toRows)
private def box26356_7_gram25_left : Option (Grid 12) := box26356_7_gram25_leftRows.map Grid.ofRows
private theorem box26356_7_gram25_left_eq : splitChild? row26356Orientation.signs box26356_7_gram25_run0 0 0 4 7 (-70838004121503) false = box26356_7_gram25_left := by decide +kernel

private def box26356_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram25_run0 0 0 4 7 (-70838004121503) true).map Grid.toRows)
private def box26356_7_gram25_right : Option (Grid 12) := box26356_7_gram25_rightRows.map Grid.ofRows
private theorem box26356_7_gram25_right_eq : splitChild? row26356Orientation.signs box26356_7_gram25_run0 0 0 4 7 (-70838004121503) true = box26356_7_gram25_right := by decide +kernel

private def box26356_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram25_left.bind (run row26356Orientation.signs 13 0x7541749071b85497b195b5749074b75491549054504354717140))).map Grid.toRows)
private def box26356_7_gram26_run0 : Option (Grid 12) := box26356_7_gram26_run0Rows.map Grid.ofRows
private theorem box26356_7_gram26_run0_eq : (box26356_7_gram25_left.bind (run row26356Orientation.signs 13 0x7541749071b85497b195b5749074b75491549054504354717140)) = box26356_7_gram26_run0 := by decide +kernel

private theorem box26356_7_gram26_run : box26356_7_gram25_left.bind (run row26356Orientation.signs 13 0x7541749071b85497b195b5749074b75491549054504354717140) = box26356_7_gram26_run0 :=
  box26356_7_gram26_run0_eq

def box26356_7_gram26 : Tree 12 := .close 13 0x7541749071b85497b195b5749074b75491549054504354717140
private theorem box26356_7_gram26_checked : box26356_7_gram26.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box26356_7_gram26_run (by decide +kernel)

private def box26356_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram25_right.bind (run row26356Orientation.signs 4 0x5094507454717140))).map Grid.toRows)
private def box26356_7_gram27_run0 : Option (Grid 12) := box26356_7_gram27_run0Rows.map Grid.ofRows
private theorem box26356_7_gram27_run0_eq : (box26356_7_gram25_right.bind (run row26356Orientation.signs 4 0x5094507454717140)) = box26356_7_gram27_run0 := by decide +kernel

private theorem box26356_7_gram27_run : box26356_7_gram25_right.bind (run row26356Orientation.signs 4 0x5094507454717140) = box26356_7_gram27_run0 :=
  box26356_7_gram27_run0_eq

def box26356_7_gram27 : Tree 12 := .close 4 0x5094507454717140
private theorem box26356_7_gram27_checked : box26356_7_gram27.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box26356_7_gram27_run (by decide +kernel)

def box26356_7_gram25 : Tree 12 := .split 2 0x71307340 4 7 (-70838004121503) box26356_7_gram26 box26356_7_gram27
private theorem box26356_7_gram25_checked : box26356_7_gram25.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box26356_7_gram25_run box26356_7_gram25_left_eq box26356_7_gram25_right_eq box26356_7_gram26_checked box26356_7_gram27_checked

private def box26356_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram24_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_7_gram28_run0 : Option (Grid 12) := box26356_7_gram28_run0Rows.map Grid.ofRows
private theorem box26356_7_gram28_run0_eq : (box26356_7_gram24_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_7_gram28_run0 := by decide +kernel

private theorem box26356_7_gram28_run : box26356_7_gram24_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_7_gram28_run0 :=
  box26356_7_gram28_run0_eq

private def box26356_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram28_run0 0 0 4 7 (-70838004121503) false).map Grid.toRows)
private def box26356_7_gram28_left : Option (Grid 12) := box26356_7_gram28_leftRows.map Grid.ofRows
private theorem box26356_7_gram28_left_eq : splitChild? row26356Orientation.signs box26356_7_gram28_run0 0 0 4 7 (-70838004121503) false = box26356_7_gram28_left := by decide +kernel

private def box26356_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram28_run0 0 0 4 7 (-70838004121503) true).map Grid.toRows)
private def box26356_7_gram28_right : Option (Grid 12) := box26356_7_gram28_rightRows.map Grid.ofRows
private theorem box26356_7_gram28_right_eq : splitChild? row26356Orientation.signs box26356_7_gram28_run0 0 0 4 7 (-70838004121503) true = box26356_7_gram28_right := by decide +kernel

private def box26356_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram28_left.bind (run row26356Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26356_7_gram29_run0 : Option (Grid 12) := box26356_7_gram29_run0Rows.map Grid.ofRows
private theorem box26356_7_gram29_run0_eq : (box26356_7_gram28_left.bind (run row26356Orientation.signs 1 0x7340)) = box26356_7_gram29_run0 := by decide +kernel

private theorem box26356_7_gram29_run : box26356_7_gram28_left.bind (run row26356Orientation.signs 1 0x7340) = box26356_7_gram29_run0 :=
  box26356_7_gram29_run0_eq

private def box26356_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram29_run0 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box26356_7_gram29_left : Option (Grid 12) := box26356_7_gram29_leftRows.map Grid.ofRows
private theorem box26356_7_gram29_left_eq : splitChild? row26356Orientation.signs box26356_7_gram29_run0 0 0 0 7 (183543774278826) false = box26356_7_gram29_left := by decide +kernel

private def box26356_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram29_run0 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box26356_7_gram29_right : Option (Grid 12) := box26356_7_gram29_rightRows.map Grid.ofRows
private theorem box26356_7_gram29_right_eq : splitChild? row26356Orientation.signs box26356_7_gram29_run0 0 0 0 7 (183543774278826) true = box26356_7_gram29_right := by decide +kernel

private def box26356_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram29_left.bind (run row26356Orientation.signs 14 0xb781b741713073b8b187b395b195b574b75491545471734071407130))).map Grid.toRows)
private def box26356_7_gram30_run0 : Option (Grid 12) := box26356_7_gram30_run0Rows.map Grid.ofRows
private theorem box26356_7_gram30_run0_eq : (box26356_7_gram29_left.bind (run row26356Orientation.signs 14 0xb781b741713073b8b187b395b195b574b75491545471734071407130)) = box26356_7_gram30_run0 := by decide +kernel

private theorem box26356_7_gram30_run : box26356_7_gram29_left.bind (run row26356Orientation.signs 14 0xb781b741713073b8b187b395b195b574b75491545471734071407130) = box26356_7_gram30_run0 :=
  box26356_7_gram30_run0_eq

def box26356_7_gram30 : Tree 12 := .close 14 0xb781b741713073b8b187b395b195b574b75491545471734071407130
private theorem box26356_7_gram30_checked : box26356_7_gram30.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box26356_7_gram30_run (by decide +kernel)

private def box26356_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram29_right.bind (run row26356Orientation.signs 2 0x71307320))).map Grid.toRows)
private def box26356_7_gram31_run0 : Option (Grid 12) := box26356_7_gram31_run0Rows.map Grid.ofRows
private theorem box26356_7_gram31_run0_eq : (box26356_7_gram29_right.bind (run row26356Orientation.signs 2 0x71307320)) = box26356_7_gram31_run0 := by decide +kernel

private theorem box26356_7_gram31_run : box26356_7_gram29_right.bind (run row26356Orientation.signs 2 0x71307320) = box26356_7_gram31_run0 :=
  box26356_7_gram31_run0_eq

private def box26356_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram31_run0 0 0 4 7 (-93488898500249) false).map Grid.toRows)
private def box26356_7_gram31_left : Option (Grid 12) := box26356_7_gram31_leftRows.map Grid.ofRows
private theorem box26356_7_gram31_left_eq : splitChild? row26356Orientation.signs box26356_7_gram31_run0 0 0 4 7 (-93488898500249) false = box26356_7_gram31_left := by decide +kernel

private def box26356_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_7_gram31_run0 0 0 4 7 (-93488898500249) true).map Grid.toRows)
private def box26356_7_gram31_right : Option (Grid 12) := box26356_7_gram31_rightRows.map Grid.ofRows
private theorem box26356_7_gram31_right_eq : splitChild? row26356Orientation.signs box26356_7_gram31_run0 0 0 4 7 (-93488898500249) true = box26356_7_gram31_right := by decide +kernel

private def box26356_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram31_left.bind (run row26356Orientation.signs 12 0xb781b74171b8b187b195b574b75491545471714071307340))).map Grid.toRows)
private def box26356_7_gram32_run0 : Option (Grid 12) := box26356_7_gram32_run0Rows.map Grid.ofRows
private theorem box26356_7_gram32_run0_eq : (box26356_7_gram31_left.bind (run row26356Orientation.signs 12 0xb781b74171b8b187b195b574b75491545471714071307340)) = box26356_7_gram32_run0 := by decide +kernel

private theorem box26356_7_gram32_run : box26356_7_gram31_left.bind (run row26356Orientation.signs 12 0xb781b74171b8b187b195b574b75491545471714071307340) = box26356_7_gram32_run0 :=
  box26356_7_gram32_run0_eq

def box26356_7_gram32 : Tree 12 := .close 12 0xb781b74171b8b187b195b574b75491545471714071307340
private theorem box26356_7_gram32_checked : box26356_7_gram32.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box26356_7_gram32_run (by decide +kernel)

private def box26356_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram31_right.bind (run row26356Orientation.signs 7 0x71b8b195b574b754915454717140))).map Grid.toRows)
private def box26356_7_gram33_run0 : Option (Grid 12) := box26356_7_gram33_run0Rows.map Grid.ofRows
private theorem box26356_7_gram33_run0_eq : (box26356_7_gram31_right.bind (run row26356Orientation.signs 7 0x71b8b195b574b754915454717140)) = box26356_7_gram33_run0 := by decide +kernel

private theorem box26356_7_gram33_run : box26356_7_gram31_right.bind (run row26356Orientation.signs 7 0x71b8b195b574b754915454717140) = box26356_7_gram33_run0 :=
  box26356_7_gram33_run0_eq

def box26356_7_gram33 : Tree 12 := .close 7 0x71b8b195b574b754915454717140
private theorem box26356_7_gram33_checked : box26356_7_gram33.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box26356_7_gram33_run (by decide +kernel)

def box26356_7_gram31 : Tree 12 := .split 2 0x71307320 4 7 (-93488898500249) box26356_7_gram32 box26356_7_gram33
private theorem box26356_7_gram31_checked : box26356_7_gram31.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box26356_7_gram31_run box26356_7_gram31_left_eq box26356_7_gram31_right_eq box26356_7_gram32_checked box26356_7_gram33_checked

def box26356_7_gram29 : Tree 12 := .split 1 0x7340 0 7 (183543774278826) box26356_7_gram30 box26356_7_gram31
private theorem box26356_7_gram29_checked : box26356_7_gram29.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box26356_7_gram29_run box26356_7_gram29_left_eq box26356_7_gram29_right_eq box26356_7_gram30_checked box26356_7_gram31_checked

private def box26356_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_7_gram28_right.bind (run row26356Orientation.signs 5 0x75405410507450415497))).map Grid.toRows)
private def box26356_7_gram34_run0 : Option (Grid 12) := box26356_7_gram34_run0Rows.map Grid.ofRows
private theorem box26356_7_gram34_run0_eq : (box26356_7_gram28_right.bind (run row26356Orientation.signs 5 0x75405410507450415497)) = box26356_7_gram34_run0 := by decide +kernel

private theorem box26356_7_gram34_run : box26356_7_gram28_right.bind (run row26356Orientation.signs 5 0x75405410507450415497) = box26356_7_gram34_run0 :=
  box26356_7_gram34_run0_eq

def box26356_7_gram34 : Tree 12 := .close 5 0x75405410507450415497
private theorem box26356_7_gram34_checked : box26356_7_gram34.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box26356_7_gram34_run (by decide +kernel)

def box26356_7_gram28 : Tree 12 := .split 1 0x7320 4 7 (-70838004121503) box26356_7_gram29 box26356_7_gram34
private theorem box26356_7_gram28_checked : box26356_7_gram28.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box26356_7_gram28_run box26356_7_gram28_left_eq box26356_7_gram28_right_eq box26356_7_gram29_checked box26356_7_gram34_checked

def box26356_7_gram24 : Tree 12 := .split 0 0x0 0 7 (160344178163677) box26356_7_gram25 box26356_7_gram28
private theorem box26356_7_gram24_checked : box26356_7_gram24.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box26356_7_gram24_run box26356_7_gram24_left_eq box26356_7_gram24_right_eq box26356_7_gram25_checked box26356_7_gram28_checked

def box26356_7_gram4 : Tree 12 := .split 0 0x0 4 7 (-116139792878994) box26356_7_gram5 box26356_7_gram24
private theorem box26356_7_gram4_checked : box26356_7_gram4.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box26356_7_gram4_run box26356_7_gram4_left_eq box26356_7_gram4_right_eq box26356_7_gram5_checked box26356_7_gram24_checked

def box26356_7_gram0 : Tree 12 := .split 7 0xb164549350939153904352618531 0 7 (113944985933378) box26356_7_gram1 box26356_7_gram4
private theorem box26356_7_gram0_checked : box26356_7_gram0.checkToFrom row26356Orientation.signs (fun _ => false) box26356_7_start = true :=
  Tree.checkToFrom_split_eq box26356_7_gram0_run box26356_7_gram0_left_eq box26356_7_gram0_right_eq box26356_7_gram1_checked box26356_7_gram4_checked

def box26356_7 : CoherenceTree 12 := .box box26356_7_gram0

theorem box26356_7_checked : box26356_7.withAngles row26356Pattern row26356Orientation.signs row26356Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26356Pattern) (s := row26356Orientation.signs) (cuts := row26356Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box26356_7_gram0)
    box26356_7_start_eq box26356_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
