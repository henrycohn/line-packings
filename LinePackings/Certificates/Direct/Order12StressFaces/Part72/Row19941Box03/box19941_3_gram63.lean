module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.Bounds

/-! # Gram checks for row 19941 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_3_gram63_run0 : Option (Grid 12) := box19941_3_gram63_run0Rows.map Grid.ofRows
private theorem box19941_3_gram63_run0_eq : (box19941_3_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_3_gram63_run0 := by decide +kernel

private theorem box19941_3_gram63_run : box19941_3_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_3_gram63_run0 :=
  box19941_3_gram63_run0_eq

private def box19941_3_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram63_run0 0 0 4 11 (62544355963930) false).map Grid.toRows)
private def box19941_3_gram63_left : Option (Grid 12) := box19941_3_gram63_leftRows.map Grid.ofRows
private theorem box19941_3_gram63_left_eq : splitChild? row19941Orientation.signs box19941_3_gram63_run0 0 0 4 11 (62544355963930) false = box19941_3_gram63_left := by decide +kernel

private def box19941_3_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram63_run0 0 0 4 11 (62544355963930) true).map Grid.toRows)
private def box19941_3_gram63_right : Option (Grid 12) := box19941_3_gram63_rightRows.map Grid.ofRows
private theorem box19941_3_gram63_right_eq : splitChild? row19941Orientation.signs box19941_3_gram63_run0 0 0 4 11 (62544355963930) true = box19941_3_gram63_right := by decide +kernel

private def box19941_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram63_left.bind (run row19941Orientation.signs 1 0xb341))).map Grid.toRows)
private def box19941_3_gram64_run0 : Option (Grid 12) := box19941_3_gram64_run0Rows.map Grid.ofRows
private theorem box19941_3_gram64_run0_eq : (box19941_3_gram63_left.bind (run row19941Orientation.signs 1 0xb341)) = box19941_3_gram64_run0 := by decide +kernel

private theorem box19941_3_gram64_run : box19941_3_gram63_left.bind (run row19941Orientation.signs 1 0xb341) = box19941_3_gram64_run0 :=
  box19941_3_gram64_run0_eq

private def box19941_3_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram64_run0 0 0 3 11 (-140455446902960) false).map Grid.toRows)
private def box19941_3_gram64_left : Option (Grid 12) := box19941_3_gram64_leftRows.map Grid.ofRows
private theorem box19941_3_gram64_left_eq : splitChild? row19941Orientation.signs box19941_3_gram64_run0 0 0 3 11 (-140455446902960) false = box19941_3_gram64_left := by decide +kernel

private def box19941_3_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram64_run0 0 0 3 11 (-140455446902960) true).map Grid.toRows)
private def box19941_3_gram64_right : Option (Grid 12) := box19941_3_gram64_rightRows.map Grid.ofRows
private theorem box19941_3_gram64_right_eq : splitChild? row19941Orientation.signs box19941_3_gram64_run0 0 0 3 11 (-140455446902960) true = box19941_3_gram64_right := by decide +kernel

private def box19941_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram64_left.bind (run row19941Orientation.signs 16 0xb0318031b183817393b887b381b3b07343b1b341b731b1838173708187b381b3))).map Grid.toRows)
private def box19941_3_gram65_run0 : Option (Grid 12) := box19941_3_gram65_run0Rows.map Grid.ofRows
private theorem box19941_3_gram65_run0_eq : (box19941_3_gram64_left.bind (run row19941Orientation.signs 16 0xb0318031b183817393b887b381b3b07343b1b341b731b1838173708187b381b3)) = box19941_3_gram65_run0 := by decide +kernel

private theorem box19941_3_gram65_run : box19941_3_gram64_left.bind (run row19941Orientation.signs 16 0xb0318031b183817393b887b381b3b07343b1b341b731b1838173708187b381b3) = box19941_3_gram65_run0 :=
  box19941_3_gram65_run0_eq

private def box19941_3_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram65_run0 0 0 4 11 (38880622799189) false).map Grid.toRows)
private def box19941_3_gram65_left : Option (Grid 12) := box19941_3_gram65_leftRows.map Grid.ofRows
private theorem box19941_3_gram65_left_eq : splitChild? row19941Orientation.signs box19941_3_gram65_run0 0 0 4 11 (38880622799189) false = box19941_3_gram65_left := by decide +kernel

private def box19941_3_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram65_run0 0 0 4 11 (38880622799189) true).map Grid.toRows)
private def box19941_3_gram65_right : Option (Grid 12) := box19941_3_gram65_rightRows.map Grid.ofRows
private theorem box19941_3_gram65_right_eq : splitChild? row19941Orientation.signs box19941_3_gram65_run0 0 0 4 11 (38880622799189) true = box19941_3_gram65_right := by decide +kernel

private def box19941_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram65_left.bind (run row19941Orientation.signs 32 0xb08484b0849090626052923193b850b4918481b3b07354b19081b971b341b731b0318031403184b0b940b183718381739062605292319031803150b4918487b381b3b07354b143b1b341b73184b0))).map Grid.toRows)
private def box19941_3_gram66_run0 : Option (Grid 12) := box19941_3_gram66_run0Rows.map Grid.ofRows
private theorem box19941_3_gram66_run0_eq : (box19941_3_gram65_left.bind (run row19941Orientation.signs 32 0xb08484b0849090626052923193b850b4918481b3b07354b19081b971b341b731b0318031403184b0b940b183718381739062605292319031803150b4918487b381b3b07354b143b1b341b73184b0)) = box19941_3_gram66_run0 := by decide +kernel

private def box19941_3_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram66_run0.bind (run row19941Orientation.signs 7 0xb08484b0849090626052923193b8))).map Grid.toRows)
private def box19941_3_gram66_run32 : Option (Grid 12) := box19941_3_gram66_run32Rows.map Grid.ofRows
private theorem box19941_3_gram66_run32_eq : (box19941_3_gram66_run0.bind (run row19941Orientation.signs 7 0xb08484b0849090626052923193b8)) = box19941_3_gram66_run32 := by decide +kernel

private theorem box19941_3_gram66_run : box19941_3_gram65_left.bind (run row19941Orientation.signs 39 0xb08484b0849090626052923193b850b4918481b3b07354b19081b971b341b731b0318031403184b0b940b183718381739062605292319031803150b4918487b381b3b07354b143b1b341b73184b0) = box19941_3_gram66_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0xb08484b0849090626052923193b850b4918481b3b07354b19081b971b341b731b0318031403184b0b940b183718381739062605292319031803150b4918487b381b3b07354b143b1b341b73184b0 box19941_3_gram66_run0_eq (box19941_3_gram66_run32_eq)

def box19941_3_gram66 : Tree 12 := .close 39 0xb08484b0849090626052923193b850b4918481b3b07354b19081b971b341b731b0318031403184b0b940b183718381739062605292319031803150b4918487b381b3b07354b143b1b341b73184b0
private theorem box19941_3_gram66_checked : box19941_3_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram65_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram66_run (by decide +kernel)

private def box19941_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram65_right.bind (run row19941Orientation.signs 32 0x80949062605292b150b184718031403143b08490b980b94091849084b18371838173b2539062605243b150b1923190318031403184b043b074bab265918487b381b3b073b671b341b73184b043b0))).map Grid.toRows)
private def box19941_3_gram67_run0 : Option (Grid 12) := box19941_3_gram67_run0Rows.map Grid.ofRows
private theorem box19941_3_gram67_run0_eq : (box19941_3_gram65_right.bind (run row19941Orientation.signs 32 0x80949062605292b150b184718031403143b08490b980b94091849084b18371838173b2539062605243b150b1923190318031403184b043b074bab265918487b381b3b073b671b341b73184b043b0)) = box19941_3_gram67_run0 := by decide +kernel

private def box19941_3_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram67_run0.bind (run row19941Orientation.signs 7 0x80949062605292b150b184718031))).map Grid.toRows)
private def box19941_3_gram67_run32 : Option (Grid 12) := box19941_3_gram67_run32Rows.map Grid.ofRows
private theorem box19941_3_gram67_run32_eq : (box19941_3_gram67_run0.bind (run row19941Orientation.signs 7 0x80949062605292b150b184718031)) = box19941_3_gram67_run32 := by decide +kernel

private theorem box19941_3_gram67_run : box19941_3_gram65_right.bind (run row19941Orientation.signs 39 0x80949062605292b150b184718031403143b08490b980b94091849084b18371838173b2539062605243b150b1923190318031403184b043b074bab265918487b381b3b073b671b341b73184b043b0) = box19941_3_gram67_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x80949062605292b150b184718031403143b08490b980b94091849084b18371838173b2539062605243b150b1923190318031403184b043b074bab265918487b381b3b073b671b341b73184b043b0 box19941_3_gram67_run0_eq (box19941_3_gram67_run32_eq)

def box19941_3_gram67 : Tree 12 := .close 39 0x80949062605292b150b184718031403143b08490b980b94091849084b18371838173b2539062605243b150b1923190318031403184b043b074bab265918487b381b3b073b671b341b73184b043b0
private theorem box19941_3_gram67_checked : box19941_3_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram65_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram67_run (by decide +kernel)

def box19941_3_gram65 : Tree 12 := .split 16 0xb0318031b183817393b887b381b3b07343b1b341b731b1838173708187b381b3 4 11 (38880622799189) box19941_3_gram66 box19941_3_gram67
private theorem box19941_3_gram65_checked : box19941_3_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram64_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram65_run box19941_3_gram65_left_eq box19941_3_gram65_right_eq box19941_3_gram66_checked box19941_3_gram67_checked

private def box19941_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram64_right.bind (run row19941Orientation.signs 2 0x817387b3))).map Grid.toRows)
private def box19941_3_gram68_run0 : Option (Grid 12) := box19941_3_gram68_run0Rows.map Grid.ofRows
private theorem box19941_3_gram68_run0_eq : (box19941_3_gram64_right.bind (run row19941Orientation.signs 2 0x817387b3)) = box19941_3_gram68_run0 := by decide +kernel

private theorem box19941_3_gram68_run : box19941_3_gram64_right.bind (run row19941Orientation.signs 2 0x817387b3) = box19941_3_gram68_run0 :=
  box19941_3_gram68_run0_eq

private def box19941_3_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram68_run0 0 0 1 11 (86208089128671) false).map Grid.toRows)
private def box19941_3_gram68_left : Option (Grid 12) := box19941_3_gram68_leftRows.map Grid.ofRows
private theorem box19941_3_gram68_left_eq : splitChild? row19941Orientation.signs box19941_3_gram68_run0 0 0 1 11 (86208089128671) false = box19941_3_gram68_left := by decide +kernel

private def box19941_3_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram68_run0 0 0 1 11 (86208089128671) true).map Grid.toRows)
private def box19941_3_gram68_right : Option (Grid 12) := box19941_3_gram68_rightRows.map Grid.ofRows
private theorem box19941_3_gram68_right_eq : splitChild? row19941Orientation.signs box19941_3_gram68_run0 0 0 1 11 (86208089128671) true = box19941_3_gram68_right := by decide +kernel

private def box19941_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram68_left.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
private def box19941_3_gram69_run0 : Option (Grid 12) := box19941_3_gram69_run0Rows.map Grid.ofRows
private theorem box19941_3_gram69_run0_eq : (box19941_3_gram68_left.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_3_gram69_run0 := by decide +kernel

private theorem box19941_3_gram69_run : box19941_3_gram68_left.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_3_gram69_run0 :=
  box19941_3_gram69_run0_eq

private def box19941_3_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram69_run0 0 0 4 11 (38880622799189) false).map Grid.toRows)
private def box19941_3_gram69_left : Option (Grid 12) := box19941_3_gram69_leftRows.map Grid.ofRows
private theorem box19941_3_gram69_left_eq : splitChild? row19941Orientation.signs box19941_3_gram69_run0 0 0 4 11 (38880622799189) false = box19941_3_gram69_left := by decide +kernel

private def box19941_3_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram69_run0 0 0 4 11 (38880622799189) true).map Grid.toRows)
private def box19941_3_gram69_right : Option (Grid 12) := box19941_3_gram69_rightRows.map Grid.ofRows
private theorem box19941_3_gram69_right_eq : splitChild? row19941Orientation.signs box19941_3_gram69_run0 0 0 4 11 (38880622799189) true = box19941_3_gram69_right := by decide +kernel

private def box19941_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram69_left.bind (run row19941Orientation.signs 3 0xa2b5a5b4a1b4))).map Grid.toRows)
private def box19941_3_gram70_run0 : Option (Grid 12) := box19941_3_gram70_run0Rows.map Grid.ofRows
private theorem box19941_3_gram70_run0_eq : (box19941_3_gram69_left.bind (run row19941Orientation.signs 3 0xa2b5a5b4a1b4)) = box19941_3_gram70_run0 := by decide +kernel

private theorem box19941_3_gram70_run : box19941_3_gram69_left.bind (run row19941Orientation.signs 3 0xa2b5a5b4a1b4) = box19941_3_gram70_run0 :=
  box19941_3_gram70_run0_eq

private def box19941_3_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram70_run0 0 0 3 11 (-125163634598187) false).map Grid.toRows)
private def box19941_3_gram70_left : Option (Grid 12) := box19941_3_gram70_leftRows.map Grid.ofRows
private theorem box19941_3_gram70_left_eq : splitChild? row19941Orientation.signs box19941_3_gram70_run0 0 0 3 11 (-125163634598187) false = box19941_3_gram70_left := by decide +kernel

private def box19941_3_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram70_run0 0 0 3 11 (-125163634598187) true).map Grid.toRows)
private def box19941_3_gram70_right : Option (Grid 12) := box19941_3_gram70_rightRows.map Grid.ofRows
private theorem box19941_3_gram70_right_eq : splitChild? row19941Orientation.signs box19941_3_gram70_run0 0 0 3 11 (-125163634598187) true = box19941_3_gram70_right := by decide +kernel

private def box19941_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram70_left.bind (run row19941Orientation.signs 13 0xa6716120b073605270b150b171838173b073708193b887b381b3))).map Grid.toRows)
private def box19941_3_gram71_run0 : Option (Grid 12) := box19941_3_gram71_run0Rows.map Grid.ofRows
private theorem box19941_3_gram71_run0_eq : (box19941_3_gram70_left.bind (run row19941Orientation.signs 13 0xa6716120b073605270b150b171838173b073708193b887b381b3)) = box19941_3_gram71_run0 := by decide +kernel

private theorem box19941_3_gram71_run : box19941_3_gram70_left.bind (run row19941Orientation.signs 13 0xa6716120b073605270b150b171838173b073708193b887b381b3) = box19941_3_gram71_run0 :=
  box19941_3_gram71_run0_eq

private def box19941_3_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram71_run0 0 0 1 11 (74376222546300) false).map Grid.toRows)
private def box19941_3_gram71_left : Option (Grid 12) := box19941_3_gram71_leftRows.map Grid.ofRows
private theorem box19941_3_gram71_left_eq : splitChild? row19941Orientation.signs box19941_3_gram71_run0 0 0 1 11 (74376222546300) false = box19941_3_gram71_left := by decide +kernel

private def box19941_3_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram71_run0 0 0 1 11 (74376222546300) true).map Grid.toRows)
private def box19941_3_gram71_right : Option (Grid 12) := box19941_3_gram71_rightRows.map Grid.ofRows
private theorem box19941_3_gram71_right_eq : splitChild? row19941Orientation.signs box19941_3_gram71_run0 0 0 1 11 (74376222546300) true = box19941_3_gram71_right := by decide +kernel

private def box19941_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram71_left.bind (run row19941Orientation.signs 32 0xb980b93093b890b89062b94060b490626052653292319031b6806320b6a760b486949184b671a67184b064b0612060b4b652605250b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_3_gram72_run0 : Option (Grid 12) := box19941_3_gram72_run0Rows.map Grid.ofRows
private theorem box19941_3_gram72_run0_eq : (box19941_3_gram71_left.bind (run row19941Orientation.signs 32 0xb980b93093b890b89062b94060b490626052653292319031b6806320b6a760b486949184b671a67184b064b0612060b4b652605250b140b1b671b251b051b731)) = box19941_3_gram72_run0 := by decide +kernel

private theorem box19941_3_gram72_run : box19941_3_gram71_left.bind (run row19941Orientation.signs 32 0xb980b93093b890b89062b94060b490626052653292319031b6806320b6a760b486949184b671a67184b064b0612060b4b652605250b140b1b671b251b051b731) = box19941_3_gram72_run0 :=
  box19941_3_gram72_run0_eq

def box19941_3_gram72 : Tree 12 := .close 32 0xb980b93093b890b89062b94060b490626052653292319031b6806320b6a760b486949184b671a67184b064b0612060b4b652605250b140b1b671b251b051b731
private theorem box19941_3_gram72_checked : box19941_3_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram71_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram72_run (by decide +kernel)

private def box19941_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram71_right.bind (run row19941Orientation.signs 32 0x409884968694809490629231903186b084b064b0b6a760b49184b6548073a6536052653240b1a34184b064b06320b6a7a5b487b381b370b3b073605254b143b150b1b671b051b731))).map Grid.toRows)
private def box19941_3_gram73_run0 : Option (Grid 12) := box19941_3_gram73_run0Rows.map Grid.ofRows
private theorem box19941_3_gram73_run0_eq : (box19941_3_gram71_right.bind (run row19941Orientation.signs 32 0x409884968694809490629231903186b084b064b0b6a760b49184b6548073a6536052653240b1a34184b064b06320b6a7a5b487b381b370b3b073605254b143b150b1b671b051b731)) = box19941_3_gram73_run0 := by decide +kernel

private def box19941_3_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram73_run0.bind (run row19941Orientation.signs 4 0x4098849686948094))).map Grid.toRows)
private def box19941_3_gram73_run32 : Option (Grid 12) := box19941_3_gram73_run32Rows.map Grid.ofRows
private theorem box19941_3_gram73_run32_eq : (box19941_3_gram73_run0.bind (run row19941Orientation.signs 4 0x4098849686948094)) = box19941_3_gram73_run32 := by decide +kernel

private theorem box19941_3_gram73_run : box19941_3_gram71_right.bind (run row19941Orientation.signs 36 0x409884968694809490629231903186b084b064b0b6a760b49184b6548073a6536052653240b1a34184b064b06320b6a7a5b487b381b370b3b073605254b143b150b1b671b051b731) = box19941_3_gram73_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x409884968694809490629231903186b084b064b0b6a760b49184b6548073a6536052653240b1a34184b064b06320b6a7a5b487b381b370b3b073605254b143b150b1b671b051b731 box19941_3_gram73_run0_eq (box19941_3_gram73_run32_eq)

def box19941_3_gram73 : Tree 12 := .close 36 0x409884968694809490629231903186b084b064b0b6a760b49184b6548073a6536052653240b1a34184b064b06320b6a7a5b487b381b370b3b073605254b143b150b1b671b051b731
private theorem box19941_3_gram73_checked : box19941_3_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram71_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram73_run (by decide +kernel)

def box19941_3_gram71 : Tree 12 := .split 13 0xa6716120b073605270b150b171838173b073708193b887b381b3 1 11 (74376222546300) box19941_3_gram72 box19941_3_gram73
private theorem box19941_3_gram71_checked : box19941_3_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram70_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram71_run box19941_3_gram71_left_eq box19941_3_gram71_right_eq box19941_3_gram72_checked box19941_3_gram73_checked

private def box19941_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram70_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_3_gram74_run0 : Option (Grid 12) := box19941_3_gram74_run0Rows.map Grid.ofRows
private theorem box19941_3_gram74_run0_eq : (box19941_3_gram70_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_3_gram74_run0 := by decide +kernel

private theorem box19941_3_gram74_run : box19941_3_gram70_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_3_gram74_run0 :=
  box19941_3_gram74_run0_eq

private def box19941_3_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram74_run0 0 0 1 11 (74376222546300) false).map Grid.toRows)
private def box19941_3_gram74_left : Option (Grid 12) := box19941_3_gram74_leftRows.map Grid.ofRows
private theorem box19941_3_gram74_left_eq : splitChild? row19941Orientation.signs box19941_3_gram74_run0 0 0 1 11 (74376222546300) false = box19941_3_gram74_left := by decide +kernel

private def box19941_3_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram74_run0 0 0 1 11 (74376222546300) true).map Grid.toRows)
private def box19941_3_gram74_right : Option (Grid 12) := box19941_3_gram74_rightRows.map Grid.ofRows
private theorem box19941_3_gram74_right_eq : splitChild? row19941Orientation.signs box19941_3_gram74_run0 0 0 1 11 (74376222546300) true = box19941_3_gram74_right := by decide +kernel

private def box19941_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram74_left.bind (run row19941Orientation.signs 9 0xb153536253b13250b310531050b1b051b031))).map Grid.toRows)
private def box19941_3_gram75_run0 : Option (Grid 12) := box19941_3_gram75_run0Rows.map Grid.ofRows
private theorem box19941_3_gram75_run0_eq : (box19941_3_gram74_left.bind (run row19941Orientation.signs 9 0xb153536253b13250b310531050b1b051b031)) = box19941_3_gram75_run0 := by decide +kernel

private theorem box19941_3_gram75_run : box19941_3_gram74_left.bind (run row19941Orientation.signs 9 0xb153536253b13250b310531050b1b051b031) = box19941_3_gram75_run0 :=
  box19941_3_gram75_run0_eq

def box19941_3_gram75 : Tree 12 := .close 9 0xb153536253b13250b310531050b1b051b031
private theorem box19941_3_gram75_checked : box19941_3_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram74_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram75_run (by decide +kernel)

private def box19941_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram74_right.bind (run row19941Orientation.signs 32 0x31a5a365a16561b4a6b3a5b365b3b6a3a563b65353626152a632653263b0b6303210b6a721b560b4b654b25353626052a632653250b1b671a34164b0b730632061203210b6a721b5b754a2b3b073a6537453b253a2536052653270b150b143517051a34143b021306320321075ba21b5a5b4a1b4b073b25354b1b251b051b731))).map Grid.toRows)
private def box19941_3_gram76_run0 : Option (Grid 12) := box19941_3_gram76_run0Rows.map Grid.ofRows
private theorem box19941_3_gram76_run0_eq : (box19941_3_gram74_right.bind (run row19941Orientation.signs 32 0x31a5a365a16561b4a6b3a5b365b3b6a3a563b65353626152a632653263b0b6303210b6a721b560b4b654b25353626052a632653250b1b671a34164b0b730632061203210b6a721b5b754a2b3b073a6537453b253a2536052653270b150b143517051a34143b021306320321075ba21b5a5b4a1b4b073b25354b1b251b051b731)) = box19941_3_gram76_run0 := by decide +kernel

private def box19941_3_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram76_run0.bind (run row19941Orientation.signs 32 0x31a5a365a16561b4a6b3a5b365b3b6a3a563b65353626152a632653263b0b6303210b6a721b560b4b654b25353626052a632653250b1b671a34164b0b7306320))).map Grid.toRows)
private def box19941_3_gram76_run32 : Option (Grid 12) := box19941_3_gram76_run32Rows.map Grid.ofRows
private theorem box19941_3_gram76_run32_eq : (box19941_3_gram76_run0.bind (run row19941Orientation.signs 32 0x31a5a365a16561b4a6b3a5b365b3b6a3a563b65353626152a632653263b0b6303210b6a721b560b4b654b25353626052a632653250b1b671a34164b0b7306320)) = box19941_3_gram76_run32 := by decide +kernel

private theorem box19941_3_gram76_run : box19941_3_gram74_right.bind (run row19941Orientation.signs 64 0x31a5a365a16561b4a6b3a5b365b3b6a3a563b65353626152a632653263b0b6303210b6a721b560b4b654b25353626052a632653250b1b671a34164b0b730632061203210b6a721b5b754a2b3b073a6537453b253a2536052653270b150b143517051a34143b021306320321075ba21b5a5b4a1b4b073b25354b1b251b051b731) = box19941_3_gram76_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0x31a5a365a16561b4a6b3a5b365b3b6a3a563b65353626152a632653263b0b6303210b6a721b560b4b654b25353626052a632653250b1b671a34164b0b730632061203210b6a721b5b754a2b3b073a6537453b253a2536052653270b150b143517051a34143b021306320321075ba21b5a5b4a1b4b073b25354b1b251b051b731 box19941_3_gram76_run0_eq (box19941_3_gram76_run32_eq)

def box19941_3_gram76 : Tree 12 := .close 64 0x31a5a365a16561b4a6b3a5b365b3b6a3a563b65353626152a632653263b0b6303210b6a721b560b4b654b25353626052a632653250b1b671a34164b0b730632061203210b6a721b5b754a2b3b073a6537453b253a2536052653270b150b143517051a34143b021306320321075ba21b5a5b4a1b4b073b25354b1b251b051b731
private theorem box19941_3_gram76_checked : box19941_3_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram74_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram76_run (by decide +kernel)

def box19941_3_gram74 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (74376222546300) box19941_3_gram75 box19941_3_gram76
private theorem box19941_3_gram74_checked : box19941_3_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram70_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram74_run box19941_3_gram74_left_eq box19941_3_gram74_right_eq box19941_3_gram75_checked box19941_3_gram76_checked

def box19941_3_gram70 : Tree 12 := .split 3 0xa2b5a5b4a1b4 3 11 (-125163634598187) box19941_3_gram71 box19941_3_gram74
private theorem box19941_3_gram70_checked : box19941_3_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram69_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram70_run box19941_3_gram70_left_eq box19941_3_gram70_right_eq box19941_3_gram71_checked box19941_3_gram74_checked

private def box19941_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram69_right.bind (run row19941Orientation.signs 32 0xb754b073605250b174ba75b4b75474ba75b4b754b073703174ba71ba75b4b75474ba75b4b75474bab75474ba75b4b75474bab75474ba70b4b754a34175ba74bab7544351a05175ba74baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_3_gram77_run0 : Option (Grid 12) := box19941_3_gram77_run0Rows.map Grid.ofRows
private theorem box19941_3_gram77_run0_eq : (box19941_3_gram69_right.bind (run row19941Orientation.signs 32 0xb754b073605250b174ba75b4b75474ba75b4b754b073703174ba71ba75b4b75474ba75b4b75474bab75474ba75b4b75474bab75474ba70b4b754a34175ba74bab7544351a05175ba74baa5b4a1b474b154b1)) = box19941_3_gram77_run0 := by decide +kernel

private def box19941_3_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram77_run0.bind (run row19941Orientation.signs 9 0xb754b073605250b174ba75b4b75474ba75b4))).map Grid.toRows)
private def box19941_3_gram77_run32 : Option (Grid 12) := box19941_3_gram77_run32Rows.map Grid.ofRows
private theorem box19941_3_gram77_run32_eq : (box19941_3_gram77_run0.bind (run row19941Orientation.signs 9 0xb754b073605250b174ba75b4b75474ba75b4)) = box19941_3_gram77_run32 := by decide +kernel

private theorem box19941_3_gram77_run : box19941_3_gram69_right.bind (run row19941Orientation.signs 41 0xb754b073605250b174ba75b4b75474ba75b4b754b073703174ba71ba75b4b75474ba75b4b75474bab75474ba75b4b75474bab75474ba70b4b754a34175ba74bab7544351a05175ba74baa5b4a1b474b154b1) = box19941_3_gram77_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0xb754b073605250b174ba75b4b75474ba75b4b754b073703174ba71ba75b4b75474ba75b4b75474bab75474ba75b4b75474bab75474ba70b4b754a34175ba74bab7544351a05175ba74baa5b4a1b474b154b1 box19941_3_gram77_run0_eq (box19941_3_gram77_run32_eq)

private def box19941_3_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram77_run32 0 0 3 11 (-125163634598187) false).map Grid.toRows)
private def box19941_3_gram77_left : Option (Grid 12) := box19941_3_gram77_leftRows.map Grid.ofRows
private theorem box19941_3_gram77_left_eq : splitChild? row19941Orientation.signs box19941_3_gram77_run32 0 0 3 11 (-125163634598187) false = box19941_3_gram77_left := by decide +kernel

private def box19941_3_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram77_run32 0 0 3 11 (-125163634598187) true).map Grid.toRows)
private def box19941_3_gram77_right : Option (Grid 12) := box19941_3_gram77_rightRows.map Grid.ofRows
private theorem box19941_3_gram77_right_eq : splitChild? row19941Orientation.signs box19941_3_gram77_run32 0 0 3 11 (-125163634598187) true = box19941_3_gram77_right := by decide +kernel

private def box19941_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram77_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b49184976484b064b0b6806120b6a760b48694b6546532a6b164b1b051b68063706120b6a761b460b486945062a6b164b0b6806120b6a761b460b4869464b0b680a680b6a7869464b1a6806120b6a761b460b48694a6536532b67184b064b063206120a087a0b460b48173605250b140b1b6717031a8b0612074ba71bab6a7a087a8b387b381b3b073a6536532b7316320))).map Grid.toRows)
private def box19941_3_gram78_run0 : Option (Grid 12) := box19941_3_gram78_run0Rows.map Grid.ofRows
private theorem box19941_3_gram78_run0_eq : (box19941_3_gram77_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b49184976484b064b0b6806120b6a760b48694b6546532a6b164b1b051b68063706120b6a761b460b486945062a6b164b0b6806120b6a761b460b4869464b0b680a680b6a7869464b1a6806120b6a761b460b48694a6536532b67184b064b063206120a087a0b460b48173605250b140b1b6717031a8b0612074ba71bab6a7a087a8b387b381b3b073a6536532b7316320)) = box19941_3_gram78_run0 := by decide +kernel

private def box19941_3_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram78_run0.bind (run row19941Orientation.signs 32 0x8094906292719761726161b49184976484b064b0b6806120b6a760b48694b6546532a6b164b1b051b68063706120b6a761b460b486945062a6b164b0b6806120b6a761b460b4869464b0b680a680b6a7869464b1a6806120b6a761b4))).map Grid.toRows)
private def box19941_3_gram78_run32 : Option (Grid 12) := box19941_3_gram78_run32Rows.map Grid.ofRows
private theorem box19941_3_gram78_run32_eq : (box19941_3_gram78_run0.bind (run row19941Orientation.signs 32 0x8094906292719761726161b49184976484b064b0b6806120b6a760b48694b6546532a6b164b1b051b68063706120b6a761b460b486945062a6b164b0b6806120b6a761b460b4869464b0b680a680b6a7869464b1a6806120b6a761b4)) = box19941_3_gram78_run32 := by decide +kernel

private def box19941_3_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram78_run32.bind (run row19941Orientation.signs 14 0x8094906292719761726161b49184976484b064b0b6806120b6a760b4))).map Grid.toRows)
private def box19941_3_gram78_run64 : Option (Grid 12) := box19941_3_gram78_run64Rows.map Grid.ofRows
private theorem box19941_3_gram78_run64_eq : (box19941_3_gram78_run32.bind (run row19941Orientation.signs 14 0x8094906292719761726161b49184976484b064b0b6806120b6a760b4)) = box19941_3_gram78_run64 := by decide +kernel

private theorem box19941_3_gram78_run : box19941_3_gram77_left.bind (run row19941Orientation.signs 78 0x8094906292719761726161b49184976484b064b0b6806120b6a760b48694b6546532a6b164b1b051b68063706120b6a761b460b486945062a6b164b0b6806120b6a761b460b4869464b0b680a680b6a7869464b1a6806120b6a761b460b48694a6536532b67184b064b063206120a087a0b460b48173605250b140b1b6717031a8b0612074ba71bab6a7a087a8b387b381b3b073a6536532b7316320) = box19941_3_gram78_run64 :=
  run_from_eq row19941Orientation.signs 32 46 0x8094906292719761726161b49184976484b064b0b6806120b6a760b48694b6546532a6b164b1b051b68063706120b6a761b460b486945062a6b164b0b6806120b6a761b460b4869464b0b680a680b6a7869464b1a6806120b6a761b460b48694a6536532b67184b064b063206120a087a0b460b48173605250b140b1b6717031a8b0612074ba71bab6a7a087a8b387b381b3b073a6536532b7316320 box19941_3_gram78_run0_eq (run_from_eq row19941Orientation.signs 32 14 0x8094906292719761726161b49184976484b064b0b6806120b6a760b48694b6546532a6b164b1b051b68063706120b6a761b460b486945062a6b164b0b6806120b6a761b460b4869464b0b680a680b6a7869464b1a6806120b6a761b4 box19941_3_gram78_run32_eq (box19941_3_gram78_run64_eq))

def box19941_3_gram78 : Tree 12 := .close 78 0x8094906292719761726161b49184976484b064b0b6806120b6a760b48694b6546532a6b164b1b051b68063706120b6a761b460b486945062a6b164b0b6806120b6a761b460b4869464b0b680a680b6a7869464b1a6806120b6a761b460b48694a6536532b67184b064b063206120a087a0b460b48173605250b140b1b6717031a8b0612074ba71bab6a7a087a8b387b381b3b073a6536532b7316320
private theorem box19941_3_gram78_checked : box19941_3_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram77_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram78_run (by decide +kernel)

private def box19941_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram77_right.bind (run row19941Orientation.signs 32 0x10b5b16561b450b4b6a4b064b05450626532b6a164b063b061b0b640b6a761b460b4b054a6b3b6535062653264b063b0b6806370b6a760b48694a6b164b0b6806120b6a761b460b48694b073a6536052653250b140b1b671703184b064b0b7306320612071bab6a760b4b073a6536052653250b140b1b671b730632071bab6a7b073a65361526052653250b16320))).map Grid.toRows)
private def box19941_3_gram79_run0 : Option (Grid 12) := box19941_3_gram79_run0Rows.map Grid.ofRows
private theorem box19941_3_gram79_run0_eq : (box19941_3_gram77_right.bind (run row19941Orientation.signs 32 0x10b5b16561b450b4b6a4b064b05450626532b6a164b063b061b0b640b6a761b460b4b054a6b3b6535062653264b063b0b6806370b6a760b48694a6b164b0b6806120b6a761b460b48694b073a6536052653250b140b1b671703184b064b0b7306320612071bab6a760b4b073a6536052653250b140b1b671b730632071bab6a7b073a65361526052653250b16320)) = box19941_3_gram79_run0 := by decide +kernel

private def box19941_3_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram79_run0.bind (run row19941Orientation.signs 32 0x10b5b16561b450b4b6a4b064b05450626532b6a164b063b061b0b640b6a761b460b4b054a6b3b6535062653264b063b0b6806370b6a760b48694a6b164b0b6806120b6a761b460b48694b073a653))).map Grid.toRows)
private def box19941_3_gram79_run32 : Option (Grid 12) := box19941_3_gram79_run32Rows.map Grid.ofRows
private theorem box19941_3_gram79_run32_eq : (box19941_3_gram79_run0.bind (run row19941Orientation.signs 32 0x10b5b16561b450b4b6a4b064b05450626532b6a164b063b061b0b640b6a761b460b4b054a6b3b6535062653264b063b0b6806370b6a760b48694a6b164b0b6806120b6a761b460b48694b073a653)) = box19941_3_gram79_run32 := by decide +kernel

private def box19941_3_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram79_run32.bind (run row19941Orientation.signs 7 0x10b5b16561b450b4b6a4b064b054))).map Grid.toRows)
private def box19941_3_gram79_run64 : Option (Grid 12) := box19941_3_gram79_run64Rows.map Grid.ofRows
private theorem box19941_3_gram79_run64_eq : (box19941_3_gram79_run32.bind (run row19941Orientation.signs 7 0x10b5b16561b450b4b6a4b064b054)) = box19941_3_gram79_run64 := by decide +kernel

private theorem box19941_3_gram79_run : box19941_3_gram77_right.bind (run row19941Orientation.signs 71 0x10b5b16561b450b4b6a4b064b05450626532b6a164b063b061b0b640b6a761b460b4b054a6b3b6535062653264b063b0b6806370b6a760b48694a6b164b0b6806120b6a761b460b48694b073a6536052653250b140b1b671703184b064b0b7306320612071bab6a760b4b073a6536052653250b140b1b671b730632071bab6a7b073a65361526052653250b16320) = box19941_3_gram79_run64 :=
  run_from_eq row19941Orientation.signs 32 39 0x10b5b16561b450b4b6a4b064b05450626532b6a164b063b061b0b640b6a761b460b4b054a6b3b6535062653264b063b0b6806370b6a760b48694a6b164b0b6806120b6a761b460b48694b073a6536052653250b140b1b671703184b064b0b7306320612071bab6a760b4b073a6536052653250b140b1b671b730632071bab6a7b073a65361526052653250b16320 box19941_3_gram79_run0_eq (run_from_eq row19941Orientation.signs 32 7 0x10b5b16561b450b4b6a4b064b05450626532b6a164b063b061b0b640b6a761b460b4b054a6b3b6535062653264b063b0b6806370b6a760b48694a6b164b0b6806120b6a761b460b48694b073a653 box19941_3_gram79_run32_eq (box19941_3_gram79_run64_eq))

def box19941_3_gram79 : Tree 12 := .close 71 0x10b5b16561b450b4b6a4b064b05450626532b6a164b063b061b0b640b6a761b460b4b054a6b3b6535062653264b063b0b6806370b6a760b48694a6b164b0b6806120b6a761b460b48694b073a6536052653250b140b1b671703184b064b0b7306320612071bab6a760b4b073a6536052653250b140b1b671b730632071bab6a7b073a65361526052653250b16320
private theorem box19941_3_gram79_checked : box19941_3_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram77_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram79_run (by decide +kernel)

def box19941_3_gram77 : Tree 12 := .split 41 0xb754b073605250b174ba75b4b75474ba75b4b754b073703174ba71ba75b4b75474ba75b4b75474bab75474ba75b4b75474bab75474ba70b4b754a34175ba74bab7544351a05175ba74baa5b4a1b474b154b1 3 11 (-125163634598187) box19941_3_gram78 box19941_3_gram79
private theorem box19941_3_gram77_checked : box19941_3_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram69_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram77_run box19941_3_gram77_left_eq box19941_3_gram77_right_eq box19941_3_gram78_checked box19941_3_gram79_checked

def box19941_3_gram69 : Tree 12 := .split 2 0xb251b051 4 11 (38880622799189) box19941_3_gram70 box19941_3_gram77
private theorem box19941_3_gram69_checked : box19941_3_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram68_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram69_run box19941_3_gram69_left_eq box19941_3_gram69_right_eq box19941_3_gram70_checked box19941_3_gram77_checked

private def box19941_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram68_right.bind (run row19941Orientation.signs 15 0x6532632075b4605250b17430b07370814351754181b354b1b251b051b731))).map Grid.toRows)
private def box19941_3_gram80_run0 : Option (Grid 12) := box19941_3_gram80_run0Rows.map Grid.ofRows
private theorem box19941_3_gram80_run0_eq : (box19941_3_gram68_right.bind (run row19941Orientation.signs 15 0x6532632075b4605250b17430b07370814351754181b354b1b251b051b731)) = box19941_3_gram80_run0 := by decide +kernel

private theorem box19941_3_gram80_run : box19941_3_gram68_right.bind (run row19941Orientation.signs 15 0x6532632075b4605250b17430b07370814351754181b354b1b251b051b731) = box19941_3_gram80_run0 :=
  box19941_3_gram80_run0_eq

private def box19941_3_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram80_run0 0 0 4 11 (38880622799189) false).map Grid.toRows)
private def box19941_3_gram80_left : Option (Grid 12) := box19941_3_gram80_leftRows.map Grid.ofRows
private theorem box19941_3_gram80_left_eq : splitChild? row19941Orientation.signs box19941_3_gram80_run0 0 0 4 11 (38880622799189) false = box19941_3_gram80_left := by decide +kernel

private def box19941_3_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram80_run0 0 0 4 11 (38880622799189) true).map Grid.toRows)
private def box19941_3_gram80_right : Option (Grid 12) := box19941_3_gram80_rightRows.map Grid.ofRows
private theorem box19941_3_gram80_right_eq : splitChild? row19941Orientation.signs box19941_3_gram80_run0 0 0 4 11 (38880622799189) true = box19941_3_gram80_right := by decide +kernel

private def box19941_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram80_left.bind (run row19941Orientation.signs 32 0x60b49184b654b051652060b4b654506264b0652060b4b6545062b05164b06520b6a760b4b6545062a632b05164b06520632060b450626052b6a760b450b4b654b073a6326532b05164b06320b6a770b4b05474535062605260b450b4b654b073a632653264b0b6806320b6a775b470b48694b07374536052a632b67184b064b06120b6a775b470b460b450b4b073a6537453a2536532b671a34163206120b6a775b470b4a653745360524351a34174baa2b5a5b475b4a1b450b4745354b143b1))).map Grid.toRows)
private def box19941_3_gram81_run0 : Option (Grid 12) := box19941_3_gram81_run0Rows.map Grid.ofRows
private theorem box19941_3_gram81_run0_eq : (box19941_3_gram80_left.bind (run row19941Orientation.signs 32 0x60b49184b654b051652060b4b654506264b0652060b4b6545062b05164b06520b6a760b4b6545062a632b05164b06520632060b450626052b6a760b450b4b654b073a6326532b05164b06320b6a770b4b05474535062605260b450b4b654b073a632653264b0b6806320b6a775b470b48694b07374536052a632b67184b064b06120b6a775b470b460b450b4b073a6537453a2536532b671a34163206120b6a775b470b4a653745360524351a34174baa2b5a5b475b4a1b450b4745354b143b1)) = box19941_3_gram81_run0 := by decide +kernel

private def box19941_3_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram81_run0.bind (run row19941Orientation.signs 32 0x60b49184b654b051652060b4b654506264b0652060b4b6545062b05164b06520b6a760b4b6545062a632b05164b06520632060b450626052b6a760b450b4b654b073a6326532b05164b06320b6a770b4b05474535062605260b450b4b654b073a632653264b0b6806320b6a775b470b48694b07374536052a632b67184b064b0))).map Grid.toRows)
private def box19941_3_gram81_run32 : Option (Grid 12) := box19941_3_gram81_run32Rows.map Grid.ofRows
private theorem box19941_3_gram81_run32_eq : (box19941_3_gram81_run0.bind (run row19941Orientation.signs 32 0x60b49184b654b051652060b4b654506264b0652060b4b6545062b05164b06520b6a760b4b6545062a632b05164b06520632060b450626052b6a760b450b4b654b073a6326532b05164b06320b6a770b4b05474535062605260b450b4b654b073a632653264b0b6806320b6a775b470b48694b07374536052a632b67184b064b0)) = box19941_3_gram81_run32 := by decide +kernel

private def box19941_3_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram81_run32.bind (run row19941Orientation.signs 32 0x60b49184b654b051652060b4b654506264b0652060b4b6545062b05164b06520b6a760b4b6545062a632b05164b06520632060b450626052b6a760b450b4b654))).map Grid.toRows)
private def box19941_3_gram81_run64 : Option (Grid 12) := box19941_3_gram81_run64Rows.map Grid.ofRows
private theorem box19941_3_gram81_run64_eq : (box19941_3_gram81_run32.bind (run row19941Orientation.signs 32 0x60b49184b654b051652060b4b654506264b0652060b4b6545062b05164b06520b6a760b4b6545062a632b05164b06520632060b450626052b6a760b450b4b654)) = box19941_3_gram81_run64 := by decide +kernel

private theorem box19941_3_gram81_run : box19941_3_gram80_left.bind (run row19941Orientation.signs 96 0x60b49184b654b051652060b4b654506264b0652060b4b6545062b05164b06520b6a760b4b6545062a632b05164b06520632060b450626052b6a760b450b4b654b073a6326532b05164b06320b6a770b4b05474535062605260b450b4b654b073a632653264b0b6806320b6a775b470b48694b07374536052a632b67184b064b06120b6a775b470b460b450b4b073a6537453a2536532b671a34163206120b6a775b470b4a653745360524351a34174baa2b5a5b475b4a1b450b4745354b143b1) = box19941_3_gram81_run64 :=
  run_from_eq row19941Orientation.signs 32 64 0x60b49184b654b051652060b4b654506264b0652060b4b6545062b05164b06520b6a760b4b6545062a632b05164b06520632060b450626052b6a760b450b4b654b073a6326532b05164b06320b6a770b4b05474535062605260b450b4b654b073a632653264b0b6806320b6a775b470b48694b07374536052a632b67184b064b06120b6a775b470b460b450b4b073a6537453a2536532b671a34163206120b6a775b470b4a653745360524351a34174baa2b5a5b475b4a1b450b4745354b143b1 box19941_3_gram81_run0_eq (run_from_eq row19941Orientation.signs 32 32 0x60b49184b654b051652060b4b654506264b0652060b4b6545062b05164b06520b6a760b4b6545062a632b05164b06520632060b450626052b6a760b450b4b654b073a6326532b05164b06320b6a770b4b05474535062605260b450b4b654b073a632653264b0b6806320b6a775b470b48694b07374536052a632b67184b064b0 box19941_3_gram81_run32_eq (box19941_3_gram81_run64_eq))

private def box19941_3_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram81_run64 0 0 3 11 (-125163634598187) false).map Grid.toRows)
private def box19941_3_gram81_left : Option (Grid 12) := box19941_3_gram81_leftRows.map Grid.ofRows
private theorem box19941_3_gram81_left_eq : splitChild? row19941Orientation.signs box19941_3_gram81_run64 0 0 3 11 (-125163634598187) false = box19941_3_gram81_left := by decide +kernel

private def box19941_3_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram81_run64 0 0 3 11 (-125163634598187) true).map Grid.toRows)
private def box19941_3_gram81_right : Option (Grid 12) := box19941_3_gram81_rightRows.map Grid.ofRows
private theorem box19941_3_gram81_right_eq : splitChild? row19941Orientation.signs box19941_3_gram81_run64 0 0 3 11 (-125163634598187) true = box19941_3_gram81_right := by decide +kernel

private def box19941_3_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram81_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_3_gram82_run0 : Option (Grid 12) := box19941_3_gram82_run0Rows.map Grid.ofRows
private theorem box19941_3_gram82_run0_eq : (box19941_3_gram81_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_3_gram82_run0 := by decide +kernel

private theorem box19941_3_gram82_run : box19941_3_gram81_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_3_gram82_run0 :=
  box19941_3_gram82_run0_eq

def box19941_3_gram82 : Tree 12 := .close 1 0xb031
private theorem box19941_3_gram82_checked : box19941_3_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram81_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram82_run (by decide +kernel)

private def box19941_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram81_right.bind (run row19941Orientation.signs 15 0x432121b03210429621b592659564b2a3a263a6536532954164b063b0b630))).map Grid.toRows)
private def box19941_3_gram83_run0 : Option (Grid 12) := box19941_3_gram83_run0Rows.map Grid.ofRows
private theorem box19941_3_gram83_run0_eq : (box19941_3_gram81_right.bind (run row19941Orientation.signs 15 0x432121b03210429621b592659564b2a3a263a6536532954164b063b0b630)) = box19941_3_gram83_run0 := by decide +kernel

private theorem box19941_3_gram83_run : box19941_3_gram81_right.bind (run row19941Orientation.signs 15 0x432121b03210429621b592659564b2a3a263a6536532954164b063b0b630) = box19941_3_gram83_run0 :=
  box19941_3_gram83_run0_eq

def box19941_3_gram83 : Tree 12 := .close 15 0x432121b03210429621b592659564b2a3a263a6536532954164b063b0b630
private theorem box19941_3_gram83_checked : box19941_3_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram81_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram83_run (by decide +kernel)

def box19941_3_gram81 : Tree 12 := .split 96 0x60b49184b654b051652060b4b654506264b0652060b4b6545062b05164b06520b6a760b4b6545062a632b05164b06520632060b450626052b6a760b450b4b654b073a6326532b05164b06320b6a770b4b05474535062605260b450b4b654b073a632653264b0b6806320b6a775b470b48694b07374536052a632b67184b064b06120b6a775b470b460b450b4b073a6537453a2536532b671a34163206120b6a775b470b4a653745360524351a34174baa2b5a5b475b4a1b450b4745354b143b1 3 11 (-125163634598187) box19941_3_gram82 box19941_3_gram83
private theorem box19941_3_gram81_checked : box19941_3_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram80_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram81_run box19941_3_gram81_left_eq box19941_3_gram81_right_eq box19941_3_gram82_checked box19941_3_gram83_checked

private def box19941_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram80_right.bind (run row19941Orientation.signs 32 0x6053536250626052653265b15361b65163b061baa1b561b5b654b0545062653264b1b65154b6a57661b5a675637561b460b4b654653264b1b6a76375a6536152653263756532a341637575b474baa5b4a1b454b1))).map Grid.toRows)
private def box19941_3_gram84_run0 : Option (Grid 12) := box19941_3_gram84_run0Rows.map Grid.ofRows
private theorem box19941_3_gram84_run0_eq : (box19941_3_gram80_right.bind (run row19941Orientation.signs 32 0x6053536250626052653265b15361b65163b061baa1b561b5b654b0545062653264b1b65154b6a57661b5a675637561b460b4b654653264b1b6a76375a6536152653263756532a341637575b474baa5b4a1b454b1)) = box19941_3_gram84_run0 := by decide +kernel

private def box19941_3_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram84_run0.bind (run row19941Orientation.signs 10 0x6053536250626052653265b15361b65163b061ba))).map Grid.toRows)
private def box19941_3_gram84_run32 : Option (Grid 12) := box19941_3_gram84_run32Rows.map Grid.ofRows
private theorem box19941_3_gram84_run32_eq : (box19941_3_gram84_run0.bind (run row19941Orientation.signs 10 0x6053536250626052653265b15361b65163b061ba)) = box19941_3_gram84_run32 := by decide +kernel

private theorem box19941_3_gram84_run : box19941_3_gram80_right.bind (run row19941Orientation.signs 42 0x6053536250626052653265b15361b65163b061baa1b561b5b654b0545062653264b1b65154b6a57661b5a675637561b460b4b654653264b1b6a76375a6536152653263756532a341637575b474baa5b4a1b454b1) = box19941_3_gram84_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x6053536250626052653265b15361b65163b061baa1b561b5b654b0545062653264b1b65154b6a57661b5a675637561b460b4b654653264b1b6a76375a6536152653263756532a341637575b474baa5b4a1b454b1 box19941_3_gram84_run0_eq (box19941_3_gram84_run32_eq)

def box19941_3_gram84 : Tree 12 := .close 42 0x6053536250626052653265b15361b65163b061baa1b561b5b654b0545062653264b1b65154b6a57661b5a675637561b460b4b654653264b1b6a76375a6536152653263756532a341637575b474baa5b4a1b454b1
private theorem box19941_3_gram84_checked : box19941_3_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram80_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram84_run (by decide +kernel)

def box19941_3_gram80 : Tree 12 := .split 15 0x6532632075b4605250b17430b07370814351754181b354b1b251b051b731 4 11 (38880622799189) box19941_3_gram81 box19941_3_gram84
private theorem box19941_3_gram80_checked : box19941_3_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram68_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram80_run box19941_3_gram80_left_eq box19941_3_gram80_right_eq box19941_3_gram81_checked box19941_3_gram84_checked

def box19941_3_gram68 : Tree 12 := .split 2 0x817387b3 1 11 (86208089128671) box19941_3_gram69 box19941_3_gram80
private theorem box19941_3_gram68_checked : box19941_3_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram64_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram68_run box19941_3_gram68_left_eq box19941_3_gram68_right_eq box19941_3_gram69_checked box19941_3_gram80_checked

def box19941_3_gram64 : Tree 12 := .split 1 0xb341 3 11 (-140455446902960) box19941_3_gram65 box19941_3_gram68
private theorem box19941_3_gram64_checked : box19941_3_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram63_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram64_run box19941_3_gram64_left_eq box19941_3_gram64_right_eq box19941_3_gram65_checked box19941_3_gram68_checked

private def box19941_3_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram63_right.bind (run row19941Orientation.signs 32 0x3120219661b561b4b1749174653264b1b671b4719271976174bab6a7637575b471b461b4a674b174917461536152653254b1b671b4715471b74164b074bab6a7637597b475b471b491a4a974a674b174b07464b1b4715471b74174bab6a775b4a1b470b4a674b174b4715471b051b74174ba75b4b471b74174bab74174bab74174bab74174bab74174ba54b1))).map Grid.toRows)
private def box19941_3_gram85_run0 : Option (Grid 12) := box19941_3_gram85_run0Rows.map Grid.ofRows
private theorem box19941_3_gram85_run0_eq : (box19941_3_gram63_right.bind (run row19941Orientation.signs 32 0x3120219661b561b4b1749174653264b1b671b4719271976174bab6a7637575b471b461b4a674b174917461536152653254b1b671b4715471b74164b074bab6a7637597b475b471b491a4a974a674b174b07464b1b4715471b74174bab6a775b4a1b470b4a674b174b4715471b051b74174ba75b4b471b74174bab74174bab74174bab74174bab74174ba54b1)) = box19941_3_gram85_run0 := by decide +kernel

private def box19941_3_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram85_run0.bind (run row19941Orientation.signs 32 0x3120219661b561b4b1749174653264b1b671b4719271976174bab6a7637575b471b461b4a674b174917461536152653254b1b671b4715471b74164b074bab6a7637597b475b471b491a4a974))).map Grid.toRows)
private def box19941_3_gram85_run32 : Option (Grid 12) := box19941_3_gram85_run32Rows.map Grid.ofRows
private theorem box19941_3_gram85_run32_eq : (box19941_3_gram85_run0.bind (run row19941Orientation.signs 32 0x3120219661b561b4b1749174653264b1b671b4719271976174bab6a7637575b471b461b4a674b174917461536152653254b1b671b4715471b74164b074bab6a7637597b475b471b491a4a974)) = box19941_3_gram85_run32 := by decide +kernel

private def box19941_3_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram85_run32.bind (run row19941Orientation.signs 6 0x3120219661b561b4b1749174))).map Grid.toRows)
private def box19941_3_gram85_run64 : Option (Grid 12) := box19941_3_gram85_run64Rows.map Grid.ofRows
private theorem box19941_3_gram85_run64_eq : (box19941_3_gram85_run32.bind (run row19941Orientation.signs 6 0x3120219661b561b4b1749174)) = box19941_3_gram85_run64 := by decide +kernel

private theorem box19941_3_gram85_run : box19941_3_gram63_right.bind (run row19941Orientation.signs 70 0x3120219661b561b4b1749174653264b1b671b4719271976174bab6a7637575b471b461b4a674b174917461536152653254b1b671b4715471b74164b074bab6a7637597b475b471b491a4a974a674b174b07464b1b4715471b74174bab6a775b4a1b470b4a674b174b4715471b051b74174ba75b4b471b74174bab74174bab74174bab74174bab74174ba54b1) = box19941_3_gram85_run64 :=
  run_from_eq row19941Orientation.signs 32 38 0x3120219661b561b4b1749174653264b1b671b4719271976174bab6a7637575b471b461b4a674b174917461536152653254b1b671b4715471b74164b074bab6a7637597b475b471b491a4a974a674b174b07464b1b4715471b74174bab6a775b4a1b470b4a674b174b4715471b051b74174ba75b4b471b74174bab74174bab74174bab74174bab74174ba54b1 box19941_3_gram85_run0_eq (run_from_eq row19941Orientation.signs 32 6 0x3120219661b561b4b1749174653264b1b671b4719271976174bab6a7637575b471b461b4a674b174917461536152653254b1b671b4715471b74164b074bab6a7637597b475b471b491a4a974 box19941_3_gram85_run32_eq (box19941_3_gram85_run64_eq))

def box19941_3_gram85 : Tree 12 := .close 70 0x3120219661b561b4b1749174653264b1b671b4719271976174bab6a7637575b471b461b4a674b174917461536152653254b1b671b4715471b74164b074bab6a7637597b475b471b491a4a974a674b174b07464b1b4715471b74174bab6a775b4a1b470b4a674b174b4715471b051b74174ba75b4b471b74174bab74174bab74174bab74174bab74174ba54b1
private theorem box19941_3_gram85_checked : box19941_3_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram63_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram85_run (by decide +kernel)

def box19941_3_gram63 : Tree 12 := .split 1 0xb731 4 11 (62544355963930) box19941_3_gram64 box19941_3_gram85
theorem box19941_3_gram63_checked : box19941_3_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram63_run box19941_3_gram63_left_eq box19941_3_gram63_right_eq box19941_3_gram64_checked box19941_3_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
