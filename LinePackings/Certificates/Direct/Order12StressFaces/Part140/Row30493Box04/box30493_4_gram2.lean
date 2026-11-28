module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.Bounds

/-! # Gram checks for row 30493 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_4_gram2_run : box30493_4_gram1_left.bind (run row30493Orientation.signs 0 0x0) = box30493_4_gram1_left :=
  run_from_zero row30493Orientation.signs 0 box30493_4_gram1_left

private def box30493_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram1_left 0 0 2 3 (64837470614226) false).map Grid.toRows)
private def box30493_4_gram2_left : Option (Grid 12) := box30493_4_gram2_leftRows.map Grid.ofRows
private theorem box30493_4_gram2_left_eq : splitChild? row30493Orientation.signs box30493_4_gram1_left 0 0 2 3 (64837470614226) false = box30493_4_gram2_left := by decide +kernel

private def box30493_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram1_left 0 0 2 3 (64837470614226) true).map Grid.toRows)
private def box30493_4_gram2_right : Option (Grid 12) := box30493_4_gram2_rightRows.map Grid.ofRows
private theorem box30493_4_gram2_right_eq : splitChild? row30493Orientation.signs box30493_4_gram1_left 0 0 2 3 (64837470614226) true = box30493_4_gram2_right := by decide +kernel

private def box30493_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram2_left.bind (run row30493Orientation.signs 17 0x70327562763232707650215070325032327070323270703232707032327087207032))).map Grid.toRows)
private def box30493_4_gram3_run0 : Option (Grid 12) := box30493_4_gram3_run0Rows.map Grid.ofRows
private theorem box30493_4_gram3_run0_eq : (box30493_4_gram2_left.bind (run row30493Orientation.signs 17 0x70327562763232707650215070325032327070323270703232707032327087207032)) = box30493_4_gram3_run0 := by decide +kernel

private theorem box30493_4_gram3_run : box30493_4_gram2_left.bind (run row30493Orientation.signs 17 0x70327562763232707650215070325032327070323270703232707032327087207032) = box30493_4_gram3_run0 :=
  box30493_4_gram3_run0_eq

private def box30493_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram3_run0 0 0 3 5 (-130627759720622) false).map Grid.toRows)
private def box30493_4_gram3_left : Option (Grid 12) := box30493_4_gram3_leftRows.map Grid.ofRows
private theorem box30493_4_gram3_left_eq : splitChild? row30493Orientation.signs box30493_4_gram3_run0 0 0 3 5 (-130627759720622) false = box30493_4_gram3_left := by decide +kernel

private def box30493_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram3_run0 0 0 3 5 (-130627759720622) true).map Grid.toRows)
private def box30493_4_gram3_right : Option (Grid 12) := box30493_4_gram3_rightRows.map Grid.ofRows
private theorem box30493_4_gram3_right_eq : splitChild? row30493Orientation.signs box30493_4_gram3_run0 0 0 3 5 (-130627759720622) true = box30493_4_gram3_right := by decide +kernel

private def box30493_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram3_left.bind (run row30493Orientation.signs 32 0xb5a3a583a3b1b560b360b160a3b8b375b175b075607276325371506163517531b860b560b36086507650615071203120b07580738753215360528732503253717531327071203120))).map Grid.toRows)
private def box30493_4_gram4_run0 : Option (Grid 12) := box30493_4_gram4_run0Rows.map Grid.ofRows
private theorem box30493_4_gram4_run0_eq : (box30493_4_gram3_left.bind (run row30493Orientation.signs 32 0xb5a3a583a3b1b560b360b160a3b8b375b175b075607276325371506163517531b860b560b36086507650615071203120b07580738753215360528732503253717531327071203120)) = box30493_4_gram4_run0 := by decide +kernel

private def box30493_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram4_run0.bind (run row30493Orientation.signs 4 0xb5a3a583a3b1b560))).map Grid.toRows)
private def box30493_4_gram4_run32 : Option (Grid 12) := box30493_4_gram4_run32Rows.map Grid.ofRows
private theorem box30493_4_gram4_run32_eq : (box30493_4_gram4_run0.bind (run row30493Orientation.signs 4 0xb5a3a583a3b1b560)) = box30493_4_gram4_run32 := by decide +kernel

private theorem box30493_4_gram4_run : box30493_4_gram3_left.bind (run row30493Orientation.signs 36 0xb5a3a583a3b1b560b360b160a3b8b375b175b075607276325371506163517531b860b560b36086507650615071203120b07580738753215360528732503253717531327071203120) = box30493_4_gram4_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0xb5a3a583a3b1b560b360b160a3b8b375b175b075607276325371506163517531b860b560b36086507650615071203120b07580738753215360528732503253717531327071203120 box30493_4_gram4_run0_eq (box30493_4_gram4_run32_eq)

def box30493_4_gram4 : Tree 12 := .close 36 0xb5a3a583a3b1b560b360b160a3b8b375b175b075607276325371506163517531b860b560b36086507650615071203120b07580738753215360528732503253717531327071203120
private theorem box30493_4_gram4_checked : box30493_4_gram4.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram4_run (by decide +kernel)

private def box30493_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram3_right.bind (run row30493Orientation.signs 32 0xb860b560865071203120a3b8b375b07580736052873275323270b860b56086507650b075703250323270b56070323270b0758073703232708253b362635260528732703250323270))).map Grid.toRows)
private def box30493_4_gram5_run0 : Option (Grid 12) := box30493_4_gram5_run0Rows.map Grid.ofRows
private theorem box30493_4_gram5_run0_eq : (box30493_4_gram3_right.bind (run row30493Orientation.signs 32 0xb860b560865071203120a3b8b375b07580736052873275323270b860b56086507650b075703250323270b56070323270b0758073703232708253b362635260528732703250323270)) = box30493_4_gram5_run0 := by decide +kernel

private def box30493_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram5_run0.bind (run row30493Orientation.signs 4 0xb860b56086507120))).map Grid.toRows)
private def box30493_4_gram5_run32 : Option (Grid 12) := box30493_4_gram5_run32Rows.map Grid.ofRows
private theorem box30493_4_gram5_run32_eq : (box30493_4_gram5_run0.bind (run row30493Orientation.signs 4 0xb860b56086507120)) = box30493_4_gram5_run32 := by decide +kernel

private theorem box30493_4_gram5_run : box30493_4_gram3_right.bind (run row30493Orientation.signs 36 0xb860b560865071203120a3b8b375b07580736052873275323270b860b56086507650b075703250323270b56070323270b0758073703232708253b362635260528732703250323270) = box30493_4_gram5_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0xb860b560865071203120a3b8b375b07580736052873275323270b860b56086507650b075703250323270b56070323270b0758073703232708253b362635260528732703250323270 box30493_4_gram5_run0_eq (box30493_4_gram5_run32_eq)

private def box30493_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram5_run32 0 0 3 5 (-121198880510583) false).map Grid.toRows)
private def box30493_4_gram5_left : Option (Grid 12) := box30493_4_gram5_leftRows.map Grid.ofRows
private theorem box30493_4_gram5_left_eq : splitChild? row30493Orientation.signs box30493_4_gram5_run32 0 0 3 5 (-121198880510583) false = box30493_4_gram5_left := by decide +kernel

private def box30493_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram5_run32 0 0 3 5 (-121198880510583) true).map Grid.toRows)
private def box30493_4_gram5_right : Option (Grid 12) := box30493_4_gram5_rightRows.map Grid.ofRows
private theorem box30493_4_gram5_right_eq : splitChild? row30493Orientation.signs box30493_4_gram5_run32 0 0 3 5 (-121198880510583) true = box30493_4_gram5_right := by decide +kernel

private def box30493_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram5_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a38298329132b1609286a185b3753175b075a5b3a2b3a2539832b56081608650b230a3b89286b375b275b075a5b3807387538653825363526052983275325032))).map Grid.toRows)
private def box30493_4_gram6_run0 : Option (Grid 12) := box30493_4_gram6_run0Rows.map Grid.ofRows
private theorem box30493_4_gram6_run0_eq : (box30493_4_gram5_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a38298329132b1609286a185b3753175b075a5b3a2b3a2539832b56081608650b230a3b89286b375b275b075a5b3807387538653825363526052983275325032)) = box30493_4_gram6_run0 := by decide +kernel

private def box30493_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram6_run0.bind (run row30493Orientation.signs 4 0xa194a1b3b1a3a982))).map Grid.toRows)
private def box30493_4_gram6_run32 : Option (Grid 12) := box30493_4_gram6_run32Rows.map Grid.ofRows
private theorem box30493_4_gram6_run32_eq : (box30493_4_gram6_run0.bind (run row30493Orientation.signs 4 0xa194a1b3b1a3a982)) = box30493_4_gram6_run32 := by decide +kernel

private theorem box30493_4_gram6_run : box30493_4_gram5_left.bind (run row30493Orientation.signs 36 0xa194a1b3b1a3a982a38298329132b1609286a185b3753175b075a5b3a2b3a2539832b56081608650b230a3b89286b375b275b075a5b3807387538653825363526052983275325032) = box30493_4_gram6_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0xa194a1b3b1a3a982a38298329132b1609286a185b3753175b075a5b3a2b3a2539832b56081608650b230a3b89286b375b275b075a5b3807387538653825363526052983275325032 box30493_4_gram6_run0_eq (box30493_4_gram6_run32_eq)

def box30493_4_gram6 : Tree 12 := .close 36 0xa194a1b3b1a3a982a38298329132b1609286a185b3753175b075a5b3a2b3a2539832b56081608650b230a3b89286b375b275b075a5b3807387538653825363526052983275325032
private theorem box30493_4_gram6_checked : box30493_4_gram6.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram6_run (by decide +kernel)

private def box30493_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram5_right.bind (run row30493Orientation.signs 30 0x821081baa185a5b380738732b860b560b16081608650a3b8b896b975b3756175b0758173807398639563875386538253635260529832953275325032))).map Grid.toRows)
private def box30493_4_gram7_run0 : Option (Grid 12) := box30493_4_gram7_run0Rows.map Grid.ofRows
private theorem box30493_4_gram7_run0_eq : (box30493_4_gram5_right.bind (run row30493Orientation.signs 30 0x821081baa185a5b380738732b860b560b16081608650a3b8b896b975b3756175b0758173807398639563875386538253635260529832953275325032)) = box30493_4_gram7_run0 := by decide +kernel

private theorem box30493_4_gram7_run : box30493_4_gram5_right.bind (run row30493Orientation.signs 30 0x821081baa185a5b380738732b860b560b16081608650a3b8b896b975b3756175b0758173807398639563875386538253635260529832953275325032) = box30493_4_gram7_run0 :=
  box30493_4_gram7_run0_eq

def box30493_4_gram7 : Tree 12 := .close 30 0x821081baa185a5b380738732b860b560b16081608650a3b8b896b975b3756175b0758173807398639563875386538253635260529832953275325032
private theorem box30493_4_gram7_checked : box30493_4_gram7.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram7_run (by decide +kernel)

def box30493_4_gram5 : Tree 12 := .split 36 0xb860b560865071203120a3b8b375b07580736052873275323270b860b56086507650b075703250323270b56070323270b0758073703232708253b362635260528732703250323270 3 5 (-121198880510583) box30493_4_gram6 box30493_4_gram7
private theorem box30493_4_gram5_checked : box30493_4_gram5.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram5_run box30493_4_gram5_left_eq box30493_4_gram5_right_eq box30493_4_gram6_checked box30493_4_gram7_checked

def box30493_4_gram3 : Tree 12 := .split 17 0x70327562763232707650215070325032327070323270703232707032327087207032 3 5 (-130627759720622) box30493_4_gram4 box30493_4_gram5
private theorem box30493_4_gram3_checked : box30493_4_gram3.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram3_run box30493_4_gram3_left_eq box30493_4_gram3_right_eq box30493_4_gram4_checked box30493_4_gram5_checked

private def box30493_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram2_right.bind (run row30493Orientation.signs 2 0x31202153))).map Grid.toRows)
private def box30493_4_gram8_run0 : Option (Grid 12) := box30493_4_gram8_run0Rows.map Grid.ofRows
private theorem box30493_4_gram8_run0_eq : (box30493_4_gram2_right.bind (run row30493Orientation.signs 2 0x31202153)) = box30493_4_gram8_run0 := by decide +kernel

private theorem box30493_4_gram8_run : box30493_4_gram2_right.bind (run row30493Orientation.signs 2 0x31202153) = box30493_4_gram8_run0 :=
  box30493_4_gram8_run0_eq

private def box30493_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram8_run0 0 0 3 5 (-142124448008057) false).map Grid.toRows)
private def box30493_4_gram8_left : Option (Grid 12) := box30493_4_gram8_leftRows.map Grid.ofRows
private theorem box30493_4_gram8_left_eq : splitChild? row30493Orientation.signs box30493_4_gram8_run0 0 0 3 5 (-142124448008057) false = box30493_4_gram8_left := by decide +kernel

private def box30493_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram8_run0 0 0 3 5 (-142124448008057) true).map Grid.toRows)
private def box30493_4_gram8_right : Option (Grid 12) := box30493_4_gram8_rightRows.map Grid.ofRows
private theorem box30493_4_gram8_right_eq : splitChild? row30493Orientation.signs box30493_4_gram8_run0 0 0 3 5 (-142124448008057) true = box30493_4_gram8_right := by decide +kernel

private def box30493_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram8_left.bind (run row30493Orientation.signs 1 0x5032))).map Grid.toRows)
private def box30493_4_gram9_run0 : Option (Grid 12) := box30493_4_gram9_run0Rows.map Grid.ofRows
private theorem box30493_4_gram9_run0_eq : (box30493_4_gram8_left.bind (run row30493Orientation.signs 1 0x5032)) = box30493_4_gram9_run0 := by decide +kernel

private theorem box30493_4_gram9_run : box30493_4_gram8_left.bind (run row30493Orientation.signs 1 0x5032) = box30493_4_gram9_run0 :=
  box30493_4_gram9_run0_eq

def box30493_4_gram9 : Tree 12 := .close 1 0x5032
private theorem box30493_4_gram9_checked : box30493_4_gram9.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram9_run (by decide +kernel)

private def box30493_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram8_right.bind (run row30493Orientation.signs 1 0x7153))).map Grid.toRows)
private def box30493_4_gram10_run0 : Option (Grid 12) := box30493_4_gram10_run0Rows.map Grid.ofRows
private theorem box30493_4_gram10_run0_eq : (box30493_4_gram8_right.bind (run row30493Orientation.signs 1 0x7153)) = box30493_4_gram10_run0 := by decide +kernel

private theorem box30493_4_gram10_run : box30493_4_gram8_right.bind (run row30493Orientation.signs 1 0x7153) = box30493_4_gram10_run0 :=
  box30493_4_gram10_run0_eq

private def box30493_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram10_run0 0 0 2 3 (88303735957384) false).map Grid.toRows)
private def box30493_4_gram10_left : Option (Grid 12) := box30493_4_gram10_leftRows.map Grid.ofRows
private theorem box30493_4_gram10_left_eq : splitChild? row30493Orientation.signs box30493_4_gram10_run0 0 0 2 3 (88303735957384) false = box30493_4_gram10_left := by decide +kernel

private def box30493_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram10_run0 0 0 2 3 (88303735957384) true).map Grid.toRows)
private def box30493_4_gram10_right : Option (Grid 12) := box30493_4_gram10_rightRows.map Grid.ofRows
private theorem box30493_4_gram10_right_eq : splitChild? row30493Orientation.signs box30493_4_gram10_run0 0 0 2 3 (88303735957384) true = box30493_4_gram10_right := by decide +kernel

private def box30493_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram10_left.bind (run row30493Orientation.signs 4 0x7120879298327032))).map Grid.toRows)
private def box30493_4_gram11_run0 : Option (Grid 12) := box30493_4_gram11_run0Rows.map Grid.ofRows
private theorem box30493_4_gram11_run0_eq : (box30493_4_gram10_left.bind (run row30493Orientation.signs 4 0x7120879298327032)) = box30493_4_gram11_run0 := by decide +kernel

private theorem box30493_4_gram11_run : box30493_4_gram10_left.bind (run row30493Orientation.signs 4 0x7120879298327032) = box30493_4_gram11_run0 :=
  box30493_4_gram11_run0_eq

private def box30493_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram11_run0 0 0 3 5 (-126947224654301) false).map Grid.toRows)
private def box30493_4_gram11_left : Option (Grid 12) := box30493_4_gram11_leftRows.map Grid.ofRows
private theorem box30493_4_gram11_left_eq : splitChild? row30493Orientation.signs box30493_4_gram11_run0 0 0 3 5 (-126947224654301) false = box30493_4_gram11_left := by decide +kernel

private def box30493_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram11_run0 0 0 3 5 (-126947224654301) true).map Grid.toRows)
private def box30493_4_gram11_right : Option (Grid 12) := box30493_4_gram11_rightRows.map Grid.ofRows
private theorem box30493_4_gram11_right_eq : splitChild? row30493Orientation.signs box30493_4_gram11_run0 0 0 3 5 (-126947224654301) true = box30493_4_gram11_right := by decide +kernel

private def box30493_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram11_left.bind (run row30493Orientation.signs 32 0x81ba80baa1b8b075b1a48154a061a6b0b8a0a6805480b860b560b16084bab0a8b475b0757453b061a0415480b860b560745084ba43854085b475b075b1a4a184b0615480745084ba74b54085b475b1a4a18474315480b860b560b160b450745084ba4085b0754382547174314231b860b560b4507430421084ba4085b07543924382547174314231b860b56081608650b450712042104085b075807343826052873270325032547175317431421084bab860b5608650b45071203120b07532658073439260528732703250325471635175317431423140317421b560712031204210b075326543926052703250325061635175314231403131204310326554934392615263514231312087537153215395327531))).map Grid.toRows)
private def box30493_4_gram12_run0 : Option (Grid 12) := box30493_4_gram12_run0Rows.map Grid.ofRows
private theorem box30493_4_gram12_run0_eq : (box30493_4_gram11_left.bind (run row30493Orientation.signs 32 0x81ba80baa1b8b075b1a48154a061a6b0b8a0a6805480b860b560b16084bab0a8b475b0757453b061a0415480b860b560745084ba43854085b475b075b1a4a184b0615480745084ba74b54085b475b1a4a18474315480b860b560b160b450745084ba4085b0754382547174314231b860b560b4507430421084ba4085b07543924382547174314231b860b56081608650b450712042104085b075807343826052873270325032547175317431421084bab860b5608650b45071203120b07532658073439260528732703250325471635175317431423140317421b560712031204210b075326543926052703250325061635175314231403131204310326554934392615263514231312087537153215395327531)) = box30493_4_gram12_run0 := by decide +kernel

private def box30493_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram12_run0.bind (run row30493Orientation.signs 32 0x81ba80baa1b8b075b1a48154a061a6b0b8a0a6805480b860b560b16084bab0a8b475b0757453b061a0415480b860b560745084ba43854085b475b075b1a4a184b0615480745084ba74b54085b475b1a4a18474315480b860b560b160b450745084ba4085b0754382547174314231b860b560b4507430421084ba4085b07543924382547174314231b860b56081608650b450712042104085b075807343826052873270325032547175317431421084bab860b5608650b45071203120b07532658073439260528732703250325471635175317431))).map Grid.toRows)
private def box30493_4_gram12_run32 : Option (Grid 12) := box30493_4_gram12_run32Rows.map Grid.ofRows
private theorem box30493_4_gram12_run32_eq : (box30493_4_gram12_run0.bind (run row30493Orientation.signs 32 0x81ba80baa1b8b075b1a48154a061a6b0b8a0a6805480b860b560b16084bab0a8b475b0757453b061a0415480b860b560745084ba43854085b475b075b1a4a184b0615480745084ba74b54085b475b1a4a18474315480b860b560b160b450745084ba4085b0754382547174314231b860b560b4507430421084ba4085b07543924382547174314231b860b56081608650b450712042104085b075807343826052873270325032547175317431421084bab860b5608650b45071203120b07532658073439260528732703250325471635175317431)) = box30493_4_gram12_run32 := by decide +kernel

private def box30493_4_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram12_run32.bind (run row30493Orientation.signs 32 0x81ba80baa1b8b075b1a48154a061a6b0b8a0a6805480b860b560b16084bab0a8b475b0757453b061a0415480b860b560745084ba43854085b475b075b1a4a184b0615480745084ba74b54085b475b1a4a18474315480b860b560b160b450745084ba4085b0754382547174314231b860b560b4507430421084ba4085b07543924382547174314231b860b56081608650b4507120))).map Grid.toRows)
private def box30493_4_gram12_run64 : Option (Grid 12) := box30493_4_gram12_run64Rows.map Grid.ofRows
private theorem box30493_4_gram12_run64_eq : (box30493_4_gram12_run32.bind (run row30493Orientation.signs 32 0x81ba80baa1b8b075b1a48154a061a6b0b8a0a6805480b860b560b16084bab0a8b475b0757453b061a0415480b860b560745084ba43854085b475b075b1a4a184b0615480745084ba74b54085b475b1a4a18474315480b860b560b160b450745084ba4085b0754382547174314231b860b560b4507430421084ba4085b07543924382547174314231b860b56081608650b4507120)) = box30493_4_gram12_run64 := by decide +kernel

private def box30493_4_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram12_run64.bind (run row30493Orientation.signs 32 0x81ba80baa1b8b075b1a48154a061a6b0b8a0a6805480b860b560b16084bab0a8b475b0757453b061a0415480b860b560745084ba43854085b475b075b1a4a184b0615480745084ba74b54085b475b1a4a1847431))).map Grid.toRows)
private def box30493_4_gram12_run96 : Option (Grid 12) := box30493_4_gram12_run96Rows.map Grid.ofRows
private theorem box30493_4_gram12_run96_eq : (box30493_4_gram12_run64.bind (run row30493Orientation.signs 32 0x81ba80baa1b8b075b1a48154a061a6b0b8a0a6805480b860b560b16084bab0a8b475b0757453b061a0415480b860b560745084ba43854085b475b075b1a4a184b0615480745084ba74b54085b475b1a4a1847431)) = box30493_4_gram12_run96 := by decide +kernel

private def box30493_4_gram12_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram12_run96.bind (run row30493Orientation.signs 10 0x81ba80baa1b8b075b1a48154a061a6b0b8a0a680))).map Grid.toRows)
private def box30493_4_gram12_run128 : Option (Grid 12) := box30493_4_gram12_run128Rows.map Grid.ofRows
private theorem box30493_4_gram12_run128_eq : (box30493_4_gram12_run96.bind (run row30493Orientation.signs 10 0x81ba80baa1b8b075b1a48154a061a6b0b8a0a680)) = box30493_4_gram12_run128 := by decide +kernel

private theorem box30493_4_gram12_run : box30493_4_gram11_left.bind (run row30493Orientation.signs 138 0x81ba80baa1b8b075b1a48154a061a6b0b8a0a6805480b860b560b16084bab0a8b475b0757453b061a0415480b860b560745084ba43854085b475b075b1a4a184b0615480745084ba74b54085b475b1a4a18474315480b860b560b160b450745084ba4085b0754382547174314231b860b560b4507430421084ba4085b07543924382547174314231b860b56081608650b450712042104085b075807343826052873270325032547175317431421084bab860b5608650b45071203120b07532658073439260528732703250325471635175317431423140317421b560712031204210b075326543926052703250325061635175314231403131204310326554934392615263514231312087537153215395327531) = box30493_4_gram12_run128 :=
  run_from_eq row30493Orientation.signs 32 106 0x81ba80baa1b8b075b1a48154a061a6b0b8a0a6805480b860b560b16084bab0a8b475b0757453b061a0415480b860b560745084ba43854085b475b075b1a4a184b0615480745084ba74b54085b475b1a4a18474315480b860b560b160b450745084ba4085b0754382547174314231b860b560b4507430421084ba4085b07543924382547174314231b860b56081608650b450712042104085b075807343826052873270325032547175317431421084bab860b5608650b45071203120b07532658073439260528732703250325471635175317431423140317421b560712031204210b075326543926052703250325061635175314231403131204310326554934392615263514231312087537153215395327531 box30493_4_gram12_run0_eq (run_from_eq row30493Orientation.signs 32 74 0x81ba80baa1b8b075b1a48154a061a6b0b8a0a6805480b860b560b16084bab0a8b475b0757453b061a0415480b860b560745084ba43854085b475b075b1a4a184b0615480745084ba74b54085b475b1a4a18474315480b860b560b160b450745084ba4085b0754382547174314231b860b560b4507430421084ba4085b07543924382547174314231b860b56081608650b450712042104085b075807343826052873270325032547175317431421084bab860b5608650b45071203120b07532658073439260528732703250325471635175317431 box30493_4_gram12_run32_eq (run_from_eq row30493Orientation.signs 32 42 0x81ba80baa1b8b075b1a48154a061a6b0b8a0a6805480b860b560b16084bab0a8b475b0757453b061a0415480b860b560745084ba43854085b475b075b1a4a184b0615480745084ba74b54085b475b1a4a18474315480b860b560b160b450745084ba4085b0754382547174314231b860b560b4507430421084ba4085b07543924382547174314231b860b56081608650b4507120 box30493_4_gram12_run64_eq (run_from_eq row30493Orientation.signs 32 10 0x81ba80baa1b8b075b1a48154a061a6b0b8a0a6805480b860b560b16084bab0a8b475b0757453b061a0415480b860b560745084ba43854085b475b075b1a4a184b0615480745084ba74b54085b475b1a4a1847431 box30493_4_gram12_run96_eq (box30493_4_gram12_run128_eq))))

private def box30493_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram12_run128 0 0 2 3 (74833353660026) false).map Grid.toRows)
private def box30493_4_gram12_left : Option (Grid 12) := box30493_4_gram12_leftRows.map Grid.ofRows
private theorem box30493_4_gram12_left_eq : splitChild? row30493Orientation.signs box30493_4_gram12_run128 0 0 2 3 (74833353660026) false = box30493_4_gram12_left := by decide +kernel

private def box30493_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram12_run128 0 0 2 3 (74833353660026) true).map Grid.toRows)
private def box30493_4_gram12_right : Option (Grid 12) := box30493_4_gram12_rightRows.map Grid.ofRows
private theorem box30493_4_gram12_right_eq : splitChild? row30493Orientation.signs box30493_4_gram12_run128 0 0 2 3 (74833353660026) true = box30493_4_gram12_right := by decide +kernel

private def box30493_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram12_left.bind (run row30493Orientation.signs 1 0x8210))).map Grid.toRows)
private def box30493_4_gram13_run0 : Option (Grid 12) := box30493_4_gram13_run0Rows.map Grid.ofRows
private theorem box30493_4_gram13_run0_eq : (box30493_4_gram12_left.bind (run row30493Orientation.signs 1 0x8210)) = box30493_4_gram13_run0 := by decide +kernel

private theorem box30493_4_gram13_run : box30493_4_gram12_left.bind (run row30493Orientation.signs 1 0x8210) = box30493_4_gram13_run0 :=
  box30493_4_gram13_run0_eq

def box30493_4_gram13 : Tree 12 := .close 1 0x8210
private theorem box30493_4_gram13_checked : box30493_4_gram13.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram13_run (by decide +kernel)

private def box30493_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram12_right.bind (run row30493Orientation.signs 1 0x8210))).map Grid.toRows)
private def box30493_4_gram14_run0 : Option (Grid 12) := box30493_4_gram14_run0Rows.map Grid.ofRows
private theorem box30493_4_gram14_run0_eq : (box30493_4_gram12_right.bind (run row30493Orientation.signs 1 0x8210)) = box30493_4_gram14_run0 := by decide +kernel

private theorem box30493_4_gram14_run : box30493_4_gram12_right.bind (run row30493Orientation.signs 1 0x8210) = box30493_4_gram14_run0 :=
  box30493_4_gram14_run0_eq

def box30493_4_gram14 : Tree 12 := .close 1 0x8210
private theorem box30493_4_gram14_checked : box30493_4_gram14.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram14_run (by decide +kernel)

def box30493_4_gram12 : Tree 12 := .split 138 0x81ba80baa1b8b075b1a48154a061a6b0b8a0a6805480b860b560b16084bab0a8b475b0757453b061a0415480b860b560745084ba43854085b475b075b1a4a184b0615480745084ba74b54085b475b1a4a18474315480b860b560b160b450745084ba4085b0754382547174314231b860b560b4507430421084ba4085b07543924382547174314231b860b56081608650b450712042104085b075807343826052873270325032547175317431421084bab860b5608650b45071203120b07532658073439260528732703250325471635175317431423140317421b560712031204210b075326543926052703250325061635175314231403131204310326554934392615263514231312087537153215395327531 2 3 (74833353660026) box30493_4_gram13 box30493_4_gram14
private theorem box30493_4_gram12_checked : box30493_4_gram12.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram12_run box30493_4_gram12_left_eq box30493_4_gram12_right_eq box30493_4_gram13_checked box30493_4_gram14_checked

private theorem box30493_4_gram15_run : box30493_4_gram11_right.bind (run row30493Orientation.signs 0 0x0) = box30493_4_gram11_right :=
  run_from_zero row30493Orientation.signs 0 box30493_4_gram11_right

private def box30493_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram11_right 0 0 2 3 (76570603285805) false).map Grid.toRows)
private def box30493_4_gram15_left : Option (Grid 12) := box30493_4_gram15_leftRows.map Grid.ofRows
private theorem box30493_4_gram15_left_eq : splitChild? row30493Orientation.signs box30493_4_gram11_right 0 0 2 3 (76570603285805) false = box30493_4_gram15_left := by decide +kernel

private def box30493_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram11_right 0 0 2 3 (76570603285805) true).map Grid.toRows)
private def box30493_4_gram15_right : Option (Grid 12) := box30493_4_gram15_rightRows.map Grid.ofRows
private theorem box30493_4_gram15_right_eq : splitChild? row30493Orientation.signs box30493_4_gram11_right 0 0 2 3 (76570603285805) true = box30493_4_gram15_right := by decide +kernel

private def box30493_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram15_left.bind (run row30493Orientation.signs 4 0xb360b07570325032))).map Grid.toRows)
private def box30493_4_gram16_run0 : Option (Grid 12) := box30493_4_gram16_run0Rows.map Grid.ofRows
private theorem box30493_4_gram16_run0_eq : (box30493_4_gram15_left.bind (run row30493Orientation.signs 4 0xb360b07570325032)) = box30493_4_gram16_run0 := by decide +kernel

private theorem box30493_4_gram16_run : box30493_4_gram15_left.bind (run row30493Orientation.signs 4 0xb360b07570325032) = box30493_4_gram16_run0 :=
  box30493_4_gram16_run0_eq

private def box30493_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram16_run0 0 0 3 5 (-119358612977423) false).map Grid.toRows)
private def box30493_4_gram16_left : Option (Grid 12) := box30493_4_gram16_leftRows.map Grid.ofRows
private theorem box30493_4_gram16_left_eq : splitChild? row30493Orientation.signs box30493_4_gram16_run0 0 0 3 5 (-119358612977423) false = box30493_4_gram16_left := by decide +kernel

private def box30493_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram16_run0 0 0 3 5 (-119358612977423) true).map Grid.toRows)
private def box30493_4_gram16_right : Option (Grid 12) := box30493_4_gram16_rightRows.map Grid.ofRows
private theorem box30493_4_gram16_right_eq : splitChild? row30493Orientation.signs box30493_4_gram16_run0 0 0 3 5 (-119358612977423) true = box30493_4_gram16_right := by decide +kernel

private def box30493_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram16_left.bind (run row30493Orientation.signs 8 0x75627650875321537632953250326351))).map Grid.toRows)
private def box30493_4_gram17_run0 : Option (Grid 12) := box30493_4_gram17_run0Rows.map Grid.ofRows
private theorem box30493_4_gram17_run0_eq : (box30493_4_gram16_left.bind (run row30493Orientation.signs 8 0x75627650875321537632953250326351)) = box30493_4_gram17_run0 := by decide +kernel

private theorem box30493_4_gram17_run : box30493_4_gram16_left.bind (run row30493Orientation.signs 8 0x75627650875321537632953250326351) = box30493_4_gram17_run0 :=
  box30493_4_gram17_run0_eq

private def box30493_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram17_run0 0 0 2 3 (70704036950015) false).map Grid.toRows)
private def box30493_4_gram17_left : Option (Grid 12) := box30493_4_gram17_leftRows.map Grid.ofRows
private theorem box30493_4_gram17_left_eq : splitChild? row30493Orientation.signs box30493_4_gram17_run0 0 0 2 3 (70704036950015) false = box30493_4_gram17_left := by decide +kernel

private def box30493_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram17_run0 0 0 2 3 (70704036950015) true).map Grid.toRows)
private def box30493_4_gram17_right : Option (Grid 12) := box30493_4_gram17_rightRows.map Grid.ofRows
private theorem box30493_4_gram17_right_eq : splitChild? row30493Orientation.signs box30493_4_gram17_run0 0 0 2 3 (70704036950015) true = box30493_4_gram17_right := by decide +kernel

private def box30493_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram17_left.bind (run row30493Orientation.signs 32 0x984343924382984298324280421084ba42989286b48084bab496b075b9539853b860b56086506410b375b075807395638753825363526052753270325032423140313120))).map Grid.toRows)
private def box30493_4_gram18_run0 : Option (Grid 12) := box30493_4_gram18_run0Rows.map Grid.ofRows
private theorem box30493_4_gram18_run0_eq : (box30493_4_gram17_left.bind (run row30493Orientation.signs 32 0x984343924382984298324280421084ba42989286b48084bab496b075b9539853b860b56086506410b375b075807395638753825363526052753270325032423140313120)) = box30493_4_gram18_run0 := by decide +kernel

private def box30493_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram18_run0.bind (run row30493Orientation.signs 2 0x98434392))).map Grid.toRows)
private def box30493_4_gram18_run32 : Option (Grid 12) := box30493_4_gram18_run32Rows.map Grid.ofRows
private theorem box30493_4_gram18_run32_eq : (box30493_4_gram18_run0.bind (run row30493Orientation.signs 2 0x98434392)) = box30493_4_gram18_run32 := by decide +kernel

private theorem box30493_4_gram18_run : box30493_4_gram17_left.bind (run row30493Orientation.signs 34 0x984343924382984298324280421084ba42989286b48084bab496b075b9539853b860b56086506410b375b075807395638753825363526052753270325032423140313120) = box30493_4_gram18_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x984343924382984298324280421084ba42989286b48084bab496b075b9539853b860b56086506410b375b075807395638753825363526052753270325032423140313120 box30493_4_gram18_run0_eq (box30493_4_gram18_run32_eq)

def box30493_4_gram18 : Tree 12 := .close 34 0x984343924382984298324280421084ba42989286b48084bab496b075b9539853b860b56086506410b375b075807395638753825363526052753270325032423140313120
private theorem box30493_4_gram18_checked : box30493_4_gram18.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram18_run (by decide +kernel)

private def box30493_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram17_right.bind (run row30493Orientation.signs 32 0xb8a0b860865080bab0a8b075a083a0414031a1b3a3b8b375b1754392756276324231b860b560b160865071203120b075807321537562635260528732763270325032))).map Grid.toRows)
private def box30493_4_gram19_run0 : Option (Grid 12) := box30493_4_gram19_run0Rows.map Grid.ofRows
private theorem box30493_4_gram19_run0_eq : (box30493_4_gram17_right.bind (run row30493Orientation.signs 32 0xb8a0b860865080bab0a8b075a083a0414031a1b3a3b8b375b1754392756276324231b860b560b160865071203120b075807321537562635260528732763270325032)) = box30493_4_gram19_run0 := by decide +kernel

private def box30493_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram19_run0.bind (run row30493Orientation.signs 1 0xb8a0))).map Grid.toRows)
private def box30493_4_gram19_run32 : Option (Grid 12) := box30493_4_gram19_run32Rows.map Grid.ofRows
private theorem box30493_4_gram19_run32_eq : (box30493_4_gram19_run0.bind (run row30493Orientation.signs 1 0xb8a0)) = box30493_4_gram19_run32 := by decide +kernel

private theorem box30493_4_gram19_run : box30493_4_gram17_right.bind (run row30493Orientation.signs 33 0xb8a0b860865080bab0a8b075a083a0414031a1b3a3b8b375b1754392756276324231b860b560b160865071203120b075807321537562635260528732763270325032) = box30493_4_gram19_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0xb8a0b860865080bab0a8b075a083a0414031a1b3a3b8b375b1754392756276324231b860b560b160865071203120b075807321537562635260528732763270325032 box30493_4_gram19_run0_eq (box30493_4_gram19_run32_eq)

def box30493_4_gram19 : Tree 12 := .close 33 0xb8a0b860865080bab0a8b075a083a0414031a1b3a3b8b375b1754392756276324231b860b560b160865071203120b075807321537562635260528732763270325032
private theorem box30493_4_gram19_checked : box30493_4_gram19.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram19_run (by decide +kernel)

def box30493_4_gram17 : Tree 12 := .split 8 0x75627650875321537632953250326351 2 3 (70704036950015) box30493_4_gram18 box30493_4_gram19
private theorem box30493_4_gram17_checked : box30493_4_gram17.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram17_run box30493_4_gram17_left_eq box30493_4_gram17_right_eq box30493_4_gram18_checked box30493_4_gram19_checked

private def box30493_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram16_right.bind (run row30493Orientation.signs 22 0xb860b560a3b8b375b075b860b560b075b560b175b07580738753753275627632765086537153635260525032))).map Grid.toRows)
private def box30493_4_gram20_run0 : Option (Grid 12) := box30493_4_gram20_run0Rows.map Grid.ofRows
private theorem box30493_4_gram20_run0_eq : (box30493_4_gram16_right.bind (run row30493Orientation.signs 22 0xb860b560a3b8b375b075b860b560b075b560b175b07580738753753275627632765086537153635260525032)) = box30493_4_gram20_run0 := by decide +kernel

private theorem box30493_4_gram20_run : box30493_4_gram16_right.bind (run row30493Orientation.signs 22 0xb860b560a3b8b375b075b860b560b075b560b175b07580738753753275627632765086537153635260525032) = box30493_4_gram20_run0 :=
  box30493_4_gram20_run0_eq

private def box30493_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram20_run0 0 0 2 3 (70704036950015) false).map Grid.toRows)
private def box30493_4_gram20_left : Option (Grid 12) := box30493_4_gram20_leftRows.map Grid.ofRows
private theorem box30493_4_gram20_left_eq : splitChild? row30493Orientation.signs box30493_4_gram20_run0 0 0 2 3 (70704036950015) false = box30493_4_gram20_left := by decide +kernel

private def box30493_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram20_run0 0 0 2 3 (70704036950015) true).map Grid.toRows)
private def box30493_4_gram20_right : Option (Grid 12) := box30493_4_gram20_rightRows.map Grid.ofRows
private theorem box30493_4_gram20_right_eq : splitChild? row30493Orientation.signs box30493_4_gram20_run0 0 0 2 3 (70704036950015) true = box30493_4_gram20_right := by decide +kernel

private def box30493_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram20_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a3829832b1609286b375b1759175b075a2b3a1b3b253a25398329732b560b2307120a3b89286b375b075a5b39832b860b560865080739563825363526052753270325032))).map Grid.toRows)
private def box30493_4_gram21_run0 : Option (Grid 12) := box30493_4_gram21_run0Rows.map Grid.ofRows
private theorem box30493_4_gram21_run0_eq : (box30493_4_gram20_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a3829832b1609286b375b1759175b075a2b3a1b3b253a25398329732b560b2307120a3b89286b375b075a5b39832b860b560865080739563825363526052753270325032)) = box30493_4_gram21_run0 := by decide +kernel

private def box30493_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram21_run0.bind (run row30493Orientation.signs 6 0xa194a1b3b1a3a982a3829832))).map Grid.toRows)
private def box30493_4_gram21_run32 : Option (Grid 12) := box30493_4_gram21_run32Rows.map Grid.ofRows
private theorem box30493_4_gram21_run32_eq : (box30493_4_gram21_run0.bind (run row30493Orientation.signs 6 0xa194a1b3b1a3a982a3829832)) = box30493_4_gram21_run32 := by decide +kernel

private theorem box30493_4_gram21_run : box30493_4_gram20_left.bind (run row30493Orientation.signs 38 0xa194a1b3b1a3a982a3829832b1609286b375b1759175b075a2b3a1b3b253a25398329732b560b2307120a3b89286b375b075a5b39832b860b560865080739563825363526052753270325032) = box30493_4_gram21_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0xa194a1b3b1a3a982a3829832b1609286b375b1759175b075a2b3a1b3b253a25398329732b560b2307120a3b89286b375b075a5b39832b860b560865080739563825363526052753270325032 box30493_4_gram21_run0_eq (box30493_4_gram21_run32_eq)

def box30493_4_gram21 : Tree 12 := .close 38 0xa194a1b3b1a3a982a3829832b1609286b375b1759175b075a2b3a1b3b253a25398329732b560b2307120a3b89286b375b075a5b39832b860b560865080739563825363526052753270325032
private theorem box30493_4_gram21_checked : box30493_4_gram21.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram21_run (by decide +kernel)

private def box30493_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram20_right.bind (run row30493Orientation.signs 32 0x821081ba80baa185b075a5b3a061a6b0a680b860b560b160a3b8b375b075a0838173a0414031b860b56081608650615071203120a3b8b375b075a1b3807387538653215363526052753270325032b1603120))).map Grid.toRows)
private def box30493_4_gram22_run0 : Option (Grid 12) := box30493_4_gram22_run0Rows.map Grid.ofRows
private theorem box30493_4_gram22_run0_eq : (box30493_4_gram20_right.bind (run row30493Orientation.signs 32 0x821081ba80baa185b075a5b3a061a6b0a680b860b560b160a3b8b375b075a0838173a0414031b860b56081608650615071203120a3b8b375b075a1b3807387538653215363526052753270325032b1603120)) = box30493_4_gram22_run0 := by decide +kernel

private def box30493_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram22_run0.bind (run row30493Orientation.signs 9 0x821081ba80baa185b075a5b3a061a6b0a680))).map Grid.toRows)
private def box30493_4_gram22_run32 : Option (Grid 12) := box30493_4_gram22_run32Rows.map Grid.ofRows
private theorem box30493_4_gram22_run32_eq : (box30493_4_gram22_run0.bind (run row30493Orientation.signs 9 0x821081ba80baa185b075a5b3a061a6b0a680)) = box30493_4_gram22_run32 := by decide +kernel

private theorem box30493_4_gram22_run : box30493_4_gram20_right.bind (run row30493Orientation.signs 41 0x821081ba80baa185b075a5b3a061a6b0a680b860b560b160a3b8b375b075a0838173a0414031b860b56081608650615071203120a3b8b375b075a1b3807387538653215363526052753270325032b1603120) = box30493_4_gram22_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x821081ba80baa185b075a5b3a061a6b0a680b860b560b160a3b8b375b075a0838173a0414031b860b56081608650615071203120a3b8b375b075a1b3807387538653215363526052753270325032b1603120 box30493_4_gram22_run0_eq (box30493_4_gram22_run32_eq)

def box30493_4_gram22 : Tree 12 := .close 41 0x821081ba80baa185b075a5b3a061a6b0a680b860b560b160a3b8b375b075a0838173a0414031b860b56081608650615071203120a3b8b375b075a1b3807387538653215363526052753270325032b1603120
private theorem box30493_4_gram22_checked : box30493_4_gram22.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram22_run (by decide +kernel)

def box30493_4_gram20 : Tree 12 := .split 22 0xb860b560a3b8b375b075b860b560b075b560b175b07580738753753275627632765086537153635260525032 2 3 (70704036950015) box30493_4_gram21 box30493_4_gram22
private theorem box30493_4_gram20_checked : box30493_4_gram20.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram20_run box30493_4_gram20_left_eq box30493_4_gram20_right_eq box30493_4_gram21_checked box30493_4_gram22_checked

def box30493_4_gram16 : Tree 12 := .split 4 0xb360b07570325032 3 5 (-119358612977423) box30493_4_gram17 box30493_4_gram20
private theorem box30493_4_gram16_checked : box30493_4_gram16.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram16_run box30493_4_gram16_left_eq box30493_4_gram16_right_eq box30493_4_gram17_checked box30493_4_gram20_checked

private def box30493_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram15_right.bind (run row30493Orientation.signs 16 0x765064104210439260525061615242314031b36071203120b075215370325032))).map Grid.toRows)
private def box30493_4_gram23_run0 : Option (Grid 12) := box30493_4_gram23_run0Rows.map Grid.ofRows
private theorem box30493_4_gram23_run0_eq : (box30493_4_gram15_right.bind (run row30493Orientation.signs 16 0x765064104210439260525061615242314031b36071203120b075215370325032)) = box30493_4_gram23_run0 := by decide +kernel

private theorem box30493_4_gram23_run : box30493_4_gram15_right.bind (run row30493Orientation.signs 16 0x765064104210439260525061615242314031b36071203120b075215370325032) = box30493_4_gram23_run0 :=
  box30493_4_gram23_run0_eq

private def box30493_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram23_run0 0 0 3 5 (-119358612977423) false).map Grid.toRows)
private def box30493_4_gram23_left : Option (Grid 12) := box30493_4_gram23_leftRows.map Grid.ofRows
private theorem box30493_4_gram23_left_eq : splitChild? row30493Orientation.signs box30493_4_gram23_run0 0 0 3 5 (-119358612977423) false = box30493_4_gram23_left := by decide +kernel

private def box30493_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram23_run0 0 0 3 5 (-119358612977423) true).map Grid.toRows)
private def box30493_4_gram23_right : Option (Grid 12) := box30493_4_gram23_rightRows.map Grid.ofRows
private theorem box30493_4_gram23_right_eq : splitChild? row30493Orientation.signs box30493_4_gram23_run0 0 0 3 5 (-119358612977423) true = box30493_4_gram23_right := by decide +kernel

private def box30493_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram23_left.bind (run row30493Orientation.signs 32 0x43b5b4a5b3a5a3854385b475b5a4a584a3b15480b560b160b4508450745084ba4085b475b375b075b1a4a1b3b1536072756250615480b860b560b160b450845074507430431084baa3b8b375b0757683439260727562615276325471506163517431423140317421b860b5608650b45031205496b0758073875371536153215363526052953250327531))).map Grid.toRows)
private def box30493_4_gram24_run0 : Option (Grid 12) := box30493_4_gram24_run0Rows.map Grid.ofRows
private theorem box30493_4_gram24_run0_eq : (box30493_4_gram23_left.bind (run row30493Orientation.signs 32 0x43b5b4a5b3a5a3854385b475b5a4a584a3b15480b560b160b4508450745084ba4085b475b375b075b1a4a1b3b1536072756250615480b860b560b160b450845074507430431084baa3b8b375b0757683439260727562615276325471506163517431423140317421b860b5608650b45031205496b0758073875371536153215363526052953250327531)) = box30493_4_gram24_run0 := by decide +kernel

private def box30493_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram24_run0.bind (run row30493Orientation.signs 32 0x43b5b4a5b3a5a3854385b475b5a4a584a3b15480b560b160b4508450745084ba4085b475b375b075b1a4a1b3b1536072756250615480b860b560b160b450845074507430431084baa3b8))).map Grid.toRows)
private def box30493_4_gram24_run32 : Option (Grid 12) := box30493_4_gram24_run32Rows.map Grid.ofRows
private theorem box30493_4_gram24_run32_eq : (box30493_4_gram24_run0.bind (run row30493Orientation.signs 32 0x43b5b4a5b3a5a3854385b475b5a4a584a3b15480b560b160b4508450745084ba4085b475b375b075b1a4a1b3b1536072756250615480b860b560b160b450845074507430431084baa3b8)) = box30493_4_gram24_run32 := by decide +kernel

private def box30493_4_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram24_run32.bind (run row30493Orientation.signs 5 0x43b5b4a5b3a5a3854385))).map Grid.toRows)
private def box30493_4_gram24_run64 : Option (Grid 12) := box30493_4_gram24_run64Rows.map Grid.ofRows
private theorem box30493_4_gram24_run64_eq : (box30493_4_gram24_run32.bind (run row30493Orientation.signs 5 0x43b5b4a5b3a5a3854385)) = box30493_4_gram24_run64 := by decide +kernel

private theorem box30493_4_gram24_run : box30493_4_gram23_left.bind (run row30493Orientation.signs 69 0x43b5b4a5b3a5a3854385b475b5a4a584a3b15480b560b160b4508450745084ba4085b475b375b075b1a4a1b3b1536072756250615480b860b560b160b450845074507430431084baa3b8b375b0757683439260727562615276325471506163517431423140317421b860b5608650b45031205496b0758073875371536153215363526052953250327531) = box30493_4_gram24_run64 :=
  run_from_eq row30493Orientation.signs 32 37 0x43b5b4a5b3a5a3854385b475b5a4a584a3b15480b560b160b4508450745084ba4085b475b375b075b1a4a1b3b1536072756250615480b860b560b160b450845074507430431084baa3b8b375b0757683439260727562615276325471506163517431423140317421b860b5608650b45031205496b0758073875371536153215363526052953250327531 box30493_4_gram24_run0_eq (run_from_eq row30493Orientation.signs 32 5 0x43b5b4a5b3a5a3854385b475b5a4a584a3b15480b560b160b4508450745084ba4085b475b375b075b1a4a1b3b1536072756250615480b860b560b160b450845074507430431084baa3b8 box30493_4_gram24_run32_eq (box30493_4_gram24_run64_eq))

def box30493_4_gram24 : Tree 12 := .close 69 0x43b5b4a5b3a5a3854385b475b5a4a584a3b15480b560b160b4508450745084ba4085b475b375b075b1a4a1b3b1536072756250615480b860b560b160b450845074507430431084baa3b8b375b0757683439260727562615276325471506163517431423140317421b860b5608650b45031205496b0758073875371536153215363526052953250327531
private theorem box30493_4_gram24_checked : box30493_4_gram24.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram24_run (by decide +kernel)

private def box30493_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram23_right.bind (run row30493Orientation.signs 3 0x756276326352))).map Grid.toRows)
private def box30493_4_gram25_run0 : Option (Grid 12) := box30493_4_gram25_run0Rows.map Grid.ofRows
private theorem box30493_4_gram25_run0_eq : (box30493_4_gram23_right.bind (run row30493Orientation.signs 3 0x756276326352)) = box30493_4_gram25_run0 := by decide +kernel

private theorem box30493_4_gram25_run : box30493_4_gram23_right.bind (run row30493Orientation.signs 3 0x756276326352) = box30493_4_gram25_run0 :=
  box30493_4_gram25_run0_eq

private def box30493_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram25_run0 0 0 2 3 (82437169621594) false).map Grid.toRows)
private def box30493_4_gram25_left : Option (Grid 12) := box30493_4_gram25_leftRows.map Grid.ofRows
private theorem box30493_4_gram25_left_eq : splitChild? row30493Orientation.signs box30493_4_gram25_run0 0 0 2 3 (82437169621594) false = box30493_4_gram25_left := by decide +kernel

private def box30493_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram25_run0 0 0 2 3 (82437169621594) true).map Grid.toRows)
private def box30493_4_gram25_right : Option (Grid 12) := box30493_4_gram25_rightRows.map Grid.ofRows
private theorem box30493_4_gram25_right_eq : splitChild? row30493Orientation.signs box30493_4_gram25_run0 0 0 2 3 (82437169621594) true = box30493_4_gram25_right := by decide +kernel

private def box30493_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram25_left.bind (run row30493Orientation.signs 32 0xb0a5a085b075a5b3a3b1a581a041b560b16081baa3b8a185b075b1a4a5b3a1b3b480b860b560b16084baa3b8b496b375b075b953b860b560816086506410b375b07581738073956387536352605275327032503240313120))).map Grid.toRows)
private def box30493_4_gram26_run0 : Option (Grid 12) := box30493_4_gram26_run0Rows.map Grid.ofRows
private theorem box30493_4_gram26_run0_eq : (box30493_4_gram25_left.bind (run row30493Orientation.signs 32 0xb0a5a085b075a5b3a3b1a581a041b560b16081baa3b8a185b075b1a4a5b3a1b3b480b860b560b16084baa3b8b496b375b075b953b860b560816086506410b375b07581738073956387536352605275327032503240313120)) = box30493_4_gram26_run0 := by decide +kernel

private def box30493_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram26_run0.bind (run row30493Orientation.signs 12 0xb0a5a085b075a5b3a3b1a581a041b560b16081baa3b8a185))).map Grid.toRows)
private def box30493_4_gram26_run32 : Option (Grid 12) := box30493_4_gram26_run32Rows.map Grid.ofRows
private theorem box30493_4_gram26_run32_eq : (box30493_4_gram26_run0.bind (run row30493Orientation.signs 12 0xb0a5a085b075a5b3a3b1a581a041b560b16081baa3b8a185)) = box30493_4_gram26_run32 := by decide +kernel

private theorem box30493_4_gram26_run : box30493_4_gram25_left.bind (run row30493Orientation.signs 44 0xb0a5a085b075a5b3a3b1a581a041b560b16081baa3b8a185b075b1a4a5b3a1b3b480b860b560b16084baa3b8b496b375b075b953b860b560816086506410b375b07581738073956387536352605275327032503240313120) = box30493_4_gram26_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0xb0a5a085b075a5b3a3b1a581a041b560b16081baa3b8a185b075b1a4a5b3a1b3b480b860b560b16084baa3b8b496b375b075b953b860b560816086506410b375b07581738073956387536352605275327032503240313120 box30493_4_gram26_run0_eq (box30493_4_gram26_run32_eq)

def box30493_4_gram26 : Tree 12 := .close 44 0xb0a5a085b075a5b3a3b1a581a041b560b16081baa3b8a185b075b1a4a5b3a1b3b480b860b560b16084baa3b8b496b375b075b953b860b560816086506410b375b07581738073956387536352605275327032503240313120
private theorem box30493_4_gram26_checked : box30493_4_gram26.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram26_run (by decide +kernel)

private def box30493_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram25_right.bind (run row30493Orientation.signs 32 0xb5a3a583a3b1b371b560b160a3b8b375b075b1a4a1b3b480b860b560b16084baa3b8b1a8b375b0758173607275627632b860b5608650b450712031205496b075807387532153607275626352763295327032503263513120))).map Grid.toRows)
private def box30493_4_gram27_run0 : Option (Grid 12) := box30493_4_gram27_run0Rows.map Grid.ofRows
private theorem box30493_4_gram27_run0_eq : (box30493_4_gram25_right.bind (run row30493Orientation.signs 32 0xb5a3a583a3b1b371b560b160a3b8b375b075b1a4a1b3b480b860b560b16084baa3b8b1a8b375b0758173607275627632b860b5608650b450712031205496b075807387532153607275626352763295327032503263513120)) = box30493_4_gram27_run0 := by decide +kernel

private def box30493_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram27_run0.bind (run row30493Orientation.signs 12 0xb5a3a583a3b1b371b560b160a3b8b375b075b1a4a1b3b480))).map Grid.toRows)
private def box30493_4_gram27_run32 : Option (Grid 12) := box30493_4_gram27_run32Rows.map Grid.ofRows
private theorem box30493_4_gram27_run32_eq : (box30493_4_gram27_run0.bind (run row30493Orientation.signs 12 0xb5a3a583a3b1b371b560b160a3b8b375b075b1a4a1b3b480)) = box30493_4_gram27_run32 := by decide +kernel

private theorem box30493_4_gram27_run : box30493_4_gram25_right.bind (run row30493Orientation.signs 44 0xb5a3a583a3b1b371b560b160a3b8b375b075b1a4a1b3b480b860b560b16084baa3b8b1a8b375b0758173607275627632b860b5608650b450712031205496b075807387532153607275626352763295327032503263513120) = box30493_4_gram27_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0xb5a3a583a3b1b371b560b160a3b8b375b075b1a4a1b3b480b860b560b16084baa3b8b1a8b375b0758173607275627632b860b5608650b450712031205496b075807387532153607275626352763295327032503263513120 box30493_4_gram27_run0_eq (box30493_4_gram27_run32_eq)

def box30493_4_gram27 : Tree 12 := .close 44 0xb5a3a583a3b1b371b560b160a3b8b375b075b1a4a1b3b480b860b560b16084baa3b8b1a8b375b0758173607275627632b860b5608650b450712031205496b075807387532153607275626352763295327032503263513120
private theorem box30493_4_gram27_checked : box30493_4_gram27.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram27_run (by decide +kernel)

def box30493_4_gram25 : Tree 12 := .split 3 0x756276326352 2 3 (82437169621594) box30493_4_gram26 box30493_4_gram27
private theorem box30493_4_gram25_checked : box30493_4_gram25.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram23_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram25_run box30493_4_gram25_left_eq box30493_4_gram25_right_eq box30493_4_gram26_checked box30493_4_gram27_checked

def box30493_4_gram23 : Tree 12 := .split 16 0x765064104210439260525061615242314031b36071203120b075215370325032 3 5 (-119358612977423) box30493_4_gram24 box30493_4_gram25
private theorem box30493_4_gram23_checked : box30493_4_gram23.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram23_run box30493_4_gram23_left_eq box30493_4_gram23_right_eq box30493_4_gram24_checked box30493_4_gram25_checked

def box30493_4_gram15 : Tree 12 := .split 0 0x0 2 3 (76570603285805) box30493_4_gram16 box30493_4_gram23
private theorem box30493_4_gram15_checked : box30493_4_gram15.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram15_run box30493_4_gram15_left_eq box30493_4_gram15_right_eq box30493_4_gram16_checked box30493_4_gram23_checked

def box30493_4_gram11 : Tree 12 := .split 4 0x7120879298327032 3 5 (-126947224654301) box30493_4_gram12 box30493_4_gram15
private theorem box30493_4_gram11_checked : box30493_4_gram11.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram11_run box30493_4_gram11_left_eq box30493_4_gram11_right_eq box30493_4_gram12_checked box30493_4_gram15_checked

private def box30493_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram10_right.bind (run row30493Orientation.signs 32 0xb0a8a086b07580738762756276b1a061a6b0b860b560b1a4a184b061a04184bab475b1a4a18481608650745084ba549774b5b47580737492876242314031b860865074505496b175b075807343926072876275625061763142314031865074306410431080734392607287626152506163517631423140318650712031208653615321536352953270325032))).map Grid.toRows)
private def box30493_4_gram28_run0 : Option (Grid 12) := box30493_4_gram28_run0Rows.map Grid.ofRows
private theorem box30493_4_gram28_run0_eq : (box30493_4_gram10_right.bind (run row30493Orientation.signs 32 0xb0a8a086b07580738762756276b1a061a6b0b860b560b1a4a184b061a04184bab475b1a4a18481608650745084ba549774b5b47580737492876242314031b860865074505496b175b075807343926072876275625061763142314031865074306410431080734392607287626152506163517631423140318650712031208653615321536352953270325032)) = box30493_4_gram28_run0 := by decide +kernel

private def box30493_4_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram28_run0.bind (run row30493Orientation.signs 32 0xb0a8a086b07580738762756276b1a061a6b0b860b560b1a4a184b061a04184bab475b1a4a18481608650745084ba549774b5b47580737492876242314031b860865074505496b175b0758073))).map Grid.toRows)
private def box30493_4_gram28_run32 : Option (Grid 12) := box30493_4_gram28_run32Rows.map Grid.ofRows
private theorem box30493_4_gram28_run32_eq : (box30493_4_gram28_run0.bind (run row30493Orientation.signs 32 0xb0a8a086b07580738762756276b1a061a6b0b860b560b1a4a184b061a04184bab475b1a4a18481608650745084ba549774b5b47580737492876242314031b860865074505496b175b0758073)) = box30493_4_gram28_run32 := by decide +kernel

private def box30493_4_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram28_run32.bind (run row30493Orientation.signs 6 0xb0a8a086b075807387627562))).map Grid.toRows)
private def box30493_4_gram28_run64 : Option (Grid 12) := box30493_4_gram28_run64Rows.map Grid.ofRows
private theorem box30493_4_gram28_run64_eq : (box30493_4_gram28_run32.bind (run row30493Orientation.signs 6 0xb0a8a086b075807387627562)) = box30493_4_gram28_run64 := by decide +kernel

private theorem box30493_4_gram28_run : box30493_4_gram10_right.bind (run row30493Orientation.signs 70 0xb0a8a086b07580738762756276b1a061a6b0b860b560b1a4a184b061a04184bab475b1a4a18481608650745084ba549774b5b47580737492876242314031b860865074505496b175b075807343926072876275625061763142314031865074306410431080734392607287626152506163517631423140318650712031208653615321536352953270325032) = box30493_4_gram28_run64 :=
  run_from_eq row30493Orientation.signs 32 38 0xb0a8a086b07580738762756276b1a061a6b0b860b560b1a4a184b061a04184bab475b1a4a18481608650745084ba549774b5b47580737492876242314031b860865074505496b175b075807343926072876275625061763142314031865074306410431080734392607287626152506163517631423140318650712031208653615321536352953270325032 box30493_4_gram28_run0_eq (run_from_eq row30493Orientation.signs 32 6 0xb0a8a086b07580738762756276b1a061a6b0b860b560b1a4a184b061a04184bab475b1a4a18481608650745084ba549774b5b47580737492876242314031b860865074505496b175b0758073 box30493_4_gram28_run32_eq (box30493_4_gram28_run64_eq))

def box30493_4_gram28 : Tree 12 := .close 70 0xb0a8a086b07580738762756276b1a061a6b0b860b560b1a4a184b061a04184bab475b1a4a18481608650745084ba549774b5b47580737492876242314031b860865074505496b175b075807343926072876275625061763142314031865074306410431080734392607287626152506163517631423140318650712031208653615321536352953270325032
private theorem box30493_4_gram28_checked : box30493_4_gram28.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram28_run (by decide +kernel)

def box30493_4_gram10 : Tree 12 := .split 1 0x7153 2 3 (88303735957384) box30493_4_gram11 box30493_4_gram28
private theorem box30493_4_gram10_checked : box30493_4_gram10.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram10_run box30493_4_gram10_left_eq box30493_4_gram10_right_eq box30493_4_gram11_checked box30493_4_gram28_checked

def box30493_4_gram8 : Tree 12 := .split 2 0x31202153 3 5 (-142124448008057) box30493_4_gram9 box30493_4_gram10
private theorem box30493_4_gram8_checked : box30493_4_gram8.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram8_run box30493_4_gram8_left_eq box30493_4_gram8_right_eq box30493_4_gram9_checked box30493_4_gram10_checked

def box30493_4_gram2 : Tree 12 := .split 0 0x0 2 3 (64837470614226) box30493_4_gram3 box30493_4_gram8
theorem box30493_4_gram2_checked : box30493_4_gram2.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram2_run box30493_4_gram2_left_eq box30493_4_gram2_right_eq box30493_4_gram3_checked box30493_4_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
