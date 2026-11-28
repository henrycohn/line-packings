module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.Bounds

/-! # Gram checks for row 30493 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram39_left.bind (run row30493Orientation.signs 2 0xb3613120))).map Grid.toRows)
private def box30493_5_gram40_run0 : Option (Grid 12) := box30493_5_gram40_run0Rows.map Grid.ofRows
private theorem box30493_5_gram40_run0_eq : (box30493_5_gram39_left.bind (run row30493Orientation.signs 2 0xb3613120)) = box30493_5_gram40_run0 := by decide +kernel

private theorem box30493_5_gram40_run : box30493_5_gram39_left.bind (run row30493Orientation.signs 2 0xb3613120) = box30493_5_gram40_run0 :=
  box30493_5_gram40_run0_eq

private def box30493_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram40_run0 0 0 2 3 (77427599344693) false).map Grid.toRows)
private def box30493_5_gram40_left : Option (Grid 12) := box30493_5_gram40_leftRows.map Grid.ofRows
private theorem box30493_5_gram40_left_eq : splitChild? row30493Orientation.signs box30493_5_gram40_run0 0 0 2 3 (77427599344693) false = box30493_5_gram40_left := by decide +kernel

private def box30493_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram40_run0 0 0 2 3 (77427599344693) true).map Grid.toRows)
private def box30493_5_gram40_right : Option (Grid 12) := box30493_5_gram40_rightRows.map Grid.ofRows
private theorem box30493_5_gram40_right_eq : splitChild? row30493Orientation.signs box30493_5_gram40_run0 0 0 2 3 (77427599344693) true = box30493_5_gram40_right := by decide +kernel

private def box30493_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram40_left.bind (run row30493Orientation.signs 2 0xb2637032))).map Grid.toRows)
private def box30493_5_gram41_run0 : Option (Grid 12) := box30493_5_gram41_run0Rows.map Grid.ofRows
private theorem box30493_5_gram41_run0_eq : (box30493_5_gram40_left.bind (run row30493Orientation.signs 2 0xb2637032)) = box30493_5_gram41_run0 := by decide +kernel

private theorem box30493_5_gram41_run : box30493_5_gram40_left.bind (run row30493Orientation.signs 2 0xb2637032) = box30493_5_gram41_run0 :=
  box30493_5_gram41_run0_eq

private def box30493_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram41_run0 0 0 3 5 (-100805217387497) false).map Grid.toRows)
private def box30493_5_gram41_left : Option (Grid 12) := box30493_5_gram41_leftRows.map Grid.ofRows
private theorem box30493_5_gram41_left_eq : splitChild? row30493Orientation.signs box30493_5_gram41_run0 0 0 3 5 (-100805217387497) false = box30493_5_gram41_left := by decide +kernel

private def box30493_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram41_run0 0 0 3 5 (-100805217387497) true).map Grid.toRows)
private def box30493_5_gram41_right : Option (Grid 12) := box30493_5_gram41_rightRows.map Grid.ofRows
private theorem box30493_5_gram41_right_eq : splitChild? row30493Orientation.signs box30493_5_gram41_run0 0 0 3 5 (-100805217387497) true = box30493_5_gram41_right := by decide +kernel

private theorem box30493_5_gram42_run : box30493_5_gram41_left.bind (run row30493Orientation.signs 0 0x0) = box30493_5_gram41_left :=
  run_from_zero row30493Orientation.signs 0 box30493_5_gram41_left

private def box30493_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram41_left 0 0 2 3 (71583194833992) false).map Grid.toRows)
private def box30493_5_gram42_left : Option (Grid 12) := box30493_5_gram42_leftRows.map Grid.ofRows
private theorem box30493_5_gram42_left_eq : splitChild? row30493Orientation.signs box30493_5_gram41_left 0 0 2 3 (71583194833992) false = box30493_5_gram42_left := by decide +kernel

private def box30493_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram41_left 0 0 2 3 (71583194833992) true).map Grid.toRows)
private def box30493_5_gram42_right : Option (Grid 12) := box30493_5_gram42_rightRows.map Grid.ofRows
private theorem box30493_5_gram42_right_eq : splitChild? row30493Orientation.signs box30493_5_gram41_left 0 0 2 3 (71583194833992) true = box30493_5_gram42_right := by decide +kernel

private def box30493_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram42_left.bind (run row30493Orientation.signs 12 0xa3b8b860b375b07580738753865363526052753270325032))).map Grid.toRows)
private def box30493_5_gram43_run0 : Option (Grid 12) := box30493_5_gram43_run0Rows.map Grid.ofRows
private theorem box30493_5_gram43_run0_eq : (box30493_5_gram42_left.bind (run row30493Orientation.signs 12 0xa3b8b860b375b07580738753865363526052753270325032)) = box30493_5_gram43_run0 := by decide +kernel

private theorem box30493_5_gram43_run : box30493_5_gram42_left.bind (run row30493Orientation.signs 12 0xa3b8b860b375b07580738753865363526052753270325032) = box30493_5_gram43_run0 :=
  box30493_5_gram43_run0_eq

private def box30493_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram43_run0 0 0 3 5 (-106649621898198) false).map Grid.toRows)
private def box30493_5_gram43_left : Option (Grid 12) := box30493_5_gram43_leftRows.map Grid.ofRows
private theorem box30493_5_gram43_left_eq : splitChild? row30493Orientation.signs box30493_5_gram43_run0 0 0 3 5 (-106649621898198) false = box30493_5_gram43_left := by decide +kernel

private def box30493_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram43_run0 0 0 3 5 (-106649621898198) true).map Grid.toRows)
private def box30493_5_gram43_right : Option (Grid 12) := box30493_5_gram43_rightRows.map Grid.ofRows
private theorem box30493_5_gram43_right_eq : splitChild? row30493Orientation.signs box30493_5_gram43_run0 0 0 3 5 (-106649621898198) true = box30493_5_gram43_right := by decide +kernel

private def box30493_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram43_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a38231209286a185b375b1759175a5b3a2b398539753b253a253b560b160816021507120a3b8b375b075a5b395638253215363526052953275325032))).map Grid.toRows)
private def box30493_5_gram44_run0 : Option (Grid 12) := box30493_5_gram44_run0Rows.map Grid.ofRows
private theorem box30493_5_gram44_run0_eq : (box30493_5_gram43_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a38231209286a185b375b1759175a5b3a2b398539753b253a253b560b160816021507120a3b8b375b075a5b395638253215363526052953275325032)) = box30493_5_gram44_run0 := by decide +kernel

private def box30493_5_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram44_run0.bind (run row30493Orientation.signs 2 0xa194a1b3))).map Grid.toRows)
private def box30493_5_gram44_run32 : Option (Grid 12) := box30493_5_gram44_run32Rows.map Grid.ofRows
private theorem box30493_5_gram44_run32_eq : (box30493_5_gram44_run0.bind (run row30493Orientation.signs 2 0xa194a1b3)) = box30493_5_gram44_run32 := by decide +kernel

private theorem box30493_5_gram44_run : box30493_5_gram43_left.bind (run row30493Orientation.signs 34 0xa194a1b3b1a3a982a38231209286a185b375b1759175a5b3a2b398539753b253a253b560b160816021507120a3b8b375b075a5b395638253215363526052953275325032) = box30493_5_gram44_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0xa194a1b3b1a3a982a38231209286a185b375b1759175a5b3a2b398539753b253a253b560b160816021507120a3b8b375b075a5b395638253215363526052953275325032 box30493_5_gram44_run0_eq (box30493_5_gram44_run32_eq)

def box30493_5_gram44 : Tree 12 := .close 34 0xa194a1b3b1a3a982a38231209286a185b375b1759175a5b3a2b398539753b253a253b560b160816021507120a3b8b375b075a5b395638253215363526052953275325032
private theorem box30493_5_gram44_checked : box30493_5_gram44.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram43_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram44_run (by decide +kernel)

private def box30493_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram43_right.bind (run row30493Orientation.signs 21 0xa194a1b3a982a382312092869185a2b3a2839853b16081602150a3b8b3759563b2638253635295327532))).map Grid.toRows)
private def box30493_5_gram45_run0 : Option (Grid 12) := box30493_5_gram45_run0Rows.map Grid.ofRows
private theorem box30493_5_gram45_run0_eq : (box30493_5_gram43_right.bind (run row30493Orientation.signs 21 0xa194a1b3a982a382312092869185a2b3a2839853b16081602150a3b8b3759563b2638253635295327532)) = box30493_5_gram45_run0 := by decide +kernel

private theorem box30493_5_gram45_run : box30493_5_gram43_right.bind (run row30493Orientation.signs 21 0xa194a1b3a982a382312092869185a2b3a2839853b16081602150a3b8b3759563b2638253635295327532) = box30493_5_gram45_run0 :=
  box30493_5_gram45_run0_eq

def box30493_5_gram45 : Tree 12 := .close 21 0xa194a1b3a982a382312092869185a2b3a2839853b16081602150a3b8b3759563b2638253635295327532
private theorem box30493_5_gram45_checked : box30493_5_gram45.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram43_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram45_run (by decide +kernel)

def box30493_5_gram43 : Tree 12 := .split 12 0xa3b8b860b375b07580738753865363526052753270325032 3 5 (-106649621898198) box30493_5_gram44 box30493_5_gram45
private theorem box30493_5_gram43_checked : box30493_5_gram43.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram42_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram43_run box30493_5_gram43_left_eq box30493_5_gram43_right_eq box30493_5_gram44_checked box30493_5_gram45_checked

private def box30493_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram42_right.bind (run row30493Orientation.signs 23 0xa3b8b375a5b3b860b560a3b8b375b075b860b5607120b07580739563875386532153635260529832753270325032))).map Grid.toRows)
private def box30493_5_gram46_run0 : Option (Grid 12) := box30493_5_gram46_run0Rows.map Grid.ofRows
private theorem box30493_5_gram46_run0_eq : (box30493_5_gram42_right.bind (run row30493Orientation.signs 23 0xa3b8b375a5b3b860b560a3b8b375b075b860b5607120b07580739563875386532153635260529832753270325032)) = box30493_5_gram46_run0 := by decide +kernel

private theorem box30493_5_gram46_run : box30493_5_gram42_right.bind (run row30493Orientation.signs 23 0xa3b8b375a5b3b860b560a3b8b375b075b860b5607120b07580739563875386532153635260529832753270325032) = box30493_5_gram46_run0 :=
  box30493_5_gram46_run0_eq

private def box30493_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram46_run0 0 0 3 5 (-106649621898198) false).map Grid.toRows)
private def box30493_5_gram46_left : Option (Grid 12) := box30493_5_gram46_leftRows.map Grid.ofRows
private theorem box30493_5_gram46_left_eq : splitChild? row30493Orientation.signs box30493_5_gram46_run0 0 0 3 5 (-106649621898198) false = box30493_5_gram46_left := by decide +kernel

private def box30493_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram46_run0 0 0 3 5 (-106649621898198) true).map Grid.toRows)
private def box30493_5_gram46_right : Option (Grid 12) := box30493_5_gram46_rightRows.map Grid.ofRows
private theorem box30493_5_gram46_right_eq : splitChild? row30493Orientation.signs box30493_5_gram46_run0 0 0 3 5 (-106649621898198) true = box30493_5_gram46_right := by decide +kernel

private def box30493_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram46_left.bind (run row30493Orientation.signs 30 0x81bab1a8a185a194a5b3a982a3829832b860b560b16081609286b3759175b075a2b3978380739563985387538653b253a25382537153635275325032))).map Grid.toRows)
private def box30493_5_gram47_run0 : Option (Grid 12) := box30493_5_gram47_run0Rows.map Grid.ofRows
private theorem box30493_5_gram47_run0_eq : (box30493_5_gram46_left.bind (run row30493Orientation.signs 30 0x81bab1a8a185a194a5b3a982a3829832b860b560b16081609286b3759175b075a2b3978380739563985387538653b253a25382537153635275325032)) = box30493_5_gram47_run0 := by decide +kernel

private theorem box30493_5_gram47_run : box30493_5_gram46_left.bind (run row30493Orientation.signs 30 0x81bab1a8a185a194a5b3a982a3829832b860b560b16081609286b3759175b075a2b3978380739563985387538653b253a25382537153635275325032) = box30493_5_gram47_run0 :=
  box30493_5_gram47_run0_eq

def box30493_5_gram47 : Tree 12 := .close 30 0x81bab1a8a185a194a5b3a982a3829832b860b560b16081609286b3759175b075a2b3978380739563985387538653b253a25382537153635275325032
private theorem box30493_5_gram47_checked : box30493_5_gram47.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram46_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram47_run (by decide +kernel)

private def box30493_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram46_right.bind (run row30493Orientation.signs 30 0xb1a8a185a194a5b3a982a3829832b860b560b16081609286b3759175b075a2b39783807398639563a26387538653b253a25382536352605275325032))).map Grid.toRows)
private def box30493_5_gram48_run0 : Option (Grid 12) := box30493_5_gram48_run0Rows.map Grid.ofRows
private theorem box30493_5_gram48_run0_eq : (box30493_5_gram46_right.bind (run row30493Orientation.signs 30 0xb1a8a185a194a5b3a982a3829832b860b560b16081609286b3759175b075a2b39783807398639563a26387538653b253a25382536352605275325032)) = box30493_5_gram48_run0 := by decide +kernel

private theorem box30493_5_gram48_run : box30493_5_gram46_right.bind (run row30493Orientation.signs 30 0xb1a8a185a194a5b3a982a3829832b860b560b16081609286b3759175b075a2b39783807398639563a26387538653b253a25382536352605275325032) = box30493_5_gram48_run0 :=
  box30493_5_gram48_run0_eq

def box30493_5_gram48 : Tree 12 := .close 30 0xb1a8a185a194a5b3a982a3829832b860b560b16081609286b3759175b075a2b39783807398639563a26387538653b253a25382536352605275325032
private theorem box30493_5_gram48_checked : box30493_5_gram48.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram46_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram48_run (by decide +kernel)

def box30493_5_gram46 : Tree 12 := .split 23 0xa3b8b375a5b3b860b560a3b8b375b075b860b5607120b07580739563875386532153635260529832753270325032 3 5 (-106649621898198) box30493_5_gram47 box30493_5_gram48
private theorem box30493_5_gram46_checked : box30493_5_gram46.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram42_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram46_run box30493_5_gram46_left_eq box30493_5_gram46_right_eq box30493_5_gram47_checked box30493_5_gram48_checked

def box30493_5_gram42 : Tree 12 := .split 0 0x0 2 3 (71583194833992) box30493_5_gram43 box30493_5_gram46
private theorem box30493_5_gram42_checked : box30493_5_gram42.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram41_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram42_run box30493_5_gram42_left_eq box30493_5_gram42_right_eq box30493_5_gram43_checked box30493_5_gram46_checked

private def box30493_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram41_right.bind (run row30493Orientation.signs 7 0x71202150b3759563635275325032))).map Grid.toRows)
private def box30493_5_gram49_run0 : Option (Grid 12) := box30493_5_gram49_run0Rows.map Grid.ofRows
private theorem box30493_5_gram49_run0_eq : (box30493_5_gram41_right.bind (run row30493Orientation.signs 7 0x71202150b3759563635275325032)) = box30493_5_gram49_run0 := by decide +kernel

private theorem box30493_5_gram49_run : box30493_5_gram41_right.bind (run row30493Orientation.signs 7 0x71202150b3759563635275325032) = box30493_5_gram49_run0 :=
  box30493_5_gram49_run0_eq

private def box30493_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram49_run0 0 0 3 5 (-94960812876796) false).map Grid.toRows)
private def box30493_5_gram49_left : Option (Grid 12) := box30493_5_gram49_leftRows.map Grid.ofRows
private theorem box30493_5_gram49_left_eq : splitChild? row30493Orientation.signs box30493_5_gram49_run0 0 0 3 5 (-94960812876796) false = box30493_5_gram49_left := by decide +kernel

private def box30493_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram49_run0 0 0 3 5 (-94960812876796) true).map Grid.toRows)
private def box30493_5_gram49_right : Option (Grid 12) := box30493_5_gram49_rightRows.map Grid.ofRows
private theorem box30493_5_gram49_right_eq : splitChild? row30493Orientation.signs box30493_5_gram49_run0 0 0 3 5 (-94960812876796) true = box30493_5_gram49_right := by decide +kernel

private def box30493_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram49_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a5b3a982a3829175a2b37120a3b89286a283b85398539753b253b86081602150a3b8b896b375b07580739563b953b853985387538653825363526052953275325032))).map Grid.toRows)
private def box30493_5_gram50_run0 : Option (Grid 12) := box30493_5_gram50_run0Rows.map Grid.ofRows
private theorem box30493_5_gram50_run0_eq : (box30493_5_gram49_left.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a5b3a982a3829175a2b37120a3b89286a283b85398539753b253b86081602150a3b8b896b375b07580739563b953b853985387538653825363526052953275325032)) = box30493_5_gram50_run0 := by decide +kernel

private def box30493_5_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram50_run0.bind (run row30493Orientation.signs 6 0x81bab1a8a185b175a194a5b3))).map Grid.toRows)
private def box30493_5_gram50_run32 : Option (Grid 12) := box30493_5_gram50_run32Rows.map Grid.ofRows
private theorem box30493_5_gram50_run32_eq : (box30493_5_gram50_run0.bind (run row30493Orientation.signs 6 0x81bab1a8a185b175a194a5b3)) = box30493_5_gram50_run32 := by decide +kernel

private theorem box30493_5_gram50_run : box30493_5_gram49_left.bind (run row30493Orientation.signs 38 0x81bab1a8a185b175a194a5b3a982a3829175a2b37120a3b89286a283b85398539753b253b86081602150a3b8b896b375b07580739563b953b853985387538653825363526052953275325032) = box30493_5_gram50_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0x81bab1a8a185b175a194a5b3a982a3829175a2b37120a3b89286a283b85398539753b253b86081602150a3b8b896b375b07580739563b953b853985387538653825363526052953275325032 box30493_5_gram50_run0_eq (box30493_5_gram50_run32_eq)

def box30493_5_gram50 : Tree 12 := .close 38 0x81bab1a8a185b175a194a5b3a982a3829175a2b37120a3b89286a283b85398539753b253b86081602150a3b8b896b375b07580739563b953b853985387538653825363526052953275325032
private theorem box30493_5_gram50_checked : box30493_5_gram50.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram49_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram50_run (by decide +kernel)

private def box30493_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram49_right.bind (run row30493Orientation.signs 30 0x31baa185b175a194a5b3a982a38281207120312092b69175a2b3a283b9539853b2532150a3b8b896b975b3759563b853985386538253635275325032))).map Grid.toRows)
private def box30493_5_gram51_run0 : Option (Grid 12) := box30493_5_gram51_run0Rows.map Grid.ofRows
private theorem box30493_5_gram51_run0_eq : (box30493_5_gram49_right.bind (run row30493Orientation.signs 30 0x31baa185b175a194a5b3a982a38281207120312092b69175a2b3a283b9539853b2532150a3b8b896b975b3759563b853985386538253635275325032)) = box30493_5_gram51_run0 := by decide +kernel

private theorem box30493_5_gram51_run : box30493_5_gram49_right.bind (run row30493Orientation.signs 30 0x31baa185b175a194a5b3a982a38281207120312092b69175a2b3a283b9539853b2532150a3b8b896b975b3759563b853985386538253635275325032) = box30493_5_gram51_run0 :=
  box30493_5_gram51_run0_eq

def box30493_5_gram51 : Tree 12 := .close 30 0x31baa185b175a194a5b3a982a38281207120312092b69175a2b3a283b9539853b2532150a3b8b896b975b3759563b853985386538253635275325032
private theorem box30493_5_gram51_checked : box30493_5_gram51.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram49_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram51_run (by decide +kernel)

def box30493_5_gram49 : Tree 12 := .split 7 0x71202150b3759563635275325032 3 5 (-94960812876796) box30493_5_gram50 box30493_5_gram51
private theorem box30493_5_gram49_checked : box30493_5_gram49.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram49_run box30493_5_gram49_left_eq box30493_5_gram49_right_eq box30493_5_gram50_checked box30493_5_gram51_checked

def box30493_5_gram41 : Tree 12 := .split 2 0xb2637032 3 5 (-100805217387497) box30493_5_gram42 box30493_5_gram49
private theorem box30493_5_gram41_checked : box30493_5_gram41.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram40_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram41_run box30493_5_gram41_left_eq box30493_5_gram41_right_eq box30493_5_gram42_checked box30493_5_gram49_checked

private def box30493_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram40_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_5_gram52_run0 : Option (Grid 12) := box30493_5_gram52_run0Rows.map Grid.ofRows
private theorem box30493_5_gram52_run0_eq : (box30493_5_gram40_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_5_gram52_run0 := by decide +kernel

private theorem box30493_5_gram52_run : box30493_5_gram40_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_5_gram52_run0 :=
  box30493_5_gram52_run0_eq

private def box30493_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram52_run0 0 0 3 5 (-100805217387497) false).map Grid.toRows)
private def box30493_5_gram52_left : Option (Grid 12) := box30493_5_gram52_leftRows.map Grid.ofRows
private theorem box30493_5_gram52_left_eq : splitChild? row30493Orientation.signs box30493_5_gram52_run0 0 0 3 5 (-100805217387497) false = box30493_5_gram52_left := by decide +kernel

private def box30493_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram52_run0 0 0 3 5 (-100805217387497) true).map Grid.toRows)
private def box30493_5_gram52_right : Option (Grid 12) := box30493_5_gram52_rightRows.map Grid.ofRows
private theorem box30493_5_gram52_right_eq : splitChild? row30493Orientation.signs box30493_5_gram52_run0 0 0 3 5 (-100805217387497) true = box30493_5_gram52_right := by decide +kernel

private def box30493_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram52_left.bind (run row30493Orientation.signs 7 0x4031765031208753215363525032))).map Grid.toRows)
private def box30493_5_gram53_run0 : Option (Grid 12) := box30493_5_gram53_run0Rows.map Grid.ofRows
private theorem box30493_5_gram53_run0_eq : (box30493_5_gram52_left.bind (run row30493Orientation.signs 7 0x4031765031208753215363525032)) = box30493_5_gram53_run0 := by decide +kernel

private theorem box30493_5_gram53_run : box30493_5_gram52_left.bind (run row30493Orientation.signs 7 0x4031765031208753215363525032) = box30493_5_gram53_run0 :=
  box30493_5_gram53_run0_eq

private def box30493_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram53_run0 0 0 2 3 (83272003855394) false).map Grid.toRows)
private def box30493_5_gram53_left : Option (Grid 12) := box30493_5_gram53_leftRows.map Grid.ofRows
private theorem box30493_5_gram53_left_eq : splitChild? row30493Orientation.signs box30493_5_gram53_run0 0 0 2 3 (83272003855394) false = box30493_5_gram53_left := by decide +kernel

private def box30493_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram53_run0 0 0 2 3 (83272003855394) true).map Grid.toRows)
private def box30493_5_gram53_right : Option (Grid 12) := box30493_5_gram53_rightRows.map Grid.ofRows
private theorem box30493_5_gram53_right_eq : splitChild? row30493Orientation.signs box30493_5_gram53_run0 0 0 2 3 (83272003855394) true = box30493_5_gram53_right := by decide +kernel

private def box30493_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram53_left.bind (run row30493Orientation.signs 32 0x806586b0b8a080bab0a8b075a063a061a6b0a063a061a6b0a680b560a3b8a083a041b375b075a1b3b860b560b160a3b8b375b175b075b860b56086507120b07580738753865363526052753270325032))).map Grid.toRows)
private def box30493_5_gram54_run0 : Option (Grid 12) := box30493_5_gram54_run0Rows.map Grid.ofRows
private theorem box30493_5_gram54_run0_eq : (box30493_5_gram53_left.bind (run row30493Orientation.signs 32 0x806586b0b8a080bab0a8b075a063a061a6b0a063a061a6b0a680b560a3b8a083a041b375b075a1b3b860b560b160a3b8b375b175b075b860b56086507120b07580738753865363526052753270325032)) = box30493_5_gram54_run0 := by decide +kernel

private def box30493_5_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram54_run0.bind (run row30493Orientation.signs 8 0x806586b0b8a080bab0a8b075a063a061))).map Grid.toRows)
private def box30493_5_gram54_run32 : Option (Grid 12) := box30493_5_gram54_run32Rows.map Grid.ofRows
private theorem box30493_5_gram54_run32_eq : (box30493_5_gram54_run0.bind (run row30493Orientation.signs 8 0x806586b0b8a080bab0a8b075a063a061)) = box30493_5_gram54_run32 := by decide +kernel

private theorem box30493_5_gram54_run : box30493_5_gram53_left.bind (run row30493Orientation.signs 40 0x806586b0b8a080bab0a8b075a063a061a6b0a063a061a6b0a680b560a3b8a083a041b375b075a1b3b860b560b160a3b8b375b175b075b860b56086507120b07580738753865363526052753270325032) = box30493_5_gram54_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x806586b0b8a080bab0a8b075a063a061a6b0a063a061a6b0a680b560a3b8a083a041b375b075a1b3b860b560b160a3b8b375b175b075b860b56086507120b07580738753865363526052753270325032 box30493_5_gram54_run0_eq (box30493_5_gram54_run32_eq)

def box30493_5_gram54 : Tree 12 := .close 40 0x806586b0b8a080bab0a8b075a063a061a6b0a063a061a6b0a680b560a3b8a083a041b375b075a1b3b860b560b160a3b8b375b175b075b860b56086507120b07580738753865363526052753270325032
private theorem box30493_5_gram54_checked : box30493_5_gram54.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram53_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram54_run (by decide +kernel)

private def box30493_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram53_right.bind (run row30493Orientation.signs 32 0xb8a0b860b0a8a086a063a061a6b0a041a680b075a1b3a083b153a3b8a185a5b3b860b560b160a3b8b375b07575324031b860816086503120b075807321537562635260528732763270325032))).map Grid.toRows)
private def box30493_5_gram55_run0 : Option (Grid 12) := box30493_5_gram55_run0Rows.map Grid.ofRows
private theorem box30493_5_gram55_run0_eq : (box30493_5_gram53_right.bind (run row30493Orientation.signs 32 0xb8a0b860b0a8a086a063a061a6b0a041a680b075a1b3a083b153a3b8a185a5b3b860b560b160a3b8b375b07575324031b860816086503120b075807321537562635260528732763270325032)) = box30493_5_gram55_run0 := by decide +kernel

private def box30493_5_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram55_run0.bind (run row30493Orientation.signs 6 0xb8a0b860b0a8a086a063a061))).map Grid.toRows)
private def box30493_5_gram55_run32 : Option (Grid 12) := box30493_5_gram55_run32Rows.map Grid.ofRows
private theorem box30493_5_gram55_run32_eq : (box30493_5_gram55_run0.bind (run row30493Orientation.signs 6 0xb8a0b860b0a8a086a063a061)) = box30493_5_gram55_run32 := by decide +kernel

private theorem box30493_5_gram55_run : box30493_5_gram53_right.bind (run row30493Orientation.signs 38 0xb8a0b860b0a8a086a063a061a6b0a041a680b075a1b3a083b153a3b8a185a5b3b860b560b160a3b8b375b07575324031b860816086503120b075807321537562635260528732763270325032) = box30493_5_gram55_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0xb8a0b860b0a8a086a063a061a6b0a041a680b075a1b3a083b153a3b8a185a5b3b860b560b160a3b8b375b07575324031b860816086503120b075807321537562635260528732763270325032 box30493_5_gram55_run0_eq (box30493_5_gram55_run32_eq)

def box30493_5_gram55 : Tree 12 := .close 38 0xb8a0b860b0a8a086a063a061a6b0a041a680b075a1b3a083b153a3b8a185a5b3b860b560b160a3b8b375b07575324031b860816086503120b075807321537562635260528732763270325032
private theorem box30493_5_gram55_checked : box30493_5_gram55.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram53_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram55_run (by decide +kernel)

def box30493_5_gram53 : Tree 12 := .split 7 0x4031765031208753215363525032 2 3 (83272003855394) box30493_5_gram54 box30493_5_gram55
private theorem box30493_5_gram53_checked : box30493_5_gram53.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram52_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram53_run box30493_5_gram53_left_eq box30493_5_gram53_right_eq box30493_5_gram54_checked box30493_5_gram55_checked

private theorem box30493_5_gram56_run : box30493_5_gram52_right.bind (run row30493Orientation.signs 0 0x0) = box30493_5_gram52_right :=
  run_from_zero row30493Orientation.signs 0 box30493_5_gram52_right

private def box30493_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram52_right 0 0 2 3 (83272003855394) false).map Grid.toRows)
private def box30493_5_gram56_left : Option (Grid 12) := box30493_5_gram56_leftRows.map Grid.ofRows
private theorem box30493_5_gram56_left_eq : splitChild? row30493Orientation.signs box30493_5_gram52_right 0 0 2 3 (83272003855394) false = box30493_5_gram56_left := by decide +kernel

private def box30493_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram52_right 0 0 2 3 (83272003855394) true).map Grid.toRows)
private def box30493_5_gram56_right : Option (Grid 12) := box30493_5_gram56_rightRows.map Grid.ofRows
private theorem box30493_5_gram56_right_eq : splitChild? row30493Orientation.signs box30493_5_gram52_right 0 0 2 3 (83272003855394) true = box30493_5_gram56_right := by decide +kernel

private def box30493_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram56_left.bind (run row30493Orientation.signs 32 0x71b57195b1a491a4a194b453a98254a14391a941a580a280b560a560a160a0b8b0a891a4a194a2b3a982a382a061a251a6b0b8a0a580a160a0b8a5b3a2b3a0b3a063a382a061a6b0b8a0a2b3a083a382a061a6b0a2b3a083a382a061a6b0a680a2b3a083a382a041a18591756175a5b3a2b3a28340318160812071203120a3b8928697839853b25398327632b8602150b375b0758073956387538653825363526052753270325032))).map Grid.toRows)
private def box30493_5_gram57_run0 : Option (Grid 12) := box30493_5_gram57_run0Rows.map Grid.ofRows
private theorem box30493_5_gram57_run0_eq : (box30493_5_gram56_left.bind (run row30493Orientation.signs 32 0x71b57195b1a491a4a194b453a98254a14391a941a580a280b560a560a160a0b8b0a891a4a194a2b3a982a382a061a251a6b0b8a0a580a160a0b8a5b3a2b3a0b3a063a382a061a6b0b8a0a2b3a083a382a061a6b0a2b3a083a382a061a6b0a680a2b3a083a382a041a18591756175a5b3a2b3a28340318160812071203120a3b8928697839853b25398327632b8602150b375b0758073956387538653825363526052753270325032)) = box30493_5_gram57_run0 := by decide +kernel

private def box30493_5_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram57_run0.bind (run row30493Orientation.signs 32 0x71b57195b1a491a4a194b453a98254a14391a941a580a280b560a560a160a0b8b0a891a4a194a2b3a982a382a061a251a6b0b8a0a580a160a0b8a5b3a2b3a0b3a063a382a061a6b0b8a0a2b3a083a382a061a6b0a2b3a083a382a061a6b0a680a2b3a083a382a041))).map Grid.toRows)
private def box30493_5_gram57_run32 : Option (Grid 12) := box30493_5_gram57_run32Rows.map Grid.ofRows
private theorem box30493_5_gram57_run32_eq : (box30493_5_gram57_run0.bind (run row30493Orientation.signs 32 0x71b57195b1a491a4a194b453a98254a14391a941a580a280b560a560a160a0b8b0a891a4a194a2b3a982a382a061a251a6b0b8a0a580a160a0b8a5b3a2b3a0b3a063a382a061a6b0b8a0a2b3a083a382a061a6b0a2b3a083a382a061a6b0a680a2b3a083a382a041)) = box30493_5_gram57_run32 := by decide +kernel

private def box30493_5_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram57_run32.bind (run row30493Orientation.signs 20 0x71b57195b1a491a4a194b453a98254a14391a941a580a280b560a560a160a0b8b0a891a4a194a2b3))).map Grid.toRows)
private def box30493_5_gram57_run64 : Option (Grid 12) := box30493_5_gram57_run64Rows.map Grid.ofRows
private theorem box30493_5_gram57_run64_eq : (box30493_5_gram57_run32.bind (run row30493Orientation.signs 20 0x71b57195b1a491a4a194b453a98254a14391a941a580a280b560a560a160a0b8b0a891a4a194a2b3)) = box30493_5_gram57_run64 := by decide +kernel

private theorem box30493_5_gram57_run : box30493_5_gram56_left.bind (run row30493Orientation.signs 84 0x71b57195b1a491a4a194b453a98254a14391a941a580a280b560a560a160a0b8b0a891a4a194a2b3a982a382a061a251a6b0b8a0a580a160a0b8a5b3a2b3a0b3a063a382a061a6b0b8a0a2b3a083a382a061a6b0a2b3a083a382a061a6b0a680a2b3a083a382a041a18591756175a5b3a2b3a28340318160812071203120a3b8928697839853b25398327632b8602150b375b0758073956387538653825363526052753270325032) = box30493_5_gram57_run64 :=
  run_from_eq row30493Orientation.signs 32 52 0x71b57195b1a491a4a194b453a98254a14391a941a580a280b560a560a160a0b8b0a891a4a194a2b3a982a382a061a251a6b0b8a0a580a160a0b8a5b3a2b3a0b3a063a382a061a6b0b8a0a2b3a083a382a061a6b0a2b3a083a382a061a6b0a680a2b3a083a382a041a18591756175a5b3a2b3a28340318160812071203120a3b8928697839853b25398327632b8602150b375b0758073956387538653825363526052753270325032 box30493_5_gram57_run0_eq (run_from_eq row30493Orientation.signs 32 20 0x71b57195b1a491a4a194b453a98254a14391a941a580a280b560a560a160a0b8b0a891a4a194a2b3a982a382a061a251a6b0b8a0a580a160a0b8a5b3a2b3a0b3a063a382a061a6b0b8a0a2b3a083a382a061a6b0a2b3a083a382a061a6b0a680a2b3a083a382a041 box30493_5_gram57_run32_eq (box30493_5_gram57_run64_eq))

def box30493_5_gram57 : Tree 12 := .close 84 0x71b57195b1a491a4a194b453a98254a14391a941a580a280b560a560a160a0b8b0a891a4a194a2b3a982a382a061a251a6b0b8a0a580a160a0b8a5b3a2b3a0b3a063a382a061a6b0b8a0a2b3a083a382a061a6b0a2b3a083a382a061a6b0a680a2b3a083a382a041a18591756175a5b3a2b3a28340318160812071203120a3b8928697839853b25398327632b8602150b375b0758073956387538653825363526052753270325032
private theorem box30493_5_gram57_checked : box30493_5_gram57.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram56_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram57_run (by decide +kernel)

private def box30493_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram56_right.bind (run row30493Orientation.signs 32 0x821081ba80baa1b8b1a8a185a5b3a061a6b0b8a0b860b560b160a3b8b0a8a063a061a6b0b8a0a680b075a083a041b560a185b075a5b340313120a3b8b375b860b56081602150b075807387538653215363526052753270325032))).map Grid.toRows)
private def box30493_5_gram58_run0 : Option (Grid 12) := box30493_5_gram58_run0Rows.map Grid.ofRows
private theorem box30493_5_gram58_run0_eq : (box30493_5_gram56_right.bind (run row30493Orientation.signs 32 0x821081ba80baa1b8b1a8a185a5b3a061a6b0b8a0b860b560b160a3b8b0a8a063a061a6b0b8a0a680b075a083a041b560a185b075a5b340313120a3b8b375b860b56081602150b075807387538653215363526052753270325032)) = box30493_5_gram58_run0 := by decide +kernel

private def box30493_5_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram58_run0.bind (run row30493Orientation.signs 13 0x821081ba80baa1b8b1a8a185a5b3a061a6b0b8a0b860b560b160))).map Grid.toRows)
private def box30493_5_gram58_run32 : Option (Grid 12) := box30493_5_gram58_run32Rows.map Grid.ofRows
private theorem box30493_5_gram58_run32_eq : (box30493_5_gram58_run0.bind (run row30493Orientation.signs 13 0x821081ba80baa1b8b1a8a185a5b3a061a6b0b8a0b860b560b160)) = box30493_5_gram58_run32 := by decide +kernel

private theorem box30493_5_gram58_run : box30493_5_gram56_right.bind (run row30493Orientation.signs 45 0x821081ba80baa1b8b1a8a185a5b3a061a6b0b8a0b860b560b160a3b8b0a8a063a061a6b0b8a0a680b075a083a041b560a185b075a5b340313120a3b8b375b860b56081602150b075807387538653215363526052753270325032) = box30493_5_gram58_run32 :=
  run_from_eq row30493Orientation.signs 32 13 0x821081ba80baa1b8b1a8a185a5b3a061a6b0b8a0b860b560b160a3b8b0a8a063a061a6b0b8a0a680b075a083a041b560a185b075a5b340313120a3b8b375b860b56081602150b075807387538653215363526052753270325032 box30493_5_gram58_run0_eq (box30493_5_gram58_run32_eq)

def box30493_5_gram58 : Tree 12 := .close 45 0x821081ba80baa1b8b1a8a185a5b3a061a6b0b8a0b860b560b160a3b8b0a8a063a061a6b0b8a0a680b075a083a041b560a185b075a5b340313120a3b8b375b860b56081602150b075807387538653215363526052753270325032
private theorem box30493_5_gram58_checked : box30493_5_gram58.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram56_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram58_run (by decide +kernel)

def box30493_5_gram56 : Tree 12 := .split 0 0x0 2 3 (83272003855394) box30493_5_gram57 box30493_5_gram58
private theorem box30493_5_gram56_checked : box30493_5_gram56.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram52_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram56_run box30493_5_gram56_left_eq box30493_5_gram56_right_eq box30493_5_gram57_checked box30493_5_gram58_checked

def box30493_5_gram52 : Tree 12 := .split 1 0x7032 3 5 (-100805217387497) box30493_5_gram53 box30493_5_gram56
private theorem box30493_5_gram52_checked : box30493_5_gram52.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram40_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram52_run box30493_5_gram52_left_eq box30493_5_gram52_right_eq box30493_5_gram53_checked box30493_5_gram56_checked

def box30493_5_gram40 : Tree 12 := .split 2 0xb3613120 2 3 (77427599344693) box30493_5_gram41 box30493_5_gram52
theorem box30493_5_gram40_checked : box30493_5_gram40.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram39_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram40_run box30493_5_gram40_left_eq box30493_5_gram40_right_eq box30493_5_gram41_checked box30493_5_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
