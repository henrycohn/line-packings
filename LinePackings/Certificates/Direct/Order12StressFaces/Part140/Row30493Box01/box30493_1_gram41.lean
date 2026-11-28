module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.Bounds

/-! # Gram checks for row 30493 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram40_left.bind (run row30493Orientation.signs 3 0x879298327032))).map Grid.toRows)
private def box30493_1_gram41_run0 : Option (Grid 12) := box30493_1_gram41_run0Rows.map Grid.ofRows
private theorem box30493_1_gram41_run0_eq : (box30493_1_gram40_left.bind (run row30493Orientation.signs 3 0x879298327032)) = box30493_1_gram41_run0 := by decide +kernel

private theorem box30493_1_gram41_run : box30493_1_gram40_left.bind (run row30493Orientation.signs 3 0x879298327032) = box30493_1_gram41_run0 :=
  box30493_1_gram41_run0_eq

private def box30493_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram41_run0 0 0 3 5 (-85872992000668) false).map Grid.toRows)
private def box30493_1_gram41_left : Option (Grid 12) := box30493_1_gram41_leftRows.map Grid.ofRows
private theorem box30493_1_gram41_left_eq : splitChild? row30493Orientation.signs box30493_1_gram41_run0 0 0 3 5 (-85872992000668) false = box30493_1_gram41_left := by decide +kernel

private def box30493_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram41_run0 0 0 3 5 (-85872992000668) true).map Grid.toRows)
private def box30493_1_gram41_right : Option (Grid 12) := box30493_1_gram41_rightRows.map Grid.ofRows
private theorem box30493_1_gram41_right_eq : splitChild? row30493Orientation.signs box30493_1_gram41_run0 0 0 3 5 (-85872992000668) true = box30493_1_gram41_right := by decide +kernel

private theorem box30493_1_gram42_run : box30493_1_gram41_left.bind (run row30493Orientation.signs 0 0x0) = box30493_1_gram41_left :=
  run_from_zero row30493Orientation.signs 0 box30493_1_gram41_left

private def box30493_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram41_left 0 0 2 3 (74007615705495) false).map Grid.toRows)
private def box30493_1_gram42_left : Option (Grid 12) := box30493_1_gram42_leftRows.map Grid.ofRows
private theorem box30493_1_gram42_left_eq : splitChild? row30493Orientation.signs box30493_1_gram41_left 0 0 2 3 (74007615705495) false = box30493_1_gram42_left := by decide +kernel

private def box30493_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram41_left 0 0 2 3 (74007615705495) true).map Grid.toRows)
private def box30493_1_gram42_right : Option (Grid 12) := box30493_1_gram42_rightRows.map Grid.ofRows
private theorem box30493_1_gram42_right_eq : splitChild? row30493Orientation.signs box30493_1_gram41_left 0 0 2 3 (74007615705495) true = box30493_1_gram42_right := by decide +kernel

private def box30493_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram42_left.bind (run row30493Orientation.signs 2 0xb3757532))).map Grid.toRows)
private def box30493_1_gram43_run0 : Option (Grid 12) := box30493_1_gram43_run0Rows.map Grid.ofRows
private theorem box30493_1_gram43_run0_eq : (box30493_1_gram42_left.bind (run row30493Orientation.signs 2 0xb3757532)) = box30493_1_gram43_run0 := by decide +kernel

private theorem box30493_1_gram43_run : box30493_1_gram42_left.bind (run row30493Orientation.signs 2 0xb3757532) = box30493_1_gram43_run0 :=
  box30493_1_gram43_run0_eq

private def box30493_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram43_run0 0 0 3 5 (-97738368295839) false).map Grid.toRows)
private def box30493_1_gram43_left : Option (Grid 12) := box30493_1_gram43_leftRows.map Grid.ofRows
private theorem box30493_1_gram43_left_eq : splitChild? row30493Orientation.signs box30493_1_gram43_run0 0 0 3 5 (-97738368295839) false = box30493_1_gram43_left := by decide +kernel

private def box30493_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram43_run0 0 0 3 5 (-97738368295839) true).map Grid.toRows)
private def box30493_1_gram43_right : Option (Grid 12) := box30493_1_gram43_rightRows.map Grid.ofRows
private theorem box30493_1_gram43_right_eq : splitChild? row30493Orientation.signs box30493_1_gram43_run0 0 0 3 5 (-97738368295839) true = box30493_1_gram43_right := by decide +kernel

private def box30493_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram43_left.bind (run row30493Orientation.signs 1 0xb853))).map Grid.toRows)
private def box30493_1_gram44_run0 : Option (Grid 12) := box30493_1_gram44_run0Rows.map Grid.ofRows
private theorem box30493_1_gram44_run0_eq : (box30493_1_gram43_left.bind (run row30493Orientation.signs 1 0xb853)) = box30493_1_gram44_run0 := by decide +kernel

private theorem box30493_1_gram44_run : box30493_1_gram43_left.bind (run row30493Orientation.signs 1 0xb853) = box30493_1_gram44_run0 :=
  box30493_1_gram44_run0_eq

private def box30493_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram44_run0 0 0 2 3 (68074927557909) false).map Grid.toRows)
private def box30493_1_gram44_left : Option (Grid 12) := box30493_1_gram44_leftRows.map Grid.ofRows
private theorem box30493_1_gram44_left_eq : splitChild? row30493Orientation.signs box30493_1_gram44_run0 0 0 2 3 (68074927557909) false = box30493_1_gram44_left := by decide +kernel

private def box30493_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram44_run0 0 0 2 3 (68074927557909) true).map Grid.toRows)
private def box30493_1_gram44_right : Option (Grid 12) := box30493_1_gram44_rightRows.map Grid.ofRows
private theorem box30493_1_gram44_right_eq : splitChild? row30493Orientation.signs box30493_1_gram44_run0 0 0 2 3 (68074927557909) true = box30493_1_gram44_right := by decide +kernel

private def box30493_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram44_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a382a185b1759175a5b3a2b3816071203120a3b8a2b7a7b3b8602150a3b8b896b975b375b07580739563b263875386538253635260529832753270325032))).map Grid.toRows)
private def box30493_1_gram45_run0 : Option (Grid 12) := box30493_1_gram45_run0Rows.map Grid.ofRows
private theorem box30493_1_gram45_run0_eq : (box30493_1_gram44_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a382a185b1759175a5b3a2b3816071203120a3b8a2b7a7b3b8602150a3b8b896b975b375b07580739563b263875386538253635260529832753270325032)) = box30493_1_gram45_run0 := by decide +kernel

private def box30493_1_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram45_run0.bind (run row30493Orientation.signs 3 0xa194a1b3b1a3))).map Grid.toRows)
private def box30493_1_gram45_run32 : Option (Grid 12) := box30493_1_gram45_run32Rows.map Grid.ofRows
private theorem box30493_1_gram45_run32_eq : (box30493_1_gram45_run0.bind (run row30493Orientation.signs 3 0xa194a1b3b1a3)) = box30493_1_gram45_run32 := by decide +kernel

private theorem box30493_1_gram45_run : box30493_1_gram44_left.bind (run row30493Orientation.signs 35 0xa194a1b3b1a3a982a382a185b1759175a5b3a2b3816071203120a3b8a2b7a7b3b8602150a3b8b896b975b375b07580739563b263875386538253635260529832753270325032) = box30493_1_gram45_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0xa194a1b3b1a3a982a382a185b1759175a5b3a2b3816071203120a3b8a2b7a7b3b8602150a3b8b896b975b375b07580739563b263875386538253635260529832753270325032 box30493_1_gram45_run0_eq (box30493_1_gram45_run32_eq)

def box30493_1_gram45 : Tree 12 := .close 35 0xa194a1b3b1a3a982a382a185b1759175a5b3a2b3816071203120a3b8a2b7a7b3b8602150a3b8b896b975b375b07580739563b263875386538253635260529832753270325032
private theorem box30493_1_gram45_checked : box30493_1_gram45.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram44_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram45_run (by decide +kernel)

private def box30493_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram44_right.bind (run row30493Orientation.signs 31 0xa194a1b3a982a382b1759175a2b3a283973271203120a3b892869853b860b160b375b0758073956387538653b25382532153635260529532753270325032))).map Grid.toRows)
private def box30493_1_gram46_run0 : Option (Grid 12) := box30493_1_gram46_run0Rows.map Grid.ofRows
private theorem box30493_1_gram46_run0_eq : (box30493_1_gram44_right.bind (run row30493Orientation.signs 31 0xa194a1b3a982a382b1759175a2b3a283973271203120a3b892869853b860b160b375b0758073956387538653b25382532153635260529532753270325032)) = box30493_1_gram46_run0 := by decide +kernel

private theorem box30493_1_gram46_run : box30493_1_gram44_right.bind (run row30493Orientation.signs 31 0xa194a1b3a982a382b1759175a2b3a283973271203120a3b892869853b860b160b375b0758073956387538653b25382532153635260529532753270325032) = box30493_1_gram46_run0 :=
  box30493_1_gram46_run0_eq

def box30493_1_gram46 : Tree 12 := .close 31 0xa194a1b3a982a382b1759175a2b3a283973271203120a3b892869853b860b160b375b0758073956387538653b25382532153635260529532753270325032
private theorem box30493_1_gram46_checked : box30493_1_gram46.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram44_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram46_run (by decide +kernel)

def box30493_1_gram44 : Tree 12 := .split 1 0xb853 2 3 (68074927557909) box30493_1_gram45 box30493_1_gram46
private theorem box30493_1_gram44_checked : box30493_1_gram44.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram43_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram44_run box30493_1_gram44_left_eq box30493_1_gram44_right_eq box30493_1_gram45_checked box30493_1_gram46_checked

private def box30493_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram43_right.bind (run row30493Orientation.signs 32 0x31bab1a8a194a1b3a982a382a185b1759175a2b37160812071203120a3b8a2b7a7b3a5b3b8539853b2537632b8602150a3b8b375b07580739563b853875386537653825363526052953275325032))).map Grid.toRows)
private def box30493_1_gram47_run0 : Option (Grid 12) := box30493_1_gram47_run0Rows.map Grid.ofRows
private theorem box30493_1_gram47_run0_eq : (box30493_1_gram43_right.bind (run row30493Orientation.signs 32 0x31bab1a8a194a1b3a982a382a185b1759175a2b37160812071203120a3b8a2b7a7b3a5b3b8539853b2537632b8602150a3b8b375b07580739563b853875386537653825363526052953275325032)) = box30493_1_gram47_run0 := by decide +kernel

private def box30493_1_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram47_run0.bind (run row30493Orientation.signs 7 0x31bab1a8a194a1b3a982a382a185))).map Grid.toRows)
private def box30493_1_gram47_run32 : Option (Grid 12) := box30493_1_gram47_run32Rows.map Grid.ofRows
private theorem box30493_1_gram47_run32_eq : (box30493_1_gram47_run0.bind (run row30493Orientation.signs 7 0x31bab1a8a194a1b3a982a382a185)) = box30493_1_gram47_run32 := by decide +kernel

private theorem box30493_1_gram47_run : box30493_1_gram43_right.bind (run row30493Orientation.signs 39 0x31bab1a8a194a1b3a982a382a185b1759175a2b37160812071203120a3b8a2b7a7b3a5b3b8539853b2537632b8602150a3b8b375b07580739563b853875386537653825363526052953275325032) = box30493_1_gram47_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0x31bab1a8a194a1b3a982a382a185b1759175a2b37160812071203120a3b8a2b7a7b3a5b3b8539853b2537632b8602150a3b8b375b07580739563b853875386537653825363526052953275325032 box30493_1_gram47_run0_eq (box30493_1_gram47_run32_eq)

def box30493_1_gram47 : Tree 12 := .close 39 0x31bab1a8a194a1b3a982a382a185b1759175a2b37160812071203120a3b8a2b7a7b3a5b3b8539853b2537632b8602150a3b8b375b07580739563b853875386537653825363526052953275325032
private theorem box30493_1_gram47_checked : box30493_1_gram47.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram43_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram47_run (by decide +kernel)

def box30493_1_gram43 : Tree 12 := .split 2 0xb3757532 3 5 (-97738368295839) box30493_1_gram44 box30493_1_gram47
private theorem box30493_1_gram43_checked : box30493_1_gram43.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram42_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram43_run box30493_1_gram43_left_eq box30493_1_gram43_right_eq box30493_1_gram44_checked box30493_1_gram47_checked

private def box30493_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram42_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_1_gram48_run0 : Option (Grid 12) := box30493_1_gram48_run0Rows.map Grid.ofRows
private theorem box30493_1_gram48_run0_eq : (box30493_1_gram42_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_1_gram48_run0 := by decide +kernel

private theorem box30493_1_gram48_run : box30493_1_gram42_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_1_gram48_run0 :=
  box30493_1_gram48_run0_eq

private def box30493_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram48_run0 0 0 3 5 (-97738368295839) false).map Grid.toRows)
private def box30493_1_gram48_left : Option (Grid 12) := box30493_1_gram48_leftRows.map Grid.ofRows
private theorem box30493_1_gram48_left_eq : splitChild? row30493Orientation.signs box30493_1_gram48_run0 0 0 3 5 (-97738368295839) false = box30493_1_gram48_left := by decide +kernel

private def box30493_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram48_run0 0 0 3 5 (-97738368295839) true).map Grid.toRows)
private def box30493_1_gram48_right : Option (Grid 12) := box30493_1_gram48_rightRows.map Grid.ofRows
private theorem box30493_1_gram48_right_eq : splitChild? row30493Orientation.signs box30493_1_gram48_run0 0 0 3 5 (-97738368295839) true = box30493_1_gram48_right := by decide +kernel

private def box30493_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram48_left.bind (run row30493Orientation.signs 4 0xb853b37521537532))).map Grid.toRows)
private def box30493_1_gram49_run0 : Option (Grid 12) := box30493_1_gram49_run0Rows.map Grid.ofRows
private theorem box30493_1_gram49_run0_eq : (box30493_1_gram48_left.bind (run row30493Orientation.signs 4 0xb853b37521537532)) = box30493_1_gram49_run0 := by decide +kernel

private theorem box30493_1_gram49_run : box30493_1_gram48_left.bind (run row30493Orientation.signs 4 0xb853b37521537532) = box30493_1_gram49_run0 :=
  box30493_1_gram49_run0_eq

private def box30493_1_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram49_run0 0 0 2 3 (79940303853080) false).map Grid.toRows)
private def box30493_1_gram49_left : Option (Grid 12) := box30493_1_gram49_leftRows.map Grid.ofRows
private theorem box30493_1_gram49_left_eq : splitChild? row30493Orientation.signs box30493_1_gram49_run0 0 0 2 3 (79940303853080) false = box30493_1_gram49_left := by decide +kernel

private def box30493_1_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram49_run0 0 0 2 3 (79940303853080) true).map Grid.toRows)
private def box30493_1_gram49_right : Option (Grid 12) := box30493_1_gram49_rightRows.map Grid.ofRows
private theorem box30493_1_gram49_right_eq : splitChild? row30493Orientation.signs box30493_1_gram49_run0 0 0 2 3 (79940303853080) true = box30493_1_gram49_right := by decide +kernel

private def box30493_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram49_left.bind (run row30493Orientation.signs 32 0xa185a194a5b3a982a382a581b56081ba9286a185a5b3a2b3a283a3b8b375b1759175b0759853b2539732b860b560b16081607120b0758073956387538653825363526052753270325032))).map Grid.toRows)
private def box30493_1_gram50_run0 : Option (Grid 12) := box30493_1_gram50_run0Rows.map Grid.ofRows
private theorem box30493_1_gram50_run0_eq : (box30493_1_gram49_left.bind (run row30493Orientation.signs 32 0xa185a194a5b3a982a382a581b56081ba9286a185a5b3a2b3a283a3b8b375b1759175b0759853b2539732b860b560b16081607120b0758073956387538653825363526052753270325032)) = box30493_1_gram50_run0 := by decide +kernel

private def box30493_1_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram50_run0.bind (run row30493Orientation.signs 5 0xa185a194a5b3a982a382))).map Grid.toRows)
private def box30493_1_gram50_run32 : Option (Grid 12) := box30493_1_gram50_run32Rows.map Grid.ofRows
private theorem box30493_1_gram50_run32_eq : (box30493_1_gram50_run0.bind (run row30493Orientation.signs 5 0xa185a194a5b3a982a382)) = box30493_1_gram50_run32 := by decide +kernel

private theorem box30493_1_gram50_run : box30493_1_gram49_left.bind (run row30493Orientation.signs 37 0xa185a194a5b3a982a382a581b56081ba9286a185a5b3a2b3a283a3b8b375b1759175b0759853b2539732b860b560b16081607120b0758073956387538653825363526052753270325032) = box30493_1_gram50_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0xa185a194a5b3a982a382a581b56081ba9286a185a5b3a2b3a283a3b8b375b1759175b0759853b2539732b860b560b16081607120b0758073956387538653825363526052753270325032 box30493_1_gram50_run0_eq (box30493_1_gram50_run32_eq)

def box30493_1_gram50 : Tree 12 := .close 37 0xa185a194a5b3a982a382a581b56081ba9286a185a5b3a2b3a283a3b8b375b1759175b0759853b2539732b860b560b16081607120b0758073956387538653825363526052753270325032
private theorem box30493_1_gram50_checked : box30493_1_gram50.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram49_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram50_run (by decide +kernel)

private def box30493_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram49_right.bind (run row30493Orientation.signs 32 0xa086a0b5a5b3a3b1a581a061a6b03180b56081baa6b5a185b075b1a4a5b3a083a041b480b860b560b16084baa3b8b496a185b375b075a5b3b953b860b56081606410a3b8b375b075807395638753865363526052953275327032503240313120))).map Grid.toRows)
private def box30493_1_gram51_run0 : Option (Grid 12) := box30493_1_gram51_run0Rows.map Grid.ofRows
private theorem box30493_1_gram51_run0_eq : (box30493_1_gram49_right.bind (run row30493Orientation.signs 32 0xa086a0b5a5b3a3b1a581a061a6b03180b56081baa6b5a185b075b1a4a5b3a083a041b480b860b560b16084baa3b8b496a185b375b075a5b3b953b860b56081606410a3b8b375b075807395638753865363526052953275327032503240313120)) = box30493_1_gram51_run0 := by decide +kernel

private def box30493_1_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram51_run0.bind (run row30493Orientation.signs 16 0xa086a0b5a5b3a3b1a581a061a6b03180b56081baa6b5a185b075b1a4a5b3a083))).map Grid.toRows)
private def box30493_1_gram51_run32 : Option (Grid 12) := box30493_1_gram51_run32Rows.map Grid.ofRows
private theorem box30493_1_gram51_run32_eq : (box30493_1_gram51_run0.bind (run row30493Orientation.signs 16 0xa086a0b5a5b3a3b1a581a061a6b03180b56081baa6b5a185b075b1a4a5b3a083)) = box30493_1_gram51_run32 := by decide +kernel

private theorem box30493_1_gram51_run : box30493_1_gram49_right.bind (run row30493Orientation.signs 48 0xa086a0b5a5b3a3b1a581a061a6b03180b56081baa6b5a185b075b1a4a5b3a083a041b480b860b560b16084baa3b8b496a185b375b075a5b3b953b860b56081606410a3b8b375b075807395638753865363526052953275327032503240313120) = box30493_1_gram51_run32 :=
  run_from_eq row30493Orientation.signs 32 16 0xa086a0b5a5b3a3b1a581a061a6b03180b56081baa6b5a185b075b1a4a5b3a083a041b480b860b560b16084baa3b8b496a185b375b075a5b3b953b860b56081606410a3b8b375b075807395638753865363526052953275327032503240313120 box30493_1_gram51_run0_eq (box30493_1_gram51_run32_eq)

def box30493_1_gram51 : Tree 12 := .close 48 0xa086a0b5a5b3a3b1a581a061a6b03180b56081baa6b5a185b075b1a4a5b3a083a041b480b860b560b16084baa3b8b496a185b375b075a5b3b953b860b56081606410a3b8b375b075807395638753865363526052953275327032503240313120
private theorem box30493_1_gram51_checked : box30493_1_gram51.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram49_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram51_run (by decide +kernel)

def box30493_1_gram49 : Tree 12 := .split 4 0xb853b37521537532 2 3 (79940303853080) box30493_1_gram50 box30493_1_gram51
private theorem box30493_1_gram49_checked : box30493_1_gram49.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram48_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram49_run box30493_1_gram49_left_eq box30493_1_gram49_right_eq box30493_1_gram50_checked box30493_1_gram51_checked

private def box30493_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram48_right.bind (run row30493Orientation.signs 19 0xa185a5b3a3b8b8539853b86081602150b375b075807395638753865321536352605275325032))).map Grid.toRows)
private def box30493_1_gram52_run0 : Option (Grid 12) := box30493_1_gram52_run0Rows.map Grid.ofRows
private theorem box30493_1_gram52_run0_eq : (box30493_1_gram48_right.bind (run row30493Orientation.signs 19 0xa185a5b3a3b8b8539853b86081602150b375b075807395638753865321536352605275325032)) = box30493_1_gram52_run0 := by decide +kernel

private theorem box30493_1_gram52_run : box30493_1_gram48_right.bind (run row30493Orientation.signs 19 0xa185a5b3a3b8b8539853b86081602150b375b075807395638753865321536352605275325032) = box30493_1_gram52_run0 :=
  box30493_1_gram52_run0_eq

private def box30493_1_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram52_run0 0 0 2 3 (79940303853080) false).map Grid.toRows)
private def box30493_1_gram52_left : Option (Grid 12) := box30493_1_gram52_leftRows.map Grid.ofRows
private theorem box30493_1_gram52_left_eq : splitChild? row30493Orientation.signs box30493_1_gram52_run0 0 0 2 3 (79940303853080) false = box30493_1_gram52_left := by decide +kernel

private def box30493_1_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram52_run0 0 0 2 3 (79940303853080) true).map Grid.toRows)
private def box30493_1_gram52_right : Option (Grid 12) := box30493_1_gram52_rightRows.map Grid.ofRows
private theorem box30493_1_gram52_right_eq : splitChild? row30493Orientation.signs box30493_1_gram52_run0 0 0 2 3 (79940303853080) true = box30493_1_gram52_right := by decide +kernel

private def box30493_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram52_left.bind (run row30493Orientation.signs 26 0xa194a1b3a982a3829286b1759175a2b398539753b253a253983271203120a3b8b896b975b3759563865382536352953275327032))).map Grid.toRows)
private def box30493_1_gram53_run0 : Option (Grid 12) := box30493_1_gram53_run0Rows.map Grid.ofRows
private theorem box30493_1_gram53_run0_eq : (box30493_1_gram52_left.bind (run row30493Orientation.signs 26 0xa194a1b3a982a3829286b1759175a2b398539753b253a253983271203120a3b8b896b975b3759563865382536352953275327032)) = box30493_1_gram53_run0 := by decide +kernel

private theorem box30493_1_gram53_run : box30493_1_gram52_left.bind (run row30493Orientation.signs 26 0xa194a1b3a982a3829286b1759175a2b398539753b253a253983271203120a3b8b896b975b3759563865382536352953275327032) = box30493_1_gram53_run0 :=
  box30493_1_gram53_run0_eq

def box30493_1_gram53 : Tree 12 := .close 26 0xa194a1b3a982a3829286b1759175a2b398539753b253a253983271203120a3b8b896b975b3759563865382536352953275327032
private theorem box30493_1_gram53_checked : box30493_1_gram53.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram52_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram53_run (by decide +kernel)

private def box30493_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram52_right.bind (run row30493Orientation.signs 32 0x10a6a186a0866185a194a982a061a6b086b0a2b0b8a0a680b230812081bab0a8a2b79286a076a185b17591756175a5b380739853b253973287327632a761a061a6b0a680b860b16081607650215081207120a3b89286b375b075a0838073956387538653825321536352605298327632753270325032a04140313120))).map Grid.toRows)
private def box30493_1_gram54_run0 : Option (Grid 12) := box30493_1_gram54_run0Rows.map Grid.ofRows
private theorem box30493_1_gram54_run0_eq : (box30493_1_gram52_right.bind (run row30493Orientation.signs 32 0x10a6a186a0866185a194a982a061a6b086b0a2b0b8a0a680b230812081bab0a8a2b79286a076a185b17591756175a5b380739853b253973287327632a761a061a6b0a680b860b16081607650215081207120a3b89286b375b075a0838073956387538653825321536352605298327632753270325032a04140313120)) = box30493_1_gram54_run0 := by decide +kernel

private def box30493_1_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram54_run0.bind (run row30493Orientation.signs 30 0x10a6a186a0866185a194a982a061a6b086b0a2b0b8a0a680b230812081bab0a8a2b79286a076a185b17591756175a5b380739853b253973287327632))).map Grid.toRows)
private def box30493_1_gram54_run32 : Option (Grid 12) := box30493_1_gram54_run32Rows.map Grid.ofRows
private theorem box30493_1_gram54_run32_eq : (box30493_1_gram54_run0.bind (run row30493Orientation.signs 30 0x10a6a186a0866185a194a982a061a6b086b0a2b0b8a0a680b230812081bab0a8a2b79286a076a185b17591756175a5b380739853b253973287327632)) = box30493_1_gram54_run32 := by decide +kernel

private theorem box30493_1_gram54_run : box30493_1_gram52_right.bind (run row30493Orientation.signs 62 0x10a6a186a0866185a194a982a061a6b086b0a2b0b8a0a680b230812081bab0a8a2b79286a076a185b17591756175a5b380739853b253973287327632a761a061a6b0a680b860b16081607650215081207120a3b89286b375b075a0838073956387538653825321536352605298327632753270325032a04140313120) = box30493_1_gram54_run32 :=
  run_from_eq row30493Orientation.signs 32 30 0x10a6a186a0866185a194a982a061a6b086b0a2b0b8a0a680b230812081bab0a8a2b79286a076a185b17591756175a5b380739853b253973287327632a761a061a6b0a680b860b16081607650215081207120a3b89286b375b075a0838073956387538653825321536352605298327632753270325032a04140313120 box30493_1_gram54_run0_eq (box30493_1_gram54_run32_eq)

def box30493_1_gram54 : Tree 12 := .close 62 0x10a6a186a0866185a194a982a061a6b086b0a2b0b8a0a680b230812081bab0a8a2b79286a076a185b17591756175a5b380739853b253973287327632a761a061a6b0a680b860b16081607650215081207120a3b89286b375b075a0838073956387538653825321536352605298327632753270325032a04140313120
private theorem box30493_1_gram54_checked : box30493_1_gram54.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram52_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram54_run (by decide +kernel)

def box30493_1_gram52 : Tree 12 := .split 19 0xa185a5b3a3b8b8539853b86081602150b375b075807395638753865321536352605275325032 2 3 (79940303853080) box30493_1_gram53 box30493_1_gram54
private theorem box30493_1_gram52_checked : box30493_1_gram52.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram48_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram52_run box30493_1_gram52_left_eq box30493_1_gram52_right_eq box30493_1_gram53_checked box30493_1_gram54_checked

def box30493_1_gram48 : Tree 12 := .split 1 0x7032 3 5 (-97738368295839) box30493_1_gram49 box30493_1_gram52
private theorem box30493_1_gram48_checked : box30493_1_gram48.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram42_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram48_run box30493_1_gram48_left_eq box30493_1_gram48_right_eq box30493_1_gram49_checked box30493_1_gram52_checked

def box30493_1_gram42 : Tree 12 := .split 0 0x0 2 3 (74007615705495) box30493_1_gram43 box30493_1_gram48
private theorem box30493_1_gram42_checked : box30493_1_gram42.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram41_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram42_run box30493_1_gram42_left_eq box30493_1_gram42_right_eq box30493_1_gram43_checked box30493_1_gram48_checked

private def box30493_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram41_right.bind (run row30493Orientation.signs 4 0xb375507395636352))).map Grid.toRows)
private def box30493_1_gram55_run0 : Option (Grid 12) := box30493_1_gram55_run0Rows.map Grid.ofRows
private theorem box30493_1_gram55_run0_eq : (box30493_1_gram41_right.bind (run row30493Orientation.signs 4 0xb375507395636352)) = box30493_1_gram55_run0 := by decide +kernel

private theorem box30493_1_gram55_run : box30493_1_gram41_right.bind (run row30493Orientation.signs 4 0xb375507395636352) = box30493_1_gram55_run0 :=
  box30493_1_gram55_run0_eq

private def box30493_1_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram55_run0 0 0 3 5 (-74007615705497) false).map Grid.toRows)
private def box30493_1_gram55_left : Option (Grid 12) := box30493_1_gram55_leftRows.map Grid.ofRows
private theorem box30493_1_gram55_left_eq : splitChild? row30493Orientation.signs box30493_1_gram55_run0 0 0 3 5 (-74007615705497) false = box30493_1_gram55_left := by decide +kernel

private def box30493_1_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram55_run0 0 0 3 5 (-74007615705497) true).map Grid.toRows)
private def box30493_1_gram55_right : Option (Grid 12) := box30493_1_gram55_rightRows.map Grid.ofRows
private theorem box30493_1_gram55_right_eq : splitChild? row30493Orientation.signs box30493_1_gram55_run0 0 0 3 5 (-74007615705497) true = box30493_1_gram55_right := by decide +kernel

private def box30493_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram55_left.bind (run row30493Orientation.signs 3 0xb853b3757532))).map Grid.toRows)
private def box30493_1_gram56_run0 : Option (Grid 12) := box30493_1_gram56_run0Rows.map Grid.ofRows
private theorem box30493_1_gram56_run0_eq : (box30493_1_gram55_left.bind (run row30493Orientation.signs 3 0xb853b3757532)) = box30493_1_gram56_run0 := by decide +kernel

private theorem box30493_1_gram56_run : box30493_1_gram55_left.bind (run row30493Orientation.signs 3 0xb853b3757532) = box30493_1_gram56_run0 :=
  box30493_1_gram56_run0_eq

private def box30493_1_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram56_run0 0 0 2 3 (74007615705495) false).map Grid.toRows)
private def box30493_1_gram56_left : Option (Grid 12) := box30493_1_gram56_leftRows.map Grid.ofRows
private theorem box30493_1_gram56_left_eq : splitChild? row30493Orientation.signs box30493_1_gram56_run0 0 0 2 3 (74007615705495) false = box30493_1_gram56_left := by decide +kernel

private def box30493_1_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram56_run0 0 0 2 3 (74007615705495) true).map Grid.toRows)
private def box30493_1_gram56_right : Option (Grid 12) := box30493_1_gram56_rightRows.map Grid.ofRows
private theorem box30493_1_gram56_right_eq : splitChild? row30493Orientation.signs box30493_1_gram56_run0 0 0 2 3 (74007615705495) true = box30493_1_gram56_right := by decide +kernel

private def box30493_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram56_left.bind (run row30493Orientation.signs 28 0xa185a194a5b3a982a38298329175a2b3a28381607160a3b8b89676b5b975b37580739563875386537653b253825363526052753270325032))).map Grid.toRows)
private def box30493_1_gram57_run0 : Option (Grid 12) := box30493_1_gram57_run0Rows.map Grid.ofRows
private theorem box30493_1_gram57_run0_eq : (box30493_1_gram56_left.bind (run row30493Orientation.signs 28 0xa185a194a5b3a982a38298329175a2b3a28381607160a3b8b89676b5b975b37580739563875386537653b253825363526052753270325032)) = box30493_1_gram57_run0 := by decide +kernel

private theorem box30493_1_gram57_run : box30493_1_gram56_left.bind (run row30493Orientation.signs 28 0xa185a194a5b3a982a38298329175a2b3a28381607160a3b8b89676b5b975b37580739563875386537653b253825363526052753270325032) = box30493_1_gram57_run0 :=
  box30493_1_gram57_run0_eq

def box30493_1_gram57 : Tree 12 := .close 28 0xa185a194a5b3a982a38298329175a2b3a28381607160a3b8b89676b5b975b37580739563875386537653b253825363526052753270325032
private theorem box30493_1_gram57_checked : box30493_1_gram57.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram56_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram57_run (by decide +kernel)

private def box30493_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram56_right.bind (run row30493Orientation.signs 32 0x81bab1a8a185a194a5b3a982a382b1759175a2b381207120a3b8a2b7a7b3b8539853b860816071602150b375b07580739563875386537653b253825363526052753270325032))).map Grid.toRows)
private def box30493_1_gram58_run0 : Option (Grid 12) := box30493_1_gram58_run0Rows.map Grid.ofRows
private theorem box30493_1_gram58_run0_eq : (box30493_1_gram56_right.bind (run row30493Orientation.signs 32 0x81bab1a8a185a194a5b3a982a382b1759175a2b381207120a3b8a2b7a7b3b8539853b860816071602150b375b07580739563875386537653b253825363526052753270325032)) = box30493_1_gram58_run0 := by decide +kernel

private def box30493_1_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram58_run0.bind (run row30493Orientation.signs 3 0x81bab1a8a185))).map Grid.toRows)
private def box30493_1_gram58_run32 : Option (Grid 12) := box30493_1_gram58_run32Rows.map Grid.ofRows
private theorem box30493_1_gram58_run32_eq : (box30493_1_gram58_run0.bind (run row30493Orientation.signs 3 0x81bab1a8a185)) = box30493_1_gram58_run32 := by decide +kernel

private theorem box30493_1_gram58_run : box30493_1_gram56_right.bind (run row30493Orientation.signs 35 0x81bab1a8a185a194a5b3a982a382b1759175a2b381207120a3b8a2b7a7b3b8539853b860816071602150b375b07580739563875386537653b253825363526052753270325032) = box30493_1_gram58_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x81bab1a8a185a194a5b3a982a382b1759175a2b381207120a3b8a2b7a7b3b8539853b860816071602150b375b07580739563875386537653b253825363526052753270325032 box30493_1_gram58_run0_eq (box30493_1_gram58_run32_eq)

def box30493_1_gram58 : Tree 12 := .close 35 0x81bab1a8a185a194a5b3a982a382b1759175a2b381207120a3b8a2b7a7b3b8539853b860816071602150b375b07580739563875386537653b253825363526052753270325032
private theorem box30493_1_gram58_checked : box30493_1_gram58.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram56_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram58_run (by decide +kernel)

def box30493_1_gram56 : Tree 12 := .split 3 0xb853b3757532 2 3 (74007615705495) box30493_1_gram57 box30493_1_gram58
private theorem box30493_1_gram56_checked : box30493_1_gram56.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram55_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram56_run box30493_1_gram56_left_eq box30493_1_gram56_right_eq box30493_1_gram57_checked box30493_1_gram58_checked

private def box30493_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram55_right.bind (run row30493Orientation.signs 22 0x2160a3b8a2b3b860b072a3b8a2b7a7b3b853b253a3b8b37576838073b8538753865382536352605275325032))).map Grid.toRows)
private def box30493_1_gram59_run0 : Option (Grid 12) := box30493_1_gram59_run0Rows.map Grid.ofRows
private theorem box30493_1_gram59_run0_eq : (box30493_1_gram55_right.bind (run row30493Orientation.signs 22 0x2160a3b8a2b3b860b072a3b8a2b7a7b3b853b253a3b8b37576838073b8538753865382536352605275325032)) = box30493_1_gram59_run0 := by decide +kernel

private theorem box30493_1_gram59_run : box30493_1_gram55_right.bind (run row30493Orientation.signs 22 0x2160a3b8a2b3b860b072a3b8a2b7a7b3b853b253a3b8b37576838073b8538753865382536352605275325032) = box30493_1_gram59_run0 :=
  box30493_1_gram59_run0_eq

private def box30493_1_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram59_run0 0 0 2 3 (74007615705495) false).map Grid.toRows)
private def box30493_1_gram59_left : Option (Grid 12) := box30493_1_gram59_leftRows.map Grid.ofRows
private theorem box30493_1_gram59_left_eq : splitChild? row30493Orientation.signs box30493_1_gram59_run0 0 0 2 3 (74007615705495) false = box30493_1_gram59_left := by decide +kernel

private def box30493_1_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram59_run0 0 0 2 3 (74007615705495) true).map Grid.toRows)
private def box30493_1_gram59_right : Option (Grid 12) := box30493_1_gram59_rightRows.map Grid.ofRows
private theorem box30493_1_gram59_right_eq : splitChild? row30493Orientation.signs box30493_1_gram59_run0 0 0 2 3 (74007615705495) true = box30493_1_gram59_right := by decide +kernel

private def box30493_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram59_left.bind (run row30493Orientation.signs 28 0xa185a194a5b3a982a38298328160a5b792b6b3759175a2b38073b563b953975387538653b2538253a3826352605295327532703250327160))).map Grid.toRows)
private def box30493_1_gram60_run0 : Option (Grid 12) := box30493_1_gram60_run0Rows.map Grid.ofRows
private theorem box30493_1_gram60_run0_eq : (box30493_1_gram59_left.bind (run row30493Orientation.signs 28 0xa185a194a5b3a982a38298328160a5b792b6b3759175a2b38073b563b953975387538653b2538253a3826352605295327532703250327160)) = box30493_1_gram60_run0 := by decide +kernel

private theorem box30493_1_gram60_run : box30493_1_gram59_left.bind (run row30493Orientation.signs 28 0xa185a194a5b3a982a38298328160a5b792b6b3759175a2b38073b563b953975387538653b2538253a3826352605295327532703250327160) = box30493_1_gram60_run0 :=
  box30493_1_gram60_run0_eq

def box30493_1_gram60 : Tree 12 := .close 28 0xa185a194a5b3a982a38298328160a5b792b6b3759175a2b38073b563b953975387538653b2538253a3826352605295327532703250327160
private theorem box30493_1_gram60_checked : box30493_1_gram60.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram59_left = true :=
  Tree.checkToFrom_close_eq box30493_1_gram60_run (by decide +kernel)

private def box30493_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram59_right.bind (run row30493Orientation.signs 32 0x31bab1a831966185b17591a4a194a982a38281608120712092b6a18561859175a5b3a2b3b95398539753b253a38281607160216021508120b375a2b37683807395638753865382532153635260527532703250323120))).map Grid.toRows)
private def box30493_1_gram61_run0 : Option (Grid 12) := box30493_1_gram61_run0Rows.map Grid.ofRows
private theorem box30493_1_gram61_run0_eq : (box30493_1_gram59_right.bind (run row30493Orientation.signs 32 0x31bab1a831966185b17591a4a194a982a38281608120712092b6a18561859175a5b3a2b3b95398539753b253a38281607160216021508120b375a2b37683807395638753865382532153635260527532703250323120)) = box30493_1_gram61_run0 := by decide +kernel

private def box30493_1_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram61_run0.bind (run row30493Orientation.signs 11 0x31bab1a831966185b17591a4a194a982a38281608120))).map Grid.toRows)
private def box30493_1_gram61_run32 : Option (Grid 12) := box30493_1_gram61_run32Rows.map Grid.ofRows
private theorem box30493_1_gram61_run32_eq : (box30493_1_gram61_run0.bind (run row30493Orientation.signs 11 0x31bab1a831966185b17591a4a194a982a38281608120)) = box30493_1_gram61_run32 := by decide +kernel

private theorem box30493_1_gram61_run : box30493_1_gram59_right.bind (run row30493Orientation.signs 43 0x31bab1a831966185b17591a4a194a982a38281608120712092b6a18561859175a5b3a2b3b95398539753b253a38281607160216021508120b375a2b37683807395638753865382532153635260527532703250323120) = box30493_1_gram61_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0x31bab1a831966185b17591a4a194a982a38281608120712092b6a18561859175a5b3a2b3b95398539753b253a38281607160216021508120b375a2b37683807395638753865382532153635260527532703250323120 box30493_1_gram61_run0_eq (box30493_1_gram61_run32_eq)

def box30493_1_gram61 : Tree 12 := .close 43 0x31bab1a831966185b17591a4a194a982a38281608120712092b6a18561859175a5b3a2b3b95398539753b253a38281607160216021508120b375a2b37683807395638753865382532153635260527532703250323120
private theorem box30493_1_gram61_checked : box30493_1_gram61.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram59_right = true :=
  Tree.checkToFrom_close_eq box30493_1_gram61_run (by decide +kernel)

def box30493_1_gram59 : Tree 12 := .split 22 0x2160a3b8a2b3b860b072a3b8a2b7a7b3b853b253a3b8b37576838073b8538753865382536352605275325032 2 3 (74007615705495) box30493_1_gram60 box30493_1_gram61
private theorem box30493_1_gram59_checked : box30493_1_gram59.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram55_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram59_run box30493_1_gram59_left_eq box30493_1_gram59_right_eq box30493_1_gram60_checked box30493_1_gram61_checked

def box30493_1_gram55 : Tree 12 := .split 4 0xb375507395636352 3 5 (-74007615705497) box30493_1_gram56 box30493_1_gram59
private theorem box30493_1_gram55_checked : box30493_1_gram55.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram41_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram55_run box30493_1_gram55_left_eq box30493_1_gram55_right_eq box30493_1_gram56_checked box30493_1_gram59_checked

def box30493_1_gram41 : Tree 12 := .split 3 0x879298327032 3 5 (-85872992000668) box30493_1_gram42 box30493_1_gram55
theorem box30493_1_gram41_checked : box30493_1_gram41.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram40_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram41_run box30493_1_gram41_left_eq box30493_1_gram41_right_eq box30493_1_gram42_checked box30493_1_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
