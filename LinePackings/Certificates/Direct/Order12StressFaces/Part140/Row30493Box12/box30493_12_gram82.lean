module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.Bounds

/-! # Gram checks for row 30493 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_12_gram82_run : box30493_12_gram81_left.bind (run row30493Orientation.signs 0 0x0) = box30493_12_gram81_left :=
  run_from_zero row30493Orientation.signs 0 box30493_12_gram81_left

private def box30493_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram81_left 0 0 2 3 (73948015177200) false).map Grid.toRows)
private def box30493_12_gram82_left : Option (Grid 12) := box30493_12_gram82_leftRows.map Grid.ofRows
private theorem box30493_12_gram82_left_eq : splitChild? row30493Orientation.signs box30493_12_gram81_left 0 0 2 3 (73948015177200) false = box30493_12_gram82_left := by decide +kernel

private def box30493_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram81_left 0 0 2 3 (73948015177200) true).map Grid.toRows)
private def box30493_12_gram82_right : Option (Grid 12) := box30493_12_gram82_rightRows.map Grid.ofRows
private theorem box30493_12_gram82_right_eq : splitChild? row30493Orientation.signs box30493_12_gram81_left 0 0 2 3 (73948015177200) true = box30493_12_gram82_right := by decide +kernel

private def box30493_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram82_left.bind (run row30493Orientation.signs 2 0x95327032))).map Grid.toRows)
private def box30493_12_gram83_run0 : Option (Grid 12) := box30493_12_gram83_run0Rows.map Grid.ofRows
private theorem box30493_12_gram83_run0_eq : (box30493_12_gram82_left.bind (run row30493Orientation.signs 2 0x95327032)) = box30493_12_gram83_run0 := by decide +kernel

private theorem box30493_12_gram83_run : box30493_12_gram82_left.bind (run row30493Orientation.signs 2 0x95327032) = box30493_12_gram83_run0 :=
  box30493_12_gram83_run0_eq

private def box30493_12_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram83_run0 0 0 3 5 (-89151482512147) false).map Grid.toRows)
private def box30493_12_gram83_left : Option (Grid 12) := box30493_12_gram83_leftRows.map Grid.ofRows
private theorem box30493_12_gram83_left_eq : splitChild? row30493Orientation.signs box30493_12_gram83_run0 0 0 3 5 (-89151482512147) false = box30493_12_gram83_left := by decide +kernel

private def box30493_12_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram83_run0 0 0 3 5 (-89151482512147) true).map Grid.toRows)
private def box30493_12_gram83_right : Option (Grid 12) := box30493_12_gram83_rightRows.map Grid.ofRows
private theorem box30493_12_gram83_right_eq : splitChild? row30493Orientation.signs box30493_12_gram83_run0 0 0 3 5 (-89151482512147) true = box30493_12_gram83_right := by decide +kernel

private def box30493_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram83_left.bind (run row30493Orientation.signs 32 0xa2b3a382a2b3a38271606175a2b3a38271606175a2b3a382a2b3a2837120a3b8b8539853b8602150b375b075768380739563b2638753865382536352605275325032))).map Grid.toRows)
private def box30493_12_gram84_run0 : Option (Grid 12) := box30493_12_gram84_run0Rows.map Grid.ofRows
private theorem box30493_12_gram84_run0_eq : (box30493_12_gram83_left.bind (run row30493Orientation.signs 32 0xa2b3a382a2b3a38271606175a2b3a38271606175a2b3a382a2b3a2837120a3b8b8539853b8602150b375b075768380739563b2638753865382536352605275325032)) = box30493_12_gram84_run0 := by decide +kernel

private def box30493_12_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram84_run0.bind (run row30493Orientation.signs 1 0xa2b3))).map Grid.toRows)
private def box30493_12_gram84_run32 : Option (Grid 12) := box30493_12_gram84_run32Rows.map Grid.ofRows
private theorem box30493_12_gram84_run32_eq : (box30493_12_gram84_run0.bind (run row30493Orientation.signs 1 0xa2b3)) = box30493_12_gram84_run32 := by decide +kernel

private theorem box30493_12_gram84_run : box30493_12_gram83_left.bind (run row30493Orientation.signs 33 0xa2b3a382a2b3a38271606175a2b3a38271606175a2b3a382a2b3a2837120a3b8b8539853b8602150b375b075768380739563b2638753865382536352605275325032) = box30493_12_gram84_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0xa2b3a382a2b3a38271606175a2b3a38271606175a2b3a382a2b3a2837120a3b8b8539853b8602150b375b075768380739563b2638753865382536352605275325032 box30493_12_gram84_run0_eq (box30493_12_gram84_run32_eq)

private def box30493_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram84_run32 0 0 2 3 (69212029807926) false).map Grid.toRows)
private def box30493_12_gram84_left : Option (Grid 12) := box30493_12_gram84_leftRows.map Grid.ofRows
private theorem box30493_12_gram84_left_eq : splitChild? row30493Orientation.signs box30493_12_gram84_run32 0 0 2 3 (69212029807926) false = box30493_12_gram84_left := by decide +kernel

private def box30493_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram84_run32 0 0 2 3 (69212029807926) true).map Grid.toRows)
private def box30493_12_gram84_right : Option (Grid 12) := box30493_12_gram84_rightRows.map Grid.ofRows
private theorem box30493_12_gram84_right_eq : splitChild? row30493Orientation.signs box30493_12_gram84_run32 0 0 2 3 (69212029807926) true = box30493_12_gram84_right := by decide +kernel

private def box30493_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram84_left.bind (run row30493Orientation.signs 1 0x7320))).map Grid.toRows)
private def box30493_12_gram85_run0 : Option (Grid 12) := box30493_12_gram85_run0Rows.map Grid.ofRows
private theorem box30493_12_gram85_run0_eq : (box30493_12_gram84_left.bind (run row30493Orientation.signs 1 0x7320)) = box30493_12_gram85_run0 := by decide +kernel

private theorem box30493_12_gram85_run : box30493_12_gram84_left.bind (run row30493Orientation.signs 1 0x7320) = box30493_12_gram85_run0 :=
  box30493_12_gram85_run0_eq

def box30493_12_gram85 : Tree 12 := .close 1 0x7320
private theorem box30493_12_gram85_checked : box30493_12_gram85.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram84_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram85_run (by decide +kernel)

private def box30493_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram84_right.bind (run row30493Orientation.signs 32 0x81bab1a8b175a194a1b38173b853a982a382b860b16081607160316071209286b375917561753175b075a2b3978376839563b263875386538253a382635260529832753270325032))).map Grid.toRows)
private def box30493_12_gram86_run0 : Option (Grid 12) := box30493_12_gram86_run0Rows.map Grid.ofRows
private theorem box30493_12_gram86_run0_eq : (box30493_12_gram84_right.bind (run row30493Orientation.signs 32 0x81bab1a8b175a194a1b38173b853a982a382b860b16081607160316071209286b375917561753175b075a2b3978376839563b263875386538253a382635260529832753270325032)) = box30493_12_gram86_run0 := by decide +kernel

private def box30493_12_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram86_run0.bind (run row30493Orientation.signs 4 0x81bab1a8b175a194))).map Grid.toRows)
private def box30493_12_gram86_run32 : Option (Grid 12) := box30493_12_gram86_run32Rows.map Grid.ofRows
private theorem box30493_12_gram86_run32_eq : (box30493_12_gram86_run0.bind (run row30493Orientation.signs 4 0x81bab1a8b175a194)) = box30493_12_gram86_run32 := by decide +kernel

private theorem box30493_12_gram86_run : box30493_12_gram84_right.bind (run row30493Orientation.signs 36 0x81bab1a8b175a194a1b38173b853a982a382b860b16081607160316071209286b375917561753175b075a2b3978376839563b263875386538253a382635260529832753270325032) = box30493_12_gram86_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0x81bab1a8b175a194a1b38173b853a982a382b860b16081607160316071209286b375917561753175b075a2b3978376839563b263875386538253a382635260529832753270325032 box30493_12_gram86_run0_eq (box30493_12_gram86_run32_eq)

def box30493_12_gram86 : Tree 12 := .close 36 0x81bab1a8b175a194a1b38173b853a982a382b860b16081607160316071209286b375917561753175b075a2b3978376839563b263875386538253a382635260529832753270325032
private theorem box30493_12_gram86_checked : box30493_12_gram86.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram84_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram86_run (by decide +kernel)

def box30493_12_gram84 : Tree 12 := .split 33 0xa2b3a382a2b3a38271606175a2b3a38271606175a2b3a382a2b3a2837120a3b8b8539853b8602150b375b075768380739563b2638753865382536352605275325032 2 3 (69212029807926) box30493_12_gram85 box30493_12_gram86
private theorem box30493_12_gram84_checked : box30493_12_gram84.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram83_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram84_run box30493_12_gram84_left_eq box30493_12_gram84_right_eq box30493_12_gram85_checked box30493_12_gram86_checked

private def box30493_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram83_right.bind (run row30493Orientation.signs 32 0x821081bab1a4a194a982b481b431a28081603160a2b3a1b381738492a3824391a0614231a680b17591756175317591a4a194a2b3a1b3a0b3a982a38271603160b175917561753175a2b3a38271606175a2b3a382a2b3a083a382a2b3716071204210a3b892b6b2766175b953b85398539753b860b160716076502150a287b375b075768380739563b0638753865382536352605275325032))).map Grid.toRows)
private def box30493_12_gram87_run0 : Option (Grid 12) := box30493_12_gram87_run0Rows.map Grid.ofRows
private theorem box30493_12_gram87_run0_eq : (box30493_12_gram83_right.bind (run row30493Orientation.signs 32 0x821081bab1a4a194a982b481b431a28081603160a2b3a1b381738492a3824391a0614231a680b17591756175317591a4a194a2b3a1b3a0b3a982a38271603160b175917561753175a2b3a38271606175a2b3a382a2b3a083a382a2b3716071204210a3b892b6b2766175b953b85398539753b860b160716076502150a287b375b075768380739563b0638753865382536352605275325032)) = box30493_12_gram87_run0 := by decide +kernel

private def box30493_12_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram87_run0.bind (run row30493Orientation.signs 32 0x821081bab1a4a194a982b481b431a28081603160a2b3a1b381738492a3824391a0614231a680b17591756175317591a4a194a2b3a1b3a0b3a982a38271603160b175917561753175a2b3a38271606175a2b3a382a2b3a083))).map Grid.toRows)
private def box30493_12_gram87_run32 : Option (Grid 12) := box30493_12_gram87_run32Rows.map Grid.ofRows
private theorem box30493_12_gram87_run32_eq : (box30493_12_gram87_run0.bind (run row30493Orientation.signs 32 0x821081bab1a4a194a982b481b431a28081603160a2b3a1b381738492a3824391a0614231a680b17591756175317591a4a194a2b3a1b3a0b3a982a38271603160b175917561753175a2b3a38271606175a2b3a382a2b3a083)) = box30493_12_gram87_run32 := by decide +kernel

private def box30493_12_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram87_run32.bind (run row30493Orientation.signs 12 0x821081bab1a4a194a982b481b431a28081603160a2b3a1b3))).map Grid.toRows)
private def box30493_12_gram87_run64 : Option (Grid 12) := box30493_12_gram87_run64Rows.map Grid.ofRows
private theorem box30493_12_gram87_run64_eq : (box30493_12_gram87_run32.bind (run row30493Orientation.signs 12 0x821081bab1a4a194a982b481b431a28081603160a2b3a1b3)) = box30493_12_gram87_run64 := by decide +kernel

private theorem box30493_12_gram87_run : box30493_12_gram83_right.bind (run row30493Orientation.signs 76 0x821081bab1a4a194a982b481b431a28081603160a2b3a1b381738492a3824391a0614231a680b17591756175317591a4a194a2b3a1b3a0b3a982a38271603160b175917561753175a2b3a38271606175a2b3a382a2b3a083a382a2b3716071204210a3b892b6b2766175b953b85398539753b860b160716076502150a287b375b075768380739563b0638753865382536352605275325032) = box30493_12_gram87_run64 :=
  run_from_eq row30493Orientation.signs 32 44 0x821081bab1a4a194a982b481b431a28081603160a2b3a1b381738492a3824391a0614231a680b17591756175317591a4a194a2b3a1b3a0b3a982a38271603160b175917561753175a2b3a38271606175a2b3a382a2b3a083a382a2b3716071204210a3b892b6b2766175b953b85398539753b860b160716076502150a287b375b075768380739563b0638753865382536352605275325032 box30493_12_gram87_run0_eq (run_from_eq row30493Orientation.signs 32 12 0x821081bab1a4a194a982b481b431a28081603160a2b3a1b381738492a3824391a0614231a680b17591756175317591a4a194a2b3a1b3a0b3a982a38271603160b175917561753175a2b3a38271606175a2b3a382a2b3a083 box30493_12_gram87_run32_eq (box30493_12_gram87_run64_eq))

def box30493_12_gram87 : Tree 12 := .close 76 0x821081bab1a4a194a982b481b431a28081603160a2b3a1b381738492a3824391a0614231a680b17591756175317591a4a194a2b3a1b3a0b3a982a38271603160b175917561753175a2b3a38271606175a2b3a382a2b3a083a382a2b3716071204210a3b892b6b2766175b953b85398539753b860b160716076502150a287b375b075768380739563b0638753865382536352605275325032
private theorem box30493_12_gram87_checked : box30493_12_gram87.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram83_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram87_run (by decide +kernel)

def box30493_12_gram83 : Tree 12 := .split 2 0x95327032 3 5 (-89151482512147) box30493_12_gram84 box30493_12_gram87
private theorem box30493_12_gram83_checked : box30493_12_gram83.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram82_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram83_run box30493_12_gram83_left_eq box30493_12_gram83_right_eq box30493_12_gram84_checked box30493_12_gram87_checked

private def box30493_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram82_right.bind (run row30493Orientation.signs 2 0x98327032))).map Grid.toRows)
private def box30493_12_gram88_run0 : Option (Grid 12) := box30493_12_gram88_run0Rows.map Grid.ofRows
private theorem box30493_12_gram88_run0_eq : (box30493_12_gram82_right.bind (run row30493Orientation.signs 2 0x98327032)) = box30493_12_gram88_run0 := by decide +kernel

private theorem box30493_12_gram88_run : box30493_12_gram82_right.bind (run row30493Orientation.signs 2 0x98327032) = box30493_12_gram88_run0 :=
  box30493_12_gram88_run0_eq

private def box30493_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram88_run0 0 0 3 5 (-89151482512147) false).map Grid.toRows)
private def box30493_12_gram88_left : Option (Grid 12) := box30493_12_gram88_leftRows.map Grid.ofRows
private theorem box30493_12_gram88_left_eq : splitChild? row30493Orientation.signs box30493_12_gram88_run0 0 0 3 5 (-89151482512147) false = box30493_12_gram88_left := by decide +kernel

private def box30493_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram88_run0 0 0 3 5 (-89151482512147) true).map Grid.toRows)
private def box30493_12_gram88_right : Option (Grid 12) := box30493_12_gram88_rightRows.map Grid.ofRows
private theorem box30493_12_gram88_right_eq : splitChild? row30493Orientation.signs box30493_12_gram88_run0 0 0 3 5 (-89151482512147) true = box30493_12_gram88_right := by decide +kernel

private def box30493_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram88_left.bind (run row30493Orientation.signs 7 0x4210403171203120215095325032))).map Grid.toRows)
private def box30493_12_gram89_run0 : Option (Grid 12) := box30493_12_gram89_run0Rows.map Grid.ofRows
private theorem box30493_12_gram89_run0_eq : (box30493_12_gram88_left.bind (run row30493Orientation.signs 7 0x4210403171203120215095325032)) = box30493_12_gram89_run0 := by decide +kernel

private theorem box30493_12_gram89_run : box30493_12_gram88_left.bind (run row30493Orientation.signs 7 0x4210403171203120215095325032) = box30493_12_gram89_run0 :=
  box30493_12_gram89_run0_eq

private def box30493_12_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram89_run0 0 0 2 3 (78684000546474) false).map Grid.toRows)
private def box30493_12_gram89_left : Option (Grid 12) := box30493_12_gram89_leftRows.map Grid.ofRows
private theorem box30493_12_gram89_left_eq : splitChild? row30493Orientation.signs box30493_12_gram89_run0 0 0 2 3 (78684000546474) false = box30493_12_gram89_left := by decide +kernel

private def box30493_12_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram89_run0 0 0 2 3 (78684000546474) true).map Grid.toRows)
private def box30493_12_gram89_right : Option (Grid 12) := box30493_12_gram89_rightRows.map Grid.ofRows
private theorem box30493_12_gram89_right_eq : splitChild? row30493Orientation.signs box30493_12_gram89_run0 0 0 2 3 (78684000546474) true = box30493_12_gram89_right := by decide +kernel

private def box30493_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram89_left.bind (run row30493Orientation.signs 32 0x8294423184bab4a884924392b431423184ba4392b4314231b1754392423171203120928698534391b8602150b3759175b075978380739863956387538653825363526052753270325032))).map Grid.toRows)
private def box30493_12_gram90_run0 : Option (Grid 12) := box30493_12_gram90_run0Rows.map Grid.ofRows
private theorem box30493_12_gram90_run0_eq : (box30493_12_gram89_left.bind (run row30493Orientation.signs 32 0x8294423184bab4a884924392b431423184ba4392b4314231b1754392423171203120928698534391b8602150b3759175b075978380739863956387538653825363526052753270325032)) = box30493_12_gram90_run0 := by decide +kernel

private def box30493_12_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram90_run0.bind (run row30493Orientation.signs 5 0x8294423184bab4a88492))).map Grid.toRows)
private def box30493_12_gram90_run32 : Option (Grid 12) := box30493_12_gram90_run32Rows.map Grid.ofRows
private theorem box30493_12_gram90_run32_eq : (box30493_12_gram90_run0.bind (run row30493Orientation.signs 5 0x8294423184bab4a88492)) = box30493_12_gram90_run32 := by decide +kernel

private theorem box30493_12_gram90_run : box30493_12_gram89_left.bind (run row30493Orientation.signs 37 0x8294423184bab4a884924392b431423184ba4392b4314231b1754392423171203120928698534391b8602150b3759175b075978380739863956387538653825363526052753270325032) = box30493_12_gram90_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x8294423184bab4a884924392b431423184ba4392b4314231b1754392423171203120928698534391b8602150b3759175b075978380739863956387538653825363526052753270325032 box30493_12_gram90_run0_eq (box30493_12_gram90_run32_eq)

def box30493_12_gram90 : Tree 12 := .close 37 0x8294423184bab4a884924392b431423184ba4392b4314231b1754392423171203120928698534391b8602150b3759175b075978380739863956387538653825363526052753270325032
private theorem box30493_12_gram90_checked : box30493_12_gram90.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram89_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram90_run (by decide +kernel)

private def box30493_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram89_right.bind (run row30493Orientation.signs 32 0x52969284423184bab4a884924392b431423184bab175b1a4a1b34392b4314231b560a3b8b375b17543924231b8604392423143917120312092869175b07598532150712097838073956387538653825321536352605298329532753270325032))).map Grid.toRows)
private def box30493_12_gram91_run0 : Option (Grid 12) := box30493_12_gram91_run0Rows.map Grid.ofRows
private theorem box30493_12_gram91_run0_eq : (box30493_12_gram89_right.bind (run row30493Orientation.signs 32 0x52969284423184bab4a884924392b431423184bab175b1a4a1b34392b4314231b560a3b8b375b17543924231b8604392423143917120312092869175b07598532150712097838073956387538653825321536352605298329532753270325032)) = box30493_12_gram91_run0 := by decide +kernel

private def box30493_12_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram91_run0.bind (run row30493Orientation.signs 16 0x52969284423184bab4a884924392b431423184bab175b1a4a1b34392b4314231))).map Grid.toRows)
private def box30493_12_gram91_run32 : Option (Grid 12) := box30493_12_gram91_run32Rows.map Grid.ofRows
private theorem box30493_12_gram91_run32_eq : (box30493_12_gram91_run0.bind (run row30493Orientation.signs 16 0x52969284423184bab4a884924392b431423184bab175b1a4a1b34392b4314231)) = box30493_12_gram91_run32 := by decide +kernel

private theorem box30493_12_gram91_run : box30493_12_gram89_right.bind (run row30493Orientation.signs 48 0x52969284423184bab4a884924392b431423184bab175b1a4a1b34392b4314231b560a3b8b375b17543924231b8604392423143917120312092869175b07598532150712097838073956387538653825321536352605298329532753270325032) = box30493_12_gram91_run32 :=
  run_from_eq row30493Orientation.signs 32 16 0x52969284423184bab4a884924392b431423184bab175b1a4a1b34392b4314231b560a3b8b375b17543924231b8604392423143917120312092869175b07598532150712097838073956387538653825321536352605298329532753270325032 box30493_12_gram91_run0_eq (box30493_12_gram91_run32_eq)

def box30493_12_gram91 : Tree 12 := .close 48 0x52969284423184bab4a884924392b431423184bab175b1a4a1b34392b4314231b560a3b8b375b17543924231b8604392423143917120312092869175b07598532150712097838073956387538653825321536352605298329532753270325032
private theorem box30493_12_gram91_checked : box30493_12_gram91.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram89_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram91_run (by decide +kernel)

def box30493_12_gram89 : Tree 12 := .split 7 0x4210403171203120215095325032 2 3 (78684000546474) box30493_12_gram90 box30493_12_gram91
private theorem box30493_12_gram89_checked : box30493_12_gram89.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram88_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram89_run box30493_12_gram89_left_eq box30493_12_gram89_right_eq box30493_12_gram90_checked box30493_12_gram91_checked

private def box30493_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram88_right.bind (run row30493Orientation.signs 13 0x7120b853985384922150a287b375956387538253635275325032))).map Grid.toRows)
private def box30493_12_gram92_run0 : Option (Grid 12) := box30493_12_gram92_run0Rows.map Grid.ofRows
private theorem box30493_12_gram92_run0_eq : (box30493_12_gram88_right.bind (run row30493Orientation.signs 13 0x7120b853985384922150a287b375956387538253635275325032)) = box30493_12_gram92_run0 := by decide +kernel

private theorem box30493_12_gram92_run : box30493_12_gram88_right.bind (run row30493Orientation.signs 13 0x7120b853985384922150a287b375956387538253635275325032) = box30493_12_gram92_run0 :=
  box30493_12_gram92_run0_eq

private def box30493_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram92_run0 0 0 2 3 (78684000546474) false).map Grid.toRows)
private def box30493_12_gram92_left : Option (Grid 12) := box30493_12_gram92_leftRows.map Grid.ofRows
private theorem box30493_12_gram92_left_eq : splitChild? row30493Orientation.signs box30493_12_gram92_run0 0 0 2 3 (78684000546474) false = box30493_12_gram92_left := by decide +kernel

private def box30493_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram92_run0 0 0 2 3 (78684000546474) true).map Grid.toRows)
private def box30493_12_gram92_right : Option (Grid 12) := box30493_12_gram92_rightRows.map Grid.ofRows
private theorem box30493_12_gram92_right_eq : splitChild? row30493Orientation.signs box30493_12_gram92_run0 0 0 2 3 (78684000546474) true = box30493_12_gram92_right := by decide +kernel

private def box30493_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram92_left.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3b1434392a982a3824382a281b431423184ba43bab4a8b896b375b175b1a4a194a2b3a1b384924392a982a382b4314231b56084bab1759175a2b381734392a382b4314231712031209286b175b194a2b3b953b853985343924391428142318160716021504210a3b8b8969286b276b975b37591756175b075978376838073956387538653765382536352605275327032503240313120))).map Grid.toRows)
private def box30493_12_gram93_run0 : Option (Grid 12) := box30493_12_gram93_run0Rows.map Grid.ofRows
private theorem box30493_12_gram93_run0_eq : (box30493_12_gram92_left.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3b1434392a982a3824382a281b431423184ba43bab4a8b896b375b175b1a4a194a2b3a1b384924392a982a382b4314231b56084bab1759175a2b381734392a382b4314231712031209286b175b194a2b3b953b853985343924391428142318160716021504210a3b8b8969286b276b975b37591756175b075978376838073956387538653765382536352605275327032503240313120)) = box30493_12_gram93_run0 := by decide +kernel

private def box30493_12_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram93_run0.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3b1434392a982a3824382a281b431423184ba43bab4a8b896b375b175b1a4a194a2b3a1b384924392a982a382b4314231b56084bab1759175a2b381734392a382b4314231712031209286b175b194a2b3b953b8539853))).map Grid.toRows)
private def box30493_12_gram93_run32 : Option (Grid 12) := box30493_12_gram93_run32Rows.map Grid.ofRows
private theorem box30493_12_gram93_run32_eq : (box30493_12_gram93_run0.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3b1434392a982a3824382a281b431423184ba43bab4a8b896b375b175b1a4a194a2b3a1b384924392a982a382b4314231b56084bab1759175a2b381734392a382b4314231712031209286b175b194a2b3b953b8539853)) = box30493_12_gram93_run32 := by decide +kernel

private def box30493_12_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram93_run32.bind (run row30493Orientation.signs 14 0xb1a4a194a1b3b1434392a982a3824382a281b431423184ba43bab4a8))).map Grid.toRows)
private def box30493_12_gram93_run64 : Option (Grid 12) := box30493_12_gram93_run64Rows.map Grid.ofRows
private theorem box30493_12_gram93_run64_eq : (box30493_12_gram93_run32.bind (run row30493Orientation.signs 14 0xb1a4a194a1b3b1434392a982a3824382a281b431423184ba43bab4a8)) = box30493_12_gram93_run64 := by decide +kernel

private theorem box30493_12_gram93_run : box30493_12_gram92_left.bind (run row30493Orientation.signs 78 0xb1a4a194a1b3b1434392a982a3824382a281b431423184ba43bab4a8b896b375b175b1a4a194a2b3a1b384924392a982a382b4314231b56084bab1759175a2b381734392a382b4314231712031209286b175b194a2b3b953b853985343924391428142318160716021504210a3b8b8969286b276b975b37591756175b075978376838073956387538653765382536352605275327032503240313120) = box30493_12_gram93_run64 :=
  run_from_eq row30493Orientation.signs 32 46 0xb1a4a194a1b3b1434392a982a3824382a281b431423184ba43bab4a8b896b375b175b1a4a194a2b3a1b384924392a982a382b4314231b56084bab1759175a2b381734392a382b4314231712031209286b175b194a2b3b953b853985343924391428142318160716021504210a3b8b8969286b276b975b37591756175b075978376838073956387538653765382536352605275327032503240313120 box30493_12_gram93_run0_eq (run_from_eq row30493Orientation.signs 32 14 0xb1a4a194a1b3b1434392a982a3824382a281b431423184ba43bab4a8b896b375b175b1a4a194a2b3a1b384924392a982a382b4314231b56084bab1759175a2b381734392a382b4314231712031209286b175b194a2b3b953b8539853 box30493_12_gram93_run32_eq (box30493_12_gram93_run64_eq))

def box30493_12_gram93 : Tree 12 := .close 78 0xb1a4a194a1b3b1434392a982a3824382a281b431423184ba43bab4a8b896b375b175b1a4a194a2b3a1b384924392a982a382b4314231b56084bab1759175a2b381734392a382b4314231712031209286b175b194a2b3b953b853985343924391428142318160716021504210a3b8b8969286b276b975b37591756175b075978376838073956387538653765382536352605275327032503240313120
private theorem box30493_12_gram93_checked : box30493_12_gram93.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram92_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram93_run (by decide +kernel)

private def box30493_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram92_right.bind (run row30493Orientation.signs 32 0x82949284423184ba43bab4a884924392b431423184bab1a4a1b34392b4314231b17543924231712031204210a3b89286985343914031b86021503120b3759175b075978380739563875386536352605298329532753270325032))).map Grid.toRows)
private def box30493_12_gram94_run0 : Option (Grid 12) := box30493_12_gram94_run0Rows.map Grid.ofRows
private theorem box30493_12_gram94_run0_eq : (box30493_12_gram92_right.bind (run row30493Orientation.signs 32 0x82949284423184ba43bab4a884924392b431423184bab1a4a1b34392b4314231b17543924231712031204210a3b89286985343914031b86021503120b3759175b075978380739563875386536352605298329532753270325032)) = box30493_12_gram94_run0 := by decide +kernel

private def box30493_12_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram94_run0.bind (run row30493Orientation.signs 13 0x82949284423184ba43bab4a884924392b431423184bab1a4a1b3))).map Grid.toRows)
private def box30493_12_gram94_run32 : Option (Grid 12) := box30493_12_gram94_run32Rows.map Grid.ofRows
private theorem box30493_12_gram94_run32_eq : (box30493_12_gram94_run0.bind (run row30493Orientation.signs 13 0x82949284423184ba43bab4a884924392b431423184bab1a4a1b3)) = box30493_12_gram94_run32 := by decide +kernel

private theorem box30493_12_gram94_run : box30493_12_gram92_right.bind (run row30493Orientation.signs 45 0x82949284423184ba43bab4a884924392b431423184bab1a4a1b34392b4314231b17543924231712031204210a3b89286985343914031b86021503120b3759175b075978380739563875386536352605298329532753270325032) = box30493_12_gram94_run32 :=
  run_from_eq row30493Orientation.signs 32 13 0x82949284423184ba43bab4a884924392b431423184bab1a4a1b34392b4314231b17543924231712031204210a3b89286985343914031b86021503120b3759175b075978380739563875386536352605298329532753270325032 box30493_12_gram94_run0_eq (box30493_12_gram94_run32_eq)

def box30493_12_gram94 : Tree 12 := .close 45 0x82949284423184ba43bab4a884924392b431423184bab1a4a1b34392b4314231b17543924231712031204210a3b89286985343914031b86021503120b3759175b075978380739563875386536352605298329532753270325032
private theorem box30493_12_gram94_checked : box30493_12_gram94.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram92_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram94_run (by decide +kernel)

def box30493_12_gram92 : Tree 12 := .split 13 0x7120b853985384922150a287b375956387538253635275325032 2 3 (78684000546474) box30493_12_gram93 box30493_12_gram94
private theorem box30493_12_gram92_checked : box30493_12_gram92.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram88_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram92_run box30493_12_gram92_left_eq box30493_12_gram92_right_eq box30493_12_gram93_checked box30493_12_gram94_checked

def box30493_12_gram88 : Tree 12 := .split 2 0x98327032 3 5 (-89151482512147) box30493_12_gram89 box30493_12_gram92
private theorem box30493_12_gram88_checked : box30493_12_gram88.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram82_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram88_run box30493_12_gram88_left_eq box30493_12_gram88_right_eq box30493_12_gram89_checked box30493_12_gram92_checked

def box30493_12_gram82 : Tree 12 := .split 0 0x0 2 3 (73948015177200) box30493_12_gram83 box30493_12_gram88
theorem box30493_12_gram82_checked : box30493_12_gram82.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram81_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram82_run box30493_12_gram82_left_eq box30493_12_gram82_right_eq box30493_12_gram83_checked box30493_12_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
