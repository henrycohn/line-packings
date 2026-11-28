module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13.Bounds

/-! # Gram checks for row 30493 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_13_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram206_left.bind (run row30493Orientation.signs 19 0x5431403174305496641043104392607287627631423140313120865371532153635295325032))).map Grid.toRows)
private def box30493_13_gram207_run0 : Option (Grid 12) := box30493_13_gram207_run0Rows.map Grid.ofRows
private theorem box30493_13_gram207_run0_eq : (box30493_13_gram206_left.bind (run row30493Orientation.signs 19 0x5431403174305496641043104392607287627631423140313120865371532153635295325032)) = box30493_13_gram207_run0 := by decide +kernel

private theorem box30493_13_gram207_run : box30493_13_gram206_left.bind (run row30493Orientation.signs 19 0x5431403174305496641043104392607287627631423140313120865371532153635295325032) = box30493_13_gram207_run0 :=
  box30493_13_gram207_run0_eq

private def box30493_13_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram207_run0 0 0 2 3 (109339437294270) false).map Grid.toRows)
private def box30493_13_gram207_left : Option (Grid 12) := box30493_13_gram207_leftRows.map Grid.ofRows
private theorem box30493_13_gram207_left_eq : splitChild? row30493Orientation.signs box30493_13_gram207_run0 0 0 2 3 (109339437294270) false = box30493_13_gram207_left := by decide +kernel

private def box30493_13_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram207_run0 0 0 2 3 (109339437294270) true).map Grid.toRows)
private def box30493_13_gram207_right : Option (Grid 12) := box30493_13_gram207_rightRows.map Grid.ofRows
private theorem box30493_13_gram207_right_eq : splitChild? row30493Orientation.signs box30493_13_gram207_run0 0 0 2 3 (109339437294270) true = box30493_13_gram207_right := by decide +kernel

private def box30493_13_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram207_left.bind (run row30493Orientation.signs 32 0x84ba549774b5b475b075a184425343924031b860b56081608650745084ba549774b5b475b075807342534392a680b860b56074508720549786507450b0759783a08380739853875374534253439260727562763295715061425361536352703250323120))).map Grid.toRows)
private def box30493_13_gram208_run0 : Option (Grid 12) := box30493_13_gram208_run0Rows.map Grid.ofRows
private theorem box30493_13_gram208_run0_eq : (box30493_13_gram207_left.bind (run row30493Orientation.signs 32 0x84ba549774b5b475b075a184425343924031b860b56081608650745084ba549774b5b475b075807342534392a680b860b56074508720549786507450b0759783a08380739853875374534253439260727562763295715061425361536352703250323120)) = box30493_13_gram208_run0 := by decide +kernel

private def box30493_13_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram208_run0.bind (run row30493Orientation.signs 18 0x84ba549774b5b475b075a184425343924031b860b56081608650745084ba549774b5b475))).map Grid.toRows)
private def box30493_13_gram208_run32 : Option (Grid 12) := box30493_13_gram208_run32Rows.map Grid.ofRows
private theorem box30493_13_gram208_run32_eq : (box30493_13_gram208_run0.bind (run row30493Orientation.signs 18 0x84ba549774b5b475b075a184425343924031b860b56081608650745084ba549774b5b475)) = box30493_13_gram208_run32 := by decide +kernel

private theorem box30493_13_gram208_run : box30493_13_gram207_left.bind (run row30493Orientation.signs 50 0x84ba549774b5b475b075a184425343924031b860b56081608650745084ba549774b5b475b075807342534392a680b860b56074508720549786507450b0759783a08380739853875374534253439260727562763295715061425361536352703250323120) = box30493_13_gram208_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0x84ba549774b5b475b075a184425343924031b860b56081608650745084ba549774b5b475b075807342534392a680b860b56074508720549786507450b0759783a08380739853875374534253439260727562763295715061425361536352703250323120 box30493_13_gram208_run0_eq (box30493_13_gram208_run32_eq)

private def box30493_13_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram208_run32 0 0 3 5 (-89996499323132) false).map Grid.toRows)
private def box30493_13_gram208_left : Option (Grid 12) := box30493_13_gram208_leftRows.map Grid.ofRows
private theorem box30493_13_gram208_left_eq : splitChild? row30493Orientation.signs box30493_13_gram208_run32 0 0 3 5 (-89996499323132) false = box30493_13_gram208_left := by decide +kernel

private def box30493_13_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram208_run32 0 0 3 5 (-89996499323132) true).map Grid.toRows)
private def box30493_13_gram208_right : Option (Grid 12) := box30493_13_gram208_rightRows.map Grid.ofRows
private theorem box30493_13_gram208_right_eq : splitChild? row30493Orientation.signs box30493_13_gram208_run32 0 0 3 5 (-89996499323132) true = box30493_13_gram208_right := by decide +kernel

private def box30493_13_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram208_left.bind (run row30493Orientation.signs 32 0x81bab1a4a184b163b8a0b860816084bab475b375b07581738073a0638753745361534392607275627632a341a041a6b0b860b5607450712031205497b075a1848073506387538653425381532153635295325032a041))).map Grid.toRows)
private def box30493_13_gram209_run0 : Option (Grid 12) := box30493_13_gram209_run0Rows.map Grid.ofRows
private theorem box30493_13_gram209_run0_eq : (box30493_13_gram208_left.bind (run row30493Orientation.signs 32 0x81bab1a4a184b163b8a0b860816084bab475b375b07581738073a0638753745361534392607275627632a341a041a6b0b860b5607450712031205497b075a1848073506387538653425381532153635295325032a041)) = box30493_13_gram209_run0 := by decide +kernel

private def box30493_13_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram209_run0.bind (run row30493Orientation.signs 11 0x81bab1a4a184b163b8a0b860816084bab475b375b075))).map Grid.toRows)
private def box30493_13_gram209_run32 : Option (Grid 12) := box30493_13_gram209_run32Rows.map Grid.ofRows
private theorem box30493_13_gram209_run32_eq : (box30493_13_gram209_run0.bind (run row30493Orientation.signs 11 0x81bab1a4a184b163b8a0b860816084bab475b375b075)) = box30493_13_gram209_run32 := by decide +kernel

private theorem box30493_13_gram209_run : box30493_13_gram208_left.bind (run row30493Orientation.signs 43 0x81bab1a4a184b163b8a0b860816084bab475b375b07581738073a0638753745361534392607275627632a341a041a6b0b860b5607450712031205497b075a1848073506387538653425381532153635295325032a041) = box30493_13_gram209_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0x81bab1a4a184b163b8a0b860816084bab475b375b07581738073a0638753745361534392607275627632a341a041a6b0b860b5607450712031205497b075a1848073506387538653425381532153635295325032a041 box30493_13_gram209_run0_eq (box30493_13_gram209_run32_eq)

def box30493_13_gram209 : Tree 12 := .close 43 0x81bab1a4a184b163b8a0b860816084bab475b375b07581738073a0638753745361534392607275627632a341a041a6b0b860b5607450712031205497b075a1848073506387538653425381532153635295325032a041
private theorem box30493_13_gram209_checked : box30493_13_gram209.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram208_left = true :=
  Tree.checkToFrom_close_eq box30493_13_gram209_run (by decide +kernel)

private def box30493_13_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram208_right.bind (run row30493Orientation.signs 32 0xb0a8b075a061a6b0b860b560b0a8a086b075a061a6b0b860b560a0b8a086b075b061a061a6b0b8a0b860b560b075b1a4a063b061a041a6b0b560a3b8b475b375b075b1a4a184a063a341a041a6b0b860b560b1608160745084ba549774b5b475b075a1849783a063875343926072756276325032a341a041a6b0b860b560745084ba549774b5b475b075a1849783807350738753865342538153615343926352a0414031b5607450))).map Grid.toRows)
private def box30493_13_gram210_run0 : Option (Grid 12) := box30493_13_gram210_run0Rows.map Grid.ofRows
private theorem box30493_13_gram210_run0_eq : (box30493_13_gram208_right.bind (run row30493Orientation.signs 32 0xb0a8b075a061a6b0b860b560b0a8a086b075a061a6b0b860b560a0b8a086b075b061a061a6b0b8a0b860b560b075b1a4a063b061a041a6b0b560a3b8b475b375b075b1a4a184a063a341a041a6b0b860b560b1608160745084ba549774b5b475b075a1849783a063875343926072756276325032a341a041a6b0b860b560745084ba549774b5b475b075a1849783807350738753865342538153615343926352a0414031b5607450)) = box30493_13_gram210_run0 := by decide +kernel

private def box30493_13_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram210_run0.bind (run row30493Orientation.signs 32 0xb0a8b075a061a6b0b860b560b0a8a086b075a061a6b0b860b560a0b8a086b075b061a061a6b0b8a0b860b560b075b1a4a063b061a041a6b0b560a3b8b475b375b075b1a4a184a063a341a041a6b0b860b560b1608160745084ba549774b5b475b075a1849783a063))).map Grid.toRows)
private def box30493_13_gram210_run32 : Option (Grid 12) := box30493_13_gram210_run32Rows.map Grid.ofRows
private theorem box30493_13_gram210_run32_eq : (box30493_13_gram210_run0.bind (run row30493Orientation.signs 32 0xb0a8b075a061a6b0b860b560b0a8a086b075a061a6b0b860b560a0b8a086b075b061a061a6b0b8a0b860b560b075b1a4a063b061a041a6b0b560a3b8b475b375b075b1a4a184a063a341a041a6b0b860b560b1608160745084ba549774b5b475b075a1849783a063)) = box30493_13_gram210_run32 := by decide +kernel

private def box30493_13_gram210_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram210_run32.bind (run row30493Orientation.signs 20 0xb0a8b075a061a6b0b860b560b0a8a086b075a061a6b0b860b560a0b8a086b075b061a061a6b0b8a0))).map Grid.toRows)
private def box30493_13_gram210_run64 : Option (Grid 12) := box30493_13_gram210_run64Rows.map Grid.ofRows
private theorem box30493_13_gram210_run64_eq : (box30493_13_gram210_run32.bind (run row30493Orientation.signs 20 0xb0a8b075a061a6b0b860b560b0a8a086b075a061a6b0b860b560a0b8a086b075b061a061a6b0b8a0)) = box30493_13_gram210_run64 := by decide +kernel

private theorem box30493_13_gram210_run : box30493_13_gram208_right.bind (run row30493Orientation.signs 84 0xb0a8b075a061a6b0b860b560b0a8a086b075a061a6b0b860b560a0b8a086b075b061a061a6b0b8a0b860b560b075b1a4a063b061a041a6b0b560a3b8b475b375b075b1a4a184a063a341a041a6b0b860b560b1608160745084ba549774b5b475b075a1849783a063875343926072756276325032a341a041a6b0b860b560745084ba549774b5b475b075a1849783807350738753865342538153615343926352a0414031b5607450) = box30493_13_gram210_run64 :=
  run_from_eq row30493Orientation.signs 32 52 0xb0a8b075a061a6b0b860b560b0a8a086b075a061a6b0b860b560a0b8a086b075b061a061a6b0b8a0b860b560b075b1a4a063b061a041a6b0b560a3b8b475b375b075b1a4a184a063a341a041a6b0b860b560b1608160745084ba549774b5b475b075a1849783a063875343926072756276325032a341a041a6b0b860b560745084ba549774b5b475b075a1849783807350738753865342538153615343926352a0414031b5607450 box30493_13_gram210_run0_eq (run_from_eq row30493Orientation.signs 32 20 0xb0a8b075a061a6b0b860b560b0a8a086b075a061a6b0b860b560a0b8a086b075b061a061a6b0b8a0b860b560b075b1a4a063b061a041a6b0b560a3b8b475b375b075b1a4a184a063a341a041a6b0b860b560b1608160745084ba549774b5b475b075a1849783a063 box30493_13_gram210_run32_eq (box30493_13_gram210_run64_eq))

def box30493_13_gram210 : Tree 12 := .close 84 0xb0a8b075a061a6b0b860b560b0a8a086b075a061a6b0b860b560a0b8a086b075b061a061a6b0b8a0b860b560b075b1a4a063b061a041a6b0b560a3b8b475b375b075b1a4a184a063a341a041a6b0b860b560b1608160745084ba549774b5b475b075a1849783a063875343926072756276325032a341a041a6b0b860b560745084ba549774b5b475b075a1849783807350738753865342538153615343926352a0414031b5607450
private theorem box30493_13_gram210_checked : box30493_13_gram210.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram208_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram210_run (by decide +kernel)

def box30493_13_gram208 : Tree 12 := .split 50 0x84ba549774b5b475b075a184425343924031b860b56081608650745084ba549774b5b475b075807342534392a680b860b56074508720549786507450b0759783a08380739853875374534253439260727562763295715061425361536352703250323120 3 5 (-89996499323132) box30493_13_gram209 box30493_13_gram210
private theorem box30493_13_gram208_checked : box30493_13_gram208.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram207_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram208_run box30493_13_gram208_left_eq box30493_13_gram208_right_eq box30493_13_gram209_checked box30493_13_gram210_checked

private def box30493_13_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram207_right.bind (run row30493Orientation.signs 32 0x81bab1a4a184b163b860865084bab475b375b075817380738753749260727562b86074508720712031205497b07597837683807350638753865342532153607275626352763295327032503274502130))).map Grid.toRows)
private def box30493_13_gram211_run0 : Option (Grid 12) := box30493_13_gram211_run0Rows.map Grid.ofRows
private theorem box30493_13_gram211_run0_eq : (box30493_13_gram207_right.bind (run row30493Orientation.signs 32 0x81bab1a4a184b163b860865084bab475b375b075817380738753749260727562b86074508720712031205497b07597837683807350638753865342532153607275626352763295327032503274502130)) = box30493_13_gram211_run0 := by decide +kernel

private def box30493_13_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram211_run0.bind (run row30493Orientation.signs 8 0x81bab1a4a184b163b860865084bab475))).map Grid.toRows)
private def box30493_13_gram211_run32 : Option (Grid 12) := box30493_13_gram211_run32Rows.map Grid.ofRows
private theorem box30493_13_gram211_run32_eq : (box30493_13_gram211_run0.bind (run row30493Orientation.signs 8 0x81bab1a4a184b163b860865084bab475)) = box30493_13_gram211_run32 := by decide +kernel

private theorem box30493_13_gram211_run : box30493_13_gram207_right.bind (run row30493Orientation.signs 40 0x81bab1a4a184b163b860865084bab475b375b075817380738753749260727562b86074508720712031205497b07597837683807350638753865342532153607275626352763295327032503274502130) = box30493_13_gram211_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x81bab1a4a184b163b860865084bab475b375b075817380738753749260727562b86074508720712031205497b07597837683807350638753865342532153607275626352763295327032503274502130 box30493_13_gram211_run0_eq (box30493_13_gram211_run32_eq)

def box30493_13_gram211 : Tree 12 := .close 40 0x81bab1a4a184b163b860865084bab475b375b075817380738753749260727562b86074508720712031205497b07597837683807350638753865342532153607275626352763295327032503274502130
private theorem box30493_13_gram211_checked : box30493_13_gram211.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram207_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram211_run (by decide +kernel)

def box30493_13_gram207 : Tree 12 := .split 19 0x5431403174305496641043104392607287627631423140313120865371532153635295325032 2 3 (109339437294270) box30493_13_gram208 box30493_13_gram211
theorem box30493_13_gram207_checked : box30493_13_gram207.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram206_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram207_run box30493_13_gram207_left_eq box30493_13_gram207_right_eq box30493_13_gram208_checked box30493_13_gram211_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
