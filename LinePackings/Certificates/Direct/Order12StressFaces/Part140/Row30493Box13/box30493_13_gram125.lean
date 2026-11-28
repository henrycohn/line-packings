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
private def box30493_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram111_right.bind (run row30493Orientation.signs 6 0x756276327650872070325032))).map Grid.toRows)
private def box30493_13_gram125_run0 : Option (Grid 12) := box30493_13_gram125_run0Rows.map Grid.ofRows
private theorem box30493_13_gram125_run0_eq : (box30493_13_gram111_right.bind (run row30493Orientation.signs 6 0x756276327650872070325032)) = box30493_13_gram125_run0 := by decide +kernel

private theorem box30493_13_gram125_run : box30493_13_gram111_right.bind (run row30493Orientation.signs 6 0x756276327650872070325032) = box30493_13_gram125_run0 :=
  box30493_13_gram125_run0_eq

private def box30493_13_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram125_run0 0 0 3 5 (-89996499323132) false).map Grid.toRows)
private def box30493_13_gram125_left : Option (Grid 12) := box30493_13_gram125_leftRows.map Grid.ofRows
private theorem box30493_13_gram125_left_eq : splitChild? row30493Orientation.signs box30493_13_gram125_run0 0 0 3 5 (-89996499323132) false = box30493_13_gram125_left := by decide +kernel

private def box30493_13_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram125_run0 0 0 3 5 (-89996499323132) true).map Grid.toRows)
private def box30493_13_gram125_right : Option (Grid 12) := box30493_13_gram125_rightRows.map Grid.ofRows
private theorem box30493_13_gram125_right_eq : splitChild? row30493Orientation.signs box30493_13_gram125_run0 0 0 3 5 (-89996499323132) true = box30493_13_gram125_right := by decide +kernel

private def box30493_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram125_left.bind (run row30493Orientation.signs 4 0x8273875321537532))).map Grid.toRows)
private def box30493_13_gram126_run0 : Option (Grid 12) := box30493_13_gram126_run0Rows.map Grid.ofRows
private theorem box30493_13_gram126_run0_eq : (box30493_13_gram125_left.bind (run row30493Orientation.signs 4 0x8273875321537532)) = box30493_13_gram126_run0 := by decide +kernel

private theorem box30493_13_gram126_run : box30493_13_gram125_left.bind (run row30493Orientation.signs 4 0x8273875321537532) = box30493_13_gram126_run0 :=
  box30493_13_gram126_run0_eq

private def box30493_13_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram126_run0 0 0 2 3 (97527777492469) false).map Grid.toRows)
private def box30493_13_gram126_left : Option (Grid 12) := box30493_13_gram126_leftRows.map Grid.ofRows
private theorem box30493_13_gram126_left_eq : splitChild? row30493Orientation.signs box30493_13_gram126_run0 0 0 2 3 (97527777492469) false = box30493_13_gram126_left := by decide +kernel

private def box30493_13_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram126_run0 0 0 2 3 (97527777492469) true).map Grid.toRows)
private def box30493_13_gram126_right : Option (Grid 12) := box30493_13_gram126_rightRows.map Grid.ofRows
private theorem box30493_13_gram126_right_eq : splitChild? row30493Orientation.signs box30493_13_gram126_run0 0 0 2 3 (97527777492469) true = box30493_13_gram126_right := by decide +kernel

private def box30493_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram126_left.bind (run row30493Orientation.signs 32 0x821081ba80bab1a88265a061a6b086b0b8a0b860b160a160b0a8a086b075a061a6b0b860b560a0b8b075a0414031b860b560a1b3a0833120a3b8b375b175b075b860b560b160816021507120b075807387538653615343926352605275327032503242313120))).map Grid.toRows)
private def box30493_13_gram127_run0 : Option (Grid 12) := box30493_13_gram127_run0Rows.map Grid.ofRows
private theorem box30493_13_gram127_run0_eq : (box30493_13_gram126_left.bind (run row30493Orientation.signs 32 0x821081ba80bab1a88265a061a6b086b0b8a0b860b160a160b0a8a086b075a061a6b0b860b560a0b8b075a0414031b860b560a1b3a0833120a3b8b375b175b075b860b560b160816021507120b075807387538653615343926352605275327032503242313120)) = box30493_13_gram127_run0 := by decide +kernel

private def box30493_13_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram127_run0.bind (run row30493Orientation.signs 19 0x821081ba80bab1a88265a061a6b086b0b8a0b860b160a160b0a8a086b075a061a6b0b860b560))).map Grid.toRows)
private def box30493_13_gram127_run32 : Option (Grid 12) := box30493_13_gram127_run32Rows.map Grid.ofRows
private theorem box30493_13_gram127_run32_eq : (box30493_13_gram127_run0.bind (run row30493Orientation.signs 19 0x821081ba80bab1a88265a061a6b086b0b8a0b860b160a160b0a8a086b075a061a6b0b860b560)) = box30493_13_gram127_run32 := by decide +kernel

private theorem box30493_13_gram127_run : box30493_13_gram126_left.bind (run row30493Orientation.signs 51 0x821081ba80bab1a88265a061a6b086b0b8a0b860b160a160b0a8a086b075a061a6b0b860b560a0b8b075a0414031b860b560a1b3a0833120a3b8b375b175b075b860b560b160816021507120b075807387538653615343926352605275327032503242313120) = box30493_13_gram127_run32 :=
  run_from_eq row30493Orientation.signs 32 19 0x821081ba80bab1a88265a061a6b086b0b8a0b860b160a160b0a8a086b075a061a6b0b860b560a0b8b075a0414031b860b560a1b3a0833120a3b8b375b175b075b860b560b160816021507120b075807387538653615343926352605275327032503242313120 box30493_13_gram127_run0_eq (box30493_13_gram127_run32_eq)

def box30493_13_gram127 : Tree 12 := .close 51 0x821081ba80bab1a88265a061a6b086b0b8a0b860b160a160b0a8a086b075a061a6b0b860b560a0b8b075a0414031b860b560a1b3a0833120a3b8b375b175b075b860b560b160816021507120b075807387538653615343926352605275327032503242313120
private theorem box30493_13_gram127_checked : box30493_13_gram127.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram126_left = true :=
  Tree.checkToFrom_close_eq box30493_13_gram127_run (by decide +kernel)

private def box30493_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram126_right.bind (run row30493Orientation.signs 32 0x821081baa1b8b1a8b8a0b860b160b0a8b075a041a1b3a083b153b860b560b1608160a3b8b375b075607276324031b860b5608650b0758073875382538153615343926352605275327032503242313120))).map Grid.toRows)
private def box30493_13_gram128_run0 : Option (Grid 12) := box30493_13_gram128_run0Rows.map Grid.ofRows
private theorem box30493_13_gram128_run0_eq : (box30493_13_gram126_right.bind (run row30493Orientation.signs 32 0x821081baa1b8b1a8b8a0b860b160b0a8b075a041a1b3a083b153b860b560b1608160a3b8b375b075607276324031b860b5608650b0758073875382538153615343926352605275327032503242313120)) = box30493_13_gram128_run0 := by decide +kernel

private def box30493_13_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram128_run0.bind (run row30493Orientation.signs 8 0x821081baa1b8b1a8b8a0b860b160b0a8))).map Grid.toRows)
private def box30493_13_gram128_run32 : Option (Grid 12) := box30493_13_gram128_run32Rows.map Grid.ofRows
private theorem box30493_13_gram128_run32_eq : (box30493_13_gram128_run0.bind (run row30493Orientation.signs 8 0x821081baa1b8b1a8b8a0b860b160b0a8)) = box30493_13_gram128_run32 := by decide +kernel

private theorem box30493_13_gram128_run : box30493_13_gram126_right.bind (run row30493Orientation.signs 40 0x821081baa1b8b1a8b8a0b860b160b0a8b075a041a1b3a083b153b860b560b1608160a3b8b375b075607276324031b860b5608650b0758073875382538153615343926352605275327032503242313120) = box30493_13_gram128_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x821081baa1b8b1a8b8a0b860b160b0a8b075a041a1b3a083b153b860b560b1608160a3b8b375b075607276324031b860b5608650b0758073875382538153615343926352605275327032503242313120 box30493_13_gram128_run0_eq (box30493_13_gram128_run32_eq)

def box30493_13_gram128 : Tree 12 := .close 40 0x821081baa1b8b1a8b8a0b860b160b0a8b075a041a1b3a083b153b860b560b1608160a3b8b375b075607276324031b860b5608650b0758073875382538153615343926352605275327032503242313120
private theorem box30493_13_gram128_checked : box30493_13_gram128.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram126_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram128_run (by decide +kernel)

def box30493_13_gram126 : Tree 12 := .split 4 0x8273875321537532 2 3 (97527777492469) box30493_13_gram127 box30493_13_gram128
private theorem box30493_13_gram126_checked : box30493_13_gram126.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram125_left = true :=
  Tree.checkToFrom_split_eq box30493_13_gram126_run box30493_13_gram126_left_eq box30493_13_gram126_right_eq box30493_13_gram127_checked box30493_13_gram128_checked

private def box30493_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram125_right.bind (run row30493Orientation.signs 26 0x81538492312042108173985321534231403131202153439242313120215371203120215343924231312087538253715321537532))).map Grid.toRows)
private def box30493_13_gram129_run0 : Option (Grid 12) := box30493_13_gram129_run0Rows.map Grid.ofRows
private theorem box30493_13_gram129_run0_eq : (box30493_13_gram125_right.bind (run row30493Orientation.signs 26 0x81538492312042108173985321534231403131202153439242313120215371203120215343924231312087538253715321537532)) = box30493_13_gram129_run0 := by decide +kernel

private theorem box30493_13_gram129_run : box30493_13_gram125_right.bind (run row30493Orientation.signs 26 0x81538492312042108173985321534231403131202153439242313120215371203120215343924231312087538253715321537532) = box30493_13_gram129_run0 :=
  box30493_13_gram129_run0_eq

private def box30493_13_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram129_run0 0 0 2 3 (97527777492469) false).map Grid.toRows)
private def box30493_13_gram129_left : Option (Grid 12) := box30493_13_gram129_leftRows.map Grid.ofRows
private theorem box30493_13_gram129_left_eq : splitChild? row30493Orientation.signs box30493_13_gram129_run0 0 0 2 3 (97527777492469) false = box30493_13_gram129_left := by decide +kernel

private def box30493_13_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_13_gram129_run0 0 0 2 3 (97527777492469) true).map Grid.toRows)
private def box30493_13_gram129_right : Option (Grid 12) := box30493_13_gram129_rightRows.map Grid.ofRows
private theorem box30493_13_gram129_right_eq : splitChild? row30493Orientation.signs box30493_13_gram129_run0 0 0 2 3 (97527777492469) true = box30493_13_gram129_right := by decide +kernel

private def box30493_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram129_left.bind (run row30493Orientation.signs 32 0x861081ba6185b175b860b56081bab0a8b175b075b1a4a061a6b0b860b560a160a0b8b0a8b4755471a061a6b0b8a07450a0b874b55471a0414031b560b45074b5a185b075a5b3a08381736153439242314031b560b45071203120a3b89286b375b07598537453439242314031b860b560215031209286b07580739863956386538253215343926352605275327032503254814231))).map Grid.toRows)
private def box30493_13_gram130_run0 : Option (Grid 12) := box30493_13_gram130_run0Rows.map Grid.ofRows
private theorem box30493_13_gram130_run0_eq : (box30493_13_gram129_left.bind (run row30493Orientation.signs 32 0x861081ba6185b175b860b56081bab0a8b175b075b1a4a061a6b0b860b560a160a0b8b0a8b4755471a061a6b0b8a07450a0b874b55471a0414031b560b45074b5a185b075a5b3a08381736153439242314031b560b45071203120a3b89286b375b07598537453439242314031b860b560215031209286b07580739863956386538253215343926352605275327032503254814231)) = box30493_13_gram130_run0 := by decide +kernel

private def box30493_13_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram130_run0.bind (run row30493Orientation.signs 32 0x861081ba6185b175b860b56081bab0a8b175b075b1a4a061a6b0b860b560a160a0b8b0a8b4755471a061a6b0b8a07450a0b874b55471a0414031b560b45074b5a185b075a5b3a08381736153439242314031b560))).map Grid.toRows)
private def box30493_13_gram130_run32 : Option (Grid 12) := box30493_13_gram130_run32Rows.map Grid.ofRows
private theorem box30493_13_gram130_run32_eq : (box30493_13_gram130_run0.bind (run row30493Orientation.signs 32 0x861081ba6185b175b860b56081bab0a8b175b075b1a4a061a6b0b860b560a160a0b8b0a8b4755471a061a6b0b8a07450a0b874b55471a0414031b560b45074b5a185b075a5b3a08381736153439242314031b560)) = box30493_13_gram130_run32 := by decide +kernel

private def box30493_13_gram130_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram130_run32.bind (run row30493Orientation.signs 10 0x861081ba6185b175b860b56081bab0a8b175b075))).map Grid.toRows)
private def box30493_13_gram130_run64 : Option (Grid 12) := box30493_13_gram130_run64Rows.map Grid.ofRows
private theorem box30493_13_gram130_run64_eq : (box30493_13_gram130_run32.bind (run row30493Orientation.signs 10 0x861081ba6185b175b860b56081bab0a8b175b075)) = box30493_13_gram130_run64 := by decide +kernel

private theorem box30493_13_gram130_run : box30493_13_gram129_left.bind (run row30493Orientation.signs 74 0x861081ba6185b175b860b56081bab0a8b175b075b1a4a061a6b0b860b560a160a0b8b0a8b4755471a061a6b0b8a07450a0b874b55471a0414031b560b45074b5a185b075a5b3a08381736153439242314031b560b45071203120a3b89286b375b07598537453439242314031b860b560215031209286b07580739863956386538253215343926352605275327032503254814231) = box30493_13_gram130_run64 :=
  run_from_eq row30493Orientation.signs 32 42 0x861081ba6185b175b860b56081bab0a8b175b075b1a4a061a6b0b860b560a160a0b8b0a8b4755471a061a6b0b8a07450a0b874b55471a0414031b560b45074b5a185b075a5b3a08381736153439242314031b560b45071203120a3b89286b375b07598537453439242314031b860b560215031209286b07580739863956386538253215343926352605275327032503254814231 box30493_13_gram130_run0_eq (run_from_eq row30493Orientation.signs 32 10 0x861081ba6185b175b860b56081bab0a8b175b075b1a4a061a6b0b860b560a160a0b8b0a8b4755471a061a6b0b8a07450a0b874b55471a0414031b560b45074b5a185b075a5b3a08381736153439242314031b560 box30493_13_gram130_run32_eq (box30493_13_gram130_run64_eq))

def box30493_13_gram130 : Tree 12 := .close 74 0x861081ba6185b175b860b56081bab0a8b175b075b1a4a061a6b0b860b560a160a0b8b0a8b4755471a061a6b0b8a07450a0b874b55471a0414031b560b45074b5a185b075a5b3a08381736153439242314031b560b45071203120a3b89286b375b07598537453439242314031b860b560215031209286b07580739863956386538253215343926352605275327032503254814231
private theorem box30493_13_gram130_checked : box30493_13_gram130.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram129_left = true :=
  Tree.checkToFrom_close_eq box30493_13_gram130_run (by decide +kernel)

private def box30493_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram129_right.bind (run row30493Orientation.signs 32 0x10b8b1a8b0a881a6a1856185b175b0758173a061a6b086b0a5b0b8a0b860b56071203120a0b8b0a8b075a061a6b0b8a0b860b560a0b8b075b85361532153a0414031b860b560a185b375b075a5b3a0838173b56071203120a3b8b375b075b860b5602150b075807386532153439263526052753270325032))).map Grid.toRows)
private def box30493_13_gram131_run0 : Option (Grid 12) := box30493_13_gram131_run0Rows.map Grid.ofRows
private theorem box30493_13_gram131_run0_eq : (box30493_13_gram129_right.bind (run row30493Orientation.signs 32 0x10b8b1a8b0a881a6a1856185b175b0758173a061a6b086b0a5b0b8a0b860b56071203120a0b8b0a8b075a061a6b0b8a0b860b560a0b8b075b85361532153a0414031b860b560a185b375b075a5b3a0838173b56071203120a3b8b375b075b860b5602150b075807386532153439263526052753270325032)) = box30493_13_gram131_run0 := by decide +kernel

private def box30493_13_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_13_gram131_run0.bind (run row30493Orientation.signs 28 0x10b8b1a8b0a881a6a1856185b175b0758173a061a6b086b0a5b0b8a0b860b56071203120a0b8b0a8b075a061a6b0b8a0b860b560a0b8b075))).map Grid.toRows)
private def box30493_13_gram131_run32 : Option (Grid 12) := box30493_13_gram131_run32Rows.map Grid.ofRows
private theorem box30493_13_gram131_run32_eq : (box30493_13_gram131_run0.bind (run row30493Orientation.signs 28 0x10b8b1a8b0a881a6a1856185b175b0758173a061a6b086b0a5b0b8a0b860b56071203120a0b8b0a8b075a061a6b0b8a0b860b560a0b8b075)) = box30493_13_gram131_run32 := by decide +kernel

private theorem box30493_13_gram131_run : box30493_13_gram129_right.bind (run row30493Orientation.signs 60 0x10b8b1a8b0a881a6a1856185b175b0758173a061a6b086b0a5b0b8a0b860b56071203120a0b8b0a8b075a061a6b0b8a0b860b560a0b8b075b85361532153a0414031b860b560a185b375b075a5b3a0838173b56071203120a3b8b375b075b860b5602150b075807386532153439263526052753270325032) = box30493_13_gram131_run32 :=
  run_from_eq row30493Orientation.signs 32 28 0x10b8b1a8b0a881a6a1856185b175b0758173a061a6b086b0a5b0b8a0b860b56071203120a0b8b0a8b075a061a6b0b8a0b860b560a0b8b075b85361532153a0414031b860b560a185b375b075a5b3a0838173b56071203120a3b8b375b075b860b5602150b075807386532153439263526052753270325032 box30493_13_gram131_run0_eq (box30493_13_gram131_run32_eq)

def box30493_13_gram131 : Tree 12 := .close 60 0x10b8b1a8b0a881a6a1856185b175b0758173a061a6b086b0a5b0b8a0b860b56071203120a0b8b0a8b075a061a6b0b8a0b860b560a0b8b075b85361532153a0414031b860b560a185b375b075a5b3a0838173b56071203120a3b8b375b075b860b5602150b075807386532153439263526052753270325032
private theorem box30493_13_gram131_checked : box30493_13_gram131.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram129_right = true :=
  Tree.checkToFrom_close_eq box30493_13_gram131_run (by decide +kernel)

def box30493_13_gram129 : Tree 12 := .split 26 0x81538492312042108173985321534231403131202153439242313120215371203120215343924231312087538253715321537532 2 3 (97527777492469) box30493_13_gram130 box30493_13_gram131
private theorem box30493_13_gram129_checked : box30493_13_gram129.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram125_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram129_run box30493_13_gram129_left_eq box30493_13_gram129_right_eq box30493_13_gram130_checked box30493_13_gram131_checked

def box30493_13_gram125 : Tree 12 := .split 6 0x756276327650872070325032 3 5 (-89996499323132) box30493_13_gram126 box30493_13_gram129
theorem box30493_13_gram125_checked : box30493_13_gram125.checkToFrom row30493Orientation.signs (fun _ => false) box30493_13_gram111_right = true :=
  Tree.checkToFrom_split_eq box30493_13_gram125_run box30493_13_gram125_left_eq box30493_13_gram125_right_eq box30493_13_gram126_checked box30493_13_gram129_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
