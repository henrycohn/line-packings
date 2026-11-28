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
private def box30493_3_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram87_left.bind (run row30493Orientation.signs 4 0x9032907298327032))).map Grid.toRows)
private def box30493_3_gram88_run0 : Option (Grid 12) := box30493_3_gram88_run0Rows.map Grid.ofRows
private theorem box30493_3_gram88_run0_eq : (box30493_3_gram87_left.bind (run row30493Orientation.signs 4 0x9032907298327032)) = box30493_3_gram88_run0 := by decide +kernel

private theorem box30493_3_gram88_run : box30493_3_gram87_left.bind (run row30493Orientation.signs 4 0x9032907298327032) = box30493_3_gram88_run0 :=
  box30493_3_gram88_run0_eq

private def box30493_3_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram88_run0 0 0 3 5 (-40382935357843) false).map Grid.toRows)
private def box30493_3_gram88_left : Option (Grid 12) := box30493_3_gram88_leftRows.map Grid.ofRows
private theorem box30493_3_gram88_left_eq : splitChild? row30493Orientation.signs box30493_3_gram88_run0 0 0 3 5 (-40382935357843) false = box30493_3_gram88_left := by decide +kernel

private def box30493_3_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram88_run0 0 0 3 5 (-40382935357843) true).map Grid.toRows)
private def box30493_3_gram88_right : Option (Grid 12) := box30493_3_gram88_rightRows.map Grid.ofRows
private theorem box30493_3_gram88_right_eq : splitChild? row30493Orientation.signs box30493_3_gram88_run0 0 0 3 5 (-40382935357843) true = box30493_3_gram88_right := by decide +kernel

private def box30493_3_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram88_left.bind (run row30493Orientation.signs 3 0x879295636352))).map Grid.toRows)
private def box30493_3_gram89_run0 : Option (Grid 12) := box30493_3_gram89_run0Rows.map Grid.ofRows
private theorem box30493_3_gram89_run0_eq : (box30493_3_gram88_left.bind (run row30493Orientation.signs 3 0x879295636352)) = box30493_3_gram89_run0 := by decide +kernel

private theorem box30493_3_gram89_run : box30493_3_gram88_left.bind (run row30493Orientation.signs 3 0x879295636352) = box30493_3_gram89_run0 :=
  box30493_3_gram89_run0_eq

private def box30493_3_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram89_run0 0 0 2 3 (75714940659642) false).map Grid.toRows)
private def box30493_3_gram89_left : Option (Grid 12) := box30493_3_gram89_leftRows.map Grid.ofRows
private theorem box30493_3_gram89_left_eq : splitChild? row30493Orientation.signs box30493_3_gram89_run0 0 0 2 3 (75714940659642) false = box30493_3_gram89_left := by decide +kernel

private def box30493_3_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram89_run0 0 0 2 3 (75714940659642) true).map Grid.toRows)
private def box30493_3_gram89_right : Option (Grid 12) := box30493_3_gram89_rightRows.map Grid.ofRows
private theorem box30493_3_gram89_right_eq : splitChild? row30493Orientation.signs box30493_3_gram89_run0 0 0 2 3 (75714940659642) true = box30493_3_gram89_right := by decide +kernel

private def box30493_3_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram89_left.bind (run row30493Orientation.signs 32 0xb07271602160215092b676b563b5b3755093b953b253925390526052953292b6a7b35093b563b953925390529532405192b663b5b375b563b953b2539253635276329532753270325032))).map Grid.toRows)
private def box30493_3_gram90_run0 : Option (Grid 12) := box30493_3_gram90_run0Rows.map Grid.ofRows
private theorem box30493_3_gram90_run0_eq : (box30493_3_gram89_left.bind (run row30493Orientation.signs 32 0xb07271602160215092b676b563b5b3755093b953b253925390526052953292b6a7b35093b563b953925390529532405192b663b5b375b563b953b2539253635276329532753270325032)) = box30493_3_gram90_run0 := by decide +kernel

private def box30493_3_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram90_run0.bind (run row30493Orientation.signs 5 0xb07271602160215092b6))).map Grid.toRows)
private def box30493_3_gram90_run32 : Option (Grid 12) := box30493_3_gram90_run32Rows.map Grid.ofRows
private theorem box30493_3_gram90_run32_eq : (box30493_3_gram90_run0.bind (run row30493Orientation.signs 5 0xb07271602160215092b6)) = box30493_3_gram90_run32 := by decide +kernel

private theorem box30493_3_gram90_run : box30493_3_gram89_left.bind (run row30493Orientation.signs 37 0xb07271602160215092b676b563b5b3755093b953b253925390526052953292b6a7b35093b563b953925390529532405192b663b5b375b563b953b2539253635276329532753270325032) = box30493_3_gram90_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0xb07271602160215092b676b563b5b3755093b953b253925390526052953292b6a7b35093b563b953925390529532405192b663b5b375b563b953b2539253635276329532753270325032 box30493_3_gram90_run0_eq (box30493_3_gram90_run32_eq)

private def box30493_3_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram90_run32 0 0 3 5 (-52160270458443) false).map Grid.toRows)
private def box30493_3_gram90_left : Option (Grid 12) := box30493_3_gram90_leftRows.map Grid.ofRows
private theorem box30493_3_gram90_left_eq : splitChild? row30493Orientation.signs box30493_3_gram90_run32 0 0 3 5 (-52160270458443) false = box30493_3_gram90_left := by decide +kernel

private def box30493_3_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram90_run32 0 0 3 5 (-52160270458443) true).map Grid.toRows)
private def box30493_3_gram90_right : Option (Grid 12) := box30493_3_gram90_rightRows.map Grid.ofRows
private theorem box30493_3_gram90_right_eq : splitChild? row30493Orientation.signs box30493_3_gram90_run32 0 0 3 5 (-52160270458443) true = box30493_3_gram90_right := by decide +kernel

private def box30493_3_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram90_left.bind (run row30493Orientation.signs 32 0xa194a1b3a982a38298323160b175917561758265a2b38653b25360529532b16071203120a3b8a2b792b6b89663b5b37550937683b563b063b953b85398539753875386536352))).map Grid.toRows)
private def box30493_3_gram91_run0 : Option (Grid 12) := box30493_3_gram91_run0Rows.map Grid.ofRows
private theorem box30493_3_gram91_run0_eq : (box30493_3_gram90_left.bind (run row30493Orientation.signs 32 0xa194a1b3a982a38298323160b175917561758265a2b38653b25360529532b16071203120a3b8a2b792b6b89663b5b37550937683b563b063b953b85398539753875386536352)) = box30493_3_gram91_run0 := by decide +kernel

private def box30493_3_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram91_run0.bind (run row30493Orientation.signs 3 0xa194a1b3a982))).map Grid.toRows)
private def box30493_3_gram91_run32 : Option (Grid 12) := box30493_3_gram91_run32Rows.map Grid.ofRows
private theorem box30493_3_gram91_run32_eq : (box30493_3_gram91_run0.bind (run row30493Orientation.signs 3 0xa194a1b3a982)) = box30493_3_gram91_run32 := by decide +kernel

private theorem box30493_3_gram91_run : box30493_3_gram90_left.bind (run row30493Orientation.signs 35 0xa194a1b3a982a38298323160b175917561758265a2b38653b25360529532b16071203120a3b8a2b792b6b89663b5b37550937683b563b063b953b85398539753875386536352) = box30493_3_gram91_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0xa194a1b3a982a38298323160b175917561758265a2b38653b25360529532b16071203120a3b8a2b792b6b89663b5b37550937683b563b063b953b85398539753875386536352 box30493_3_gram91_run0_eq (box30493_3_gram91_run32_eq)

def box30493_3_gram91 : Tree 12 := .close 35 0xa194a1b3a982a38298323160b175917561758265a2b38653b25360529532b16071203120a3b8a2b792b6b89663b5b37550937683b563b063b953b85398539753875386536352
private theorem box30493_3_gram91_checked : box30493_3_gram91.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram90_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram91_run (by decide +kernel)

private def box30493_3_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram90_right.bind (run row30493Orientation.signs 32 0xb194b953b453b1535492439295324391423143903160216021503120421053b692b690b663b5b97591756175b3655093b563b063b9539753765392532153635290526052b53295327532503271203120))).map Grid.toRows)
private def box30493_3_gram92_run0 : Option (Grid 12) := box30493_3_gram92_run0Rows.map Grid.ofRows
private theorem box30493_3_gram92_run0_eq : (box30493_3_gram90_right.bind (run row30493Orientation.signs 32 0xb194b953b453b1535492439295324391423143903160216021503120421053b692b690b663b5b97591756175b3655093b563b063b9539753765392532153635290526052b53295327532503271203120)) = box30493_3_gram92_run0 := by decide +kernel

private def box30493_3_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram92_run0.bind (run row30493Orientation.signs 8 0xb194b953b453b1535492439295324391))).map Grid.toRows)
private def box30493_3_gram92_run32 : Option (Grid 12) := box30493_3_gram92_run32Rows.map Grid.ofRows
private theorem box30493_3_gram92_run32_eq : (box30493_3_gram92_run0.bind (run row30493Orientation.signs 8 0xb194b953b453b1535492439295324391)) = box30493_3_gram92_run32 := by decide +kernel

private theorem box30493_3_gram92_run : box30493_3_gram90_right.bind (run row30493Orientation.signs 40 0xb194b953b453b1535492439295324391423143903160216021503120421053b692b690b663b5b97591756175b3655093b563b063b9539753765392532153635290526052b53295327532503271203120) = box30493_3_gram92_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0xb194b953b453b1535492439295324391423143903160216021503120421053b692b690b663b5b97591756175b3655093b563b063b9539753765392532153635290526052b53295327532503271203120 box30493_3_gram92_run0_eq (box30493_3_gram92_run32_eq)

def box30493_3_gram92 : Tree 12 := .close 40 0xb194b953b453b1535492439295324391423143903160216021503120421053b692b690b663b5b97591756175b3655093b563b063b9539753765392532153635290526052b53295327532503271203120
private theorem box30493_3_gram92_checked : box30493_3_gram92.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram90_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram92_run (by decide +kernel)

def box30493_3_gram90 : Tree 12 := .split 37 0xb07271602160215092b676b563b5b3755093b953b253925390526052953292b6a7b35093b563b953925390529532405192b663b5b375b563b953b2539253635276329532753270325032 3 5 (-52160270458443) box30493_3_gram91 box30493_3_gram92
private theorem box30493_3_gram90_checked : box30493_3_gram90.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram89_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram90_run box30493_3_gram90_left_eq box30493_3_gram90_right_eq box30493_3_gram91_checked box30493_3_gram92_checked

private def box30493_3_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram89_right.bind (run row30493Orientation.signs 11 0xa2b7a7b3b07240512150b375b2538732753270325032))).map Grid.toRows)
private def box30493_3_gram93_run0 : Option (Grid 12) := box30493_3_gram93_run0Rows.map Grid.ofRows
private theorem box30493_3_gram93_run0_eq : (box30493_3_gram89_right.bind (run row30493Orientation.signs 11 0xa2b7a7b3b07240512150b375b2538732753270325032)) = box30493_3_gram93_run0 := by decide +kernel

private theorem box30493_3_gram93_run : box30493_3_gram89_right.bind (run row30493Orientation.signs 11 0xa2b7a7b3b07240512150b375b2538732753270325032) = box30493_3_gram93_run0 :=
  box30493_3_gram93_run0_eq

private def box30493_3_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram93_run0 0 0 3 5 (-52160270458443) false).map Grid.toRows)
private def box30493_3_gram93_left : Option (Grid 12) := box30493_3_gram93_leftRows.map Grid.ofRows
private theorem box30493_3_gram93_left_eq : splitChild? row30493Orientation.signs box30493_3_gram93_run0 0 0 3 5 (-52160270458443) false = box30493_3_gram93_left := by decide +kernel

private def box30493_3_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram93_run0 0 0 3 5 (-52160270458443) true).map Grid.toRows)
private def box30493_3_gram93_right : Option (Grid 12) := box30493_3_gram93_rightRows.map Grid.ofRows
private theorem box30493_3_gram93_right_eq : splitChild? row30493Orientation.signs box30493_3_gram93_run0 0 0 3 5 (-52160270458443) true = box30493_3_gram93_right := by decide +kernel

private def box30493_3_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram93_left.bind (run row30493Orientation.signs 32 0xb1a4a194b453a98254a14391a261a6b0a1603120a5b76185b175917591a4a194a2b3a0b39853a982a3829532a761a061a6b0a2808160716021602150712092b6a18561859175a5b3a2b3a0b3a382b0726052a061a6b081607160a2b35093b95398539753b253a382b072905260529532a051a5b792b6a07676b5a685a1856185b375a7b3a5b3a2b35093a083b563b953953290328160a3b892b66185b375b563b953b853b2539052b8608160216021508120b37576838073b5639563b0638753865382536352605275325032))).map Grid.toRows)
private def box30493_3_gram94_run0 : Option (Grid 12) := box30493_3_gram94_run0Rows.map Grid.ofRows
private theorem box30493_3_gram94_run0_eq : (box30493_3_gram93_left.bind (run row30493Orientation.signs 32 0xb1a4a194b453a98254a14391a261a6b0a1603120a5b76185b175917591a4a194a2b3a0b39853a982a3829532a761a061a6b0a2808160716021602150712092b6a18561859175a5b3a2b3a0b3a382b0726052a061a6b081607160a2b35093b95398539753b253a382b072905260529532a051a5b792b6a07676b5a685a1856185b375a7b3a5b3a2b35093a083b563b953953290328160a3b892b66185b375b563b953b853b2539052b8608160216021508120b37576838073b5639563b0638753865382536352605275325032)) = box30493_3_gram94_run0 := by decide +kernel

private def box30493_3_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram94_run0.bind (run row30493Orientation.signs 32 0xb1a4a194b453a98254a14391a261a6b0a1603120a5b76185b175917591a4a194a2b3a0b39853a982a3829532a761a061a6b0a2808160716021602150712092b6a18561859175a5b3a2b3a0b3a382b0726052a061a6b081607160a2b35093b95398539753b253a382b072905260529532a051a5b792b6a07676b5a685a1856185b375a7b3a5b3a2b35093a083))).map Grid.toRows)
private def box30493_3_gram94_run32 : Option (Grid 12) := box30493_3_gram94_run32Rows.map Grid.ofRows
private theorem box30493_3_gram94_run32_eq : (box30493_3_gram94_run0.bind (run row30493Orientation.signs 32 0xb1a4a194b453a98254a14391a261a6b0a1603120a5b76185b175917591a4a194a2b3a0b39853a982a3829532a761a061a6b0a2808160716021602150712092b6a18561859175a5b3a2b3a0b3a382b0726052a061a6b081607160a2b35093b95398539753b253a382b072905260529532a051a5b792b6a07676b5a685a1856185b375a7b3a5b3a2b35093a083)) = box30493_3_gram94_run32 := by decide +kernel

private def box30493_3_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram94_run32.bind (run row30493Orientation.signs 32 0xb1a4a194b453a98254a14391a261a6b0a1603120a5b76185b175917591a4a194a2b3a0b39853a982a3829532a761a061a6b0a2808160716021602150712092b6a18561859175a5b3a2b3a0b3))).map Grid.toRows)
private def box30493_3_gram94_run64 : Option (Grid 12) := box30493_3_gram94_run64Rows.map Grid.ofRows
private theorem box30493_3_gram94_run64_eq : (box30493_3_gram94_run32.bind (run row30493Orientation.signs 32 0xb1a4a194b453a98254a14391a261a6b0a1603120a5b76185b175917591a4a194a2b3a0b39853a982a3829532a761a061a6b0a2808160716021602150712092b6a18561859175a5b3a2b3a0b3)) = box30493_3_gram94_run64 := by decide +kernel

private def box30493_3_gram94_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram94_run64.bind (run row30493Orientation.signs 6 0xb1a4a194b453a98254a14391))).map Grid.toRows)
private def box30493_3_gram94_run96 : Option (Grid 12) := box30493_3_gram94_run96Rows.map Grid.ofRows
private theorem box30493_3_gram94_run96_eq : (box30493_3_gram94_run64.bind (run row30493Orientation.signs 6 0xb1a4a194b453a98254a14391)) = box30493_3_gram94_run96 := by decide +kernel

private theorem box30493_3_gram94_run : box30493_3_gram93_left.bind (run row30493Orientation.signs 102 0xb1a4a194b453a98254a14391a261a6b0a1603120a5b76185b175917591a4a194a2b3a0b39853a982a3829532a761a061a6b0a2808160716021602150712092b6a18561859175a5b3a2b3a0b3a382b0726052a061a6b081607160a2b35093b95398539753b253a382b072905260529532a051a5b792b6a07676b5a685a1856185b375a7b3a5b3a2b35093a083b563b953953290328160a3b892b66185b375b563b953b853b2539052b8608160216021508120b37576838073b5639563b0638753865382536352605275325032) = box30493_3_gram94_run96 :=
  run_from_eq row30493Orientation.signs 32 70 0xb1a4a194b453a98254a14391a261a6b0a1603120a5b76185b175917591a4a194a2b3a0b39853a982a3829532a761a061a6b0a2808160716021602150712092b6a18561859175a5b3a2b3a0b3a382b0726052a061a6b081607160a2b35093b95398539753b253a382b072905260529532a051a5b792b6a07676b5a685a1856185b375a7b3a5b3a2b35093a083b563b953953290328160a3b892b66185b375b563b953b853b2539052b8608160216021508120b37576838073b5639563b0638753865382536352605275325032 box30493_3_gram94_run0_eq (run_from_eq row30493Orientation.signs 32 38 0xb1a4a194b453a98254a14391a261a6b0a1603120a5b76185b175917591a4a194a2b3a0b39853a982a3829532a761a061a6b0a2808160716021602150712092b6a18561859175a5b3a2b3a0b3a382b0726052a061a6b081607160a2b35093b95398539753b253a382b072905260529532a051a5b792b6a07676b5a685a1856185b375a7b3a5b3a2b35093a083 box30493_3_gram94_run32_eq (run_from_eq row30493Orientation.signs 32 6 0xb1a4a194b453a98254a14391a261a6b0a1603120a5b76185b175917591a4a194a2b3a0b39853a982a3829532a761a061a6b0a2808160716021602150712092b6a18561859175a5b3a2b3a0b3 box30493_3_gram94_run64_eq (box30493_3_gram94_run96_eq)))

def box30493_3_gram94 : Tree 12 := .close 102 0xb1a4a194b453a98254a14391a261a6b0a1603120a5b76185b175917591a4a194a2b3a0b39853a982a3829532a761a061a6b0a2808160716021602150712092b6a18561859175a5b3a2b3a0b3a382b0726052a061a6b081607160a2b35093b95398539753b253a382b072905260529532a051a5b792b6a07676b5a685a1856185b375a7b3a5b3a2b35093a083b563b953953290328160a3b892b66185b375b563b953b853b2539052b8608160216021508120b37576838073b5639563b0638753865382536352605275325032
private theorem box30493_3_gram94_checked : box30493_3_gram94.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram93_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram94_run (by decide +kernel)

private def box30493_3_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram93_right.bind (run row30493Orientation.signs 32 0x904343929052953243b150b143914051423131b0213054b992b631b59175b194b063b953b153b07295324391b480b8603120421092b6b3759175b563b9539753b25392538492b0729532405171602160421092b6b37582658073b563b9539853875386537653b253425363526052953275325032))).map Grid.toRows)
private def box30493_3_gram95_run0 : Option (Grid 12) := box30493_3_gram95_run0Rows.map Grid.ofRows
private theorem box30493_3_gram95_run0_eq : (box30493_3_gram93_right.bind (run row30493Orientation.signs 32 0x904343929052953243b150b143914051423131b0213054b992b631b59175b194b063b953b153b07295324391b480b8603120421092b6b3759175b563b9539753b25392538492b0729532405171602160421092b6b37582658073b563b9539853875386537653b253425363526052953275325032)) = box30493_3_gram95_run0 := by decide +kernel

private def box30493_3_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram95_run0.bind (run row30493Orientation.signs 26 0x904343929052953243b150b143914051423131b0213054b992b631b59175b194b063b953b153b07295324391b480b86031204210))).map Grid.toRows)
private def box30493_3_gram95_run32 : Option (Grid 12) := box30493_3_gram95_run32Rows.map Grid.ofRows
private theorem box30493_3_gram95_run32_eq : (box30493_3_gram95_run0.bind (run row30493Orientation.signs 26 0x904343929052953243b150b143914051423131b0213054b992b631b59175b194b063b953b153b07295324391b480b86031204210)) = box30493_3_gram95_run32 := by decide +kernel

private theorem box30493_3_gram95_run : box30493_3_gram93_right.bind (run row30493Orientation.signs 58 0x904343929052953243b150b143914051423131b0213054b992b631b59175b194b063b953b153b07295324391b480b8603120421092b6b3759175b563b9539753b25392538492b0729532405171602160421092b6b37582658073b563b9539853875386537653b253425363526052953275325032) = box30493_3_gram95_run32 :=
  run_from_eq row30493Orientation.signs 32 26 0x904343929052953243b150b143914051423131b0213054b992b631b59175b194b063b953b153b07295324391b480b8603120421092b6b3759175b563b9539753b25392538492b0729532405171602160421092b6b37582658073b563b9539853875386537653b253425363526052953275325032 box30493_3_gram95_run0_eq (box30493_3_gram95_run32_eq)

def box30493_3_gram95 : Tree 12 := .close 58 0x904343929052953243b150b143914051423131b0213054b992b631b59175b194b063b953b153b07295324391b480b8603120421092b6b3759175b563b9539753b25392538492b0729532405171602160421092b6b37582658073b563b9539853875386537653b253425363526052953275325032
private theorem box30493_3_gram95_checked : box30493_3_gram95.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram93_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram95_run (by decide +kernel)

def box30493_3_gram93 : Tree 12 := .split 11 0xa2b7a7b3b07240512150b375b2538732753270325032 3 5 (-52160270458443) box30493_3_gram94 box30493_3_gram95
private theorem box30493_3_gram93_checked : box30493_3_gram93.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram89_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram93_run box30493_3_gram93_left_eq box30493_3_gram93_right_eq box30493_3_gram94_checked box30493_3_gram95_checked

def box30493_3_gram89 : Tree 12 := .split 3 0x879295636352 2 3 (75714940659642) box30493_3_gram90 box30493_3_gram93
private theorem box30493_3_gram89_checked : box30493_3_gram89.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram88_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram89_run box30493_3_gram89_left_eq box30493_3_gram89_right_eq box30493_3_gram90_checked box30493_3_gram93_checked

private def box30493_3_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram88_right.bind (run row30493Orientation.signs 32 0xb941b43131b0b130913031b5b3759175b194b563b9537592b06263529052605295324391b48071603160312092b63295b975b3759175617580935093b563b953b85397532153769275928492b062905260529532405171603160421092b663b54295b37582655093b953975386537653925321537592b07290526052953240513160312092b686b55093b563b9539753b25392539532216063b5b375b56395639853635260525032))).map Grid.toRows)
private def box30493_3_gram96_run0 : Option (Grid 12) := box30493_3_gram96_run0Rows.map Grid.ofRows
private theorem box30493_3_gram96_run0_eq : (box30493_3_gram88_right.bind (run row30493Orientation.signs 32 0xb941b43131b0b130913031b5b3759175b194b563b9537592b06263529052605295324391b48071603160312092b63295b975b3759175617580935093b563b953b85397532153769275928492b062905260529532405171603160421092b663b54295b37582655093b953975386537653925321537592b07290526052953240513160312092b686b55093b563b9539753b25392539532216063b5b375b56395639853635260525032)) = box30493_3_gram96_run0 := by decide +kernel

private def box30493_3_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram96_run0.bind (run row30493Orientation.signs 32 0xb941b43131b0b130913031b5b3759175b194b563b9537592b06263529052605295324391b48071603160312092b63295b975b3759175617580935093b563b953b85397532153769275928492b062905260529532405171603160421092b663b54295b37582655093))).map Grid.toRows)
private def box30493_3_gram96_run32 : Option (Grid 12) := box30493_3_gram96_run32Rows.map Grid.ofRows
private theorem box30493_3_gram96_run32_eq : (box30493_3_gram96_run0.bind (run row30493Orientation.signs 32 0xb941b43131b0b130913031b5b3759175b194b563b9537592b06263529052605295324391b48071603160312092b63295b975b3759175617580935093b563b953b85397532153769275928492b062905260529532405171603160421092b663b54295b37582655093)) = box30493_3_gram96_run32 := by decide +kernel

private def box30493_3_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram96_run32.bind (run row30493Orientation.signs 20 0xb941b43131b0b130913031b5b3759175b194b563b9537592b06263529052605295324391b4807160))).map Grid.toRows)
private def box30493_3_gram96_run64 : Option (Grid 12) := box30493_3_gram96_run64Rows.map Grid.ofRows
private theorem box30493_3_gram96_run64_eq : (box30493_3_gram96_run32.bind (run row30493Orientation.signs 20 0xb941b43131b0b130913031b5b3759175b194b563b9537592b06263529052605295324391b4807160)) = box30493_3_gram96_run64 := by decide +kernel

private theorem box30493_3_gram96_run : box30493_3_gram88_right.bind (run row30493Orientation.signs 84 0xb941b43131b0b130913031b5b3759175b194b563b9537592b06263529052605295324391b48071603160312092b63295b975b3759175617580935093b563b953b85397532153769275928492b062905260529532405171603160421092b663b54295b37582655093b953975386537653925321537592b07290526052953240513160312092b686b55093b563b9539753b25392539532216063b5b375b56395639853635260525032) = box30493_3_gram96_run64 :=
  run_from_eq row30493Orientation.signs 32 52 0xb941b43131b0b130913031b5b3759175b194b563b9537592b06263529052605295324391b48071603160312092b63295b975b3759175617580935093b563b953b85397532153769275928492b062905260529532405171603160421092b663b54295b37582655093b953975386537653925321537592b07290526052953240513160312092b686b55093b563b9539753b25392539532216063b5b375b56395639853635260525032 box30493_3_gram96_run0_eq (run_from_eq row30493Orientation.signs 32 20 0xb941b43131b0b130913031b5b3759175b194b563b9537592b06263529052605295324391b48071603160312092b63295b975b3759175617580935093b563b953b85397532153769275928492b062905260529532405171603160421092b663b54295b37582655093 box30493_3_gram96_run32_eq (box30493_3_gram96_run64_eq))

def box30493_3_gram96 : Tree 12 := .close 84 0xb941b43131b0b130913031b5b3759175b194b563b9537592b06263529052605295324391b48071603160312092b63295b975b3759175617580935093b563b953b85397532153769275928492b062905260529532405171603160421092b663b54295b37582655093b953975386537653925321537592b07290526052953240513160312092b686b55093b563b9539753b25392539532216063b5b375b56395639853635260525032
private theorem box30493_3_gram96_checked : box30493_3_gram96.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram88_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram96_run (by decide +kernel)

def box30493_3_gram88 : Tree 12 := .split 4 0x9032907298327032 3 5 (-40382935357843) box30493_3_gram89 box30493_3_gram96
theorem box30493_3_gram88_checked : box30493_3_gram88.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram87_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram88_run box30493_3_gram88_left_eq box30493_3_gram88_right_eq box30493_3_gram89_checked box30493_3_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
