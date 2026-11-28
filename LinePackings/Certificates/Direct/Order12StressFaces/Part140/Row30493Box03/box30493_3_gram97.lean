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
private def box30493_3_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram87_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_3_gram97_run0 : Option (Grid 12) := box30493_3_gram97_run0Rows.map Grid.ofRows
private theorem box30493_3_gram97_run0_eq : (box30493_3_gram87_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_3_gram97_run0 := by decide +kernel

private theorem box30493_3_gram97_run : box30493_3_gram87_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_3_gram97_run0 :=
  box30493_3_gram97_run0_eq

private def box30493_3_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram97_run0 0 0 3 5 (-40382935357843) false).map Grid.toRows)
private def box30493_3_gram97_left : Option (Grid 12) := box30493_3_gram97_leftRows.map Grid.ofRows
private theorem box30493_3_gram97_left_eq : splitChild? row30493Orientation.signs box30493_3_gram97_run0 0 0 3 5 (-40382935357843) false = box30493_3_gram97_left := by decide +kernel

private def box30493_3_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram97_run0 0 0 3 5 (-40382935357843) true).map Grid.toRows)
private def box30493_3_gram97_right : Option (Grid 12) := box30493_3_gram97_rightRows.map Grid.ofRows
private theorem box30493_3_gram97_right_eq : splitChild? row30493Orientation.signs box30493_3_gram97_run0 0 0 3 5 (-40382935357843) true = box30493_3_gram97_right := by decide +kernel

private def box30493_3_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram97_left.bind (run row30493Orientation.signs 1 0x4253))).map Grid.toRows)
private def box30493_3_gram98_run0 : Option (Grid 12) := box30493_3_gram98_run0Rows.map Grid.ofRows
private theorem box30493_3_gram98_run0_eq : (box30493_3_gram97_left.bind (run row30493Orientation.signs 1 0x4253)) = box30493_3_gram98_run0 := by decide +kernel

private theorem box30493_3_gram98_run : box30493_3_gram97_left.bind (run row30493Orientation.signs 1 0x4253) = box30493_3_gram98_run0 :=
  box30493_3_gram98_run0_eq

private def box30493_3_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram98_run0 0 0 2 3 (99269610860842) false).map Grid.toRows)
private def box30493_3_gram98_left : Option (Grid 12) := box30493_3_gram98_leftRows.map Grid.ofRows
private theorem box30493_3_gram98_left_eq : splitChild? row30493Orientation.signs box30493_3_gram98_run0 0 0 2 3 (99269610860842) false = box30493_3_gram98_left := by decide +kernel

private def box30493_3_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram98_run0 0 0 2 3 (99269610860842) true).map Grid.toRows)
private def box30493_3_gram98_right : Option (Grid 12) := box30493_3_gram98_rightRows.map Grid.ofRows
private theorem box30493_3_gram98_right_eq : splitChild? row30493Orientation.signs box30493_3_gram98_run0 0 0 2 3 (99269610860842) true = box30493_3_gram98_right := by decide +kernel

private def box30493_3_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram98_left.bind (run row30493Orientation.signs 19 0x849242102153b07240313120a3b8b853405121608720b375b253825360529832753270325032))).map Grid.toRows)
private def box30493_3_gram99_run0 : Option (Grid 12) := box30493_3_gram99_run0Rows.map Grid.ofRows
private theorem box30493_3_gram99_run0_eq : (box30493_3_gram98_left.bind (run row30493Orientation.signs 19 0x849242102153b07240313120a3b8b853405121608720b375b253825360529832753270325032)) = box30493_3_gram99_run0 := by decide +kernel

private theorem box30493_3_gram99_run : box30493_3_gram98_left.bind (run row30493Orientation.signs 19 0x849242102153b07240313120a3b8b853405121608720b375b253825360529832753270325032) = box30493_3_gram99_run0 :=
  box30493_3_gram99_run0_eq

private def box30493_3_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram99_run0 0 0 3 5 (-52160270458443) false).map Grid.toRows)
private def box30493_3_gram99_left : Option (Grid 12) := box30493_3_gram99_leftRows.map Grid.ofRows
private theorem box30493_3_gram99_left_eq : splitChild? row30493Orientation.signs box30493_3_gram99_run0 0 0 3 5 (-52160270458443) false = box30493_3_gram99_left := by decide +kernel

private def box30493_3_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram99_run0 0 0 3 5 (-52160270458443) true).map Grid.toRows)
private def box30493_3_gram99_right : Option (Grid 12) := box30493_3_gram99_rightRows.map Grid.ofRows
private theorem box30493_3_gram99_right_eq : splitChild? row30493Orientation.signs box30493_3_gram99_run0 0 0 3 5 (-52160270458443) true = box30493_3_gram99_right := by decide +kernel

private def box30493_3_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram99_left.bind (run row30493Orientation.signs 32 0x71b5719591b4b1a4a194b9539753b4534392a98243919571547174505410421074ba40baa0b8a2b7b49691a4a98264a1a061a941a6b0b8a0a280a760a160a0b8b0a8a2b7a082a761a061a6b0b8a0a280a2b7a076a761a061a6b0a680a05171203120a5b7a18561859175a7b3a5b3a083b1532153b0728160812071203120a3b892b66185b953b85398539753b253b86081607160216021508120b375768380739563875386537653825342536352605275325032))).map Grid.toRows)
private def box30493_3_gram100_run0 : Option (Grid 12) := box30493_3_gram100_run0Rows.map Grid.ofRows
private theorem box30493_3_gram100_run0_eq : (box30493_3_gram99_left.bind (run row30493Orientation.signs 32 0x71b5719591b4b1a4a194b9539753b4534392a98243919571547174505410421074ba40baa0b8a2b7b49691a4a98264a1a061a941a6b0b8a0a280a760a160a0b8b0a8a2b7a082a761a061a6b0b8a0a280a2b7a076a761a061a6b0a680a05171203120a5b7a18561859175a7b3a5b3a083b1532153b0728160812071203120a3b892b66185b953b85398539753b253b86081607160216021508120b375768380739563875386537653825342536352605275325032)) = box30493_3_gram100_run0 := by decide +kernel

private def box30493_3_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram100_run0.bind (run row30493Orientation.signs 32 0x71b5719591b4b1a4a194b9539753b4534392a98243919571547174505410421074ba40baa0b8a2b7b49691a4a98264a1a061a941a6b0b8a0a280a760a160a0b8b0a8a2b7a082a761a061a6b0b8a0a280a2b7a076a761a061a6b0a680a05171203120a5b7a18561859175a7b3a5b3a083b1532153))).map Grid.toRows)
private def box30493_3_gram100_run32 : Option (Grid 12) := box30493_3_gram100_run32Rows.map Grid.ofRows
private theorem box30493_3_gram100_run32_eq : (box30493_3_gram100_run0.bind (run row30493Orientation.signs 32 0x71b5719591b4b1a4a194b9539753b4534392a98243919571547174505410421074ba40baa0b8a2b7b49691a4a98264a1a061a941a6b0b8a0a280a760a160a0b8b0a8a2b7a082a761a061a6b0b8a0a280a2b7a076a761a061a6b0a680a05171203120a5b7a18561859175a7b3a5b3a083b1532153)) = box30493_3_gram100_run32 := by decide +kernel

private def box30493_3_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram100_run32.bind (run row30493Orientation.signs 26 0x71b5719591b4b1a4a194b9539753b4534392a98243919571547174505410421074ba40baa0b8a2b7b49691a4a98264a1a061a941))).map Grid.toRows)
private def box30493_3_gram100_run64 : Option (Grid 12) := box30493_3_gram100_run64Rows.map Grid.ofRows
private theorem box30493_3_gram100_run64_eq : (box30493_3_gram100_run32.bind (run row30493Orientation.signs 26 0x71b5719591b4b1a4a194b9539753b4534392a98243919571547174505410421074ba40baa0b8a2b7b49691a4a98264a1a061a941)) = box30493_3_gram100_run64 := by decide +kernel

private theorem box30493_3_gram100_run : box30493_3_gram99_left.bind (run row30493Orientation.signs 90 0x71b5719591b4b1a4a194b9539753b4534392a98243919571547174505410421074ba40baa0b8a2b7b49691a4a98264a1a061a941a6b0b8a0a280a760a160a0b8b0a8a2b7a082a761a061a6b0b8a0a280a2b7a076a761a061a6b0a680a05171203120a5b7a18561859175a7b3a5b3a083b1532153b0728160812071203120a3b892b66185b953b85398539753b253b86081607160216021508120b375768380739563875386537653825342536352605275325032) = box30493_3_gram100_run64 :=
  run_from_eq row30493Orientation.signs 32 58 0x71b5719591b4b1a4a194b9539753b4534392a98243919571547174505410421074ba40baa0b8a2b7b49691a4a98264a1a061a941a6b0b8a0a280a760a160a0b8b0a8a2b7a082a761a061a6b0b8a0a280a2b7a076a761a061a6b0a680a05171203120a5b7a18561859175a7b3a5b3a083b1532153b0728160812071203120a3b892b66185b953b85398539753b253b86081607160216021508120b375768380739563875386537653825342536352605275325032 box30493_3_gram100_run0_eq (run_from_eq row30493Orientation.signs 32 26 0x71b5719591b4b1a4a194b9539753b4534392a98243919571547174505410421074ba40baa0b8a2b7b49691a4a98264a1a061a941a6b0b8a0a280a760a160a0b8b0a8a2b7a082a761a061a6b0b8a0a280a2b7a076a761a061a6b0a680a05171203120a5b7a18561859175a7b3a5b3a083b1532153 box30493_3_gram100_run32_eq (box30493_3_gram100_run64_eq))

def box30493_3_gram100 : Tree 12 := .close 90 0x71b5719591b4b1a4a194b9539753b4534392a98243919571547174505410421074ba40baa0b8a2b7b49691a4a98264a1a061a941a6b0b8a0a280a760a160a0b8b0a8a2b7a082a761a061a6b0b8a0a280a2b7a076a761a061a6b0a680a05171203120a5b7a18561859175a7b3a5b3a083b1532153b0728160812071203120a3b892b66185b953b85398539753b253b86081607160216021508120b375768380739563875386537653825342536352605275325032
private theorem box30493_3_gram100_checked : box30493_3_gram100.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram99_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram100_run (by decide +kernel)

private def box30493_3_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram99_right.bind (run row30493Orientation.signs 32 0x71b57195b19491747453438243b15410421074ba40ba91b6a07671b56185b194b953b072a761a061a0414031a680b480b86081607160a176a07676b56185b3759175a7b3a083b563b8539753b253b1538492b072428140514231a68043808160716021608120712031204210a3b8b375a0838073b5639563b8539853875386537653b2538253615321536352605275325032))).map Grid.toRows)
private def box30493_3_gram101_run0 : Option (Grid 12) := box30493_3_gram101_run0Rows.map Grid.ofRows
private theorem box30493_3_gram101_run0_eq : (box30493_3_gram99_right.bind (run row30493Orientation.signs 32 0x71b57195b19491747453438243b15410421074ba40ba91b6a07671b56185b194b953b072a761a061a0414031a680b480b86081607160a176a07676b56185b3759175a7b3a083b563b8539753b253b1538492b072428140514231a68043808160716021608120712031204210a3b8b375a0838073b5639563b8539853875386537653b2538253615321536352605275325032)) = box30493_3_gram101_run0 := by decide +kernel

private def box30493_3_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram101_run0.bind (run row30493Orientation.signs 32 0x71b57195b19491747453438243b15410421074ba40ba91b6a07671b56185b194b953b072a761a061a0414031a680b480b86081607160a176a07676b56185b3759175a7b3a083b563b8539753b253b1538492))).map Grid.toRows)
private def box30493_3_gram101_run32 : Option (Grid 12) := box30493_3_gram101_run32Rows.map Grid.ofRows
private theorem box30493_3_gram101_run32_eq : (box30493_3_gram101_run0.bind (run row30493Orientation.signs 32 0x71b57195b19491747453438243b15410421074ba40ba91b6a07671b56185b194b953b072a761a061a0414031a680b480b86081607160a176a07676b56185b3759175a7b3a083b563b8539753b253b1538492)) = box30493_3_gram101_run32 := by decide +kernel

private def box30493_3_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram101_run32.bind (run row30493Orientation.signs 9 0x71b57195b19491747453438243b154104210))).map Grid.toRows)
private def box30493_3_gram101_run64 : Option (Grid 12) := box30493_3_gram101_run64Rows.map Grid.ofRows
private theorem box30493_3_gram101_run64_eq : (box30493_3_gram101_run32.bind (run row30493Orientation.signs 9 0x71b57195b19491747453438243b154104210)) = box30493_3_gram101_run64 := by decide +kernel

private theorem box30493_3_gram101_run : box30493_3_gram99_right.bind (run row30493Orientation.signs 73 0x71b57195b19491747453438243b15410421074ba40ba91b6a07671b56185b194b953b072a761a061a0414031a680b480b86081607160a176a07676b56185b3759175a7b3a083b563b8539753b253b1538492b072428140514231a68043808160716021608120712031204210a3b8b375a0838073b5639563b8539853875386537653b2538253615321536352605275325032) = box30493_3_gram101_run64 :=
  run_from_eq row30493Orientation.signs 32 41 0x71b57195b19491747453438243b15410421074ba40ba91b6a07671b56185b194b953b072a761a061a0414031a680b480b86081607160a176a07676b56185b3759175a7b3a083b563b8539753b253b1538492b072428140514231a68043808160716021608120712031204210a3b8b375a0838073b5639563b8539853875386537653b2538253615321536352605275325032 box30493_3_gram101_run0_eq (run_from_eq row30493Orientation.signs 32 9 0x71b57195b19491747453438243b15410421074ba40ba91b6a07671b56185b194b953b072a761a061a0414031a680b480b86081607160a176a07676b56185b3759175a7b3a083b563b8539753b253b1538492 box30493_3_gram101_run32_eq (box30493_3_gram101_run64_eq))

def box30493_3_gram101 : Tree 12 := .close 73 0x71b57195b19491747453438243b15410421074ba40ba91b6a07671b56185b194b953b072a761a061a0414031a680b480b86081607160a176a07676b56185b3759175a7b3a083b563b8539753b253b1538492b072428140514231a68043808160716021608120712031204210a3b8b375a0838073b5639563b8539853875386537653b2538253615321536352605275325032
private theorem box30493_3_gram101_checked : box30493_3_gram101.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram99_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram101_run (by decide +kernel)

def box30493_3_gram99 : Tree 12 := .split 19 0x849242102153b07240313120a3b8b853405121608720b375b253825360529832753270325032 3 5 (-52160270458443) box30493_3_gram100 box30493_3_gram101
private theorem box30493_3_gram99_checked : box30493_3_gram99.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram98_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram99_run box30493_3_gram99_left_eq box30493_3_gram99_right_eq box30493_3_gram100_checked box30493_3_gram101_checked

private def box30493_3_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram98_right.bind (run row30493Orientation.signs 12 0x8492403131208732405121608720b0726052983270325032))).map Grid.toRows)
private def box30493_3_gram102_run0 : Option (Grid 12) := box30493_3_gram102_run0Rows.map Grid.ofRows
private theorem box30493_3_gram102_run0_eq : (box30493_3_gram98_right.bind (run row30493Orientation.signs 12 0x8492403131208732405121608720b0726052983270325032)) = box30493_3_gram102_run0 := by decide +kernel

private theorem box30493_3_gram102_run : box30493_3_gram98_right.bind (run row30493Orientation.signs 12 0x8492403131208732405121608720b0726052983270325032) = box30493_3_gram102_run0 :=
  box30493_3_gram102_run0_eq

private def box30493_3_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram102_run0 0 0 3 5 (-52160270458443) false).map Grid.toRows)
private def box30493_3_gram102_left : Option (Grid 12) := box30493_3_gram102_leftRows.map Grid.ofRows
private theorem box30493_3_gram102_left_eq : splitChild? row30493Orientation.signs box30493_3_gram102_run0 0 0 3 5 (-52160270458443) false = box30493_3_gram102_left := by decide +kernel

private def box30493_3_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram102_run0 0 0 3 5 (-52160270458443) true).map Grid.toRows)
private def box30493_3_gram102_right : Option (Grid 12) := box30493_3_gram102_rightRows.map Grid.ofRows
private theorem box30493_3_gram102_right_eq : splitChild? row30493Orientation.signs box30493_3_gram102_run0 0 0 3 5 (-52160270458443) true = box30493_3_gram102_right := by decide +kernel

private def box30493_3_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram102_left.bind (run row30493Orientation.signs 32 0x2180217081baa1b771b5b1a4b48084bab0a8a087a076b153a761a061a6b0a680b48071203120a1856185a7b3a5b3a083715321538492b072a04140318160812031204210a3b8a185a5b3b853b253615321536052403181603120a3b8b375b075768380735073b85387538653765382534253215363527532))).map Grid.toRows)
private def box30493_3_gram103_run0 : Option (Grid 12) := box30493_3_gram103_run0Rows.map Grid.ofRows
private theorem box30493_3_gram103_run0_eq : (box30493_3_gram102_left.bind (run row30493Orientation.signs 32 0x2180217081baa1b771b5b1a4b48084bab0a8a087a076b153a761a061a6b0a680b48071203120a1856185a7b3a5b3a083715321538492b072a04140318160812031204210a3b8a185a5b3b853b253615321536052403181603120a3b8b375b075768380735073b85387538653765382534253215363527532)) = box30493_3_gram103_run0 := by decide +kernel

private def box30493_3_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram103_run0.bind (run row30493Orientation.signs 28 0x2180217081baa1b771b5b1a4b48084bab0a8a087a076b153a761a061a6b0a680b48071203120a1856185a7b3a5b3a083715321538492b072))).map Grid.toRows)
private def box30493_3_gram103_run32 : Option (Grid 12) := box30493_3_gram103_run32Rows.map Grid.ofRows
private theorem box30493_3_gram103_run32_eq : (box30493_3_gram103_run0.bind (run row30493Orientation.signs 28 0x2180217081baa1b771b5b1a4b48084bab0a8a087a076b153a761a061a6b0a680b48071203120a1856185a7b3a5b3a083715321538492b072)) = box30493_3_gram103_run32 := by decide +kernel

private theorem box30493_3_gram103_run : box30493_3_gram102_left.bind (run row30493Orientation.signs 60 0x2180217081baa1b771b5b1a4b48084bab0a8a087a076b153a761a061a6b0a680b48071203120a1856185a7b3a5b3a083715321538492b072a04140318160812031204210a3b8a185a5b3b853b253615321536052403181603120a3b8b375b075768380735073b85387538653765382534253215363527532) = box30493_3_gram103_run32 :=
  run_from_eq row30493Orientation.signs 32 28 0x2180217081baa1b771b5b1a4b48084bab0a8a087a076b153a761a061a6b0a680b48071203120a1856185a7b3a5b3a083715321538492b072a04140318160812031204210a3b8a185a5b3b853b253615321536052403181603120a3b8b375b075768380735073b85387538653765382534253215363527532 box30493_3_gram103_run0_eq (box30493_3_gram103_run32_eq)

def box30493_3_gram103 : Tree 12 := .close 60 0x2180217081baa1b771b5b1a4b48084bab0a8a087a076b153a761a061a6b0a680b48071203120a1856185a7b3a5b3a083715321538492b072a04140318160812031204210a3b8a185a5b3b853b253615321536052403181603120a3b8b375b075768380735073b85387538653765382534253215363527532
private theorem box30493_3_gram103_checked : box30493_3_gram103.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram102_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram103_run (by decide +kernel)

private def box30493_3_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram102_right.bind (run row30493Orientation.signs 32 0x2170213071b531b5b1a4a1b3b153b480a3b8a185a5b3b8538492b072428140518160812071204210a3b8b3758073b85387538653b2538253425361532153635275325032))).map Grid.toRows)
private def box30493_3_gram104_run0 : Option (Grid 12) := box30493_3_gram104_run0Rows.map Grid.ofRows
private theorem box30493_3_gram104_run0_eq : (box30493_3_gram102_right.bind (run row30493Orientation.signs 32 0x2170213071b531b5b1a4a1b3b153b480a3b8a185a5b3b8538492b072428140518160812071204210a3b8b3758073b85387538653b2538253425361532153635275325032)) = box30493_3_gram104_run0 := by decide +kernel

private def box30493_3_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram104_run0.bind (run row30493Orientation.signs 2 0x21702130))).map Grid.toRows)
private def box30493_3_gram104_run32 : Option (Grid 12) := box30493_3_gram104_run32Rows.map Grid.ofRows
private theorem box30493_3_gram104_run32_eq : (box30493_3_gram104_run0.bind (run row30493Orientation.signs 2 0x21702130)) = box30493_3_gram104_run32 := by decide +kernel

private theorem box30493_3_gram104_run : box30493_3_gram102_right.bind (run row30493Orientation.signs 34 0x2170213071b531b5b1a4a1b3b153b480a3b8a185a5b3b8538492b072428140518160812071204210a3b8b3758073b85387538653b2538253425361532153635275325032) = box30493_3_gram104_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x2170213071b531b5b1a4a1b3b153b480a3b8a185a5b3b8538492b072428140518160812071204210a3b8b3758073b85387538653b2538253425361532153635275325032 box30493_3_gram104_run0_eq (box30493_3_gram104_run32_eq)

def box30493_3_gram104 : Tree 12 := .close 34 0x2170213071b531b5b1a4a1b3b153b480a3b8a185a5b3b8538492b072428140518160812071204210a3b8b3758073b85387538653b2538253425361532153635275325032
private theorem box30493_3_gram104_checked : box30493_3_gram104.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram102_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram104_run (by decide +kernel)

def box30493_3_gram102 : Tree 12 := .split 12 0x8492403131208732405121608720b0726052983270325032 3 5 (-52160270458443) box30493_3_gram103 box30493_3_gram104
private theorem box30493_3_gram102_checked : box30493_3_gram102.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram98_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram102_run box30493_3_gram102_left_eq box30493_3_gram102_right_eq box30493_3_gram103_checked box30493_3_gram104_checked

def box30493_3_gram98 : Tree 12 := .split 1 0x4253 2 3 (99269610860842) box30493_3_gram99 box30493_3_gram102
private theorem box30493_3_gram98_checked : box30493_3_gram98.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram97_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram98_run box30493_3_gram98_left_eq box30493_3_gram98_right_eq box30493_3_gram99_checked box30493_3_gram102_checked

private def box30493_3_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram97_right.bind (run row30493Orientation.signs 29 0x826586b080738732826586b080732160872082656052405186b050b38073b072a3b887b3b3759563b853985387538653b2536352605275325032))).map Grid.toRows)
private def box30493_3_gram105_run0 : Option (Grid 12) := box30493_3_gram105_run0Rows.map Grid.ofRows
private theorem box30493_3_gram105_run0_eq : (box30493_3_gram97_right.bind (run row30493Orientation.signs 29 0x826586b080738732826586b080732160872082656052405186b050b38073b072a3b887b3b3759563b853985387538653b2536352605275325032)) = box30493_3_gram105_run0 := by decide +kernel

private theorem box30493_3_gram105_run : box30493_3_gram97_right.bind (run row30493Orientation.signs 29 0x826586b080738732826586b080732160872082656052405186b050b38073b072a3b887b3b3759563b853985387538653b2536352605275325032) = box30493_3_gram105_run0 :=
  box30493_3_gram105_run0_eq

private def box30493_3_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram105_run0 0 0 2 3 (99269610860842) false).map Grid.toRows)
private def box30493_3_gram105_left : Option (Grid 12) := box30493_3_gram105_leftRows.map Grid.ofRows
private theorem box30493_3_gram105_left_eq : splitChild? row30493Orientation.signs box30493_3_gram105_run0 0 0 2 3 (99269610860842) false = box30493_3_gram105_left := by decide +kernel

private def box30493_3_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram105_run0 0 0 2 3 (99269610860842) true).map Grid.toRows)
private def box30493_3_gram105_right : Option (Grid 12) := box30493_3_gram105_rightRows.map Grid.ofRows
private theorem box30493_3_gram105_right_eq : splitChild? row30493Orientation.signs box30493_3_gram105_run0 0 0 2 3 (99269610860842) true = box30493_3_gram105_right := by decide +kernel

private def box30493_3_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram105_left.bind (run row30493Orientation.signs 32 0x319631b56175b1949174b95397537453438243b1428154717160213081205410421074ba40baa07671b531b5618591758265b1a421539532b481a761a061a05186b031b0a680816071608120a5b7a1b792b6a17676b571b56185b194a083b953b853b15321538492b0729532a76186b0a680b4808160716031204210a3b892b66185b37591758265a7b3a083b563b953b85397538653b2538492b0729532405186b0816071602160215076208120421092b663b5b3758073b563b9537653b2532153b07263526052873295327532703250323120))).map Grid.toRows)
private def box30493_3_gram106_run0 : Option (Grid 12) := box30493_3_gram106_run0Rows.map Grid.ofRows
private theorem box30493_3_gram106_run0_eq : (box30493_3_gram105_left.bind (run row30493Orientation.signs 32 0x319631b56175b1949174b95397537453438243b1428154717160213081205410421074ba40baa07671b531b5618591758265b1a421539532b481a761a061a05186b031b0a680816071608120a5b7a1b792b6a17676b571b56185b194a083b953b853b15321538492b0729532a76186b0a680b4808160716031204210a3b892b66185b37591758265a7b3a083b563b953b85397538653b2538492b0729532405186b0816071602160215076208120421092b663b5b3758073b563b9537653b2532153b07263526052873295327532703250323120)) = box30493_3_gram106_run0 := by decide +kernel

private def box30493_3_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram106_run0.bind (run row30493Orientation.signs 32 0x319631b56175b1949174b95397537453438243b1428154717160213081205410421074ba40baa07671b531b5618591758265b1a421539532b481a761a061a05186b031b0a680816071608120a5b7a1b792b6a17676b571b56185b194a083b953b853b15321538492b0729532a76186b0a680b4808160716031204210a3b892b66185b37591758265a7b3a083b563b953b8539753))).map Grid.toRows)
private def box30493_3_gram106_run32 : Option (Grid 12) := box30493_3_gram106_run32Rows.map Grid.ofRows
private theorem box30493_3_gram106_run32_eq : (box30493_3_gram106_run0.bind (run row30493Orientation.signs 32 0x319631b56175b1949174b95397537453438243b1428154717160213081205410421074ba40baa07671b531b5618591758265b1a421539532b481a761a061a05186b031b0a680816071608120a5b7a1b792b6a17676b571b56185b194a083b953b853b15321538492b0729532a76186b0a680b4808160716031204210a3b892b66185b37591758265a7b3a083b563b953b8539753)) = box30493_3_gram106_run32 := by decide +kernel

private def box30493_3_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram106_run32.bind (run row30493Orientation.signs 32 0x319631b56175b1949174b95397537453438243b1428154717160213081205410421074ba40baa07671b531b5618591758265b1a421539532b481a761a061a05186b031b0a680816071608120a5b7a1b792b6a176))).map Grid.toRows)
private def box30493_3_gram106_run64 : Option (Grid 12) := box30493_3_gram106_run64Rows.map Grid.ofRows
private theorem box30493_3_gram106_run64_eq : (box30493_3_gram106_run32.bind (run row30493Orientation.signs 32 0x319631b56175b1949174b95397537453438243b1428154717160213081205410421074ba40baa07671b531b5618591758265b1a421539532b481a761a061a05186b031b0a680816071608120a5b7a1b792b6a176)) = box30493_3_gram106_run64 := by decide +kernel

private def box30493_3_gram106_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram106_run64.bind (run row30493Orientation.signs 10 0x319631b56175b1949174b95397537453438243b1))).map Grid.toRows)
private def box30493_3_gram106_run96 : Option (Grid 12) := box30493_3_gram106_run96Rows.map Grid.ofRows
private theorem box30493_3_gram106_run96_eq : (box30493_3_gram106_run64.bind (run row30493Orientation.signs 10 0x319631b56175b1949174b95397537453438243b1)) = box30493_3_gram106_run96 := by decide +kernel

private theorem box30493_3_gram106_run : box30493_3_gram105_left.bind (run row30493Orientation.signs 106 0x319631b56175b1949174b95397537453438243b1428154717160213081205410421074ba40baa07671b531b5618591758265b1a421539532b481a761a061a05186b031b0a680816071608120a5b7a1b792b6a17676b571b56185b194a083b953b853b15321538492b0729532a76186b0a680b4808160716031204210a3b892b66185b37591758265a7b3a083b563b953b85397538653b2538492b0729532405186b0816071602160215076208120421092b663b5b3758073b563b9537653b2532153b07263526052873295327532703250323120) = box30493_3_gram106_run96 :=
  run_from_eq row30493Orientation.signs 32 74 0x319631b56175b1949174b95397537453438243b1428154717160213081205410421074ba40baa07671b531b5618591758265b1a421539532b481a761a061a05186b031b0a680816071608120a5b7a1b792b6a17676b571b56185b194a083b953b853b15321538492b0729532a76186b0a680b4808160716031204210a3b892b66185b37591758265a7b3a083b563b953b85397538653b2538492b0729532405186b0816071602160215076208120421092b663b5b3758073b563b9537653b2532153b07263526052873295327532703250323120 box30493_3_gram106_run0_eq (run_from_eq row30493Orientation.signs 32 42 0x319631b56175b1949174b95397537453438243b1428154717160213081205410421074ba40baa07671b531b5618591758265b1a421539532b481a761a061a05186b031b0a680816071608120a5b7a1b792b6a17676b571b56185b194a083b953b853b15321538492b0729532a76186b0a680b4808160716031204210a3b892b66185b37591758265a7b3a083b563b953b8539753 box30493_3_gram106_run32_eq (run_from_eq row30493Orientation.signs 32 10 0x319631b56175b1949174b95397537453438243b1428154717160213081205410421074ba40baa07671b531b5618591758265b1a421539532b481a761a061a05186b031b0a680816071608120a5b7a1b792b6a176 box30493_3_gram106_run64_eq (box30493_3_gram106_run96_eq)))

def box30493_3_gram106 : Tree 12 := .close 106 0x319631b56175b1949174b95397537453438243b1428154717160213081205410421074ba40baa07671b531b5618591758265b1a421539532b481a761a061a05186b031b0a680816071608120a5b7a1b792b6a17676b571b56185b194a083b953b853b15321538492b0729532a76186b0a680b4808160716031204210a3b892b66185b37591758265a7b3a083b563b953b85397538653b2538492b0729532405186b0816071602160215076208120421092b663b5b3758073b563b9537653b2532153b07263526052873295327532703250323120
private theorem box30493_3_gram106_checked : box30493_3_gram106.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram105_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram106_run (by decide +kernel)

private def box30493_3_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram105_right.bind (run row30493Orientation.signs 32 0x321021b771b531b5b1a4b43131b04380716040b8a1b771b531b56185b375b1a4b563b1538492b072b480816031204210a17661858265a7b3b853b2538492b0726052405186b0a680816071602160421076b5b375a08380735073b56386537653b25342532153b0726352605287327532703250323120))).map Grid.toRows)
private def box30493_3_gram107_run0 : Option (Grid 12) := box30493_3_gram107_run0Rows.map Grid.ofRows
private theorem box30493_3_gram107_run0_eq : (box30493_3_gram105_right.bind (run row30493Orientation.signs 32 0x321021b771b531b5b1a4b43131b04380716040b8a1b771b531b56185b375b1a4b563b1538492b072b480816031204210a17661858265a7b3b853b2538492b0726052405186b0a680816071602160421076b5b375a08380735073b56386537653b25342532153b0726352605287327532703250323120)) = box30493_3_gram107_run0 := by decide +kernel

private def box30493_3_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram107_run0.bind (run row30493Orientation.signs 27 0x321021b771b531b5b1a4b43131b04380716040b8a1b771b531b56185b375b1a4b563b1538492b072b480816031204210a17661858265))).map Grid.toRows)
private def box30493_3_gram107_run32 : Option (Grid 12) := box30493_3_gram107_run32Rows.map Grid.ofRows
private theorem box30493_3_gram107_run32_eq : (box30493_3_gram107_run0.bind (run row30493Orientation.signs 27 0x321021b771b531b5b1a4b43131b04380716040b8a1b771b531b56185b375b1a4b563b1538492b072b480816031204210a17661858265)) = box30493_3_gram107_run32 := by decide +kernel

private theorem box30493_3_gram107_run : box30493_3_gram105_right.bind (run row30493Orientation.signs 59 0x321021b771b531b5b1a4b43131b04380716040b8a1b771b531b56185b375b1a4b563b1538492b072b480816031204210a17661858265a7b3b853b2538492b0726052405186b0a680816071602160421076b5b375a08380735073b56386537653b25342532153b0726352605287327532703250323120) = box30493_3_gram107_run32 :=
  run_from_eq row30493Orientation.signs 32 27 0x321021b771b531b5b1a4b43131b04380716040b8a1b771b531b56185b375b1a4b563b1538492b072b480816031204210a17661858265a7b3b853b2538492b0726052405186b0a680816071602160421076b5b375a08380735073b56386537653b25342532153b0726352605287327532703250323120 box30493_3_gram107_run0_eq (box30493_3_gram107_run32_eq)

def box30493_3_gram107 : Tree 12 := .close 59 0x321021b771b531b5b1a4b43131b04380716040b8a1b771b531b56185b375b1a4b563b1538492b072b480816031204210a17661858265a7b3b853b2538492b0726052405186b0a680816071602160421076b5b375a08380735073b56386537653b25342532153b0726352605287327532703250323120
private theorem box30493_3_gram107_checked : box30493_3_gram107.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram105_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram107_run (by decide +kernel)

def box30493_3_gram105 : Tree 12 := .split 29 0x826586b080738732826586b080732160872082656052405186b050b38073b072a3b887b3b3759563b853985387538653b2536352605275325032 2 3 (99269610860842) box30493_3_gram106 box30493_3_gram107
private theorem box30493_3_gram105_checked : box30493_3_gram105.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram97_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram105_run box30493_3_gram105_left_eq box30493_3_gram105_right_eq box30493_3_gram106_checked box30493_3_gram107_checked

def box30493_3_gram97 : Tree 12 := .split 1 0x7032 3 5 (-40382935357843) box30493_3_gram98 box30493_3_gram105
theorem box30493_3_gram97_checked : box30493_3_gram97.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram87_right = true :=
  Tree.checkToFrom_split_eq box30493_3_gram97_run box30493_3_gram97_left_eq box30493_3_gram97_right_eq box30493_3_gram98_checked box30493_3_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
