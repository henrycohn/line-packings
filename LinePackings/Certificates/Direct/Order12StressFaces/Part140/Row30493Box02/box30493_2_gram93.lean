module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.Bounds

/-! # Gram checks for row 30493 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_2_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram85_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_2_gram93_run0 : Option (Grid 12) := box30493_2_gram93_run0Rows.map Grid.ofRows
private theorem box30493_2_gram93_run0_eq : (box30493_2_gram85_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_2_gram93_run0 := by decide +kernel

private theorem box30493_2_gram93_run : box30493_2_gram85_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_2_gram93_run0 :=
  box30493_2_gram93_run0_eq

private def box30493_2_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram93_run0 0 0 3 5 (-39396362540815) false).map Grid.toRows)
private def box30493_2_gram93_left : Option (Grid 12) := box30493_2_gram93_leftRows.map Grid.ofRows
private theorem box30493_2_gram93_left_eq : splitChild? row30493Orientation.signs box30493_2_gram93_run0 0 0 3 5 (-39396362540815) false = box30493_2_gram93_left := by decide +kernel

private def box30493_2_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram93_run0 0 0 3 5 (-39396362540815) true).map Grid.toRows)
private def box30493_2_gram93_right : Option (Grid 12) := box30493_2_gram93_rightRows.map Grid.ofRows
private theorem box30493_2_gram93_right_eq : splitChild? row30493Orientation.signs box30493_2_gram93_run0 0 0 3 5 (-39396362540815) true = box30493_2_gram93_right := by decide +kernel

private def box30493_2_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram93_left.bind (run row30493Orientation.signs 1 0x8720))).map Grid.toRows)
private def box30493_2_gram94_run0 : Option (Grid 12) := box30493_2_gram94_run0Rows.map Grid.ofRows
private theorem box30493_2_gram94_run0_eq : (box30493_2_gram93_left.bind (run row30493Orientation.signs 1 0x8720)) = box30493_2_gram94_run0 := by decide +kernel

private theorem box30493_2_gram94_run : box30493_2_gram93_left.bind (run row30493Orientation.signs 1 0x8720) = box30493_2_gram94_run0 :=
  box30493_2_gram94_run0_eq

private def box30493_2_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram94_run0 0 0 2 3 (98503444083134) false).map Grid.toRows)
private def box30493_2_gram94_left : Option (Grid 12) := box30493_2_gram94_leftRows.map Grid.ofRows
private theorem box30493_2_gram94_left_eq : splitChild? row30493Orientation.signs box30493_2_gram94_run0 0 0 2 3 (98503444083134) false = box30493_2_gram94_left := by decide +kernel

private def box30493_2_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram94_run0 0 0 2 3 (98503444083134) true).map Grid.toRows)
private def box30493_2_gram94_right : Option (Grid 12) := box30493_2_gram94_rightRows.map Grid.ofRows
private theorem box30493_2_gram94_right_eq : splitChild? row30493Orientation.signs box30493_2_gram94_run0 0 0 2 3 (98503444083134) true = box30493_2_gram94_right := by decide +kernel

private def box30493_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram94_left.bind (run row30493Orientation.signs 25 0x8492421040313120a7b321533120a3b84051b86081602160b3758073956386538253b0726352605298328732753270325032))).map Grid.toRows)
private def box30493_2_gram95_run0 : Option (Grid 12) := box30493_2_gram95_run0Rows.map Grid.ofRows
private theorem box30493_2_gram95_run0_eq : (box30493_2_gram94_left.bind (run row30493Orientation.signs 25 0x8492421040313120a7b321533120a3b84051b86081602160b3758073956386538253b0726352605298328732753270325032)) = box30493_2_gram95_run0 := by decide +kernel

private theorem box30493_2_gram95_run : box30493_2_gram94_left.bind (run row30493Orientation.signs 25 0x8492421040313120a7b321533120a3b84051b86081602160b3758073956386538253b0726352605298328732753270325032) = box30493_2_gram95_run0 :=
  box30493_2_gram95_run0_eq

private def box30493_2_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram95_run0 0 0 3 5 (-51217778849279) false).map Grid.toRows)
private def box30493_2_gram95_left : Option (Grid 12) := box30493_2_gram95_leftRows.map Grid.ofRows
private theorem box30493_2_gram95_left_eq : splitChild? row30493Orientation.signs box30493_2_gram95_run0 0 0 3 5 (-51217778849279) false = box30493_2_gram95_left := by decide +kernel

private def box30493_2_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram95_run0 0 0 3 5 (-51217778849279) true).map Grid.toRows)
private def box30493_2_gram95_right : Option (Grid 12) := box30493_2_gram95_rightRows.map Grid.ofRows
private theorem box30493_2_gram95_right_eq : splitChild? row30493Orientation.signs box30493_2_gram95_run0 0 0 3 5 (-51217778849279) true = box30493_2_gram95_right := by decide +kernel

private def box30493_2_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram95_left.bind (run row30493Orientation.signs 32 0x861081baa1b771b56185b194a194a982b480a2808160b0a8a2b7a07691a48492a761a061a941a6b071204210a076a1856185a5b3a083b1532153b072a0514031a680816081203120a3b8a5b792b6a18561859175a7b3a5b3a083b953b85398539753b25381607160216021508120a3b876b56185b375768380739563b853875386538253425381536352605275325032))).map Grid.toRows)
private def box30493_2_gram96_run0 : Option (Grid 12) := box30493_2_gram96_run0Rows.map Grid.ofRows
private theorem box30493_2_gram96_run0_eq : (box30493_2_gram95_left.bind (run row30493Orientation.signs 32 0x861081baa1b771b56185b194a194a982b480a2808160b0a8a2b7a07691a48492a761a061a941a6b071204210a076a1856185a5b3a083b1532153b072a0514031a680816081203120a3b8a5b792b6a18561859175a7b3a5b3a083b953b85398539753b25381607160216021508120a3b876b56185b375768380739563b853875386538253425381536352605275325032)) = box30493_2_gram96_run0 := by decide +kernel

private def box30493_2_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram96_run0.bind (run row30493Orientation.signs 32 0x861081baa1b771b56185b194a194a982b480a2808160b0a8a2b7a07691a48492a761a061a941a6b071204210a076a1856185a5b3a083b1532153b072a0514031a680816081203120a3b8a5b792b6a185))).map Grid.toRows)
private def box30493_2_gram96_run32 : Option (Grid 12) := box30493_2_gram96_run32Rows.map Grid.ofRows
private theorem box30493_2_gram96_run32_eq : (box30493_2_gram96_run0.bind (run row30493Orientation.signs 32 0x861081baa1b771b56185b194a194a982b480a2808160b0a8a2b7a07691a48492a761a061a941a6b071204210a076a1856185a5b3a083b1532153b072a0514031a680816081203120a3b8a5b792b6a185)) = box30493_2_gram96_run32 := by decide +kernel

private def box30493_2_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram96_run32.bind (run row30493Orientation.signs 8 0x861081baa1b771b56185b194a194a982))).map Grid.toRows)
private def box30493_2_gram96_run64 : Option (Grid 12) := box30493_2_gram96_run64Rows.map Grid.ofRows
private theorem box30493_2_gram96_run64_eq : (box30493_2_gram96_run32.bind (run row30493Orientation.signs 8 0x861081baa1b771b56185b194a194a982)) = box30493_2_gram96_run64 := by decide +kernel

private theorem box30493_2_gram96_run : box30493_2_gram95_left.bind (run row30493Orientation.signs 72 0x861081baa1b771b56185b194a194a982b480a2808160b0a8a2b7a07691a48492a761a061a941a6b071204210a076a1856185a5b3a083b1532153b072a0514031a680816081203120a3b8a5b792b6a18561859175a7b3a5b3a083b953b85398539753b25381607160216021508120a3b876b56185b375768380739563b853875386538253425381536352605275325032) = box30493_2_gram96_run64 :=
  run_from_eq row30493Orientation.signs 32 40 0x861081baa1b771b56185b194a194a982b480a2808160b0a8a2b7a07691a48492a761a061a941a6b071204210a076a1856185a5b3a083b1532153b072a0514031a680816081203120a3b8a5b792b6a18561859175a7b3a5b3a083b953b85398539753b25381607160216021508120a3b876b56185b375768380739563b853875386538253425381536352605275325032 box30493_2_gram96_run0_eq (run_from_eq row30493Orientation.signs 32 8 0x861081baa1b771b56185b194a194a982b480a2808160b0a8a2b7a07691a48492a761a061a941a6b071204210a076a1856185a5b3a083b1532153b072a0514031a680816081203120a3b8a5b792b6a185 box30493_2_gram96_run32_eq (box30493_2_gram96_run64_eq))

def box30493_2_gram96 : Tree 12 := .close 72 0x861081baa1b771b56185b194a194a982b480a2808160b0a8a2b7a07691a48492a761a061a941a6b071204210a076a1856185a5b3a083b1532153b072a0514031a680816081203120a3b8a5b792b6a18561859175a7b3a5b3a083b953b85398539753b25381607160216021508120a3b876b56185b375768380739563b853875386538253425381536352605275325032
private theorem box30493_2_gram96_checked : box30493_2_gram96.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram95_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram96_run (by decide +kernel)

private def box30493_2_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram95_right.bind (run row30493Orientation.signs 32 0x907390434382905243b1974174507430713031205410421074ba40ba21b791b6a07676b571b531b56185b194b953b1532153a761a061a041a680b4804380b860816071603120a176a0766185b3759175a083b563b85397538492b0724281a761405142314031a68043808160716021608120712031204210a3b892b676b56185b3758265a0838073b5639563b953b8539853875386537653b2534253215363526052953275325032))).map Grid.toRows)
private def box30493_2_gram97_run0 : Option (Grid 12) := box30493_2_gram97_run0Rows.map Grid.ofRows
private theorem box30493_2_gram97_run0_eq : (box30493_2_gram95_right.bind (run row30493Orientation.signs 32 0x907390434382905243b1974174507430713031205410421074ba40ba21b791b6a07676b571b531b56185b194b953b1532153a761a061a041a680b4804380b860816071603120a176a0766185b3759175a083b563b85397538492b0724281a761405142314031a68043808160716021608120712031204210a3b892b676b56185b3758265a0838073b5639563b953b8539853875386537653b2534253215363526052953275325032)) = box30493_2_gram97_run0 := by decide +kernel

private def box30493_2_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram97_run0.bind (run row30493Orientation.signs 32 0x907390434382905243b1974174507430713031205410421074ba40ba21b791b6a07676b571b531b56185b194b953b1532153a761a061a041a680b4804380b860816071603120a176a0766185b3759175a083b563b85397538492b0724281a761405142314031a680))).map Grid.toRows)
private def box30493_2_gram97_run32 : Option (Grid 12) := box30493_2_gram97_run32Rows.map Grid.ofRows
private theorem box30493_2_gram97_run32_eq : (box30493_2_gram97_run0.bind (run row30493Orientation.signs 32 0x907390434382905243b1974174507430713031205410421074ba40ba21b791b6a07676b571b531b56185b194b953b1532153a761a061a041a680b4804380b860816071603120a176a0766185b3759175a083b563b85397538492b0724281a761405142314031a680)) = box30493_2_gram97_run32 := by decide +kernel

private def box30493_2_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram97_run32.bind (run row30493Orientation.signs 20 0x907390434382905243b1974174507430713031205410421074ba40ba21b791b6a07676b571b531b5))).map Grid.toRows)
private def box30493_2_gram97_run64 : Option (Grid 12) := box30493_2_gram97_run64Rows.map Grid.ofRows
private theorem box30493_2_gram97_run64_eq : (box30493_2_gram97_run32.bind (run row30493Orientation.signs 20 0x907390434382905243b1974174507430713031205410421074ba40ba21b791b6a07676b571b531b5)) = box30493_2_gram97_run64 := by decide +kernel

private theorem box30493_2_gram97_run : box30493_2_gram95_right.bind (run row30493Orientation.signs 84 0x907390434382905243b1974174507430713031205410421074ba40ba21b791b6a07676b571b531b56185b194b953b1532153a761a061a041a680b4804380b860816071603120a176a0766185b3759175a083b563b85397538492b0724281a761405142314031a68043808160716021608120712031204210a3b892b676b56185b3758265a0838073b5639563b953b8539853875386537653b2534253215363526052953275325032) = box30493_2_gram97_run64 :=
  run_from_eq row30493Orientation.signs 32 52 0x907390434382905243b1974174507430713031205410421074ba40ba21b791b6a07676b571b531b56185b194b953b1532153a761a061a041a680b4804380b860816071603120a176a0766185b3759175a083b563b85397538492b0724281a761405142314031a68043808160716021608120712031204210a3b892b676b56185b3758265a0838073b5639563b953b8539853875386537653b2534253215363526052953275325032 box30493_2_gram97_run0_eq (run_from_eq row30493Orientation.signs 32 20 0x907390434382905243b1974174507430713031205410421074ba40ba21b791b6a07676b571b531b56185b194b953b1532153a761a061a041a680b4804380b860816071603120a176a0766185b3759175a083b563b85397538492b0724281a761405142314031a680 box30493_2_gram97_run32_eq (box30493_2_gram97_run64_eq))

def box30493_2_gram97 : Tree 12 := .close 84 0x907390434382905243b1974174507430713031205410421074ba40ba21b791b6a07676b571b531b56185b194b953b1532153a761a061a041a680b4804380b860816071603120a176a0766185b3759175a083b563b85397538492b0724281a761405142314031a68043808160716021608120712031204210a3b892b676b56185b3758265a0838073b5639563b953b8539853875386537653b2534253215363526052953275325032
private theorem box30493_2_gram97_checked : box30493_2_gram97.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram95_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram97_run (by decide +kernel)

def box30493_2_gram95 : Tree 12 := .split 25 0x8492421040313120a7b321533120a3b84051b86081602160b3758073956386538253b0726352605298328732753270325032 3 5 (-51217778849279) box30493_2_gram96 box30493_2_gram97
private theorem box30493_2_gram95_checked : box30493_2_gram95.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram94_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram95_run box30493_2_gram95_left_eq box30493_2_gram95_right_eq box30493_2_gram96_checked box30493_2_gram97_checked

private def box30493_2_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram94_right.bind (run row30493Orientation.signs 12 0x40313120a7b380732153b07298324051b375753270325032))).map Grid.toRows)
private def box30493_2_gram98_run0 : Option (Grid 12) := box30493_2_gram98_run0Rows.map Grid.ofRows
private theorem box30493_2_gram98_run0_eq : (box30493_2_gram94_right.bind (run row30493Orientation.signs 12 0x40313120a7b380732153b07298324051b375753270325032)) = box30493_2_gram98_run0 := by decide +kernel

private theorem box30493_2_gram98_run : box30493_2_gram94_right.bind (run row30493Orientation.signs 12 0x40313120a7b380732153b07298324051b375753270325032) = box30493_2_gram98_run0 :=
  box30493_2_gram98_run0_eq

private def box30493_2_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram98_run0 0 0 3 5 (-51217778849279) false).map Grid.toRows)
private def box30493_2_gram98_left : Option (Grid 12) := box30493_2_gram98_leftRows.map Grid.ofRows
private theorem box30493_2_gram98_left_eq : splitChild? row30493Orientation.signs box30493_2_gram98_run0 0 0 3 5 (-51217778849279) false = box30493_2_gram98_left := by decide +kernel

private def box30493_2_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram98_run0 0 0 3 5 (-51217778849279) true).map Grid.toRows)
private def box30493_2_gram98_right : Option (Grid 12) := box30493_2_gram98_rightRows.map Grid.ofRows
private theorem box30493_2_gram98_right_eq : splitChild? row30493Orientation.signs box30493_2_gram98_run0 0 0 3 5 (-51217778849279) true = box30493_2_gram98_right := by decide +kernel

private def box30493_2_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram98_left.bind (run row30493Orientation.signs 32 0x618081baa1b771b5b1a4b153a761b480812071203120a1856185a6b3a5b38492a680816021604210a3b8a083b8532153b072605240313120a3b8b375b07580735073b853875386537653b253825342532153635275328720))).map Grid.toRows)
private def box30493_2_gram99_run0 : Option (Grid 12) := box30493_2_gram99_run0Rows.map Grid.ofRows
private theorem box30493_2_gram99_run0_eq : (box30493_2_gram98_left.bind (run row30493Orientation.signs 32 0x618081baa1b771b5b1a4b153a761b480812071203120a1856185a6b3a5b38492a680816021604210a3b8a083b8532153b072605240313120a3b8b375b07580735073b853875386537653b253825342532153635275328720)) = box30493_2_gram99_run0 := by decide +kernel

private def box30493_2_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram99_run0.bind (run row30493Orientation.signs 12 0x618081baa1b771b5b1a4b153a761b480812071203120a185))).map Grid.toRows)
private def box30493_2_gram99_run32 : Option (Grid 12) := box30493_2_gram99_run32Rows.map Grid.ofRows
private theorem box30493_2_gram99_run32_eq : (box30493_2_gram99_run0.bind (run row30493Orientation.signs 12 0x618081baa1b771b5b1a4b153a761b480812071203120a185)) = box30493_2_gram99_run32 := by decide +kernel

private theorem box30493_2_gram99_run : box30493_2_gram98_left.bind (run row30493Orientation.signs 44 0x618081baa1b771b5b1a4b153a761b480812071203120a1856185a6b3a5b38492a680816021604210a3b8a083b8532153b072605240313120a3b8b375b07580735073b853875386537653b253825342532153635275328720) = box30493_2_gram99_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0x618081baa1b771b5b1a4b153a761b480812071203120a1856185a6b3a5b38492a680816021604210a3b8a083b8532153b072605240313120a3b8b375b07580735073b853875386537653b253825342532153635275328720 box30493_2_gram99_run0_eq (box30493_2_gram99_run32_eq)

def box30493_2_gram99 : Tree 12 := .close 44 0x618081baa1b771b5b1a4b153a761b480812071203120a1856185a6b3a5b38492a680816021604210a3b8a083b8532153b072605240313120a3b8b375b07580735073b853875386537653b253825342532153635275328720
private theorem box30493_2_gram99_checked : box30493_2_gram99.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram98_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram99_run (by decide +kernel)

private def box30493_2_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram98_right.bind (run row30493Orientation.signs 32 0x41baa1b771b5b1a4a1b3b153a761a680b48071603120a1856185b375a5b3a0838492b072605240518160216081204210a3b880735073b853875386537653b25382534253215363526052753250328720))).map Grid.toRows)
private def box30493_2_gram100_run0 : Option (Grid 12) := box30493_2_gram100_run0Rows.map Grid.ofRows
private theorem box30493_2_gram100_run0_eq : (box30493_2_gram98_right.bind (run row30493Orientation.signs 32 0x41baa1b771b5b1a4a1b3b153a761a680b48071603120a1856185b375a5b3a0838492b072605240518160216081204210a3b880735073b853875386537653b25382534253215363526052753250328720)) = box30493_2_gram100_run0 := by decide +kernel

private def box30493_2_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram100_run0.bind (run row30493Orientation.signs 8 0x41baa1b771b5b1a4a1b3b153a761a680))).map Grid.toRows)
private def box30493_2_gram100_run32 : Option (Grid 12) := box30493_2_gram100_run32Rows.map Grid.ofRows
private theorem box30493_2_gram100_run32_eq : (box30493_2_gram100_run0.bind (run row30493Orientation.signs 8 0x41baa1b771b5b1a4a1b3b153a761a680)) = box30493_2_gram100_run32 := by decide +kernel

private theorem box30493_2_gram100_run : box30493_2_gram98_right.bind (run row30493Orientation.signs 40 0x41baa1b771b5b1a4a1b3b153a761a680b48071603120a1856185b375a5b3a0838492b072605240518160216081204210a3b880735073b853875386537653b25382534253215363526052753250328720) = box30493_2_gram100_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x41baa1b771b5b1a4a1b3b153a761a680b48071603120a1856185b375a5b3a0838492b072605240518160216081204210a3b880735073b853875386537653b25382534253215363526052753250328720 box30493_2_gram100_run0_eq (box30493_2_gram100_run32_eq)

def box30493_2_gram100 : Tree 12 := .close 40 0x41baa1b771b5b1a4a1b3b153a761a680b48071603120a1856185b375a5b3a0838492b072605240518160216081204210a3b880735073b853875386537653b25382534253215363526052753250328720
private theorem box30493_2_gram100_checked : box30493_2_gram100.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram98_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram100_run (by decide +kernel)

def box30493_2_gram98 : Tree 12 := .split 12 0x40313120a7b380732153b07298324051b375753270325032 3 5 (-51217778849279) box30493_2_gram99 box30493_2_gram100
private theorem box30493_2_gram98_checked : box30493_2_gram98.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram94_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram98_run box30493_2_gram98_left_eq box30493_2_gram98_right_eq box30493_2_gram99_checked box30493_2_gram100_checked

def box30493_2_gram94 : Tree 12 := .split 1 0x8720 2 3 (98503444083134) box30493_2_gram95 box30493_2_gram98
private theorem box30493_2_gram94_checked : box30493_2_gram94.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram93_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram94_run box30493_2_gram94_left_eq box30493_2_gram94_right_eq box30493_2_gram95_checked box30493_2_gram98_checked

private def box30493_2_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram93_right.bind (run row30493Orientation.signs 30 0xb0728073b563b2538732405121608720a3b863b582658073b563605286b087b350b3b072b37554939563b853985387538653b2536352605275325032))).map Grid.toRows)
private def box30493_2_gram101_run0 : Option (Grid 12) := box30493_2_gram101_run0Rows.map Grid.ofRows
private theorem box30493_2_gram101_run0_eq : (box30493_2_gram93_right.bind (run row30493Orientation.signs 30 0xb0728073b563b2538732405121608720a3b863b582658073b563605286b087b350b3b072b37554939563b853985387538653b2536352605275325032)) = box30493_2_gram101_run0 := by decide +kernel

private theorem box30493_2_gram101_run : box30493_2_gram93_right.bind (run row30493Orientation.signs 30 0xb0728073b563b2538732405121608720a3b863b582658073b563605286b087b350b3b072b37554939563b853985387538653b2536352605275325032) = box30493_2_gram101_run0 :=
  box30493_2_gram101_run0_eq

private def box30493_2_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram101_run0 0 0 2 3 (98503444083134) false).map Grid.toRows)
private def box30493_2_gram101_left : Option (Grid 12) := box30493_2_gram101_leftRows.map Grid.ofRows
private theorem box30493_2_gram101_left_eq : splitChild? row30493Orientation.signs box30493_2_gram101_run0 0 0 2 3 (98503444083134) false = box30493_2_gram101_left := by decide +kernel

private def box30493_2_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram101_run0 0 0 2 3 (98503444083134) true).map Grid.toRows)
private def box30493_2_gram101_right : Option (Grid 12) := box30493_2_gram101_rightRows.map Grid.ofRows
private theorem box30493_2_gram101_right_eq : splitChild? row30493Orientation.signs box30493_2_gram101_run0 0 0 2 3 (98503444083134) true = box30493_2_gram101_right := by decide +kernel

private def box30493_2_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram101_left.bind (run row30493Orientation.signs 32 0x5041549774b3409343b131b0b48074ba31b5b194b953b8539753b1538492b072907290529532a761a680b480438071603120421092b6a17676b56185b37591758265a083b563b953b8539753b25384929532405186b0a6808160716021602150762081204210a3b892b6b896b3758265a0838073b563b953865376532153b072635260528732953275327032503286b03120))).map Grid.toRows)
private def box30493_2_gram102_run0 : Option (Grid 12) := box30493_2_gram102_run0Rows.map Grid.ofRows
private theorem box30493_2_gram102_run0_eq : (box30493_2_gram101_left.bind (run row30493Orientation.signs 32 0x5041549774b3409343b131b0b48074ba31b5b194b953b8539753b1538492b072907290529532a761a680b480438071603120421092b6a17676b56185b37591758265a083b563b953b8539753b25384929532405186b0a6808160716021602150762081204210a3b892b6b896b3758265a0838073b563b953865376532153b072635260528732953275327032503286b03120)) = box30493_2_gram102_run0 := by decide +kernel

private def box30493_2_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram102_run0.bind (run row30493Orientation.signs 32 0x5041549774b3409343b131b0b48074ba31b5b194b953b8539753b1538492b072907290529532a761a680b480438071603120421092b6a17676b56185b37591758265a083b563b953b8539753b25384929532))).map Grid.toRows)
private def box30493_2_gram102_run32 : Option (Grid 12) := box30493_2_gram102_run32Rows.map Grid.ofRows
private theorem box30493_2_gram102_run32_eq : (box30493_2_gram102_run0.bind (run row30493Orientation.signs 32 0x5041549774b3409343b131b0b48074ba31b5b194b953b8539753b1538492b072907290529532a761a680b480438071603120421092b6a17676b56185b37591758265a083b563b953b8539753b25384929532)) = box30493_2_gram102_run32 := by decide +kernel

private def box30493_2_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram102_run32.bind (run row30493Orientation.signs 9 0x5041549774b3409343b131b0b48074ba31b5))).map Grid.toRows)
private def box30493_2_gram102_run64 : Option (Grid 12) := box30493_2_gram102_run64Rows.map Grid.ofRows
private theorem box30493_2_gram102_run64_eq : (box30493_2_gram102_run32.bind (run row30493Orientation.signs 9 0x5041549774b3409343b131b0b48074ba31b5)) = box30493_2_gram102_run64 := by decide +kernel

private theorem box30493_2_gram102_run : box30493_2_gram101_left.bind (run row30493Orientation.signs 73 0x5041549774b3409343b131b0b48074ba31b5b194b953b8539753b1538492b072907290529532a761a680b480438071603120421092b6a17676b56185b37591758265a083b563b953b8539753b25384929532405186b0a6808160716021602150762081204210a3b892b6b896b3758265a0838073b563b953865376532153b072635260528732953275327032503286b03120) = box30493_2_gram102_run64 :=
  run_from_eq row30493Orientation.signs 32 41 0x5041549774b3409343b131b0b48074ba31b5b194b953b8539753b1538492b072907290529532a761a680b480438071603120421092b6a17676b56185b37591758265a083b563b953b8539753b25384929532405186b0a6808160716021602150762081204210a3b892b6b896b3758265a0838073b563b953865376532153b072635260528732953275327032503286b03120 box30493_2_gram102_run0_eq (run_from_eq row30493Orientation.signs 32 9 0x5041549774b3409343b131b0b48074ba31b5b194b953b8539753b1538492b072907290529532a761a680b480438071603120421092b6a17676b56185b37591758265a083b563b953b8539753b25384929532 box30493_2_gram102_run32_eq (box30493_2_gram102_run64_eq))

def box30493_2_gram102 : Tree 12 := .close 73 0x5041549774b3409343b131b0b48074ba31b5b194b953b8539753b1538492b072907290529532a761a680b480438071603120421092b6a17676b56185b37591758265a083b563b953b8539753b25384929532405186b0a6808160716021602150762081204210a3b892b6b896b3758265a0838073b563b953865376532153b072635260528732953275327032503286b03120
private theorem box30493_2_gram102_checked : box30493_2_gram102.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram101_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram102_run (by decide +kernel)

private def box30493_2_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram101_right.bind (run row30493Orientation.signs 32 0x3194913243b131b0213021b771b531b5b1a4b153b072b48071603120a17676b56185b375a7b3b563b853b2538492b072405186b0a68081607160216081204210a3b876b5b3758265a08380735073b56386537653b25342532153b07263526052873275327032503286b03120))).map Grid.toRows)
private def box30493_2_gram103_run0 : Option (Grid 12) := box30493_2_gram103_run0Rows.map Grid.ofRows
private theorem box30493_2_gram103_run0_eq : (box30493_2_gram101_right.bind (run row30493Orientation.signs 32 0x3194913243b131b0213021b771b531b5b1a4b153b072b48071603120a17676b56185b375a7b3b563b853b2538492b072405186b0a68081607160216081204210a3b876b5b3758265a08380735073b56386537653b25342532153b07263526052873275327032503286b03120)) = box30493_2_gram103_run0 := by decide +kernel

private def box30493_2_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram103_run0.bind (run row30493Orientation.signs 22 0x3194913243b131b0213021b771b531b5b1a4b153b072b48071603120a17676b56185b375a7b3b563b853b253))).map Grid.toRows)
private def box30493_2_gram103_run32 : Option (Grid 12) := box30493_2_gram103_run32Rows.map Grid.ofRows
private theorem box30493_2_gram103_run32_eq : (box30493_2_gram103_run0.bind (run row30493Orientation.signs 22 0x3194913243b131b0213021b771b531b5b1a4b153b072b48071603120a17676b56185b375a7b3b563b853b253)) = box30493_2_gram103_run32 := by decide +kernel

private theorem box30493_2_gram103_run : box30493_2_gram101_right.bind (run row30493Orientation.signs 54 0x3194913243b131b0213021b771b531b5b1a4b153b072b48071603120a17676b56185b375a7b3b563b853b2538492b072405186b0a68081607160216081204210a3b876b5b3758265a08380735073b56386537653b25342532153b07263526052873275327032503286b03120) = box30493_2_gram103_run32 :=
  run_from_eq row30493Orientation.signs 32 22 0x3194913243b131b0213021b771b531b5b1a4b153b072b48071603120a17676b56185b375a7b3b563b853b2538492b072405186b0a68081607160216081204210a3b876b5b3758265a08380735073b56386537653b25342532153b07263526052873275327032503286b03120 box30493_2_gram103_run0_eq (box30493_2_gram103_run32_eq)

def box30493_2_gram103 : Tree 12 := .close 54 0x3194913243b131b0213021b771b531b5b1a4b153b072b48071603120a17676b56185b375a7b3b563b853b2538492b072405186b0a68081607160216081204210a3b876b5b3758265a08380735073b56386537653b25342532153b07263526052873275327032503286b03120
private theorem box30493_2_gram103_checked : box30493_2_gram103.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram101_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram103_run (by decide +kernel)

def box30493_2_gram101 : Tree 12 := .split 30 0xb0728073b563b2538732405121608720a3b863b582658073b563605286b087b350b3b072b37554939563b853985387538653b2536352605275325032 2 3 (98503444083134) box30493_2_gram102 box30493_2_gram103
private theorem box30493_2_gram101_checked : box30493_2_gram101.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram93_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram101_run box30493_2_gram101_left_eq box30493_2_gram101_right_eq box30493_2_gram102_checked box30493_2_gram103_checked

def box30493_2_gram93 : Tree 12 := .split 1 0x7032 3 5 (-39396362540815) box30493_2_gram94 box30493_2_gram101
theorem box30493_2_gram93_checked : box30493_2_gram93.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram85_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram93_run box30493_2_gram93_left_eq box30493_2_gram93_right_eq box30493_2_gram94_checked box30493_2_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
