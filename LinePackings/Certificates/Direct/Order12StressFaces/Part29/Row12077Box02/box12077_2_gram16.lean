module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box02.Bounds

/-! # Gram checks for row 12077 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_2_gram16_run : box12077_2_gram0_right.bind (run row12077Orientation.signs 0 0x0) = box12077_2_gram0_right :=
  run_from_zero row12077Orientation.signs 0 box12077_2_gram0_right

private def box12077_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram0_right 0 0 10 11 (-110324860391599) false).map Grid.toRows)
private def box12077_2_gram16_left : Option (Grid 12) := box12077_2_gram16_leftRows.map Grid.ofRows
private theorem box12077_2_gram16_left_eq : splitChild? row12077Orientation.signs box12077_2_gram0_right 0 0 10 11 (-110324860391599) false = box12077_2_gram16_left := by decide +kernel

private def box12077_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram0_right 0 0 10 11 (-110324860391599) true).map Grid.toRows)
private def box12077_2_gram16_right : Option (Grid 12) := box12077_2_gram16_rightRows.map Grid.ofRows
private theorem box12077_2_gram16_right_eq : splitChild? row12077Orientation.signs box12077_2_gram0_right 0 0 10 11 (-110324860391599) true = box12077_2_gram16_right := by decide +kernel

private theorem box12077_2_gram17_run : box12077_2_gram16_left.bind (run row12077Orientation.signs 0 0x0) = box12077_2_gram16_left :=
  run_from_zero row12077Orientation.signs 0 box12077_2_gram16_left

private def box12077_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram16_left 0 0 8 10 (-63039195157743) false).map Grid.toRows)
private def box12077_2_gram17_left : Option (Grid 12) := box12077_2_gram17_leftRows.map Grid.ofRows
private theorem box12077_2_gram17_left_eq : splitChild? row12077Orientation.signs box12077_2_gram16_left 0 0 8 10 (-63039195157743) false = box12077_2_gram17_left := by decide +kernel

private def box12077_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram16_left 0 0 8 10 (-63039195157743) true).map Grid.toRows)
private def box12077_2_gram17_right : Option (Grid 12) := box12077_2_gram17_rightRows.map Grid.ofRows
private theorem box12077_2_gram17_right_eq : splitChild? row12077Orientation.signs box12077_2_gram16_left 0 0 8 10 (-63039195157743) true = box12077_2_gram17_right := by decide +kernel

private def box12077_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram17_left.bind (run row12077Orientation.signs 2 0xa685a285))).map Grid.toRows)
private def box12077_2_gram18_run0 : Option (Grid 12) := box12077_2_gram18_run0Rows.map Grid.ofRows
private theorem box12077_2_gram18_run0_eq : (box12077_2_gram17_left.bind (run row12077Orientation.signs 2 0xa685a285)) = box12077_2_gram18_run0 := by decide +kernel

private theorem box12077_2_gram18_run : box12077_2_gram17_left.bind (run row12077Orientation.signs 2 0xa685a285) = box12077_2_gram18_run0 :=
  box12077_2_gram18_run0_eq

private def box12077_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram18_run0 0 0 10 11 (-157610525625456) false).map Grid.toRows)
private def box12077_2_gram18_left : Option (Grid 12) := box12077_2_gram18_leftRows.map Grid.ofRows
private theorem box12077_2_gram18_left_eq : splitChild? row12077Orientation.signs box12077_2_gram18_run0 0 0 10 11 (-157610525625456) false = box12077_2_gram18_left := by decide +kernel

private def box12077_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram18_run0 0 0 10 11 (-157610525625456) true).map Grid.toRows)
private def box12077_2_gram18_right : Option (Grid 12) := box12077_2_gram18_rightRows.map Grid.ofRows
private theorem box12077_2_gram18_right_eq : splitChild? row12077Orientation.signs box12077_2_gram18_run0 0 0 10 11 (-157610525625456) true = box12077_2_gram18_right := by decide +kernel

private def box12077_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram18_left.bind (run row12077Orientation.signs 8 0xa3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a7))).map Grid.toRows)
private def box12077_2_gram19_run0 : Option (Grid 12) := box12077_2_gram19_run0Rows.map Grid.ofRows
private theorem box12077_2_gram19_run0_eq : (box12077_2_gram18_left.bind (run row12077Orientation.signs 8 0xa3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a7)) = box12077_2_gram19_run0 := by decide +kernel

private theorem box12077_2_gram19_run : box12077_2_gram18_left.bind (run row12077Orientation.signs 8 0xa3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a7) = box12077_2_gram19_run0 :=
  box12077_2_gram19_run0_eq

private def box12077_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram19_run0 0 0 8 10 (-86682027774671) false).map Grid.toRows)
private def box12077_2_gram19_left : Option (Grid 12) := box12077_2_gram19_leftRows.map Grid.ofRows
private theorem box12077_2_gram19_left_eq : splitChild? row12077Orientation.signs box12077_2_gram19_run0 0 0 8 10 (-86682027774671) false = box12077_2_gram19_left := by decide +kernel

private def box12077_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram19_run0 0 0 8 10 (-86682027774671) true).map Grid.toRows)
private def box12077_2_gram19_right : Option (Grid 12) := box12077_2_gram19_rightRows.map Grid.ofRows
private theorem box12077_2_gram19_right_eq : splitChild? row12077Orientation.signs box12077_2_gram19_run0 0 0 8 10 (-86682027774671) true = box12077_2_gram19_right := by decide +kernel

private def box12077_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram19_left.bind (run row12077Orientation.signs 2 0xa6b8a285))).map Grid.toRows)
private def box12077_2_gram20_run0 : Option (Grid 12) := box12077_2_gram20_run0Rows.map Grid.ofRows
private theorem box12077_2_gram20_run0_eq : (box12077_2_gram19_left.bind (run row12077Orientation.signs 2 0xa6b8a285)) = box12077_2_gram20_run0 := by decide +kernel

private theorem box12077_2_gram20_run : box12077_2_gram19_left.bind (run row12077Orientation.signs 2 0xa6b8a285) = box12077_2_gram20_run0 :=
  box12077_2_gram20_run0_eq

private def box12077_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram20_run0 0 0 10 11 (-181253358242384) false).map Grid.toRows)
private def box12077_2_gram20_left : Option (Grid 12) := box12077_2_gram20_leftRows.map Grid.ofRows
private theorem box12077_2_gram20_left_eq : splitChild? row12077Orientation.signs box12077_2_gram20_run0 0 0 10 11 (-181253358242384) false = box12077_2_gram20_left := by decide +kernel

private def box12077_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram20_run0 0 0 10 11 (-181253358242384) true).map Grid.toRows)
private def box12077_2_gram20_right : Option (Grid 12) := box12077_2_gram20_rightRows.map Grid.ofRows
private theorem box12077_2_gram20_right_eq : splitChild? row12077Orientation.signs box12077_2_gram20_run0 0 0 10 11 (-181253358242384) true = box12077_2_gram20_right := by decide +kernel

private def box12077_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram20_left.bind (run row12077Orientation.signs 4 0x97baa9b8a9b784a6))).map Grid.toRows)
private def box12077_2_gram21_run0 : Option (Grid 12) := box12077_2_gram21_run0Rows.map Grid.ofRows
private theorem box12077_2_gram21_run0_eq : (box12077_2_gram20_left.bind (run row12077Orientation.signs 4 0x97baa9b8a9b784a6)) = box12077_2_gram21_run0 := by decide +kernel

private theorem box12077_2_gram21_run : box12077_2_gram20_left.bind (run row12077Orientation.signs 4 0x97baa9b8a9b784a6) = box12077_2_gram21_run0 :=
  box12077_2_gram21_run0_eq

private def box12077_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram21_run0 0 0 8 10 (-98503444083135) false).map Grid.toRows)
private def box12077_2_gram21_left : Option (Grid 12) := box12077_2_gram21_leftRows.map Grid.ofRows
private theorem box12077_2_gram21_left_eq : splitChild? row12077Orientation.signs box12077_2_gram21_run0 0 0 8 10 (-98503444083135) false = box12077_2_gram21_left := by decide +kernel

private def box12077_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram21_run0 0 0 8 10 (-98503444083135) true).map Grid.toRows)
private def box12077_2_gram21_right : Option (Grid 12) := box12077_2_gram21_rightRows.map Grid.ofRows
private theorem box12077_2_gram21_right_eq : splitChild? row12077Orientation.signs box12077_2_gram21_run0 0 0 8 10 (-98503444083135) true = box12077_2_gram21_right := by decide +kernel

private def box12077_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram21_left.bind (run row12077Orientation.signs 15 0x6532321065a8219791a465a372a9a6b8a19797baa6b9a9b853a8a9b7a285))).map Grid.toRows)
private def box12077_2_gram22_run0 : Option (Grid 12) := box12077_2_gram22_run0Rows.map Grid.ofRows
private theorem box12077_2_gram22_run0_eq : (box12077_2_gram21_left.bind (run row12077Orientation.signs 15 0x6532321065a8219791a465a372a9a6b8a19797baa6b9a9b853a8a9b7a285)) = box12077_2_gram22_run0 := by decide +kernel

private theorem box12077_2_gram22_run : box12077_2_gram21_left.bind (run row12077Orientation.signs 15 0x6532321065a8219791a465a372a9a6b8a19797baa6b9a9b853a8a9b7a285) = box12077_2_gram22_run0 :=
  box12077_2_gram22_run0_eq

def box12077_2_gram22 : Tree 12 := .close 15 0x6532321065a8219791a465a372a9a6b8a19797baa6b9a9b853a8a9b7a285
private theorem box12077_2_gram22_checked : box12077_2_gram22.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box12077_2_gram22_run (by decide +kernel)

private def box12077_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram21_right.bind (run row12077Orientation.signs 32 0xa19791a4a1949174a183a3203210a3b8b3a791a781a7a085a194a36491a25062213043203210a0b865a8219742a64286a285a194b0846084658291724031213072a943a682a672953260a6b875a8608497ba87ba74baa6b984b9b4a9a9b8a9b7))).map Grid.toRows)
private def box12077_2_gram23_run0 : Option (Grid 12) := box12077_2_gram23_run0Rows.map Grid.ofRows
private theorem box12077_2_gram23_run0_eq : (box12077_2_gram21_right.bind (run row12077Orientation.signs 32 0xa19791a4a1949174a183a3203210a3b8b3a791a781a7a085a194a36491a25062213043203210a0b865a8219742a64286a285a194b0846084658291724031213072a943a682a672953260a6b875a8608497ba87ba74baa6b984b9b4a9a9b8a9b7)) = box12077_2_gram23_run0 := by decide +kernel

private def box12077_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram23_run0.bind (run row12077Orientation.signs 16 0xa19791a4a1949174a183a3203210a3b8b3a791a781a7a085a194a36491a25062))).map Grid.toRows)
private def box12077_2_gram23_run32 : Option (Grid 12) := box12077_2_gram23_run32Rows.map Grid.ofRows
private theorem box12077_2_gram23_run32_eq : (box12077_2_gram23_run0.bind (run row12077Orientation.signs 16 0xa19791a4a1949174a183a3203210a3b8b3a791a781a7a085a194a36491a25062)) = box12077_2_gram23_run32 := by decide +kernel

private theorem box12077_2_gram23_run : box12077_2_gram21_right.bind (run row12077Orientation.signs 48 0xa19791a4a1949174a183a3203210a3b8b3a791a781a7a085a194a36491a25062213043203210a0b865a8219742a64286a285a194b0846084658291724031213072a943a682a672953260a6b875a8608497ba87ba74baa6b984b9b4a9a9b8a9b7) = box12077_2_gram23_run32 :=
  run_from_eq row12077Orientation.signs 32 16 0xa19791a4a1949174a183a3203210a3b8b3a791a781a7a085a194a36491a25062213043203210a0b865a8219742a64286a285a194b0846084658291724031213072a943a682a672953260a6b875a8608497ba87ba74baa6b984b9b4a9a9b8a9b7 box12077_2_gram23_run0_eq (box12077_2_gram23_run32_eq)

def box12077_2_gram23 : Tree 12 := .close 48 0xa19791a4a1949174a183a3203210a3b8b3a791a781a7a085a194a36491a25062213043203210a0b865a8219742a64286a285a194b0846084658291724031213072a943a682a672953260a6b875a8608497ba87ba74baa6b984b9b4a9a9b8a9b7
private theorem box12077_2_gram23_checked : box12077_2_gram23.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box12077_2_gram23_run (by decide +kernel)

def box12077_2_gram21 : Tree 12 := .split 4 0x97baa9b8a9b784a6 8 10 (-98503444083135) box12077_2_gram22 box12077_2_gram23
private theorem box12077_2_gram21_checked : box12077_2_gram21.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box12077_2_gram21_run box12077_2_gram21_left_eq box12077_2_gram21_right_eq box12077_2_gram22_checked box12077_2_gram23_checked

private def box12077_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram20_right.bind (run row12077Orientation.signs 32 0x20414231403143602130632043204210321060b832a8219792b682b642a6b2864286b29582957295a285b0856085826550626032403121304310321095b865b8b5a8219743a66084b562403172a965a8a3b7b3a792b684a643a6b286a685a285658282a6a6b875a897ba87baa6b9a9b8))).map Grid.toRows)
private def box12077_2_gram24_run0 : Option (Grid 12) := box12077_2_gram24_run0Rows.map Grid.ofRows
private theorem box12077_2_gram24_run0_eq : (box12077_2_gram20_right.bind (run row12077Orientation.signs 32 0x20414231403143602130632043204210321060b832a8219792b682b642a6b2864286b29582957295a285b0856085826550626032403121304310321095b865b8b5a8219743a66084b562403172a965a8a3b7b3a792b684a643a6b286a685a285658282a6a6b875a897ba87baa6b9a9b8)) = box12077_2_gram24_run0 := by decide +kernel

private def box12077_2_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram24_run0.bind (run row12077Orientation.signs 24 0x20414231403143602130632043204210321060b832a8219792b682b642a6b2864286b29582957295a285b08560858265))).map Grid.toRows)
private def box12077_2_gram24_run32 : Option (Grid 12) := box12077_2_gram24_run32Rows.map Grid.ofRows
private theorem box12077_2_gram24_run32_eq : (box12077_2_gram24_run0.bind (run row12077Orientation.signs 24 0x20414231403143602130632043204210321060b832a8219792b682b642a6b2864286b29582957295a285b08560858265)) = box12077_2_gram24_run32 := by decide +kernel

private theorem box12077_2_gram24_run : box12077_2_gram20_right.bind (run row12077Orientation.signs 56 0x20414231403143602130632043204210321060b832a8219792b682b642a6b2864286b29582957295a285b0856085826550626032403121304310321095b865b8b5a8219743a66084b562403172a965a8a3b7b3a792b684a643a6b286a685a285658282a6a6b875a897ba87baa6b9a9b8) = box12077_2_gram24_run32 :=
  run_from_eq row12077Orientation.signs 32 24 0x20414231403143602130632043204210321060b832a8219792b682b642a6b2864286b29582957295a285b0856085826550626032403121304310321095b865b8b5a8219743a66084b562403172a965a8a3b7b3a792b684a643a6b286a685a285658282a6a6b875a897ba87baa6b9a9b8 box12077_2_gram24_run0_eq (box12077_2_gram24_run32_eq)

def box12077_2_gram24 : Tree 12 := .close 56 0x20414231403143602130632043204210321060b832a8219792b682b642a6b2864286b29582957295a285b0856085826550626032403121304310321095b865b8b5a8219743a66084b562403172a965a8a3b7b3a792b684a643a6b286a685a285658282a6a6b875a897ba87baa6b9a9b8
private theorem box12077_2_gram24_checked : box12077_2_gram24.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box12077_2_gram24_run (by decide +kernel)

def box12077_2_gram20 : Tree 12 := .split 2 0xa6b8a285 10 11 (-181253358242384) box12077_2_gram21 box12077_2_gram24
private theorem box12077_2_gram20_checked : box12077_2_gram20.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box12077_2_gram20_run box12077_2_gram20_left_eq box12077_2_gram20_right_eq box12077_2_gram21_checked box12077_2_gram24_checked

private def box12077_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram19_right.bind (run row12077Orientation.signs 1 0xa085))).map Grid.toRows)
private def box12077_2_gram25_run0 : Option (Grid 12) := box12077_2_gram25_run0Rows.map Grid.ofRows
private theorem box12077_2_gram25_run0_eq : (box12077_2_gram19_right.bind (run row12077Orientation.signs 1 0xa085)) = box12077_2_gram25_run0 := by decide +kernel

private theorem box12077_2_gram25_run : box12077_2_gram19_right.bind (run row12077Orientation.signs 1 0xa085) = box12077_2_gram25_run0 :=
  box12077_2_gram25_run0_eq

private def box12077_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram25_run0 0 0 10 11 (-181253358242384) false).map Grid.toRows)
private def box12077_2_gram25_left : Option (Grid 12) := box12077_2_gram25_leftRows.map Grid.ofRows
private theorem box12077_2_gram25_left_eq : splitChild? row12077Orientation.signs box12077_2_gram25_run0 0 0 10 11 (-181253358242384) false = box12077_2_gram25_left := by decide +kernel

private def box12077_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram25_run0 0 0 10 11 (-181253358242384) true).map Grid.toRows)
private def box12077_2_gram25_right : Option (Grid 12) := box12077_2_gram25_rightRows.map Grid.ofRows
private theorem box12077_2_gram25_right_eq : splitChild? row12077Orientation.signs box12077_2_gram25_run0 0 0 10 11 (-181253358242384) true = box12077_2_gram25_right := by decide +kernel

private def box12077_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram25_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_2_gram26_run0 : Option (Grid 12) := box12077_2_gram26_run0Rows.map Grid.ofRows
private theorem box12077_2_gram26_run0_eq : (box12077_2_gram25_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_2_gram26_run0 := by decide +kernel

private theorem box12077_2_gram26_run : box12077_2_gram25_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_2_gram26_run0 :=
  box12077_2_gram26_run0_eq

private def box12077_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram26_run0 0 0 8 10 (-74860611466207) false).map Grid.toRows)
private def box12077_2_gram26_left : Option (Grid 12) := box12077_2_gram26_leftRows.map Grid.ofRows
private theorem box12077_2_gram26_left_eq : splitChild? row12077Orientation.signs box12077_2_gram26_run0 0 0 8 10 (-74860611466207) false = box12077_2_gram26_left := by decide +kernel

private def box12077_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram26_run0 0 0 8 10 (-74860611466207) true).map Grid.toRows)
private def box12077_2_gram26_right : Option (Grid 12) := box12077_2_gram26_rightRows.map Grid.ofRows
private theorem box12077_2_gram26_right_eq : splitChild? row12077Orientation.signs box12077_2_gram26_run0 0 0 8 10 (-74860611466207) true = box12077_2_gram26_right := by decide +kernel

private def box12077_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram26_left.bind (run row12077Orientation.signs 32 0xb1a7b1a6b194a1947194613060a891a7a194a0649172603240317230213043103210a0b8b08470646032403121304310321021974031431072a972954031723043107064403176a875a887a684a643a6a6b876b891a497ba87ba74baa6b9b4a9a9b8a285))).map Grid.toRows)
private def box12077_2_gram27_run0 : Option (Grid 12) := box12077_2_gram27_run0Rows.map Grid.ofRows
private theorem box12077_2_gram27_run0_eq : (box12077_2_gram26_left.bind (run row12077Orientation.signs 32 0xb1a7b1a6b194a1947194613060a891a7a194a0649172603240317230213043103210a0b8b08470646032403121304310321021974031431072a972954031723043107064403176a875a887a684a643a6a6b876b891a497ba87ba74baa6b9b4a9a9b8a285)) = box12077_2_gram27_run0 := by decide +kernel

private def box12077_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram27_run0.bind (run row12077Orientation.signs 18 0xb1a7b1a6b194a1947194613060a891a7a194a0649172603240317230213043103210a0b8))).map Grid.toRows)
private def box12077_2_gram27_run32 : Option (Grid 12) := box12077_2_gram27_run32Rows.map Grid.ofRows
private theorem box12077_2_gram27_run32_eq : (box12077_2_gram27_run0.bind (run row12077Orientation.signs 18 0xb1a7b1a6b194a1947194613060a891a7a194a0649172603240317230213043103210a0b8)) = box12077_2_gram27_run32 := by decide +kernel

private theorem box12077_2_gram27_run : box12077_2_gram26_left.bind (run row12077Orientation.signs 50 0xb1a7b1a6b194a1947194613060a891a7a194a0649172603240317230213043103210a0b8b08470646032403121304310321021974031431072a972954031723043107064403176a875a887a684a643a6a6b876b891a497ba87ba74baa6b9b4a9a9b8a285) = box12077_2_gram27_run32 :=
  run_from_eq row12077Orientation.signs 32 18 0xb1a7b1a6b194a1947194613060a891a7a194a0649172603240317230213043103210a0b8b08470646032403121304310321021974031431072a972954031723043107064403176a875a887a684a643a6a6b876b891a497ba87ba74baa6b9b4a9a9b8a285 box12077_2_gram27_run0_eq (box12077_2_gram27_run32_eq)

def box12077_2_gram27 : Tree 12 := .close 50 0xb1a7b1a6b194a1947194613060a891a7a194a0649172603240317230213043103210a0b8b08470646032403121304310321021974031431072a972954031723043107064403176a875a887a684a643a6a6b876b891a497ba87ba74baa6b9b4a9a9b8a285
private theorem box12077_2_gram27_checked : box12077_2_gram27.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box12077_2_gram27_run (by decide +kernel)

private def box12077_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram26_right.bind (run row12077Orientation.signs 17 0x974191a774a6a19491722130321076a821977295a6b875a891a497ba87baa6b9a9b8))).map Grid.toRows)
private def box12077_2_gram28_run0 : Option (Grid 12) := box12077_2_gram28_run0Rows.map Grid.ofRows
private theorem box12077_2_gram28_run0_eq : (box12077_2_gram26_right.bind (run row12077Orientation.signs 17 0x974191a774a6a19491722130321076a821977295a6b875a891a497ba87baa6b9a9b8)) = box12077_2_gram28_run0 := by decide +kernel

private theorem box12077_2_gram28_run : box12077_2_gram26_right.bind (run row12077Orientation.signs 17 0x974191a774a6a19491722130321076a821977295a6b875a891a497ba87baa6b9a9b8) = box12077_2_gram28_run0 :=
  box12077_2_gram28_run0_eq

def box12077_2_gram28 : Tree 12 := .close 17 0x974191a774a6a19491722130321076a821977295a6b875a891a497ba87baa6b9a9b8
private theorem box12077_2_gram28_checked : box12077_2_gram28.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box12077_2_gram28_run (by decide +kernel)

def box12077_2_gram26 : Tree 12 := .split 3 0xa9b797b887ba 8 10 (-74860611466207) box12077_2_gram27 box12077_2_gram28
private theorem box12077_2_gram26_checked : box12077_2_gram26.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram25_left = true :=
  Tree.checkToFrom_split_eq box12077_2_gram26_run box12077_2_gram26_left_eq box12077_2_gram26_right_eq box12077_2_gram27_checked box12077_2_gram28_checked

private def box12077_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram25_right.bind (run row12077Orientation.signs 32 0x31b7b3a7b1a7a197b1a491a4a194a3649172432072a9a1b792b642b6b2957295a285b1a4a194b17391724031431072a9a2b875a892b682b672b687a643a6b286b29582957295a6858265403165b995b876a8b5a8b5a743a6a6b875a897ba87baa6b9b4a9a9b8))).map Grid.toRows)
private def box12077_2_gram29_run0 : Option (Grid 12) := box12077_2_gram29_run0Rows.map Grid.ofRows
private theorem box12077_2_gram29_run0_eq : (box12077_2_gram25_right.bind (run row12077Orientation.signs 32 0x31b7b3a7b1a7a197b1a491a4a194a3649172432072a9a1b792b642b6b2957295a285b1a4a194b17391724031431072a9a2b875a892b682b672b687a643a6b286b29582957295a6858265403165b995b876a8b5a8b5a743a6a6b875a897ba87baa6b9b4a9a9b8)) = box12077_2_gram29_run0 := by decide +kernel

private def box12077_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram29_run0.bind (run row12077Orientation.signs 19 0x31b7b3a7b1a7a197b1a491a4a194a3649172432072a9a1b792b642b6b2957295a285b1a4a194))).map Grid.toRows)
private def box12077_2_gram29_run32 : Option (Grid 12) := box12077_2_gram29_run32Rows.map Grid.ofRows
private theorem box12077_2_gram29_run32_eq : (box12077_2_gram29_run0.bind (run row12077Orientation.signs 19 0x31b7b3a7b1a7a197b1a491a4a194a3649172432072a9a1b792b642b6b2957295a285b1a4a194)) = box12077_2_gram29_run32 := by decide +kernel

private theorem box12077_2_gram29_run : box12077_2_gram25_right.bind (run row12077Orientation.signs 51 0x31b7b3a7b1a7a197b1a491a4a194a3649172432072a9a1b792b642b6b2957295a285b1a4a194b17391724031431072a9a2b875a892b682b672b687a643a6b286b29582957295a6858265403165b995b876a8b5a8b5a743a6a6b875a897ba87baa6b9b4a9a9b8) = box12077_2_gram29_run32 :=
  run_from_eq row12077Orientation.signs 32 19 0x31b7b3a7b1a7a197b1a491a4a194a3649172432072a9a1b792b642b6b2957295a285b1a4a194b17391724031431072a9a2b875a892b682b672b687a643a6b286b29582957295a6858265403165b995b876a8b5a8b5a743a6a6b875a897ba87baa6b9b4a9a9b8 box12077_2_gram29_run0_eq (box12077_2_gram29_run32_eq)

def box12077_2_gram29 : Tree 12 := .close 51 0x31b7b3a7b1a7a197b1a491a4a194a3649172432072a9a1b792b642b6b2957295a285b1a4a194b17391724031431072a9a2b875a892b682b672b687a643a6b286b29582957295a6858265403165b995b876a8b5a8b5a743a6a6b875a897ba87baa6b9b4a9a9b8
private theorem box12077_2_gram29_checked : box12077_2_gram29.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box12077_2_gram29_run (by decide +kernel)

def box12077_2_gram25 : Tree 12 := .split 1 0xa085 10 11 (-181253358242384) box12077_2_gram26 box12077_2_gram29
private theorem box12077_2_gram25_checked : box12077_2_gram25.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box12077_2_gram25_run box12077_2_gram25_left_eq box12077_2_gram25_right_eq box12077_2_gram26_checked box12077_2_gram29_checked

def box12077_2_gram19 : Tree 12 := .split 8 0xa3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a7 8 10 (-86682027774671) box12077_2_gram20 box12077_2_gram25
private theorem box12077_2_gram19_checked : box12077_2_gram19.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box12077_2_gram19_run box12077_2_gram19_left_eq box12077_2_gram19_right_eq box12077_2_gram20_checked box12077_2_gram25_checked

private def box12077_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram18_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8))).map Grid.toRows)
private def box12077_2_gram30_run0 : Option (Grid 12) := box12077_2_gram30_run0Rows.map Grid.ofRows
private theorem box12077_2_gram30_run0_eq : (box12077_2_gram18_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8)) = box12077_2_gram30_run0 := by decide +kernel

private theorem box12077_2_gram30_run : box12077_2_gram18_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8) = box12077_2_gram30_run0 :=
  box12077_2_gram30_run0_eq

private def box12077_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram30_run0 0 0 10 11 (-133967693008528) false).map Grid.toRows)
private def box12077_2_gram30_left : Option (Grid 12) := box12077_2_gram30_leftRows.map Grid.ofRows
private theorem box12077_2_gram30_left_eq : splitChild? row12077Orientation.signs box12077_2_gram30_run0 0 0 10 11 (-133967693008528) false = box12077_2_gram30_left := by decide +kernel

private def box12077_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram30_run0 0 0 10 11 (-133967693008528) true).map Grid.toRows)
private def box12077_2_gram30_right : Option (Grid 12) := box12077_2_gram30_rightRows.map Grid.ofRows
private theorem box12077_2_gram30_right_eq : splitChild? row12077Orientation.signs box12077_2_gram30_run0 0 0 10 11 (-133967693008528) true = box12077_2_gram30_right := by decide +kernel

private def box12077_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram30_left.bind (run row12077Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12077_2_gram31_run0 : Option (Grid 12) := box12077_2_gram31_run0Rows.map Grid.ofRows
private theorem box12077_2_gram31_run0_eq : (box12077_2_gram30_left.bind (run row12077Orientation.signs 1 0x87ba)) = box12077_2_gram31_run0 := by decide +kernel

private theorem box12077_2_gram31_run : box12077_2_gram30_left.bind (run row12077Orientation.signs 1 0x87ba) = box12077_2_gram31_run0 :=
  box12077_2_gram31_run0_eq

private def box12077_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram31_run0 0 0 8 10 (-86682027774671) false).map Grid.toRows)
private def box12077_2_gram31_left : Option (Grid 12) := box12077_2_gram31_leftRows.map Grid.ofRows
private theorem box12077_2_gram31_left_eq : splitChild? row12077Orientation.signs box12077_2_gram31_run0 0 0 8 10 (-86682027774671) false = box12077_2_gram31_left := by decide +kernel

private def box12077_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram31_run0 0 0 8 10 (-86682027774671) true).map Grid.toRows)
private def box12077_2_gram31_right : Option (Grid 12) := box12077_2_gram31_rightRows.map Grid.ofRows
private theorem box12077_2_gram31_right_eq : splitChild? row12077Orientation.signs box12077_2_gram31_run0 0 0 8 10 (-86682027774671) true = box12077_2_gram31_right := by decide +kernel

private def box12077_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram31_left.bind (run row12077Orientation.signs 5 0xa8b6a685658282a6a285))).map Grid.toRows)
private def box12077_2_gram32_run0 : Option (Grid 12) := box12077_2_gram32_run0Rows.map Grid.ofRows
private theorem box12077_2_gram32_run0_eq : (box12077_2_gram31_left.bind (run row12077Orientation.signs 5 0xa8b6a685658282a6a285)) = box12077_2_gram32_run0 := by decide +kernel

private theorem box12077_2_gram32_run : box12077_2_gram31_left.bind (run row12077Orientation.signs 5 0xa8b6a685658282a6a285) = box12077_2_gram32_run0 :=
  box12077_2_gram32_run0_eq

def box12077_2_gram32 : Tree 12 := .close 5 0xa8b6a685658282a6a285
private theorem box12077_2_gram32_checked : box12077_2_gram32.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box12077_2_gram32_run (by decide +kernel)

private def box12077_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram31_right.bind (run row12077Orientation.signs 32 0x321032a8a3b7219792b682b672b672a6b286a8b5a2b5b2958295ba85a285826591a497baa9b895b865b876a8b5a8b3a8b5a7a38787a6a986b586b286a376a685658287baa6b876a875a882a6a685))).map Grid.toRows)
private def box12077_2_gram33_run0 : Option (Grid 12) := box12077_2_gram33_run0Rows.map Grid.ofRows
private theorem box12077_2_gram33_run0_eq : (box12077_2_gram31_right.bind (run row12077Orientation.signs 32 0x321032a8a3b7219792b682b672b672a6b286a8b5a2b5b2958295ba85a285826591a497baa9b895b865b876a8b5a8b3a8b5a7a38787a6a986b586b286a376a685658287baa6b876a875a882a6a685)) = box12077_2_gram33_run0 := by decide +kernel

private def box12077_2_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram33_run0.bind (run row12077Orientation.signs 7 0x321032a8a3b7219792b682b672b6))).map Grid.toRows)
private def box12077_2_gram33_run32 : Option (Grid 12) := box12077_2_gram33_run32Rows.map Grid.ofRows
private theorem box12077_2_gram33_run32_eq : (box12077_2_gram33_run0.bind (run row12077Orientation.signs 7 0x321032a8a3b7219792b682b672b6)) = box12077_2_gram33_run32 := by decide +kernel

private theorem box12077_2_gram33_run : box12077_2_gram31_right.bind (run row12077Orientation.signs 39 0x321032a8a3b7219792b682b672b672a6b286a8b5a2b5b2958295ba85a285826591a497baa9b895b865b876a8b5a8b3a8b5a7a38787a6a986b586b286a376a685658287baa6b876a875a882a6a685) = box12077_2_gram33_run32 :=
  run_from_eq row12077Orientation.signs 32 7 0x321032a8a3b7219792b682b672b672a6b286a8b5a2b5b2958295ba85a285826591a497baa9b895b865b876a8b5a8b3a8b5a7a38787a6a986b586b286a376a685658287baa6b876a875a882a6a685 box12077_2_gram33_run0_eq (box12077_2_gram33_run32_eq)

def box12077_2_gram33 : Tree 12 := .close 39 0x321032a8a3b7219792b682b672b672a6b286a8b5a2b5b2958295ba85a285826591a497baa9b895b865b876a8b5a8b3a8b5a7a38787a6a986b586b286a376a685658287baa6b876a875a882a6a685
private theorem box12077_2_gram33_checked : box12077_2_gram33.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box12077_2_gram33_run (by decide +kernel)

def box12077_2_gram31 : Tree 12 := .split 1 0x87ba 8 10 (-86682027774671) box12077_2_gram32 box12077_2_gram33
private theorem box12077_2_gram31_checked : box12077_2_gram31.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box12077_2_gram31_run box12077_2_gram31_left_eq box12077_2_gram31_right_eq box12077_2_gram32_checked box12077_2_gram33_checked

private def box12077_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram30_right.bind (run row12077Orientation.signs 7 0xb5a8a8b6b586a685658282a6a6b8))).map Grid.toRows)
private def box12077_2_gram34_run0 : Option (Grid 12) := box12077_2_gram34_run0Rows.map Grid.ofRows
private theorem box12077_2_gram34_run0_eq : (box12077_2_gram30_right.bind (run row12077Orientation.signs 7 0xb5a8a8b6b586a685658282a6a6b8)) = box12077_2_gram34_run0 := by decide +kernel

private theorem box12077_2_gram34_run : box12077_2_gram30_right.bind (run row12077Orientation.signs 7 0xb5a8a8b6b586a685658282a6a6b8) = box12077_2_gram34_run0 :=
  box12077_2_gram34_run0_eq

def box12077_2_gram34 : Tree 12 := .close 7 0xb5a8a8b6b586a685658282a6a6b8
private theorem box12077_2_gram34_checked : box12077_2_gram34.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box12077_2_gram34_run (by decide +kernel)

def box12077_2_gram30 : Tree 12 := .split 3 0xa6b8a6b9a9b8 10 11 (-133967693008528) box12077_2_gram31 box12077_2_gram34
private theorem box12077_2_gram30_checked : box12077_2_gram30.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box12077_2_gram30_run box12077_2_gram30_left_eq box12077_2_gram30_right_eq box12077_2_gram31_checked box12077_2_gram34_checked

def box12077_2_gram18 : Tree 12 := .split 2 0xa685a285 10 11 (-157610525625456) box12077_2_gram19 box12077_2_gram30
private theorem box12077_2_gram18_checked : box12077_2_gram18.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box12077_2_gram18_run box12077_2_gram18_left_eq box12077_2_gram18_right_eq box12077_2_gram19_checked box12077_2_gram30_checked

private theorem box12077_2_gram35_run : box12077_2_gram17_right.bind (run row12077Orientation.signs 0 0x0) = box12077_2_gram17_right :=
  run_from_zero row12077Orientation.signs 0 box12077_2_gram17_right

private def box12077_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram17_right 0 0 10 11 (-157610525625456) false).map Grid.toRows)
private def box12077_2_gram35_left : Option (Grid 12) := box12077_2_gram35_leftRows.map Grid.ofRows
private theorem box12077_2_gram35_left_eq : splitChild? row12077Orientation.signs box12077_2_gram17_right 0 0 10 11 (-157610525625456) false = box12077_2_gram35_left := by decide +kernel

private def box12077_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram17_right 0 0 10 11 (-157610525625456) true).map Grid.toRows)
private def box12077_2_gram35_right : Option (Grid 12) := box12077_2_gram35_rightRows.map Grid.ofRows
private theorem box12077_2_gram35_right_eq : splitChild? row12077Orientation.signs box12077_2_gram17_right 0 0 10 11 (-157610525625456) true = box12077_2_gram35_right := by decide +kernel

private def box12077_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram35_left.bind (run row12077Orientation.signs 1 0xa3b7))).map Grid.toRows)
private def box12077_2_gram36_run0 : Option (Grid 12) := box12077_2_gram36_run0Rows.map Grid.ofRows
private theorem box12077_2_gram36_run0_eq : (box12077_2_gram35_left.bind (run row12077Orientation.signs 1 0xa3b7)) = box12077_2_gram36_run0 := by decide +kernel

private theorem box12077_2_gram36_run : box12077_2_gram35_left.bind (run row12077Orientation.signs 1 0xa3b7) = box12077_2_gram36_run0 :=
  box12077_2_gram36_run0_eq

private def box12077_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram36_run0 0 0 8 10 (-39396362540815) false).map Grid.toRows)
private def box12077_2_gram36_left : Option (Grid 12) := box12077_2_gram36_leftRows.map Grid.ofRows
private theorem box12077_2_gram36_left_eq : splitChild? row12077Orientation.signs box12077_2_gram36_run0 0 0 8 10 (-39396362540815) false = box12077_2_gram36_left := by decide +kernel

private def box12077_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram36_run0 0 0 8 10 (-39396362540815) true).map Grid.toRows)
private def box12077_2_gram36_right : Option (Grid 12) := box12077_2_gram36_rightRows.map Grid.ofRows
private theorem box12077_2_gram36_right_eq : splitChild? row12077Orientation.signs box12077_2_gram36_run0 0 0 8 10 (-39396362540815) true = box12077_2_gram36_right := by decide +kernel

private theorem box12077_2_gram37_run : box12077_2_gram36_left.bind (run row12077Orientation.signs 0 0x0) = box12077_2_gram36_left :=
  run_from_zero row12077Orientation.signs 0 box12077_2_gram36_left

private def box12077_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram36_left 0 0 10 11 (-181253358242384) false).map Grid.toRows)
private def box12077_2_gram37_left : Option (Grid 12) := box12077_2_gram37_leftRows.map Grid.ofRows
private theorem box12077_2_gram37_left_eq : splitChild? row12077Orientation.signs box12077_2_gram36_left 0 0 10 11 (-181253358242384) false = box12077_2_gram37_left := by decide +kernel

private def box12077_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram36_left 0 0 10 11 (-181253358242384) true).map Grid.toRows)
private def box12077_2_gram37_right : Option (Grid 12) := box12077_2_gram37_rightRows.map Grid.ofRows
private theorem box12077_2_gram37_right_eq : splitChild? row12077Orientation.signs box12077_2_gram36_left 0 0 10 11 (-181253358242384) true = box12077_2_gram37_right := by decide +kernel

private def box12077_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram37_left.bind (run row12077Orientation.signs 3 0xb5a775a887ba))).map Grid.toRows)
private def box12077_2_gram38_run0 : Option (Grid 12) := box12077_2_gram38_run0Rows.map Grid.ofRows
private theorem box12077_2_gram38_run0_eq : (box12077_2_gram37_left.bind (run row12077Orientation.signs 3 0xb5a775a887ba)) = box12077_2_gram38_run0 := by decide +kernel

private theorem box12077_2_gram38_run : box12077_2_gram37_left.bind (run row12077Orientation.signs 3 0xb5a775a887ba) = box12077_2_gram38_run0 :=
  box12077_2_gram38_run0_eq

private def box12077_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram38_run0 0 0 8 10 (-51217778849279) false).map Grid.toRows)
private def box12077_2_gram38_left : Option (Grid 12) := box12077_2_gram38_leftRows.map Grid.ofRows
private theorem box12077_2_gram38_left_eq : splitChild? row12077Orientation.signs box12077_2_gram38_run0 0 0 8 10 (-51217778849279) false = box12077_2_gram38_left := by decide +kernel

private def box12077_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram38_run0 0 0 8 10 (-51217778849279) true).map Grid.toRows)
private def box12077_2_gram38_right : Option (Grid 12) := box12077_2_gram38_rightRows.map Grid.ofRows
private theorem box12077_2_gram38_right_eq : splitChild? row12077Orientation.signs box12077_2_gram38_run0 0 0 8 10 (-51217778849279) true = box12077_2_gram38_right := by decide +kernel

private def box12077_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram38_left.bind (run row12077Orientation.signs 20 0x9176619491746174613063a8a38787a674a691a497baa9b8a6b876b8a986a68587ba65b9a6b8b5a8))).map Grid.toRows)
private def box12077_2_gram39_run0 : Option (Grid 12) := box12077_2_gram39_run0Rows.map Grid.ofRows
private theorem box12077_2_gram39_run0_eq : (box12077_2_gram38_left.bind (run row12077Orientation.signs 20 0x9176619491746174613063a8a38787a674a691a497baa9b8a6b876b8a986a68587ba65b9a6b8b5a8)) = box12077_2_gram39_run0 := by decide +kernel

private theorem box12077_2_gram39_run : box12077_2_gram38_left.bind (run row12077Orientation.signs 20 0x9176619491746174613063a8a38787a674a691a497baa9b8a6b876b8a986a68587ba65b9a6b8b5a8) = box12077_2_gram39_run0 :=
  box12077_2_gram39_run0_eq

def box12077_2_gram39 : Tree 12 := .close 20 0x9176619491746174613063a8a38787a674a691a497baa9b8a6b876b8a986a68587ba65b9a6b8b5a8
private theorem box12077_2_gram39_checked : box12077_2_gram39.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram38_left = true :=
  Tree.checkToFrom_close_eq box12077_2_gram39_run (by decide +kernel)

private def box12077_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram38_right.bind (run row12077Orientation.signs 32 0x61a9a1b861b8b1a86198a1b791b781b7b1a781a761a7b1a4a19487a3b173917297bab4a9a9b8a6b876b8b3a8a3b7b3a7a9867295a68565b997b895b8b5a875a8b3a8a3b7b5a7b3a7a38787a387ba65b8b5a875a8b3a8a38787a3))).map Grid.toRows)
private def box12077_2_gram40_run0 : Option (Grid 12) := box12077_2_gram40_run0Rows.map Grid.ofRows
private theorem box12077_2_gram40_run0_eq : (box12077_2_gram38_right.bind (run row12077Orientation.signs 32 0x61a9a1b861b8b1a86198a1b791b781b7b1a781a761a7b1a4a19487a3b173917297bab4a9a9b8a6b876b8b3a8a3b7b3a7a9867295a68565b997b895b8b5a875a8b3a8a3b7b5a7b3a7a38787a387ba65b8b5a875a8b3a8a38787a3)) = box12077_2_gram40_run0 := by decide +kernel

private def box12077_2_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram40_run0.bind (run row12077Orientation.signs 13 0x61a9a1b861b8b1a86198a1b791b781b7b1a781a761a7b1a4a194))).map Grid.toRows)
private def box12077_2_gram40_run32 : Option (Grid 12) := box12077_2_gram40_run32Rows.map Grid.ofRows
private theorem box12077_2_gram40_run32_eq : (box12077_2_gram40_run0.bind (run row12077Orientation.signs 13 0x61a9a1b861b8b1a86198a1b791b781b7b1a781a761a7b1a4a194)) = box12077_2_gram40_run32 := by decide +kernel

private theorem box12077_2_gram40_run : box12077_2_gram38_right.bind (run row12077Orientation.signs 45 0x61a9a1b861b8b1a86198a1b791b781b7b1a781a761a7b1a4a19487a3b173917297bab4a9a9b8a6b876b8b3a8a3b7b3a7a9867295a68565b997b895b8b5a875a8b3a8a3b7b5a7b3a7a38787a387ba65b8b5a875a8b3a8a38787a3) = box12077_2_gram40_run32 :=
  run_from_eq row12077Orientation.signs 32 13 0x61a9a1b861b8b1a86198a1b791b781b7b1a781a761a7b1a4a19487a3b173917297bab4a9a9b8a6b876b8b3a8a3b7b3a7a9867295a68565b997b895b8b5a875a8b3a8a3b7b5a7b3a7a38787a387ba65b8b5a875a8b3a8a38787a3 box12077_2_gram40_run0_eq (box12077_2_gram40_run32_eq)

def box12077_2_gram40 : Tree 12 := .close 45 0x61a9a1b861b8b1a86198a1b791b781b7b1a781a761a7b1a4a19487a3b173917297bab4a9a9b8a6b876b8b3a8a3b7b3a7a9867295a68565b997b895b8b5a875a8b3a8a3b7b5a7b3a7a38787a387ba65b8b5a875a8b3a8a38787a3
private theorem box12077_2_gram40_checked : box12077_2_gram40.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram38_right = true :=
  Tree.checkToFrom_close_eq box12077_2_gram40_run (by decide +kernel)

def box12077_2_gram38 : Tree 12 := .split 3 0xb5a775a887ba 8 10 (-51217778849279) box12077_2_gram39 box12077_2_gram40
private theorem box12077_2_gram38_checked : box12077_2_gram38.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram37_left = true :=
  Tree.checkToFrom_split_eq box12077_2_gram38_run box12077_2_gram38_left_eq box12077_2_gram38_right_eq box12077_2_gram39_checked box12077_2_gram40_checked

private def box12077_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram37_right.bind (run row12077Orientation.signs 19 0x219691a461a4a1949164a1838163613063a8a3b7a986a6b8b3a8a3b7a6b9a9b8b3a8a3b7b3a7))).map Grid.toRows)
private def box12077_2_gram41_run0 : Option (Grid 12) := box12077_2_gram41_run0Rows.map Grid.ofRows
private theorem box12077_2_gram41_run0_eq : (box12077_2_gram37_right.bind (run row12077Orientation.signs 19 0x219691a461a4a1949164a1838163613063a8a3b7a986a6b8b3a8a3b7a6b9a9b8b3a8a3b7b3a7)) = box12077_2_gram41_run0 := by decide +kernel

private theorem box12077_2_gram41_run : box12077_2_gram37_right.bind (run row12077Orientation.signs 19 0x219691a461a4a1949164a1838163613063a8a3b7a986a6b8b3a8a3b7a6b9a9b8b3a8a3b7b3a7) = box12077_2_gram41_run0 :=
  box12077_2_gram41_run0_eq

def box12077_2_gram41 : Tree 12 := .close 19 0x219691a461a4a1949164a1838163613063a8a3b7a986a6b8b3a8a3b7a6b9a9b8b3a8a3b7b3a7
private theorem box12077_2_gram41_checked : box12077_2_gram41.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram37_right = true :=
  Tree.checkToFrom_close_eq box12077_2_gram41_run (by decide +kernel)

def box12077_2_gram37 : Tree 12 := .split 0 0x0 10 11 (-181253358242384) box12077_2_gram38 box12077_2_gram41
private theorem box12077_2_gram37_checked : box12077_2_gram37.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram36_left = true :=
  Tree.checkToFrom_split_eq box12077_2_gram37_run box12077_2_gram37_left_eq box12077_2_gram37_right_eq box12077_2_gram38_checked box12077_2_gram41_checked

private def box12077_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram36_right.bind (run row12077Orientation.signs 12 0xb3a8a3b7b3a7b3a8a3b7b3a7b3a8a3b7b3a7a6b8a985a085))).map Grid.toRows)
private def box12077_2_gram42_run0 : Option (Grid 12) := box12077_2_gram42_run0Rows.map Grid.ofRows
private theorem box12077_2_gram42_run0_eq : (box12077_2_gram36_right.bind (run row12077Orientation.signs 12 0xb3a8a3b7b3a7b3a8a3b7b3a7b3a8a3b7b3a7a6b8a985a085)) = box12077_2_gram42_run0 := by decide +kernel

private theorem box12077_2_gram42_run : box12077_2_gram36_right.bind (run row12077Orientation.signs 12 0xb3a8a3b7b3a7b3a8a3b7b3a7b3a8a3b7b3a7a6b8a985a085) = box12077_2_gram42_run0 :=
  box12077_2_gram42_run0_eq

private def box12077_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram42_run0 0 0 10 11 (-181253358242384) false).map Grid.toRows)
private def box12077_2_gram42_left : Option (Grid 12) := box12077_2_gram42_leftRows.map Grid.ofRows
private theorem box12077_2_gram42_left_eq : splitChild? row12077Orientation.signs box12077_2_gram42_run0 0 0 10 11 (-181253358242384) false = box12077_2_gram42_left := by decide +kernel

private def box12077_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram42_run0 0 0 10 11 (-181253358242384) true).map Grid.toRows)
private def box12077_2_gram42_right : Option (Grid 12) := box12077_2_gram42_rightRows.map Grid.ofRows
private theorem box12077_2_gram42_right_eq : splitChild? row12077Orientation.signs box12077_2_gram42_run0 0 0 10 11 (-181253358242384) true = box12077_2_gram42_right := by decide +kernel

private def box12077_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram42_left.bind (run row12077Orientation.signs 24 0x20414231403121303210219743a6729591a4a19497baa6b9a9b8a963a6b993b875a8b3a8a3b7b3a7a96487baa9b8a6b8))).map Grid.toRows)
private def box12077_2_gram43_run0 : Option (Grid 12) := box12077_2_gram43_run0Rows.map Grid.ofRows
private theorem box12077_2_gram43_run0_eq : (box12077_2_gram42_left.bind (run row12077Orientation.signs 24 0x20414231403121303210219743a6729591a4a19497baa6b9a9b8a963a6b993b875a8b3a8a3b7b3a7a96487baa9b8a6b8)) = box12077_2_gram43_run0 := by decide +kernel

private theorem box12077_2_gram43_run : box12077_2_gram42_left.bind (run row12077Orientation.signs 24 0x20414231403121303210219743a6729591a4a19497baa6b9a9b8a963a6b993b875a8b3a8a3b7b3a7a96487baa9b8a6b8) = box12077_2_gram43_run0 :=
  box12077_2_gram43_run0_eq

def box12077_2_gram43 : Tree 12 := .close 24 0x20414231403121303210219743a6729591a4a19497baa6b9a9b8a963a6b993b875a8b3a8a3b7b3a7a96487baa9b8a6b8
private theorem box12077_2_gram43_checked : box12077_2_gram43.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram42_left = true :=
  Tree.checkToFrom_close_eq box12077_2_gram43_run (by decide +kernel)

private def box12077_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram42_right.bind (run row12077Orientation.signs 22 0xb09690a460a4a074706476a3b083403174bab4a9a9b8a6b8a3b743a6a963a6b9a9b893b8a0b8b3a8a3b7b083))).map Grid.toRows)
private def box12077_2_gram44_run0 : Option (Grid 12) := box12077_2_gram44_run0Rows.map Grid.ofRows
private theorem box12077_2_gram44_run0_eq : (box12077_2_gram42_right.bind (run row12077Orientation.signs 22 0xb09690a460a4a074706476a3b083403174bab4a9a9b8a6b8a3b743a6a963a6b9a9b893b8a0b8b3a8a3b7b083)) = box12077_2_gram44_run0 := by decide +kernel

private theorem box12077_2_gram44_run : box12077_2_gram42_right.bind (run row12077Orientation.signs 22 0xb09690a460a4a074706476a3b083403174bab4a9a9b8a6b8a3b743a6a963a6b9a9b893b8a0b8b3a8a3b7b083) = box12077_2_gram44_run0 :=
  box12077_2_gram44_run0_eq

def box12077_2_gram44 : Tree 12 := .close 22 0xb09690a460a4a074706476a3b083403174bab4a9a9b8a6b8a3b743a6a963a6b9a9b893b8a0b8b3a8a3b7b083
private theorem box12077_2_gram44_checked : box12077_2_gram44.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram42_right = true :=
  Tree.checkToFrom_close_eq box12077_2_gram44_run (by decide +kernel)

def box12077_2_gram42 : Tree 12 := .split 12 0xb3a8a3b7b3a7b3a8a3b7b3a7b3a8a3b7b3a7a6b8a985a085 10 11 (-181253358242384) box12077_2_gram43 box12077_2_gram44
private theorem box12077_2_gram42_checked : box12077_2_gram42.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram36_right = true :=
  Tree.checkToFrom_split_eq box12077_2_gram42_run box12077_2_gram42_left_eq box12077_2_gram42_right_eq box12077_2_gram43_checked box12077_2_gram44_checked

def box12077_2_gram36 : Tree 12 := .split 1 0xa3b7 8 10 (-39396362540815) box12077_2_gram37 box12077_2_gram42
private theorem box12077_2_gram36_checked : box12077_2_gram36.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram35_left = true :=
  Tree.checkToFrom_split_eq box12077_2_gram36_run box12077_2_gram36_left_eq box12077_2_gram36_right_eq box12077_2_gram37_checked box12077_2_gram42_checked

private def box12077_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram35_right.bind (run row12077Orientation.signs 6 0x65b9b5a775a887baa6b9a9b8))).map Grid.toRows)
private def box12077_2_gram45_run0 : Option (Grid 12) := box12077_2_gram45_run0Rows.map Grid.ofRows
private theorem box12077_2_gram45_run0_eq : (box12077_2_gram35_right.bind (run row12077Orientation.signs 6 0x65b9b5a775a887baa6b9a9b8)) = box12077_2_gram45_run0 := by decide +kernel

private theorem box12077_2_gram45_run : box12077_2_gram35_right.bind (run row12077Orientation.signs 6 0x65b9b5a775a887baa6b9a9b8) = box12077_2_gram45_run0 :=
  box12077_2_gram45_run0_eq

private def box12077_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram45_run0 0 0 8 10 (-39396362540815) false).map Grid.toRows)
private def box12077_2_gram45_left : Option (Grid 12) := box12077_2_gram45_leftRows.map Grid.ofRows
private theorem box12077_2_gram45_left_eq : splitChild? row12077Orientation.signs box12077_2_gram45_run0 0 0 8 10 (-39396362540815) false = box12077_2_gram45_left := by decide +kernel

private def box12077_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram45_run0 0 0 8 10 (-39396362540815) true).map Grid.toRows)
private def box12077_2_gram45_right : Option (Grid 12) := box12077_2_gram45_rightRows.map Grid.ofRows
private theorem box12077_2_gram45_right_eq : splitChild? row12077Orientation.signs box12077_2_gram45_run0 0 0 8 10 (-39396362540815) true = box12077_2_gram45_right := by decide +kernel

private def box12077_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram45_left.bind (run row12077Orientation.signs 32 0xa194a1838163913232606130213093b860b8b3a863a8a3b792b6b286b2958295b0856085826550626032326095b865b8b5a8b3a860a8a3b7b5a7a083a05275a8b3a8a38787a6a37687baa6b8))).map Grid.toRows)
private def box12077_2_gram46_run0 : Option (Grid 12) := box12077_2_gram46_run0Rows.map Grid.ofRows
private theorem box12077_2_gram46_run0_eq : (box12077_2_gram45_left.bind (run row12077Orientation.signs 32 0xa194a1838163913232606130213093b860b8b3a863a8a3b792b6b286b2958295b0856085826550626032326095b865b8b5a8b3a860a8a3b7b5a7a083a05275a8b3a8a38787a6a37687baa6b8)) = box12077_2_gram46_run0 := by decide +kernel

private def box12077_2_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram46_run0.bind (run row12077Orientation.signs 6 0xa194a1838163913232606130))).map Grid.toRows)
private def box12077_2_gram46_run32 : Option (Grid 12) := box12077_2_gram46_run32Rows.map Grid.ofRows
private theorem box12077_2_gram46_run32_eq : (box12077_2_gram46_run0.bind (run row12077Orientation.signs 6 0xa194a1838163913232606130)) = box12077_2_gram46_run32 := by decide +kernel

private theorem box12077_2_gram46_run : box12077_2_gram45_left.bind (run row12077Orientation.signs 38 0xa194a1838163913232606130213093b860b8b3a863a8a3b792b6b286b2958295b0856085826550626032326095b865b8b5a8b3a860a8a3b7b5a7a083a05275a8b3a8a38787a6a37687baa6b8) = box12077_2_gram46_run32 :=
  run_from_eq row12077Orientation.signs 32 6 0xa194a1838163913232606130213093b860b8b3a863a8a3b792b6b286b2958295b0856085826550626032326095b865b8b5a8b3a860a8a3b7b5a7a083a05275a8b3a8a38787a6a37687baa6b8 box12077_2_gram46_run0_eq (box12077_2_gram46_run32_eq)

def box12077_2_gram46 : Tree 12 := .close 38 0xa194a1838163913232606130213093b860b8b3a863a8a3b792b6b286b2958295b0856085826550626032326095b865b8b5a8b3a860a8a3b7b5a7a083a05275a8b3a8a38787a6a37687baa6b8
private theorem box12077_2_gram46_checked : box12077_2_gram46.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram45_left = true :=
  Tree.checkToFrom_close_eq box12077_2_gram46_run (by decide +kernel)

private def box12077_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram45_right.bind (run row12077Orientation.signs 27 0xa164a1838163613063a8a3b76085a1949164506260323260613065b8b3a863a860a8a3b7b5a7a9b8a6b875a8b3a8a387a08587a3a083))).map Grid.toRows)
private def box12077_2_gram47_run0 : Option (Grid 12) := box12077_2_gram47_run0Rows.map Grid.ofRows
private theorem box12077_2_gram47_run0_eq : (box12077_2_gram45_right.bind (run row12077Orientation.signs 27 0xa164a1838163613063a8a3b76085a1949164506260323260613065b8b3a863a860a8a3b7b5a7a9b8a6b875a8b3a8a387a08587a3a083)) = box12077_2_gram47_run0 := by decide +kernel

private theorem box12077_2_gram47_run : box12077_2_gram45_right.bind (run row12077Orientation.signs 27 0xa164a1838163613063a8a3b76085a1949164506260323260613065b8b3a863a860a8a3b7b5a7a9b8a6b875a8b3a8a387a08587a3a083) = box12077_2_gram47_run0 :=
  box12077_2_gram47_run0_eq

def box12077_2_gram47 : Tree 12 := .close 27 0xa164a1838163613063a8a3b76085a1949164506260323260613065b8b3a863a860a8a3b7b5a7a9b8a6b875a8b3a8a387a08587a3a083
private theorem box12077_2_gram47_checked : box12077_2_gram47.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram45_right = true :=
  Tree.checkToFrom_close_eq box12077_2_gram47_run (by decide +kernel)

def box12077_2_gram45 : Tree 12 := .split 6 0x65b9b5a775a887baa6b9a9b8 8 10 (-39396362540815) box12077_2_gram46 box12077_2_gram47
private theorem box12077_2_gram45_checked : box12077_2_gram45.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram35_right = true :=
  Tree.checkToFrom_split_eq box12077_2_gram45_run box12077_2_gram45_left_eq box12077_2_gram45_right_eq box12077_2_gram46_checked box12077_2_gram47_checked

def box12077_2_gram35 : Tree 12 := .split 0 0x0 10 11 (-157610525625456) box12077_2_gram36 box12077_2_gram45
private theorem box12077_2_gram35_checked : box12077_2_gram35.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box12077_2_gram35_run box12077_2_gram35_left_eq box12077_2_gram35_right_eq box12077_2_gram36_checked box12077_2_gram45_checked

def box12077_2_gram17 : Tree 12 := .split 0 0x0 8 10 (-63039195157743) box12077_2_gram18 box12077_2_gram35
private theorem box12077_2_gram17_checked : box12077_2_gram17.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box12077_2_gram17_run box12077_2_gram17_left_eq box12077_2_gram17_right_eq box12077_2_gram18_checked box12077_2_gram35_checked

private theorem box12077_2_gram48_run : box12077_2_gram16_right.bind (run row12077Orientation.signs 0 0x0) = box12077_2_gram16_right :=
  run_from_zero row12077Orientation.signs 0 box12077_2_gram16_right

private def box12077_2_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram16_right 0 0 8 10 (-63039195157743) false).map Grid.toRows)
private def box12077_2_gram48_left : Option (Grid 12) := box12077_2_gram48_leftRows.map Grid.ofRows
private theorem box12077_2_gram48_left_eq : splitChild? row12077Orientation.signs box12077_2_gram16_right 0 0 8 10 (-63039195157743) false = box12077_2_gram48_left := by decide +kernel

private def box12077_2_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram16_right 0 0 8 10 (-63039195157743) true).map Grid.toRows)
private def box12077_2_gram48_right : Option (Grid 12) := box12077_2_gram48_rightRows.map Grid.ofRows
private theorem box12077_2_gram48_right_eq : splitChild? row12077Orientation.signs box12077_2_gram16_right 0 0 8 10 (-63039195157743) true = box12077_2_gram48_right := by decide +kernel

private def box12077_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram48_left.bind (run row12077Orientation.signs 8 0xb9a6ba86a986a685a6b9a9b865b8b5a8))).map Grid.toRows)
private def box12077_2_gram49_run0 : Option (Grid 12) := box12077_2_gram49_run0Rows.map Grid.ofRows
private theorem box12077_2_gram49_run0_eq : (box12077_2_gram48_left.bind (run row12077Orientation.signs 8 0xb9a6ba86a986a685a6b9a9b865b8b5a8)) = box12077_2_gram49_run0 := by decide +kernel

private theorem box12077_2_gram49_run : box12077_2_gram48_left.bind (run row12077Orientation.signs 8 0xb9a6ba86a986a685a6b9a9b865b8b5a8) = box12077_2_gram49_run0 :=
  box12077_2_gram49_run0_eq

def box12077_2_gram49 : Tree 12 := .close 8 0xb9a6ba86a986a685a6b9a9b865b8b5a8
private theorem box12077_2_gram49_checked : box12077_2_gram49.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram48_left = true :=
  Tree.checkToFrom_close_eq box12077_2_gram49_run (by decide +kernel)

private def box12077_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram48_right.bind (run row12077Orientation.signs 10 0xa083a376a6b8a6b9a9b8a0b8b0a8a685a085a083))).map Grid.toRows)
private def box12077_2_gram50_run0 : Option (Grid 12) := box12077_2_gram50_run0Rows.map Grid.ofRows
private theorem box12077_2_gram50_run0_eq : (box12077_2_gram48_right.bind (run row12077Orientation.signs 10 0xa083a376a6b8a6b9a9b8a0b8b0a8a685a085a083)) = box12077_2_gram50_run0 := by decide +kernel

private theorem box12077_2_gram50_run : box12077_2_gram48_right.bind (run row12077Orientation.signs 10 0xa083a376a6b8a6b9a9b8a0b8b0a8a685a085a083) = box12077_2_gram50_run0 :=
  box12077_2_gram50_run0_eq

private def box12077_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram50_run0 0 0 10 11 (-63039195157743) false).map Grid.toRows)
private def box12077_2_gram50_left : Option (Grid 12) := box12077_2_gram50_leftRows.map Grid.ofRows
private theorem box12077_2_gram50_left_eq : splitChild? row12077Orientation.signs box12077_2_gram50_run0 0 0 10 11 (-63039195157743) false = box12077_2_gram50_left := by decide +kernel

private def box12077_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram50_run0 0 0 10 11 (-63039195157743) true).map Grid.toRows)
private def box12077_2_gram50_right : Option (Grid 12) := box12077_2_gram50_rightRows.map Grid.ofRows
private theorem box12077_2_gram50_right_eq : splitChild? row12077Orientation.signs box12077_2_gram50_run0 0 0 10 11 (-63039195157743) true = box12077_2_gram50_right := by decide +kernel

private def box12077_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram50_left.bind (run row12077Orientation.signs 7 0x65b865b9b5a790b675a860a887ba))).map Grid.toRows)
private def box12077_2_gram51_run0 : Option (Grid 12) := box12077_2_gram51_run0Rows.map Grid.ofRows
private theorem box12077_2_gram51_run0_eq : (box12077_2_gram50_left.bind (run row12077Orientation.signs 7 0x65b865b9b5a790b675a860a887ba)) = box12077_2_gram51_run0 := by decide +kernel

private theorem box12077_2_gram51_run : box12077_2_gram50_left.bind (run row12077Orientation.signs 7 0x65b865b9b5a790b675a860a887ba) = box12077_2_gram51_run0 :=
  box12077_2_gram51_run0_eq

private def box12077_2_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram51_run0 0 0 8 10 (-39396362540815) false).map Grid.toRows)
private def box12077_2_gram51_left : Option (Grid 12) := box12077_2_gram51_leftRows.map Grid.ofRows
private theorem box12077_2_gram51_left_eq : splitChild? row12077Orientation.signs box12077_2_gram51_run0 0 0 8 10 (-39396362540815) false = box12077_2_gram51_left := by decide +kernel

private def box12077_2_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_2_gram51_run0 0 0 8 10 (-39396362540815) true).map Grid.toRows)
private def box12077_2_gram51_right : Option (Grid 12) := box12077_2_gram51_rightRows.map Grid.ofRows
private theorem box12077_2_gram51_right_eq : splitChild? row12077Orientation.signs box12077_2_gram51_run0 0 0 8 10 (-39396362540815) true = box12077_2_gram51_right := by decide +kernel

private def box12077_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram51_left.bind (run row12077Orientation.signs 2 0xba86a685))).map Grid.toRows)
private def box12077_2_gram52_run0 : Option (Grid 12) := box12077_2_gram52_run0Rows.map Grid.ofRows
private theorem box12077_2_gram52_run0_eq : (box12077_2_gram51_left.bind (run row12077Orientation.signs 2 0xba86a685)) = box12077_2_gram52_run0 := by decide +kernel

private theorem box12077_2_gram52_run : box12077_2_gram51_left.bind (run row12077Orientation.signs 2 0xba86a685) = box12077_2_gram52_run0 :=
  box12077_2_gram52_run0_eq

def box12077_2_gram52 : Tree 12 := .close 2 0xba86a685
private theorem box12077_2_gram52_checked : box12077_2_gram52.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram51_left = true :=
  Tree.checkToFrom_close_eq box12077_2_gram52_run (by decide +kernel)

private def box12077_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram51_right.bind (run row12077Orientation.signs 30 0xa094a0644031431090b64095603240313260431054ba60a8b49890b64095905450626032326084ba54bab4a9a9b8a6b8a0b890b8b0a860a8a685a083))).map Grid.toRows)
private def box12077_2_gram53_run0 : Option (Grid 12) := box12077_2_gram53_run0Rows.map Grid.ofRows
private theorem box12077_2_gram53_run0_eq : (box12077_2_gram51_right.bind (run row12077Orientation.signs 30 0xa094a0644031431090b64095603240313260431054ba60a8b49890b64095905450626032326084ba54bab4a9a9b8a6b8a0b890b8b0a860a8a685a083)) = box12077_2_gram53_run0 := by decide +kernel

private theorem box12077_2_gram53_run : box12077_2_gram51_right.bind (run row12077Orientation.signs 30 0xa094a0644031431090b64095603240313260431054ba60a8b49890b64095905450626032326084ba54bab4a9a9b8a6b8a0b890b8b0a860a8a685a083) = box12077_2_gram53_run0 :=
  box12077_2_gram53_run0_eq

def box12077_2_gram53 : Tree 12 := .close 30 0xa094a0644031431090b64095603240313260431054ba60a8b49890b64095905450626032326084ba54bab4a9a9b8a6b8a0b890b8b0a860a8a685a083
private theorem box12077_2_gram53_checked : box12077_2_gram53.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram51_right = true :=
  Tree.checkToFrom_close_eq box12077_2_gram53_run (by decide +kernel)

def box12077_2_gram51 : Tree 12 := .split 7 0x65b865b9b5a790b675a860a887ba 8 10 (-39396362540815) box12077_2_gram52 box12077_2_gram53
private theorem box12077_2_gram51_checked : box12077_2_gram51.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram50_left = true :=
  Tree.checkToFrom_split_eq box12077_2_gram51_run box12077_2_gram51_left_eq box12077_2_gram51_right_eq box12077_2_gram52_checked box12077_2_gram53_checked

private def box12077_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram50_right.bind (run row12077Orientation.signs 32 0xa06460a2a652403165a0a260431060b8b0a880a640a6a062a6526032403160b8b0a860a8a286a0833260a25043ba65a8b3a860a8a3765092a380a6b8a0b890b8b0a8))).map Grid.toRows)
private def box12077_2_gram54_run0 : Option (Grid 12) := box12077_2_gram54_run0Rows.map Grid.ofRows
private theorem box12077_2_gram54_run0_eq : (box12077_2_gram50_right.bind (run row12077Orientation.signs 32 0xa06460a2a652403165a0a260431060b8b0a880a640a6a062a6526032403160b8b0a860a8a286a0833260a25043ba65a8b3a860a8a3765092a380a6b8a0b890b8b0a8)) = box12077_2_gram54_run0 := by decide +kernel

private def box12077_2_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_2_gram54_run0.bind (run row12077Orientation.signs 1 0xa064))).map Grid.toRows)
private def box12077_2_gram54_run32 : Option (Grid 12) := box12077_2_gram54_run32Rows.map Grid.ofRows
private theorem box12077_2_gram54_run32_eq : (box12077_2_gram54_run0.bind (run row12077Orientation.signs 1 0xa064)) = box12077_2_gram54_run32 := by decide +kernel

private theorem box12077_2_gram54_run : box12077_2_gram50_right.bind (run row12077Orientation.signs 33 0xa06460a2a652403165a0a260431060b8b0a880a640a6a062a6526032403160b8b0a860a8a286a0833260a25043ba65a8b3a860a8a3765092a380a6b8a0b890b8b0a8) = box12077_2_gram54_run32 :=
  run_from_eq row12077Orientation.signs 32 1 0xa06460a2a652403165a0a260431060b8b0a880a640a6a062a6526032403160b8b0a860a8a286a0833260a25043ba65a8b3a860a8a3765092a380a6b8a0b890b8b0a8 box12077_2_gram54_run0_eq (box12077_2_gram54_run32_eq)

def box12077_2_gram54 : Tree 12 := .close 33 0xa06460a2a652403165a0a260431060b8b0a880a640a6a062a6526032403160b8b0a860a8a286a0833260a25043ba65a8b3a860a8a3765092a380a6b8a0b890b8b0a8
private theorem box12077_2_gram54_checked : box12077_2_gram54.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram50_right = true :=
  Tree.checkToFrom_close_eq box12077_2_gram54_run (by decide +kernel)

def box12077_2_gram50 : Tree 12 := .split 10 0xa083a376a6b8a6b9a9b8a0b8b0a8a685a085a083 10 11 (-63039195157743) box12077_2_gram51 box12077_2_gram54
private theorem box12077_2_gram50_checked : box12077_2_gram50.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram48_right = true :=
  Tree.checkToFrom_split_eq box12077_2_gram50_run box12077_2_gram50_left_eq box12077_2_gram50_right_eq box12077_2_gram51_checked box12077_2_gram54_checked

def box12077_2_gram48 : Tree 12 := .split 0 0x0 8 10 (-63039195157743) box12077_2_gram49 box12077_2_gram50
private theorem box12077_2_gram48_checked : box12077_2_gram48.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box12077_2_gram48_run box12077_2_gram48_left_eq box12077_2_gram48_right_eq box12077_2_gram49_checked box12077_2_gram50_checked

def box12077_2_gram16 : Tree 12 := .split 0 0x0 10 11 (-110324860391599) box12077_2_gram17 box12077_2_gram48
theorem box12077_2_gram16_checked : box12077_2_gram16.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12077_2_gram16_run box12077_2_gram16_left_eq box12077_2_gram16_right_eq box12077_2_gram17_checked box12077_2_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
