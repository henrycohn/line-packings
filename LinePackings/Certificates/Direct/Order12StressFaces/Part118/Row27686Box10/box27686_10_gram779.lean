module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram778_left.bind (run row27686Orientation.signs 12 0x5041403143714351a941974195419173a471547163717031))).map Grid.toRows)
private def box27686_10_gram779_run0 : Option (Grid 12) := box27686_10_gram779_run0Rows.map Grid.ofRows
private theorem box27686_10_gram779_run0_eq : (box27686_10_gram778_left.bind (run row27686Orientation.signs 12 0x5041403143714351a941974195419173a471547163717031)) = box27686_10_gram779_run0 := by decide +kernel

private theorem box27686_10_gram779_run : box27686_10_gram778_left.bind (run row27686Orientation.signs 12 0x5041403143714351a941974195419173a471547163717031) = box27686_10_gram779_run0 :=
  box27686_10_gram779_run0_eq

private def box27686_10_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram779_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram779_left : Option (Grid 12) := box27686_10_gram779_leftRows.map Grid.ofRows
private theorem box27686_10_gram779_left_eq : splitChild? row27686Orientation.signs box27686_10_gram779_run0 0 0 1 10 (135756195730783) false = box27686_10_gram779_left := by decide +kernel

private def box27686_10_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram779_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram779_right : Option (Grid 12) := box27686_10_gram779_rightRows.map Grid.ofRows
private theorem box27686_10_gram779_right_eq : splitChild? row27686Orientation.signs box27686_10_gram779_run0 0 0 1 10 (135756195730783) true = box27686_10_gram779_right := by decide +kernel

private def box27686_10_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram779_left.bind (run row27686Orientation.signs 5 0xa98387a3a341a471a051))).map Grid.toRows)
private def box27686_10_gram780_run0 : Option (Grid 12) := box27686_10_gram780_run0Rows.map Grid.ofRows
private theorem box27686_10_gram780_run0_eq : (box27686_10_gram779_left.bind (run row27686Orientation.signs 5 0xa98387a3a341a471a051)) = box27686_10_gram780_run0 := by decide +kernel

private theorem box27686_10_gram780_run : box27686_10_gram779_left.bind (run row27686Orientation.signs 5 0xa98387a3a341a471a051) = box27686_10_gram780_run0 :=
  box27686_10_gram780_run0_eq

private def box27686_10_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram780_run0 0 0 3 7 (49537980528146) false).map Grid.toRows)
private def box27686_10_gram780_left : Option (Grid 12) := box27686_10_gram780_leftRows.map Grid.ofRows
private theorem box27686_10_gram780_left_eq : splitChild? row27686Orientation.signs box27686_10_gram780_run0 0 0 3 7 (49537980528146) false = box27686_10_gram780_left := by decide +kernel

private def box27686_10_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram780_run0 0 0 3 7 (49537980528146) true).map Grid.toRows)
private def box27686_10_gram780_right : Option (Grid 12) := box27686_10_gram780_rightRows.map Grid.ofRows
private theorem box27686_10_gram780_right_eq : splitChild? row27686Orientation.signs box27686_10_gram780_run0 0 0 3 7 (49537980528146) true = box27686_10_gram780_right := by decide +kernel

private def box27686_10_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram780_left.bind (run row27686Orientation.signs 20 0x9174978387a18193917391749783987398a087a3a9839871a341a9409740a0738073914343717031))).map Grid.toRows)
private def box27686_10_gram781_run0 : Option (Grid 12) := box27686_10_gram781_run0Rows.map Grid.ofRows
private theorem box27686_10_gram781_run0_eq : (box27686_10_gram780_left.bind (run row27686Orientation.signs 20 0x9174978387a18193917391749783987398a087a3a9839871a341a9409740a0738073914343717031)) = box27686_10_gram781_run0 := by decide +kernel

private theorem box27686_10_gram781_run : box27686_10_gram780_left.bind (run row27686Orientation.signs 20 0x9174978387a18193917391749783987398a087a3a9839871a341a9409740a0738073914343717031) = box27686_10_gram781_run0 :=
  box27686_10_gram781_run0_eq

def box27686_10_gram781 : Tree 12 := .close 20 0x9174978387a18193917391749783987398a087a3a9839871a341a9409740a0738073914343717031
private theorem box27686_10_gram781_checked : box27686_10_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram780_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram781_run (by decide +kernel)

private def box27686_10_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram780_right.bind (run row27686Orientation.signs 23 0x91749783917387a18193978398739173917497a387a3a983a341a490a98398a0a94097409830a073807343717031))).map Grid.toRows)
private def box27686_10_gram782_run0 : Option (Grid 12) := box27686_10_gram782_run0Rows.map Grid.ofRows
private theorem box27686_10_gram782_run0_eq : (box27686_10_gram780_right.bind (run row27686Orientation.signs 23 0x91749783917387a18193978398739173917497a387a3a983a341a490a98398a0a94097409830a073807343717031)) = box27686_10_gram782_run0 := by decide +kernel

private theorem box27686_10_gram782_run : box27686_10_gram780_right.bind (run row27686Orientation.signs 23 0x91749783917387a18193978398739173917497a387a3a983a341a490a98398a0a94097409830a073807343717031) = box27686_10_gram782_run0 :=
  box27686_10_gram782_run0_eq

def box27686_10_gram782 : Tree 12 := .close 23 0x91749783917387a18193978398739173917497a387a3a983a341a490a98398a0a94097409830a073807343717031
private theorem box27686_10_gram782_checked : box27686_10_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram780_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram782_run (by decide +kernel)

def box27686_10_gram780 : Tree 12 := .split 5 0xa98387a3a341a471a051 3 7 (49537980528146) box27686_10_gram781 box27686_10_gram782
private theorem box27686_10_gram780_checked : box27686_10_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram779_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram780_run box27686_10_gram780_left_eq box27686_10_gram780_right_eq box27686_10_gram781_checked box27686_10_gram782_checked

private def box27686_10_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram779_right.bind (run row27686Orientation.signs 6 0x98a3a940a073a341a471a051))).map Grid.toRows)
private def box27686_10_gram783_run0 : Option (Grid 12) := box27686_10_gram783_run0Rows.map Grid.ofRows
private theorem box27686_10_gram783_run0_eq : (box27686_10_gram779_right.bind (run row27686Orientation.signs 6 0x98a3a940a073a341a471a051)) = box27686_10_gram783_run0 := by decide +kernel

private theorem box27686_10_gram783_run : box27686_10_gram779_right.bind (run row27686Orientation.signs 6 0x98a3a940a073a341a471a051) = box27686_10_gram783_run0 :=
  box27686_10_gram783_run0_eq

private def box27686_10_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram783_run0 0 0 3 7 (49537980528146) false).map Grid.toRows)
private def box27686_10_gram783_left : Option (Grid 12) := box27686_10_gram783_leftRows.map Grid.ofRows
private theorem box27686_10_gram783_left_eq : splitChild? row27686Orientation.signs box27686_10_gram783_run0 0 0 3 7 (49537980528146) false = box27686_10_gram783_left := by decide +kernel

private def box27686_10_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram783_run0 0 0 3 7 (49537980528146) true).map Grid.toRows)
private def box27686_10_gram783_right : Option (Grid 12) := box27686_10_gram783_rightRows.map Grid.ofRows
private theorem box27686_10_gram783_right_eq : splitChild? row27686Orientation.signs box27686_10_gram783_run0 0 0 3 7 (49537980528146) true = box27686_10_gram783_right := by decide +kernel

private def box27686_10_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram783_left.bind (run row27686Orientation.signs 22 0x984084a787938493a27332a098408493a27380739840974084a787a38493a3414031327080a3a07343717031))).map Grid.toRows)
private def box27686_10_gram784_run0 : Option (Grid 12) := box27686_10_gram784_run0Rows.map Grid.ofRows
private theorem box27686_10_gram784_run0_eq : (box27686_10_gram783_left.bind (run row27686Orientation.signs 22 0x984084a787938493a27332a098408493a27380739840974084a787a38493a3414031327080a3a07343717031)) = box27686_10_gram784_run0 := by decide +kernel

private theorem box27686_10_gram784_run : box27686_10_gram783_left.bind (run row27686Orientation.signs 22 0x984084a787938493a27332a098408493a27380739840974084a787a38493a3414031327080a3a07343717031) = box27686_10_gram784_run0 :=
  box27686_10_gram784_run0_eq

private def box27686_10_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram784_run0 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram784_left : Option (Grid 12) := box27686_10_gram784_leftRows.map Grid.ofRows
private theorem box27686_10_gram784_left_eq : splitChild? row27686Orientation.signs box27686_10_gram784_run0 0 0 1 10 (147433459880093) false = box27686_10_gram784_left := by decide +kernel

private def box27686_10_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram784_run0 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram784_right : Option (Grid 12) := box27686_10_gram784_rightRows.map Grid.ofRows
private theorem box27686_10_gram784_right_eq : splitChild? row27686Orientation.signs box27686_10_gram784_run0 0 0 1 10 (147433459880093) true = box27686_10_gram784_right := by decide +kernel

private def box27686_10_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram784_left.bind (run row27686Orientation.signs 19 0x93a898a3a9839873a341a94043a787a390a3a983a073a341a490a940a983a073a471a051a341))).map Grid.toRows)
private def box27686_10_gram785_run0 : Option (Grid 12) := box27686_10_gram785_run0Rows.map Grid.ofRows
private theorem box27686_10_gram785_run0_eq : (box27686_10_gram784_left.bind (run row27686Orientation.signs 19 0x93a898a3a9839873a341a94043a787a390a3a983a073a341a490a940a983a073a471a051a341)) = box27686_10_gram785_run0 := by decide +kernel

private theorem box27686_10_gram785_run : box27686_10_gram784_left.bind (run row27686Orientation.signs 19 0x93a898a3a9839873a341a94043a787a390a3a983a073a341a490a940a983a073a471a051a341) = box27686_10_gram785_run0 :=
  box27686_10_gram785_run0_eq

def box27686_10_gram785 : Tree 12 := .close 19 0x93a898a3a9839873a341a94043a787a390a3a983a073a341a490a940a983a073a471a051a341
private theorem box27686_10_gram785_checked : box27686_10_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram784_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram785_run (by decide +kernel)

private def box27686_10_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram784_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a98398739671a651a341a62186217621632132a0a9409740914043a761a5a27382732173a07376a2a3414031a62132a0a49043a761a5a67587a375a390a370a38793a9839873a273217363725371a3414031a62132a0a490a940974043a761a5a67587a375a390a370a38793a983a2732173a073a34132a0a940984084a787a3a273a471a051a34132a0))).map Grid.toRows)
private def box27686_10_gram786_run0 : Option (Grid 12) := box27686_10_gram786_run0Rows.map Grid.ofRows
private theorem box27686_10_gram786_run0_eq : (box27686_10_gram784_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a98398739671a651a341a62186217621632132a0a9409740914043a761a5a27382732173a07376a2a3414031a62132a0a49043a761a5a67587a375a390a370a38793a9839873a273217363725371a3414031a62132a0a490a940974043a761a5a67587a375a390a370a38793a983a2732173a073a34132a0a940984084a787a3a273a471a051a34132a0)) = box27686_10_gram786_run0 := by decide +kernel

private def box27686_10_gram786_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram786_run0.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a98398739671a651a341a62186217621632132a0a9409740914043a761a5a27382732173a07376a2a3414031a62132a0a49043a761a5a67587a375a390a370a38793a9839873a2732173))).map Grid.toRows)
private def box27686_10_gram786_run32 : Option (Grid 12) := box27686_10_gram786_run32Rows.map Grid.ofRows
private theorem box27686_10_gram786_run32_eq : (box27686_10_gram786_run0.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a98398739671a651a341a62186217621632132a0a9409740914043a761a5a27382732173a07376a2a3414031a62132a0a49043a761a5a67587a375a390a370a38793a9839873a2732173)) = box27686_10_gram786_run32 := by decide +kernel

private def box27686_10_gram786_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram786_run32.bind (run row27686Orientation.signs 9 0x63a996b898b696a3a98398739671a651a341))).map Grid.toRows)
private def box27686_10_gram786_run64 : Option (Grid 12) := box27686_10_gram786_run64Rows.map Grid.ofRows
private theorem box27686_10_gram786_run64_eq : (box27686_10_gram786_run32.bind (run row27686Orientation.signs 9 0x63a996b898b696a3a98398739671a651a341)) = box27686_10_gram786_run64 := by decide +kernel

private theorem box27686_10_gram786_run : box27686_10_gram784_right.bind (run row27686Orientation.signs 73 0x63a996b898b696a3a98398739671a651a341a62186217621632132a0a9409740914043a761a5a27382732173a07376a2a3414031a62132a0a49043a761a5a67587a375a390a370a38793a9839873a273217363725371a3414031a62132a0a490a940974043a761a5a67587a375a390a370a38793a983a2732173a073a34132a0a940984084a787a3a273a471a051a34132a0) = box27686_10_gram786_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x63a996b898b696a3a98398739671a651a341a62186217621632132a0a9409740914043a761a5a27382732173a07376a2a3414031a62132a0a49043a761a5a67587a375a390a370a38793a9839873a273217363725371a3414031a62132a0a490a940974043a761a5a67587a375a390a370a38793a983a2732173a073a34132a0a940984084a787a3a273a471a051a34132a0 box27686_10_gram786_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x63a996b898b696a3a98398739671a651a341a62186217621632132a0a9409740914043a761a5a27382732173a07376a2a3414031a62132a0a49043a761a5a67587a375a390a370a38793a9839873a2732173 box27686_10_gram786_run32_eq (box27686_10_gram786_run64_eq))

def box27686_10_gram786 : Tree 12 := .close 73 0x63a996b898b696a3a98398739671a651a341a62186217621632132a0a9409740914043a761a5a27382732173a07376a2a3414031a62132a0a49043a761a5a67587a375a390a370a38793a9839873a273217363725371a3414031a62132a0a490a940974043a761a5a67587a375a390a370a38793a983a2732173a073a34132a0a940984084a787a3a273a471a051a34132a0
private theorem box27686_10_gram786_checked : box27686_10_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram784_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram786_run (by decide +kernel)

def box27686_10_gram784 : Tree 12 := .split 22 0x984084a787938493a27332a098408493a27380739840974084a787a38493a3414031327080a3a07343717031 1 10 (147433459880093) box27686_10_gram785 box27686_10_gram786
private theorem box27686_10_gram784_checked : box27686_10_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram783_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram784_run box27686_10_gram784_left_eq box27686_10_gram784_right_eq box27686_10_gram785_checked box27686_10_gram786_checked

private def box27686_10_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram783_right.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a087938493a27332a098408493a27332a0984097408493a273917380735431403132a084a787a3a27363714371327175317031))).map Grid.toRows)
private def box27686_10_gram787_run0 : Option (Grid 12) := box27686_10_gram787_run0Rows.map Grid.ofRows
private theorem box27686_10_gram787_run0_eq : (box27686_10_gram783_right.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a087938493a27332a098408493a27332a0984097408493a273917380735431403132a084a787a3a27363714371327175317031)) = box27686_10_gram787_run0 := by decide +kernel

private def box27686_10_gram787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram787_run0.bind (run row27686Orientation.signs 5 0xa27332a0a27332a0a273))).map Grid.toRows)
private def box27686_10_gram787_run32 : Option (Grid 12) := box27686_10_gram787_run32Rows.map Grid.ofRows
private theorem box27686_10_gram787_run32_eq : (box27686_10_gram787_run0.bind (run row27686Orientation.signs 5 0xa27332a0a27332a0a273)) = box27686_10_gram787_run32 := by decide +kernel

private theorem box27686_10_gram787_run : box27686_10_gram783_right.bind (run row27686Orientation.signs 37 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a087938493a27332a098408493a27332a0984097408493a273917380735431403132a084a787a3a27363714371327175317031) = box27686_10_gram787_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a087938493a27332a098408493a27332a0984097408493a273917380735431403132a084a787a3a27363714371327175317031 box27686_10_gram787_run0_eq (box27686_10_gram787_run32_eq)

private def box27686_10_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram787_run32 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram787_left : Option (Grid 12) := box27686_10_gram787_leftRows.map Grid.ofRows
private theorem box27686_10_gram787_left_eq : splitChild? row27686Orientation.signs box27686_10_gram787_run32 0 0 1 10 (147433459880093) false = box27686_10_gram787_left := by decide +kernel

private def box27686_10_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram787_run32 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram787_right : Option (Grid 12) := box27686_10_gram787_rightRows.map Grid.ofRows
private theorem box27686_10_gram787_right_eq : splitChild? row27686Orientation.signs box27686_10_gram787_run32 0 0 1 10 (147433459880093) true = box27686_10_gram787_right := by decide +kernel

private def box27686_10_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram787_left.bind (run row27686Orientation.signs 18 0x93a898a3a9839873a34198a0a490a94087a390a3a983a0734351a341a94054a1a471a051))).map Grid.toRows)
private def box27686_10_gram788_run0 : Option (Grid 12) := box27686_10_gram788_run0Rows.map Grid.ofRows
private theorem box27686_10_gram788_run0_eq : (box27686_10_gram787_left.bind (run row27686Orientation.signs 18 0x93a898a3a9839873a34198a0a490a94087a390a3a983a0734351a341a94054a1a471a051)) = box27686_10_gram788_run0 := by decide +kernel

private theorem box27686_10_gram788_run : box27686_10_gram787_left.bind (run row27686Orientation.signs 18 0x93a898a3a9839873a34198a0a490a94087a390a3a983a0734351a341a94054a1a471a051) = box27686_10_gram788_run0 :=
  box27686_10_gram788_run0_eq

def box27686_10_gram788 : Tree 12 := .close 18 0x93a898a3a9839873a34198a0a490a94087a390a3a983a0734351a341a94054a1a471a051
private theorem box27686_10_gram788_checked : box27686_10_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram787_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram788_run (by decide +kernel)

private def box27686_10_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram787_right.bind (run row27686Orientation.signs 32 0x529696a595a392a3a693a983968398735273a3829562967153718261a651a34186217621632192a032a0a490a9409740914086b996a591a561a5a675437587a395a375a390a370a38193a98398739573a273827352732173a07376a25371a34154314031a62132a0a490a940974043a782a791a561a5a67587a375a390a370a3a98398739573a2732173a07363725371a3414031a62132a0a940974043a761a5a67575a390a38793a983a27392732173a07353714351a341403132a0a9409840974084a743a7437587a370a3a273a07375a154a1a471a051a34132a0))).map Grid.toRows)
private def box27686_10_gram789_run0 : Option (Grid 12) := box27686_10_gram789_run0Rows.map Grid.ofRows
private theorem box27686_10_gram789_run0_eq : (box27686_10_gram787_right.bind (run row27686Orientation.signs 32 0x529696a595a392a3a693a983968398735273a3829562967153718261a651a34186217621632192a032a0a490a9409740914086b996a591a561a5a675437587a395a375a390a370a38193a98398739573a273827352732173a07376a25371a34154314031a62132a0a490a940974043a782a791a561a5a67587a375a390a370a3a98398739573a2732173a07363725371a3414031a62132a0a940974043a761a5a67575a390a38793a983a27392732173a07353714351a341403132a0a9409840974084a743a7437587a370a3a273a07375a154a1a471a051a34132a0)) = box27686_10_gram789_run0 := by decide +kernel

private def box27686_10_gram789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram789_run0.bind (run row27686Orientation.signs 32 0x529696a595a392a3a693a983968398735273a3829562967153718261a651a34186217621632192a032a0a490a9409740914086b996a591a561a5a675437587a395a375a390a370a38193a98398739573a273827352732173a07376a25371a34154314031a62132a0a490a940974043a782a791a561a5a67587a375a390a370a3a98398739573a2732173a07363725371a3414031a62132a0a9409740))).map Grid.toRows)
private def box27686_10_gram789_run32 : Option (Grid 12) := box27686_10_gram789_run32Rows.map Grid.ofRows
private theorem box27686_10_gram789_run32_eq : (box27686_10_gram789_run0.bind (run row27686Orientation.signs 32 0x529696a595a392a3a693a983968398735273a3829562967153718261a651a34186217621632192a032a0a490a9409740914086b996a591a561a5a675437587a395a375a390a370a38193a98398739573a273827352732173a07376a25371a34154314031a62132a0a490a940974043a782a791a561a5a67587a375a390a370a3a98398739573a2732173a07363725371a3414031a62132a0a9409740)) = box27686_10_gram789_run32 := by decide +kernel

private def box27686_10_gram789_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram789_run32.bind (run row27686Orientation.signs 32 0x529696a595a392a3a693a983968398735273a3829562967153718261a651a34186217621632192a032a0a490a9409740914086b996a591a561a5a675437587a395a375a390a370a38193a98398739573a273827352732173a07376a2))).map Grid.toRows)
private def box27686_10_gram789_run64 : Option (Grid 12) := box27686_10_gram789_run64Rows.map Grid.ofRows
private theorem box27686_10_gram789_run64_eq : (box27686_10_gram789_run32.bind (run row27686Orientation.signs 32 0x529696a595a392a3a693a983968398735273a3829562967153718261a651a34186217621632192a032a0a490a9409740914086b996a591a561a5a675437587a395a375a390a370a38193a98398739573a273827352732173a07376a2)) = box27686_10_gram789_run64 := by decide +kernel

private def box27686_10_gram789_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram789_run64.bind (run row27686Orientation.signs 14 0x529696a595a392a3a693a983968398735273a3829562967153718261))).map Grid.toRows)
private def box27686_10_gram789_run96 : Option (Grid 12) := box27686_10_gram789_run96Rows.map Grid.ofRows
private theorem box27686_10_gram789_run96_eq : (box27686_10_gram789_run64.bind (run row27686Orientation.signs 14 0x529696a595a392a3a693a983968398735273a3829562967153718261)) = box27686_10_gram789_run96 := by decide +kernel

private theorem box27686_10_gram789_run : box27686_10_gram787_right.bind (run row27686Orientation.signs 110 0x529696a595a392a3a693a983968398735273a3829562967153718261a651a34186217621632192a032a0a490a9409740914086b996a591a561a5a675437587a395a375a390a370a38193a98398739573a273827352732173a07376a25371a34154314031a62132a0a490a940974043a782a791a561a5a67587a375a390a370a3a98398739573a2732173a07363725371a3414031a62132a0a940974043a761a5a67575a390a38793a983a27392732173a07353714351a341403132a0a9409840974084a743a7437587a370a3a273a07375a154a1a471a051a34132a0) = box27686_10_gram789_run96 :=
  run_from_eq row27686Orientation.signs 32 78 0x529696a595a392a3a693a983968398735273a3829562967153718261a651a34186217621632192a032a0a490a9409740914086b996a591a561a5a675437587a395a375a390a370a38193a98398739573a273827352732173a07376a25371a34154314031a62132a0a490a940974043a782a791a561a5a67587a375a390a370a3a98398739573a2732173a07363725371a3414031a62132a0a940974043a761a5a67575a390a38793a983a27392732173a07353714351a341403132a0a9409840974084a743a7437587a370a3a273a07375a154a1a471a051a34132a0 box27686_10_gram789_run0_eq (run_from_eq row27686Orientation.signs 32 46 0x529696a595a392a3a693a983968398735273a3829562967153718261a651a34186217621632192a032a0a490a9409740914086b996a591a561a5a675437587a395a375a390a370a38193a98398739573a273827352732173a07376a25371a34154314031a62132a0a490a940974043a782a791a561a5a67587a375a390a370a3a98398739573a2732173a07363725371a3414031a62132a0a9409740 box27686_10_gram789_run32_eq (run_from_eq row27686Orientation.signs 32 14 0x529696a595a392a3a693a983968398735273a3829562967153718261a651a34186217621632192a032a0a490a9409740914086b996a591a561a5a675437587a395a375a390a370a38193a98398739573a273827352732173a07376a2 box27686_10_gram789_run64_eq (box27686_10_gram789_run96_eq)))

def box27686_10_gram789 : Tree 12 := .close 110 0x529696a595a392a3a693a983968398735273a3829562967153718261a651a34186217621632192a032a0a490a9409740914086b996a591a561a5a675437587a395a375a390a370a38193a98398739573a273827352732173a07376a25371a34154314031a62132a0a490a940974043a782a791a561a5a67587a375a390a370a3a98398739573a2732173a07363725371a3414031a62132a0a940974043a761a5a67575a390a38793a983a27392732173a07353714351a341403132a0a9409840974084a743a7437587a370a3a273a07375a154a1a471a051a34132a0
private theorem box27686_10_gram789_checked : box27686_10_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram787_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram789_run (by decide +kernel)

def box27686_10_gram787 : Tree 12 := .split 37 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27332a087938493a27332a098408493a27332a0984097408493a273917380735431403132a084a787a3a27363714371327175317031 1 10 (147433459880093) box27686_10_gram788 box27686_10_gram789
private theorem box27686_10_gram787_checked : box27686_10_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram783_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram787_run box27686_10_gram787_left_eq box27686_10_gram787_right_eq box27686_10_gram788_checked box27686_10_gram789_checked

def box27686_10_gram783 : Tree 12 := .split 6 0x98a3a940a073a341a471a051 3 7 (49537980528146) box27686_10_gram784 box27686_10_gram787
private theorem box27686_10_gram783_checked : box27686_10_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram779_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram783_run box27686_10_gram783_left_eq box27686_10_gram783_right_eq box27686_10_gram784_checked box27686_10_gram787_checked

def box27686_10_gram779 : Tree 12 := .split 12 0x5041403143714351a941974195419173a471547163717031 1 10 (135756195730783) box27686_10_gram780 box27686_10_gram783
theorem box27686_10_gram779_checked : box27686_10_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram778_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram779_run box27686_10_gram779_left_eq box27686_10_gram779_right_eq box27686_10_gram780_checked box27686_10_gram783_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
