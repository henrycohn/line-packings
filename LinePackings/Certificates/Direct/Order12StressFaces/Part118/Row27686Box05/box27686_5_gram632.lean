module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_5_gram632_run : box27686_5_gram598_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram598_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram598_right

private def box27686_5_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram598_right 0 0 1 7 (-87017731008460) false).map Grid.toRows)
private def box27686_5_gram632_left : Option (Grid 12) := box27686_5_gram632_leftRows.map Grid.ofRows
private theorem box27686_5_gram632_left_eq : splitChild? row27686Orientation.signs box27686_5_gram598_right 0 0 1 7 (-87017731008460) false = box27686_5_gram632_left := by decide +kernel

private def box27686_5_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram598_right 0 0 1 7 (-87017731008460) true).map Grid.toRows)
private def box27686_5_gram632_right : Option (Grid 12) := box27686_5_gram632_rightRows.map Grid.ofRows
private theorem box27686_5_gram632_right_eq : splitChild? row27686Orientation.signs box27686_5_gram598_right 0 0 1 7 (-87017731008460) true = box27686_5_gram632_right := by decide +kernel

private def box27686_5_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram632_left.bind (run row27686Orientation.signs 11 0x5041403143714351a941974195419173a47154717031))).map Grid.toRows)
private def box27686_5_gram633_run0 : Option (Grid 12) := box27686_5_gram633_run0Rows.map Grid.ofRows
private theorem box27686_5_gram633_run0_eq : (box27686_5_gram632_left.bind (run row27686Orientation.signs 11 0x5041403143714351a941974195419173a47154717031)) = box27686_5_gram633_run0 := by decide +kernel

private theorem box27686_5_gram633_run : box27686_5_gram632_left.bind (run row27686Orientation.signs 11 0x5041403143714351a941974195419173a47154717031) = box27686_5_gram633_run0 :=
  box27686_5_gram633_run0_eq

private def box27686_5_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram633_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram633_left : Option (Grid 12) := box27686_5_gram633_leftRows.map Grid.ofRows
private theorem box27686_5_gram633_left_eq : splitChild? row27686Orientation.signs box27686_5_gram633_run0 0 0 1 10 (134169114948800) false = box27686_5_gram633_left := by decide +kernel

private def box27686_5_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram633_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram633_right : Option (Grid 12) := box27686_5_gram633_rightRows.map Grid.ofRows
private theorem box27686_5_gram633_right_eq : splitChild? row27686Orientation.signs box27686_5_gram633_run0 0 0 1 10 (134169114948800) true = box27686_5_gram633_right := by decide +kernel

private def box27686_5_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram633_left.bind (run row27686Orientation.signs 32 0x7193978387a1819091749783807387a18193984084a791738741a49091748493a983978398a084a0984084a58493a9838573807387a3a073a341a94054a1a471a051))).map Grid.toRows)
private def box27686_5_gram634_run0 : Option (Grid 12) := box27686_5_gram634_run0Rows.map Grid.ofRows
private theorem box27686_5_gram634_run0_eq : (box27686_5_gram633_left.bind (run row27686Orientation.signs 32 0x7193978387a1819091749783807387a18193984084a791738741a49091748493a983978398a084a0984084a58493a9838573807387a3a073a341a94054a1a471a051)) = box27686_5_gram634_run0 := by decide +kernel

private def box27686_5_gram634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram634_run0.bind (run row27686Orientation.signs 1 0x7193))).map Grid.toRows)
private def box27686_5_gram634_run32 : Option (Grid 12) := box27686_5_gram634_run32Rows.map Grid.ofRows
private theorem box27686_5_gram634_run32_eq : (box27686_5_gram634_run0.bind (run row27686Orientation.signs 1 0x7193)) = box27686_5_gram634_run32 := by decide +kernel

private theorem box27686_5_gram634_run : box27686_5_gram633_left.bind (run row27686Orientation.signs 33 0x7193978387a1819091749783807387a18193984084a791738741a49091748493a983978398a084a0984084a58493a9838573807387a3a073a341a94054a1a471a051) = box27686_5_gram634_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x7193978387a1819091749783807387a18193984084a791738741a49091748493a983978398a084a0984084a58493a9838573807387a3a073a341a94054a1a471a051 box27686_5_gram634_run0_eq (box27686_5_gram634_run32_eq)

def box27686_5_gram634 : Tree 12 := .close 33 0x7193978387a1819091749783807387a18193984084a791738741a49091748493a983978398a084a0984084a58493a9838573807387a3a073a341a94054a1a471a051
private theorem box27686_5_gram634_checked : box27686_5_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram633_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram634_run (by decide +kernel)

private def box27686_5_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram633_right.bind (run row27686Orientation.signs 10 0x927498a3a34142a0a940a273a073a471a051a341))).map Grid.toRows)
private def box27686_5_gram635_run0 : Option (Grid 12) := box27686_5_gram635_run0Rows.map Grid.ofRows
private theorem box27686_5_gram635_run0_eq : (box27686_5_gram633_right.bind (run row27686Orientation.signs 10 0x927498a3a34142a0a940a273a073a471a051a341)) = box27686_5_gram635_run0 := by decide +kernel

private theorem box27686_5_gram635_run : box27686_5_gram633_right.bind (run row27686Orientation.signs 10 0x927498a3a34142a0a940a273a073a471a051a341) = box27686_5_gram635_run0 :=
  box27686_5_gram635_run0_eq

private def box27686_5_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram635_run0 0 0 3 7 (47725812163475) false).map Grid.toRows)
private def box27686_5_gram635_left : Option (Grid 12) := box27686_5_gram635_leftRows.map Grid.ofRows
private theorem box27686_5_gram635_left_eq : splitChild? row27686Orientation.signs box27686_5_gram635_run0 0 0 3 7 (47725812163475) false = box27686_5_gram635_left := by decide +kernel

private def box27686_5_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram635_run0 0 0 3 7 (47725812163475) true).map Grid.toRows)
private def box27686_5_gram635_right : Option (Grid 12) := box27686_5_gram635_rightRows.map Grid.ofRows
private theorem box27686_5_gram635_right_eq : splitChild? row27686Orientation.signs box27686_5_gram635_run0 0 0 3 7 (47725812163475) true = box27686_5_gram635_right := by decide +kernel

private def box27686_5_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram635_left.bind (run row27686Orientation.signs 20 0xa27332a0a27332a0a27332a08493a27332a0984084a78493a273a0738073a341403187a343717031))).map Grid.toRows)
private def box27686_5_gram636_run0 : Option (Grid 12) := box27686_5_gram636_run0Rows.map Grid.ofRows
private theorem box27686_5_gram636_run0_eq : (box27686_5_gram635_left.bind (run row27686Orientation.signs 20 0xa27332a0a27332a0a27332a08493a27332a0984084a78493a273a0738073a341403187a343717031)) = box27686_5_gram636_run0 := by decide +kernel

private theorem box27686_5_gram636_run : box27686_5_gram635_left.bind (run row27686Orientation.signs 20 0xa27332a0a27332a0a27332a08493a27332a0984084a78493a273a0738073a341403187a343717031) = box27686_5_gram636_run0 :=
  box27686_5_gram636_run0_eq

private def box27686_5_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram636_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram636_left : Option (Grid 12) := box27686_5_gram636_leftRows.map Grid.ofRows
private theorem box27686_5_gram636_left_eq : splitChild? row27686Orientation.signs box27686_5_gram636_run0 0 0 1 10 (145956960933885) false = box27686_5_gram636_left := by decide +kernel

private def box27686_5_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram636_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram636_right : Option (Grid 12) := box27686_5_gram636_rightRows.map Grid.ofRows
private theorem box27686_5_gram636_right_eq : splitChild? row27686Orientation.signs box27686_5_gram636_run0 0 0 1 10 (145956960933885) true = box27686_5_gram636_right := by decide +kernel

private def box27686_5_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram636_left.bind (run row27686Orientation.signs 14 0x93a8a39898a3a9839873a341a9409840974084a787a3a471a051a341))).map Grid.toRows)
private def box27686_5_gram637_run0 : Option (Grid 12) := box27686_5_gram637_run0Rows.map Grid.ofRows
private theorem box27686_5_gram637_run0_eq : (box27686_5_gram636_left.bind (run row27686Orientation.signs 14 0x93a8a39898a3a9839873a341a9409840974084a787a3a471a051a341)) = box27686_5_gram637_run0 := by decide +kernel

private theorem box27686_5_gram637_run : box27686_5_gram636_left.bind (run row27686Orientation.signs 14 0x93a8a39898a3a9839873a341a9409840974084a787a3a471a051a341) = box27686_5_gram637_run0 :=
  box27686_5_gram637_run0_eq

def box27686_5_gram637 : Tree 12 := .close 14 0x93a8a39898a3a9839873a341a9409840974084a787a3a471a051a341
private theorem box27686_5_gram637_checked : box27686_5_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram636_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram637_run (by decide +kernel)

private def box27686_5_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram636_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696a561a595a38193a9839873957382739173217396725371a651a341a621862192a032a0a940974043a782a761a597a387a375a390a370a38793a9839873a27382732173a073769296725371a341a62192a032a0a490a9409840974087a375a390a370a38493a983a2732173a073a34132a0a940984084a761a587a3a273a471a051a34132a0))).map Grid.toRows)
private def box27686_5_gram638_run0 : Option (Grid 12) := box27686_5_gram638_run0Rows.map Grid.ofRows
private theorem box27686_5_gram638_run0_eq : (box27686_5_gram636_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696a561a595a38193a9839873957382739173217396725371a651a341a621862192a032a0a940974043a782a761a597a387a375a390a370a38793a9839873a27382732173a073769296725371a341a62192a032a0a490a9409840974087a375a390a370a38493a983a2732173a073a34132a0a940984084a761a587a3a273a471a051a34132a0)) = box27686_5_gram638_run0 := by decide +kernel

private def box27686_5_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram638_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b696a561a595a38193a9839873957382739173217396725371a651a341a621862192a032a0a940974043a782a761a597a387a375a390a370a38793a9839873a27382732173a073))).map Grid.toRows)
private def box27686_5_gram638_run32 : Option (Grid 12) := box27686_5_gram638_run32Rows.map Grid.ofRows
private theorem box27686_5_gram638_run32_eq : (box27686_5_gram638_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b696a561a595a38193a9839873957382739173217396725371a651a341a621862192a032a0a940974043a782a761a597a387a375a390a370a38793a9839873a27382732173a073)) = box27686_5_gram638_run32 := by decide +kernel

private def box27686_5_gram638_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram638_run32.bind (run row27686Orientation.signs 7 0x826186b996b898b696a561a595a3))).map Grid.toRows)
private def box27686_5_gram638_run64 : Option (Grid 12) := box27686_5_gram638_run64Rows.map Grid.ofRows
private theorem box27686_5_gram638_run64_eq : (box27686_5_gram638_run32.bind (run row27686Orientation.signs 7 0x826186b996b898b696a561a595a3)) = box27686_5_gram638_run64 := by decide +kernel

private theorem box27686_5_gram638_run : box27686_5_gram636_right.bind (run row27686Orientation.signs 71 0x826186b996b898b696a561a595a38193a9839873957382739173217396725371a651a341a621862192a032a0a940974043a782a761a597a387a375a390a370a38793a9839873a27382732173a073769296725371a341a62192a032a0a490a9409840974087a375a390a370a38493a983a2732173a073a34132a0a940984084a761a587a3a273a471a051a34132a0) = box27686_5_gram638_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x826186b996b898b696a561a595a38193a9839873957382739173217396725371a651a341a621862192a032a0a940974043a782a761a597a387a375a390a370a38793a9839873a27382732173a073769296725371a341a62192a032a0a490a9409840974087a375a390a370a38493a983a2732173a073a34132a0a940984084a761a587a3a273a471a051a34132a0 box27686_5_gram638_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x826186b996b898b696a561a595a38193a9839873957382739173217396725371a651a341a621862192a032a0a940974043a782a761a597a387a375a390a370a38793a9839873a27382732173a073 box27686_5_gram638_run32_eq (box27686_5_gram638_run64_eq))

def box27686_5_gram638 : Tree 12 := .close 71 0x826186b996b898b696a561a595a38193a9839873957382739173217396725371a651a341a621862192a032a0a940974043a782a761a597a387a375a390a370a38793a9839873a27382732173a073769296725371a341a62192a032a0a490a9409840974087a375a390a370a38493a983a2732173a073a34132a0a940984084a761a587a3a273a471a051a34132a0
private theorem box27686_5_gram638_checked : box27686_5_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram636_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram638_run (by decide +kernel)

def box27686_5_gram636 : Tree 12 := .split 20 0xa27332a0a27332a0a27332a08493a27332a0984084a78493a273a0738073a341403187a343717031 1 10 (145956960933885) box27686_5_gram637 box27686_5_gram638
private theorem box27686_5_gram636_checked : box27686_5_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram635_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram636_run box27686_5_gram636_left_eq box27686_5_gram636_right_eq box27686_5_gram637_checked box27686_5_gram638_checked

private def box27686_5_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram635_right.bind (run row27686Orientation.signs 24 0xa27332a0a27332a0a27332a098408493a27384a032a09840a273a0738073a341403184a787a3849343717531703132a0))).map Grid.toRows)
private def box27686_5_gram639_run0 : Option (Grid 12) := box27686_5_gram639_run0Rows.map Grid.ofRows
private theorem box27686_5_gram639_run0_eq : (box27686_5_gram635_right.bind (run row27686Orientation.signs 24 0xa27332a0a27332a0a27332a098408493a27384a032a09840a273a0738073a341403184a787a3849343717531703132a0)) = box27686_5_gram639_run0 := by decide +kernel

private theorem box27686_5_gram639_run : box27686_5_gram635_right.bind (run row27686Orientation.signs 24 0xa27332a0a27332a0a27332a098408493a27384a032a09840a273a0738073a341403184a787a3849343717531703132a0) = box27686_5_gram639_run0 :=
  box27686_5_gram639_run0_eq

private def box27686_5_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram639_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram639_left : Option (Grid 12) := box27686_5_gram639_leftRows.map Grid.ofRows
private theorem box27686_5_gram639_left_eq : splitChild? row27686Orientation.signs box27686_5_gram639_run0 0 0 1 10 (145956960933885) false = box27686_5_gram639_left := by decide +kernel

private def box27686_5_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram639_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram639_right : Option (Grid 12) := box27686_5_gram639_rightRows.map Grid.ofRows
private theorem box27686_5_gram639_right_eq : splitChild? row27686Orientation.signs box27686_5_gram639_run0 0 0 1 10 (145956960933885) true = box27686_5_gram639_right := by decide +kernel

private def box27686_5_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram639_left.bind (run row27686Orientation.signs 8 0xa09490a3a983a34198a0a940a471a051))).map Grid.toRows)
private def box27686_5_gram640_run0 : Option (Grid 12) := box27686_5_gram640_run0Rows.map Grid.ofRows
private theorem box27686_5_gram640_run0_eq : (box27686_5_gram639_left.bind (run row27686Orientation.signs 8 0xa09490a3a983a34198a0a940a471a051)) = box27686_5_gram640_run0 := by decide +kernel

private theorem box27686_5_gram640_run : box27686_5_gram639_left.bind (run row27686Orientation.signs 8 0xa09490a3a983a34198a0a940a471a051) = box27686_5_gram640_run0 :=
  box27686_5_gram640_run0_eq

def box27686_5_gram640 : Tree 12 := .close 8 0xa09490a3a983a34198a0a940a471a051
private theorem box27686_5_gram640_checked : box27686_5_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram639_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram640_run (by decide +kernel)

private def box27686_5_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram639_right.bind (run row27686Orientation.signs 32 0x86b996b898b696a586a595a3a98398739573857396725371a341a62192a0a490a94043a761a5a675437597a387a375a390a38793a983a27321735371a34154314031a62132a021a0a490a9409840974084a743a761a587a390a370a3a983a273a07375a154a1a471a051a34132a0))).map Grid.toRows)
private def box27686_5_gram641_run0 : Option (Grid 12) := box27686_5_gram641_run0Rows.map Grid.ofRows
private theorem box27686_5_gram641_run0_eq : (box27686_5_gram639_right.bind (run row27686Orientation.signs 32 0x86b996b898b696a586a595a3a98398739573857396725371a341a62192a0a490a94043a761a5a675437597a387a375a390a38793a983a27321735371a34154314031a62132a021a0a490a9409840974084a743a761a587a390a370a3a983a273a07375a154a1a471a051a34132a0)) = box27686_5_gram641_run0 := by decide +kernel

private def box27686_5_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram641_run0.bind (run row27686Orientation.signs 23 0x86b996b898b696a586a595a3a98398739573857396725371a341a62192a0a490a94043a761a5a675437597a387a3))).map Grid.toRows)
private def box27686_5_gram641_run32 : Option (Grid 12) := box27686_5_gram641_run32Rows.map Grid.ofRows
private theorem box27686_5_gram641_run32_eq : (box27686_5_gram641_run0.bind (run row27686Orientation.signs 23 0x86b996b898b696a586a595a3a98398739573857396725371a341a62192a0a490a94043a761a5a675437597a387a3)) = box27686_5_gram641_run32 := by decide +kernel

private theorem box27686_5_gram641_run : box27686_5_gram639_right.bind (run row27686Orientation.signs 55 0x86b996b898b696a586a595a3a98398739573857396725371a341a62192a0a490a94043a761a5a675437597a387a375a390a38793a983a27321735371a34154314031a62132a021a0a490a9409840974084a743a761a587a390a370a3a983a273a07375a154a1a471a051a34132a0) = box27686_5_gram641_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x86b996b898b696a586a595a3a98398739573857396725371a341a62192a0a490a94043a761a5a675437597a387a375a390a38793a983a27321735371a34154314031a62132a021a0a490a9409840974084a743a761a587a390a370a3a983a273a07375a154a1a471a051a34132a0 box27686_5_gram641_run0_eq (box27686_5_gram641_run32_eq)

def box27686_5_gram641 : Tree 12 := .close 55 0x86b996b898b696a586a595a3a98398739573857396725371a341a62192a0a490a94043a761a5a675437597a387a375a390a38793a983a27321735371a34154314031a62132a021a0a490a9409840974084a743a761a587a390a370a3a983a273a07375a154a1a471a051a34132a0
private theorem box27686_5_gram641_checked : box27686_5_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram639_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram641_run (by decide +kernel)

def box27686_5_gram639 : Tree 12 := .split 24 0xa27332a0a27332a0a27332a098408493a27384a032a09840a273a0738073a341403184a787a3849343717531703132a0 1 10 (145956960933885) box27686_5_gram640 box27686_5_gram641
private theorem box27686_5_gram639_checked : box27686_5_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram635_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram639_run box27686_5_gram639_left_eq box27686_5_gram639_right_eq box27686_5_gram640_checked box27686_5_gram641_checked

def box27686_5_gram635 : Tree 12 := .split 10 0x927498a3a34142a0a940a273a073a471a051a341 3 7 (47725812163475) box27686_5_gram636 box27686_5_gram639
private theorem box27686_5_gram635_checked : box27686_5_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram633_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram635_run box27686_5_gram635_left_eq box27686_5_gram635_right_eq box27686_5_gram636_checked box27686_5_gram639_checked

def box27686_5_gram633 : Tree 12 := .split 11 0x5041403143714351a941974195419173a47154717031 1 10 (134169114948800) box27686_5_gram634 box27686_5_gram635
private theorem box27686_5_gram633_checked : box27686_5_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram632_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram633_run box27686_5_gram633_left_eq box27686_5_gram633_right_eq box27686_5_gram634_checked box27686_5_gram635_checked

private def box27686_5_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram632_right.bind (run row27686Orientation.signs 9 0x403192304371a941954143a7a4715471a371))).map Grid.toRows)
private def box27686_5_gram642_run0 : Option (Grid 12) := box27686_5_gram642_run0Rows.map Grid.ofRows
private theorem box27686_5_gram642_run0_eq : (box27686_5_gram632_right.bind (run row27686Orientation.signs 9 0x403192304371a941954143a7a4715471a371)) = box27686_5_gram642_run0 := by decide +kernel

private theorem box27686_5_gram642_run : box27686_5_gram632_right.bind (run row27686Orientation.signs 9 0x403192304371a941954143a7a4715471a371) = box27686_5_gram642_run0 :=
  box27686_5_gram642_run0_eq

private def box27686_5_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram642_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram642_left : Option (Grid 12) := box27686_5_gram642_leftRows.map Grid.ofRows
private theorem box27686_5_gram642_left_eq : splitChild? row27686Orientation.signs box27686_5_gram642_run0 0 0 1 10 (134169114948800) false = box27686_5_gram642_left := by decide +kernel

private def box27686_5_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram642_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram642_right : Option (Grid 12) := box27686_5_gram642_rightRows.map Grid.ofRows
private theorem box27686_5_gram642_right_eq : splitChild? row27686Orientation.signs box27686_5_gram642_run0 0 0 1 10 (134169114948800) true = box27686_5_gram642_right := by decide +kernel

private def box27686_5_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram642_left.bind (run row27686Orientation.signs 5 0xa051a341504154a1a471))).map Grid.toRows)
private def box27686_5_gram643_run0 : Option (Grid 12) := box27686_5_gram643_run0Rows.map Grid.ofRows
private theorem box27686_5_gram643_run0_eq : (box27686_5_gram642_left.bind (run row27686Orientation.signs 5 0xa051a341504154a1a471)) = box27686_5_gram643_run0 := by decide +kernel

private theorem box27686_5_gram643_run : box27686_5_gram642_left.bind (run row27686Orientation.signs 5 0xa051a341504154a1a471) = box27686_5_gram643_run0 :=
  box27686_5_gram643_run0_eq

private def box27686_5_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram643_run0 0 0 3 7 (47725812163475) false).map Grid.toRows)
private def box27686_5_gram643_left : Option (Grid 12) := box27686_5_gram643_leftRows.map Grid.ofRows
private theorem box27686_5_gram643_left_eq : splitChild? row27686Orientation.signs box27686_5_gram643_run0 0 0 3 7 (47725812163475) false = box27686_5_gram643_left := by decide +kernel

private def box27686_5_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram643_run0 0 0 3 7 (47725812163475) true).map Grid.toRows)
private def box27686_5_gram643_right : Option (Grid 12) := box27686_5_gram643_rightRows.map Grid.ofRows
private theorem box27686_5_gram643_right_eq : splitChild? row27686Orientation.signs box27686_5_gram643_run0 0 0 3 7 (47725812163475) true = box27686_5_gram643_right := by decide +kernel

private def box27686_5_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram643_left.bind (run row27686Orientation.signs 13 0x9840849398108473807387a187a3a34140319143a37143717031))).map Grid.toRows)
private def box27686_5_gram644_run0 : Option (Grid 12) := box27686_5_gram644_run0Rows.map Grid.ofRows
private theorem box27686_5_gram644_run0_eq : (box27686_5_gram643_left.bind (run row27686Orientation.signs 13 0x9840849398108473807387a187a3a34140319143a37143717031)) = box27686_5_gram644_run0 := by decide +kernel

private theorem box27686_5_gram644_run : box27686_5_gram643_left.bind (run row27686Orientation.signs 13 0x9840849398108473807387a187a3a34140319143a37143717031) = box27686_5_gram644_run0 :=
  box27686_5_gram644_run0_eq

private def box27686_5_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram644_run0 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram644_left : Option (Grid 12) := box27686_5_gram644_leftRows.map Grid.ofRows
private theorem box27686_5_gram644_left_eq : splitChild? row27686Orientation.signs box27686_5_gram644_run0 0 0 1 7 (-75229885023375) false = box27686_5_gram644_left := by decide +kernel

private def box27686_5_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram644_run0 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram644_right : Option (Grid 12) := box27686_5_gram644_rightRows.map Grid.ofRows
private theorem box27686_5_gram644_right_eq : splitChild? row27686Orientation.signs box27686_5_gram644_run0 0 0 1 7 (-75229885023375) true = box27686_5_gram644_right := by decide +kernel

private def box27686_5_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram644_left.bind (run row27686Orientation.signs 19 0xa094a0848493a983a0738073a341403198a084a0a490a94087a3a983a073a471a37143717031))).map Grid.toRows)
private def box27686_5_gram645_run0 : Option (Grid 12) := box27686_5_gram645_run0Rows.map Grid.ofRows
private theorem box27686_5_gram645_run0_eq : (box27686_5_gram644_left.bind (run row27686Orientation.signs 19 0xa094a0848493a983a0738073a341403198a084a0a490a94087a3a983a073a471a37143717031)) = box27686_5_gram645_run0 := by decide +kernel

private theorem box27686_5_gram645_run : box27686_5_gram644_left.bind (run row27686Orientation.signs 19 0xa094a0848493a983a0738073a341403198a084a0a490a94087a3a983a073a471a37143717031) = box27686_5_gram645_run0 :=
  box27686_5_gram645_run0_eq

def box27686_5_gram645 : Tree 12 := .close 19 0xa094a0848493a983a0738073a341403198a084a0a490a94087a3a983a073a471a37143717031
private theorem box27686_5_gram645_checked : box27686_5_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram644_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram645_run (by decide +kernel)

private def box27686_5_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram644_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273ba81b7818741b398b198b794917498a3b193978381738741a940b398917498a387a38493a983978352739843847153718741a341403198a084a03270a94087a38493a983a073807375a1a471a37143717031))).map Grid.toRows)
private def box27686_5_gram646_run0 : Option (Grid 12) := box27686_5_gram646_run0Rows.map Grid.ofRows
private theorem box27686_5_gram646_run0_eq : (box27686_5_gram644_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273ba81b7818741b398b198b794917498a3b193978381738741a940b398917498a387a38493a983978352739843847153718741a341403198a084a03270a94087a38493a983a073807375a1a471a37143717031)) = box27686_5_gram646_run0 := by decide +kernel

private def box27686_5_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram646_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3b573a273ba81b7818741b398b198b794917498a3b193))).map Grid.toRows)
private def box27686_5_gram646_run32 : Option (Grid 12) := box27686_5_gram646_run32Rows.map Grid.ofRows
private theorem box27686_5_gram646_run32_eq : (box27686_5_gram646_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3b573a273ba81b7818741b398b198b794917498a3b193)) = box27686_5_gram646_run32 := by decide +kernel

private theorem box27686_5_gram646_run : box27686_5_gram644_right.bind (run row27686Orientation.signs 45 0x52b6b2a3b573a273ba81b7818741b398b198b794917498a3b193978381738741a940b398917498a387a38493a983978352739843847153718741a341403198a084a03270a94087a38493a983a073807375a1a471a37143717031) = box27686_5_gram646_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b2a3b573a273ba81b7818741b398b198b794917498a3b193978381738741a940b398917498a387a38493a983978352739843847153718741a341403198a084a03270a94087a38493a983a073807375a1a471a37143717031 box27686_5_gram646_run0_eq (box27686_5_gram646_run32_eq)

def box27686_5_gram646 : Tree 12 := .close 45 0x52b6b2a3b573a273ba81b7818741b398b198b794917498a3b193978381738741a940b398917498a387a38493a983978352739843847153718741a341403198a084a03270a94087a38493a983a073807375a1a471a37143717031
private theorem box27686_5_gram646_checked : box27686_5_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram644_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram646_run (by decide +kernel)

def box27686_5_gram644 : Tree 12 := .split 13 0x9840849398108473807387a187a3a34140319143a37143717031 1 7 (-75229885023375) box27686_5_gram645 box27686_5_gram646
private theorem box27686_5_gram644_checked : box27686_5_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram643_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram644_run box27686_5_gram644_left_eq box27686_5_gram644_right_eq box27686_5_gram645_checked box27686_5_gram646_checked

private def box27686_5_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram643_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_5_gram647_run0 : Option (Grid 12) := box27686_5_gram647_run0Rows.map Grid.ofRows
private theorem box27686_5_gram647_run0_eq : (box27686_5_gram643_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_5_gram647_run0 := by decide +kernel

private theorem box27686_5_gram647_run : box27686_5_gram643_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_5_gram647_run0 :=
  box27686_5_gram647_run0_eq

private def box27686_5_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram647_run0 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram647_left : Option (Grid 12) := box27686_5_gram647_leftRows.map Grid.ofRows
private theorem box27686_5_gram647_left_eq : splitChild? row27686Orientation.signs box27686_5_gram647_run0 0 0 1 7 (-75229885023375) false = box27686_5_gram647_left := by decide +kernel

private def box27686_5_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram647_run0 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram647_right : Option (Grid 12) := box27686_5_gram647_rightRows.map Grid.ofRows
private theorem box27686_5_gram647_right_eq : splitChild? row27686Orientation.signs box27686_5_gram647_run0 0 0 1 7 (-75229885023375) true = box27686_5_gram647_right := by decide +kernel

private def box27686_5_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram647_left.bind (run row27686Orientation.signs 13 0xa094a983a341403198a0a9409810a07380739143a47143717031))).map Grid.toRows)
private def box27686_5_gram648_run0 : Option (Grid 12) := box27686_5_gram648_run0Rows.map Grid.ofRows
private theorem box27686_5_gram648_run0_eq : (box27686_5_gram647_left.bind (run row27686Orientation.signs 13 0xa094a983a341403198a0a9409810a07380739143a47143717031)) = box27686_5_gram648_run0 := by decide +kernel

private theorem box27686_5_gram648_run : box27686_5_gram647_left.bind (run row27686Orientation.signs 13 0xa094a983a341403198a0a9409810a07380739143a47143717031) = box27686_5_gram648_run0 :=
  box27686_5_gram648_run0_eq

def box27686_5_gram648 : Tree 12 := .close 13 0xa094a983a341403198a0a9409810a07380739143a47143717031
private theorem box27686_5_gram648_checked : box27686_5_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram647_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram648_run (by decide +kernel)

private def box27686_5_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram647_right.bind (run row27686Orientation.signs 32 0x8431849043a884a781a7a487a387807387a18741903191748193978398409140917487a38493978380738471a341403184a0981087a38473a0738073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_5_gram649_run0 : Option (Grid 12) := box27686_5_gram649_run0Rows.map Grid.ofRows
private theorem box27686_5_gram649_run0_eq : (box27686_5_gram647_right.bind (run row27686Orientation.signs 32 0x8431849043a884a781a7a487a387807387a18741903191748193978398409140917487a38493978380738471a341403184a0981087a38473a0738073914387a1a471a37143717031)) = box27686_5_gram649_run0 := by decide +kernel

private def box27686_5_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram649_run0.bind (run row27686Orientation.signs 4 0x8431849043a884a7))).map Grid.toRows)
private def box27686_5_gram649_run32 : Option (Grid 12) := box27686_5_gram649_run32Rows.map Grid.ofRows
private theorem box27686_5_gram649_run32_eq : (box27686_5_gram649_run0.bind (run row27686Orientation.signs 4 0x8431849043a884a7)) = box27686_5_gram649_run32 := by decide +kernel

private theorem box27686_5_gram649_run : box27686_5_gram647_right.bind (run row27686Orientation.signs 36 0x8431849043a884a781a7a487a387807387a18741903191748193978398409140917487a38493978380738471a341403184a0981087a38473a0738073914387a1a471a37143717031) = box27686_5_gram649_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x8431849043a884a781a7a487a387807387a18741903191748193978398409140917487a38493978380738471a341403184a0981087a38473a0738073914387a1a471a37143717031 box27686_5_gram649_run0_eq (box27686_5_gram649_run32_eq)

def box27686_5_gram649 : Tree 12 := .close 36 0x8431849043a884a781a7a487a387807387a18741903191748193978398409140917487a38493978380738471a341403184a0981087a38473a0738073914387a1a471a37143717031
private theorem box27686_5_gram649_checked : box27686_5_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram647_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram649_run (by decide +kernel)

def box27686_5_gram647 : Tree 12 := .split 2 0x87a3a371 1 7 (-75229885023375) box27686_5_gram648 box27686_5_gram649
private theorem box27686_5_gram647_checked : box27686_5_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram643_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram647_run box27686_5_gram647_left_eq box27686_5_gram647_right_eq box27686_5_gram648_checked box27686_5_gram649_checked

def box27686_5_gram643 : Tree 12 := .split 5 0xa051a341504154a1a471 3 7 (47725812163475) box27686_5_gram644 box27686_5_gram647
private theorem box27686_5_gram643_checked : box27686_5_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram642_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram643_run box27686_5_gram643_left_eq box27686_5_gram643_right_eq box27686_5_gram644_checked box27686_5_gram647_checked

private theorem box27686_5_gram650_run : box27686_5_gram642_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram642_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram642_right

private def box27686_5_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram642_right 0 0 3 7 (47725812163475) false).map Grid.toRows)
private def box27686_5_gram650_left : Option (Grid 12) := box27686_5_gram650_leftRows.map Grid.ofRows
private theorem box27686_5_gram650_left_eq : splitChild? row27686Orientation.signs box27686_5_gram642_right 0 0 3 7 (47725812163475) false = box27686_5_gram650_left := by decide +kernel

private def box27686_5_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram642_right 0 0 3 7 (47725812163475) true).map Grid.toRows)
private def box27686_5_gram650_right : Option (Grid 12) := box27686_5_gram650_rightRows.map Grid.ofRows
private theorem box27686_5_gram650_right_eq : splitChild? row27686Orientation.signs box27686_5_gram642_right 0 0 3 7 (47725812163475) true = box27686_5_gram650_right := by decide +kernel

private def box27686_5_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram650_left.bind (run row27686Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27686_5_gram651_run0 : Option (Grid 12) := box27686_5_gram651_run0Rows.map Grid.ofRows
private theorem box27686_5_gram651_run0_eq : (box27686_5_gram650_left.bind (run row27686Orientation.signs 1 0x9140)) = box27686_5_gram651_run0 := by decide +kernel

private theorem box27686_5_gram651_run : box27686_5_gram650_left.bind (run row27686Orientation.signs 1 0x9140) = box27686_5_gram651_run0 :=
  box27686_5_gram651_run0_eq

private def box27686_5_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram651_run0 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram651_left : Option (Grid 12) := box27686_5_gram651_leftRows.map Grid.ofRows
private theorem box27686_5_gram651_left_eq : splitChild? row27686Orientation.signs box27686_5_gram651_run0 0 0 1 7 (-75229885023375) false = box27686_5_gram651_left := by decide +kernel

private def box27686_5_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram651_run0 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram651_right : Option (Grid 12) := box27686_5_gram651_rightRows.map Grid.ofRows
private theorem box27686_5_gram651_right_eq : splitChild? row27686Orientation.signs box27686_5_gram651_run0 0 0 1 7 (-75229885023375) true = box27686_5_gram651_right := by decide +kernel

private def box27686_5_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram651_left.bind (run row27686Orientation.signs 25 0x8493a940984084a7879384939840974084a787a32173a0738073a3414031327087a38493507375a1a471a371437197417031))).map Grid.toRows)
private def box27686_5_gram652_run0 : Option (Grid 12) := box27686_5_gram652_run0Rows.map Grid.ofRows
private theorem box27686_5_gram652_run0_eq : (box27686_5_gram651_left.bind (run row27686Orientation.signs 25 0x8493a940984084a7879384939840974084a787a32173a0738073a3414031327087a38493507375a1a471a371437197417031)) = box27686_5_gram652_run0 := by decide +kernel

private theorem box27686_5_gram652_run : box27686_5_gram651_left.bind (run row27686Orientation.signs 25 0x8493a940984084a7879384939840974084a787a32173a0738073a3414031327087a38493507375a1a471a371437197417031) = box27686_5_gram652_run0 :=
  box27686_5_gram652_run0_eq

private def box27686_5_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram652_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram652_left : Option (Grid 12) := box27686_5_gram652_leftRows.map Grid.ofRows
private theorem box27686_5_gram652_left_eq : splitChild? row27686Orientation.signs box27686_5_gram652_run0 0 0 1 10 (145956960933885) false = box27686_5_gram652_left := by decide +kernel

private def box27686_5_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram652_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram652_right : Option (Grid 12) := box27686_5_gram652_rightRows.map Grid.ofRows
private theorem box27686_5_gram652_right_eq : splitChild? row27686Orientation.signs box27686_5_gram652_run0 0 0 1 10 (145956960933885) true = box27686_5_gram652_right := by decide +kernel

private def box27686_5_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram652_left.bind (run row27686Orientation.signs 13 0xa094a08490a3a9838073a341a49084a787a3a983a471a371a051))).map Grid.toRows)
private def box27686_5_gram653_run0 : Option (Grid 12) := box27686_5_gram653_run0Rows.map Grid.ofRows
private theorem box27686_5_gram653_run0_eq : (box27686_5_gram652_left.bind (run row27686Orientation.signs 13 0xa094a08490a3a9838073a341a49084a787a3a983a471a371a051)) = box27686_5_gram653_run0 := by decide +kernel

private theorem box27686_5_gram653_run : box27686_5_gram652_left.bind (run row27686Orientation.signs 13 0xa094a08490a3a9838073a341a49084a787a3a983a471a371a051) = box27686_5_gram653_run0 :=
  box27686_5_gram653_run0_eq

def box27686_5_gram653 : Tree 12 := .close 13 0xa094a08490a3a9838073a341a49084a787a3a983a471a371a051
private theorem box27686_5_gram653_checked : box27686_5_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram652_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram653_run (by decide +kernel)

private def box27686_5_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram652_right.bind (run row27686Orientation.signs 32 0x52b6529696a5b2a3b573a273b792956296719571a621762192a032a0a9409140b39861a5b79497a392a390a3a9839873a27352732173a073914376929672a341a62192a032a0a940974061a5a67597a387a390a3a983a27375a1a471a051a341a041))).map Grid.toRows)
private def box27686_5_gram654_run0 : Option (Grid 12) := box27686_5_gram654_run0Rows.map Grid.ofRows
private theorem box27686_5_gram654_run0_eq : (box27686_5_gram652_right.bind (run row27686Orientation.signs 32 0x52b6529696a5b2a3b573a273b792956296719571a621762192a032a0a9409140b39861a5b79497a392a390a3a9839873a27352732173a073914376929672a341a62192a032a0a940974061a5a67597a387a390a3a983a27375a1a471a051a341a041)) = box27686_5_gram654_run0 := by decide +kernel

private def box27686_5_gram654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram654_run0.bind (run row27686Orientation.signs 17 0x52b6529696a5b2a3b573a273b792956296719571a621762192a032a0a9409140b398))).map Grid.toRows)
private def box27686_5_gram654_run32 : Option (Grid 12) := box27686_5_gram654_run32Rows.map Grid.ofRows
private theorem box27686_5_gram654_run32_eq : (box27686_5_gram654_run0.bind (run row27686Orientation.signs 17 0x52b6529696a5b2a3b573a273b792956296719571a621762192a032a0a9409140b398)) = box27686_5_gram654_run32 := by decide +kernel

private theorem box27686_5_gram654_run : box27686_5_gram652_right.bind (run row27686Orientation.signs 49 0x52b6529696a5b2a3b573a273b792956296719571a621762192a032a0a9409140b39861a5b79497a392a390a3a9839873a27352732173a073914376929672a341a62192a032a0a940974061a5a67597a387a390a3a983a27375a1a471a051a341a041) = box27686_5_gram654_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x52b6529696a5b2a3b573a273b792956296719571a621762192a032a0a9409140b39861a5b79497a392a390a3a9839873a27352732173a073914376929672a341a62192a032a0a940974061a5a67597a387a390a3a983a27375a1a471a051a341a041 box27686_5_gram654_run0_eq (box27686_5_gram654_run32_eq)

def box27686_5_gram654 : Tree 12 := .close 49 0x52b6529696a5b2a3b573a273b792956296719571a621762192a032a0a9409140b39861a5b79497a392a390a3a9839873a27352732173a073914376929672a341a62192a032a0a940974061a5a67597a387a390a3a983a27375a1a471a051a341a041
private theorem box27686_5_gram654_checked : box27686_5_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram652_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram654_run (by decide +kernel)

def box27686_5_gram652 : Tree 12 := .split 25 0x8493a940984084a7879384939840974084a787a32173a0738073a3414031327087a38493507375a1a471a371437197417031 1 10 (145956960933885) box27686_5_gram653 box27686_5_gram654
private theorem box27686_5_gram652_checked : box27686_5_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram651_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram652_run box27686_5_gram652_left_eq box27686_5_gram652_right_eq box27686_5_gram653_checked box27686_5_gram654_checked

private def box27686_5_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram651_right.bind (run row27686Orientation.signs 32 0xa983a382826132a0a940984086b980a984a798b687a390a3a983a273a073a38287329671826186b998b661a59671a6218621762186b961a59671a621762161a576a2a621984061a5849382738073a65363529731a94098409740914084a787a38493a27352732173a0738073637253719741a3414031327087a39143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_5_gram655_run0 : Option (Grid 12) := box27686_5_gram655_run0Rows.map Grid.ofRows
private theorem box27686_5_gram655_run0_eq : (box27686_5_gram651_right.bind (run row27686Orientation.signs 32 0xa983a382826132a0a940984086b980a984a798b687a390a3a983a273a073a38287329671826186b998b661a59671a6218621762186b961a59671a621762161a576a2a621984061a5849382738073a65363529731a94098409740914084a787a38493a27352732173a0738073637253719741a3414031327087a39143a07275a1a471a37143717031)) = box27686_5_gram655_run0 := by decide +kernel

private def box27686_5_gram655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram655_run0.bind (run row27686Orientation.signs 32 0xa983a382826132a0a940984086b980a984a798b687a390a3a983a273a073a38287329671826186b998b661a59671a6218621762186b961a59671a621762161a576a2a621984061a5))).map Grid.toRows)
private def box27686_5_gram655_run32 : Option (Grid 12) := box27686_5_gram655_run32Rows.map Grid.ofRows
private theorem box27686_5_gram655_run32_eq : (box27686_5_gram655_run0.bind (run row27686Orientation.signs 32 0xa983a382826132a0a940984086b980a984a798b687a390a3a983a273a073a38287329671826186b998b661a59671a6218621762186b961a59671a621762161a576a2a621984061a5)) = box27686_5_gram655_run32 := by decide +kernel

private def box27686_5_gram655_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram655_run32.bind (run row27686Orientation.signs 4 0xa983a382826132a0))).map Grid.toRows)
private def box27686_5_gram655_run64 : Option (Grid 12) := box27686_5_gram655_run64Rows.map Grid.ofRows
private theorem box27686_5_gram655_run64_eq : (box27686_5_gram655_run32.bind (run row27686Orientation.signs 4 0xa983a382826132a0)) = box27686_5_gram655_run64 := by decide +kernel

private theorem box27686_5_gram655_run : box27686_5_gram651_right.bind (run row27686Orientation.signs 68 0xa983a382826132a0a940984086b980a984a798b687a390a3a983a273a073a38287329671826186b998b661a59671a6218621762186b961a59671a621762161a576a2a621984061a5849382738073a65363529731a94098409740914084a787a38493a27352732173a0738073637253719741a3414031327087a39143a07275a1a471a37143717031) = box27686_5_gram655_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xa983a382826132a0a940984086b980a984a798b687a390a3a983a273a073a38287329671826186b998b661a59671a6218621762186b961a59671a621762161a576a2a621984061a5849382738073a65363529731a94098409740914084a787a38493a27352732173a0738073637253719741a3414031327087a39143a07275a1a471a37143717031 box27686_5_gram655_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xa983a382826132a0a940984086b980a984a798b687a390a3a983a273a073a38287329671826186b998b661a59671a6218621762186b961a59671a621762161a576a2a621984061a5 box27686_5_gram655_run32_eq (box27686_5_gram655_run64_eq))

def box27686_5_gram655 : Tree 12 := .close 68 0xa983a382826132a0a940984086b980a984a798b687a390a3a983a273a073a38287329671826186b998b661a59671a6218621762186b961a59671a621762161a576a2a621984061a5849382738073a65363529731a94098409740914084a787a38493a27352732173a0738073637253719741a3414031327087a39143a07275a1a471a37143717031
private theorem box27686_5_gram655_checked : box27686_5_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram651_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram655_run (by decide +kernel)

def box27686_5_gram651 : Tree 12 := .split 1 0x9140 1 7 (-75229885023375) box27686_5_gram652 box27686_5_gram655
private theorem box27686_5_gram651_checked : box27686_5_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram650_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram651_run box27686_5_gram651_left_eq box27686_5_gram651_right_eq box27686_5_gram652_checked box27686_5_gram655_checked

private theorem box27686_5_gram656_run : box27686_5_gram650_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram650_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram650_right

private def box27686_5_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram650_right 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram656_left : Option (Grid 12) := box27686_5_gram656_leftRows.map Grid.ofRows
private theorem box27686_5_gram656_left_eq : splitChild? row27686Orientation.signs box27686_5_gram650_right 0 0 1 7 (-75229885023375) false = box27686_5_gram656_left := by decide +kernel

private def box27686_5_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram650_right 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram656_right : Option (Grid 12) := box27686_5_gram656_rightRows.map Grid.ofRows
private theorem box27686_5_gram656_right_eq : splitChild? row27686Orientation.signs box27686_5_gram650_right 0 0 1 7 (-75229885023375) true = box27686_5_gram656_right := by decide +kernel

private def box27686_5_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram656_left.bind (run row27686Orientation.signs 26 0x8793a940984084a78793807376a263729840974084a787a38493a273a0738073a051a341403132705073a4716371437197317031))).map Grid.toRows)
private def box27686_5_gram657_run0 : Option (Grid 12) := box27686_5_gram657_run0Rows.map Grid.ofRows
private theorem box27686_5_gram657_run0_eq : (box27686_5_gram656_left.bind (run row27686Orientation.signs 26 0x8793a940984084a78793807376a263729840974084a787a38493a273a0738073a051a341403132705073a4716371437197317031)) = box27686_5_gram657_run0 := by decide +kernel

private theorem box27686_5_gram657_run : box27686_5_gram656_left.bind (run row27686Orientation.signs 26 0x8793a940984084a78793807376a263729840974084a787a38493a273a0738073a051a341403132705073a4716371437197317031) = box27686_5_gram657_run0 :=
  box27686_5_gram657_run0_eq

private def box27686_5_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram657_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram657_left : Option (Grid 12) := box27686_5_gram657_leftRows.map Grid.ofRows
private theorem box27686_5_gram657_left_eq : splitChild? row27686Orientation.signs box27686_5_gram657_run0 0 0 1 10 (145956960933885) false = box27686_5_gram657_left := by decide +kernel

private def box27686_5_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram657_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram657_right : Option (Grid 12) := box27686_5_gram657_rightRows.map Grid.ofRows
private theorem box27686_5_gram657_right_eq : splitChild? row27686Orientation.signs box27686_5_gram657_run0 0 0 1 10 (145956960933885) true = box27686_5_gram657_right := by decide +kernel

private def box27686_5_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram657_left.bind (run row27686Orientation.signs 5 0xa09490a3a983a341a471))).map Grid.toRows)
private def box27686_5_gram658_run0 : Option (Grid 12) := box27686_5_gram658_run0Rows.map Grid.ofRows
private theorem box27686_5_gram658_run0_eq : (box27686_5_gram657_left.bind (run row27686Orientation.signs 5 0xa09490a3a983a341a471)) = box27686_5_gram658_run0 := by decide +kernel

private theorem box27686_5_gram658_run : box27686_5_gram657_left.bind (run row27686Orientation.signs 5 0xa09490a3a983a341a471) = box27686_5_gram658_run0 :=
  box27686_5_gram658_run0_eq

def box27686_5_gram658 : Tree 12 := .close 5 0xa09490a3a983a341a471
private theorem box27686_5_gram658_checked : box27686_5_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram657_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram658_run (by decide +kernel)

private def box27686_5_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram657_right.bind (run row27686Orientation.signs 32 0x826186b9617598a396a382a38193a9838273217391437692967263525371a34192a032a0a9409840914084a743a761a5a67597a387a390a380a3a983a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_5_gram659_run0 : Option (Grid 12) := box27686_5_gram659_run0Rows.map Grid.ofRows
private theorem box27686_5_gram659_run0_eq : (box27686_5_gram657_right.bind (run row27686Orientation.signs 32 0x826186b9617598a396a382a38193a9838273217391437692967263525371a34192a032a0a9409840914084a743a761a5a67597a387a390a380a3a983a2735273a07375a1a471a051a341)) = box27686_5_gram659_run0 := by decide +kernel

private def box27686_5_gram659_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram659_run0.bind (run row27686Orientation.signs 5 0x826186b9617598a396a3))).map Grid.toRows)
private def box27686_5_gram659_run32 : Option (Grid 12) := box27686_5_gram659_run32Rows.map Grid.ofRows
private theorem box27686_5_gram659_run32_eq : (box27686_5_gram659_run0.bind (run row27686Orientation.signs 5 0x826186b9617598a396a3)) = box27686_5_gram659_run32 := by decide +kernel

private theorem box27686_5_gram659_run : box27686_5_gram657_right.bind (run row27686Orientation.signs 37 0x826186b9617598a396a382a38193a9838273217391437692967263525371a34192a032a0a9409840914084a743a761a5a67597a387a390a380a3a983a2735273a07375a1a471a051a341) = box27686_5_gram659_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x826186b9617598a396a382a38193a9838273217391437692967263525371a34192a032a0a9409840914084a743a761a5a67597a387a390a380a3a983a2735273a07375a1a471a051a341 box27686_5_gram659_run0_eq (box27686_5_gram659_run32_eq)

def box27686_5_gram659 : Tree 12 := .close 37 0x826186b9617598a396a382a38193a9838273217391437692967263525371a34192a032a0a9409840914084a743a761a5a67597a387a390a380a3a983a2735273a07375a1a471a051a341
private theorem box27686_5_gram659_checked : box27686_5_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram657_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram659_run (by decide +kernel)

def box27686_5_gram657 : Tree 12 := .split 26 0x8793a940984084a78793807376a263729840974084a787a38493a273a0738073a051a341403132705073a4716371437197317031 1 10 (145956960933885) box27686_5_gram658 box27686_5_gram659
private theorem box27686_5_gram657_checked : box27686_5_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram656_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram657_run box27686_5_gram657_left_eq box27686_5_gram657_right_eq box27686_5_gram658_checked box27686_5_gram659_checked

private def box27686_5_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram656_right.bind (run row27686Orientation.signs 28 0x84936352a94098408493637290319840807376a2914084a787a3a27352732173a0735371a341403132709143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_5_gram660_run0 : Option (Grid 12) := box27686_5_gram660_run0Rows.map Grid.ofRows
private theorem box27686_5_gram660_run0_eq : (box27686_5_gram656_right.bind (run row27686Orientation.signs 28 0x84936352a94098408493637290319840807376a2914084a787a3a27352732173a0735371a341403132709143a07275a1a471a37143717031)) = box27686_5_gram660_run0 := by decide +kernel

private theorem box27686_5_gram660_run : box27686_5_gram656_right.bind (run row27686Orientation.signs 28 0x84936352a94098408493637290319840807376a2914084a787a3a27352732173a0735371a341403132709143a07275a1a471a37143717031) = box27686_5_gram660_run0 :=
  box27686_5_gram660_run0_eq

private def box27686_5_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram660_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram660_left : Option (Grid 12) := box27686_5_gram660_leftRows.map Grid.ofRows
private theorem box27686_5_gram660_left_eq : splitChild? row27686Orientation.signs box27686_5_gram660_run0 0 0 1 10 (145956960933885) false = box27686_5_gram660_left := by decide +kernel

private def box27686_5_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram660_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram660_right : Option (Grid 12) := box27686_5_gram660_rightRows.map Grid.ofRows
private theorem box27686_5_gram660_right_eq : splitChild? row27686Orientation.signs box27686_5_gram660_run0 0 0 1 10 (145956960933885) true = box27686_5_gram660_right := by decide +kernel

private def box27686_5_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram660_left.bind (run row27686Orientation.signs 32 0x71a3a382826186b996b886a561a598a382a38193a98398738573a27382739672857153718741a341a62192a0a9409840974084a761a597a387a392a3a983a273a65375a1a471a371a341))).map Grid.toRows)
private def box27686_5_gram661_run0 : Option (Grid 12) := box27686_5_gram661_run0Rows.map Grid.ofRows
private theorem box27686_5_gram661_run0_eq : (box27686_5_gram660_left.bind (run row27686Orientation.signs 32 0x71a3a382826186b996b886a561a598a382a38193a98398738573a27382739672857153718741a341a62192a0a9409840974084a761a597a387a392a3a983a273a65375a1a471a371a341)) = box27686_5_gram661_run0 := by decide +kernel

private def box27686_5_gram661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram661_run0.bind (run row27686Orientation.signs 5 0x71a3a382826186b996b8))).map Grid.toRows)
private def box27686_5_gram661_run32 : Option (Grid 12) := box27686_5_gram661_run32Rows.map Grid.ofRows
private theorem box27686_5_gram661_run32_eq : (box27686_5_gram661_run0.bind (run row27686Orientation.signs 5 0x71a3a382826186b996b8)) = box27686_5_gram661_run32 := by decide +kernel

private theorem box27686_5_gram661_run : box27686_5_gram660_left.bind (run row27686Orientation.signs 37 0x71a3a382826186b996b886a561a598a382a38193a98398738573a27382739672857153718741a341a62192a0a9409840974084a761a597a387a392a3a983a273a65375a1a471a371a341) = box27686_5_gram661_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x71a3a382826186b996b886a561a598a382a38193a98398738573a27382739672857153718741a341a62192a0a9409840974084a761a597a387a392a3a983a273a65375a1a471a371a341 box27686_5_gram661_run0_eq (box27686_5_gram661_run32_eq)

def box27686_5_gram661 : Tree 12 := .close 37 0x71a3a382826186b996b886a561a598a382a38193a98398738573a27382739672857153718741a341a62192a0a9409840974084a761a597a387a392a3a983a273a65375a1a471a371a341
private theorem box27686_5_gram661_checked : box27686_5_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram660_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram661_run (by decide +kernel)

private def box27686_5_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram660_right.bind (run row27686Orientation.signs 32 0x96b898b686a596759783987385739562967195718741a621762192a0a9409740914084a761a597a387a392a390a38493a983a27352732173914376a25371a3414031a62132a0a940984084a743a761a5a67587a3a273a073a65375a1a471a341))).map Grid.toRows)
private def box27686_5_gram662_run0 : Option (Grid 12) := box27686_5_gram662_run0Rows.map Grid.ofRows
private theorem box27686_5_gram662_run0_eq : (box27686_5_gram660_right.bind (run row27686Orientation.signs 32 0x96b898b686a596759783987385739562967195718741a621762192a0a9409740914084a761a597a387a392a390a38493a983a27352732173914376a25371a3414031a62132a0a940984084a743a761a5a67587a3a273a073a65375a1a471a341)) = box27686_5_gram662_run0 := by decide +kernel

private def box27686_5_gram662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram662_run0.bind (run row27686Orientation.signs 16 0x96b898b686a596759783987385739562967195718741a621762192a0a9409740))).map Grid.toRows)
private def box27686_5_gram662_run32 : Option (Grid 12) := box27686_5_gram662_run32Rows.map Grid.ofRows
private theorem box27686_5_gram662_run32_eq : (box27686_5_gram662_run0.bind (run row27686Orientation.signs 16 0x96b898b686a596759783987385739562967195718741a621762192a0a9409740)) = box27686_5_gram662_run32 := by decide +kernel

private theorem box27686_5_gram662_run : box27686_5_gram660_right.bind (run row27686Orientation.signs 48 0x96b898b686a596759783987385739562967195718741a621762192a0a9409740914084a761a597a387a392a390a38493a983a27352732173914376a25371a3414031a62132a0a940984084a743a761a5a67587a3a273a073a65375a1a471a341) = box27686_5_gram662_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x96b898b686a596759783987385739562967195718741a621762192a0a9409740914084a761a597a387a392a390a38493a983a27352732173914376a25371a3414031a62132a0a940984084a743a761a5a67587a3a273a073a65375a1a471a341 box27686_5_gram662_run0_eq (box27686_5_gram662_run32_eq)

def box27686_5_gram662 : Tree 12 := .close 48 0x96b898b686a596759783987385739562967195718741a621762192a0a9409740914084a761a597a387a392a390a38493a983a27352732173914376a25371a3414031a62132a0a940984084a743a761a5a67587a3a273a073a65375a1a471a341
private theorem box27686_5_gram662_checked : box27686_5_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram660_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram662_run (by decide +kernel)

def box27686_5_gram660 : Tree 12 := .split 28 0x84936352a94098408493637290319840807376a2914084a787a3a27352732173a0735371a341403132709143a07275a1a471a37143717031 1 10 (145956960933885) box27686_5_gram661 box27686_5_gram662
private theorem box27686_5_gram660_checked : box27686_5_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram656_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram660_run box27686_5_gram660_left_eq box27686_5_gram660_right_eq box27686_5_gram661_checked box27686_5_gram662_checked

def box27686_5_gram656 : Tree 12 := .split 0 0x0 1 7 (-75229885023375) box27686_5_gram657 box27686_5_gram660
private theorem box27686_5_gram656_checked : box27686_5_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram650_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram656_run box27686_5_gram656_left_eq box27686_5_gram656_right_eq box27686_5_gram657_checked box27686_5_gram660_checked

def box27686_5_gram650 : Tree 12 := .split 0 0x0 3 7 (47725812163475) box27686_5_gram651 box27686_5_gram656
private theorem box27686_5_gram650_checked : box27686_5_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram642_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram650_run box27686_5_gram650_left_eq box27686_5_gram650_right_eq box27686_5_gram651_checked box27686_5_gram656_checked

def box27686_5_gram642 : Tree 12 := .split 9 0x403192304371a941954143a7a4715471a371 1 10 (134169114948800) box27686_5_gram643 box27686_5_gram650
private theorem box27686_5_gram642_checked : box27686_5_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram632_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram642_run box27686_5_gram642_left_eq box27686_5_gram642_right_eq box27686_5_gram643_checked box27686_5_gram650_checked

def box27686_5_gram632 : Tree 12 := .split 0 0x0 1 7 (-87017731008460) box27686_5_gram633 box27686_5_gram642
theorem box27686_5_gram632_checked : box27686_5_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram598_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram632_run box27686_5_gram632_left_eq box27686_5_gram632_right_eq box27686_5_gram633_checked box27686_5_gram642_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
