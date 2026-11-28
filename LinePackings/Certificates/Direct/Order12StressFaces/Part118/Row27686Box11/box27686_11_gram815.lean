module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram814_left.bind (run row27686Orientation.signs 9 0x5041403143714351a94197419173a4715471))).map Grid.toRows)
private def box27686_11_gram815_run0 : Option (Grid 12) := box27686_11_gram815_run0Rows.map Grid.ofRows
private theorem box27686_11_gram815_run0_eq : (box27686_11_gram814_left.bind (run row27686Orientation.signs 9 0x5041403143714351a94197419173a4715471)) = box27686_11_gram815_run0 := by decide +kernel

private theorem box27686_11_gram815_run : box27686_11_gram814_left.bind (run row27686Orientation.signs 9 0x5041403143714351a94197419173a4715471) = box27686_11_gram815_run0 :=
  box27686_11_gram815_run0_eq

private def box27686_11_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram815_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram815_left : Option (Grid 12) := box27686_11_gram815_leftRows.map Grid.ofRows
private theorem box27686_11_gram815_left_eq : splitChild? row27686Orientation.signs box27686_11_gram815_run0 0 0 1 10 (136074157382387) false = box27686_11_gram815_left := by decide +kernel

private def box27686_11_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram815_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram815_right : Option (Grid 12) := box27686_11_gram815_rightRows.map Grid.ofRows
private theorem box27686_11_gram815_right_eq : splitChild? row27686Orientation.signs box27686_11_gram815_run0 0 0 1 10 (136074157382387) true = box27686_11_gram815_right := by decide +kernel

private def box27686_11_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram815_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a051))).map Grid.toRows)
private def box27686_11_gram816_run0 : Option (Grid 12) := box27686_11_gram816_run0Rows.map Grid.ofRows
private theorem box27686_11_gram816_run0_eq : (box27686_11_gram815_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a051)) = box27686_11_gram816_run0 := by decide +kernel

private theorem box27686_11_gram816_run : box27686_11_gram815_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a051) = box27686_11_gram816_run0 :=
  box27686_11_gram816_run0_eq

private def box27686_11_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram816_run0 0 0 3 7 (49902999851959) false).map Grid.toRows)
private def box27686_11_gram816_left : Option (Grid 12) := box27686_11_gram816_leftRows.map Grid.ofRows
private theorem box27686_11_gram816_left_eq : splitChild? row27686Orientation.signs box27686_11_gram816_run0 0 0 3 7 (49902999851959) false = box27686_11_gram816_left := by decide +kernel

private def box27686_11_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram816_run0 0 0 3 7 (49902999851959) true).map Grid.toRows)
private def box27686_11_gram816_right : Option (Grid 12) := box27686_11_gram816_rightRows.map Grid.ofRows
private theorem box27686_11_gram816_right_eq : splitChild? row27686Orientation.signs box27686_11_gram816_run0 0 0 3 7 (49902999851959) true = box27686_11_gram816_right := by decide +kernel

private def box27686_11_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram816_left.bind (run row27686Orientation.signs 24 0x9174978387a18193917391749783987398a0a940984084a787a38493a983a07380739871a341974087a3914343717031))).map Grid.toRows)
private def box27686_11_gram817_run0 : Option (Grid 12) := box27686_11_gram817_run0Rows.map Grid.ofRows
private theorem box27686_11_gram817_run0_eq : (box27686_11_gram816_left.bind (run row27686Orientation.signs 24 0x9174978387a18193917391749783987398a0a940984084a787a38493a983a07380739871a341974087a3914343717031)) = box27686_11_gram817_run0 := by decide +kernel

private theorem box27686_11_gram817_run : box27686_11_gram816_left.bind (run row27686Orientation.signs 24 0x9174978387a18193917391749783987398a0a940984084a787a38493a983a07380739871a341974087a3914343717031) = box27686_11_gram817_run0 :=
  box27686_11_gram817_run0_eq

def box27686_11_gram817 : Tree 12 := .close 24 0x9174978387a18193917391749783987398a0a940984084a787a38493a983a07380739871a341974087a3914343717031
private theorem box27686_11_gram817_checked : box27686_11_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram816_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram817_run (by decide +kernel)

private def box27686_11_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram816_right.bind (run row27686Orientation.signs 28 0x981091749783807387a1819398739173917497a387a3a983a341a490a98398a0a9409840974084308493a98340319830a073807343717031))).map Grid.toRows)
private def box27686_11_gram818_run0 : Option (Grid 12) := box27686_11_gram818_run0Rows.map Grid.ofRows
private theorem box27686_11_gram818_run0_eq : (box27686_11_gram816_right.bind (run row27686Orientation.signs 28 0x981091749783807387a1819398739173917497a387a3a983a341a490a98398a0a9409840974084308493a98340319830a073807343717031)) = box27686_11_gram818_run0 := by decide +kernel

private theorem box27686_11_gram818_run : box27686_11_gram816_right.bind (run row27686Orientation.signs 28 0x981091749783807387a1819398739173917497a387a3a983a341a490a98398a0a9409840974084308493a98340319830a073807343717031) = box27686_11_gram818_run0 :=
  box27686_11_gram818_run0_eq

def box27686_11_gram818 : Tree 12 := .close 28 0x981091749783807387a1819398739173917497a387a3a983a341a490a98398a0a9409840974084308493a98340319830a073807343717031
private theorem box27686_11_gram818_checked : box27686_11_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram816_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram818_run (by decide +kernel)

def box27686_11_gram816 : Tree 12 := .split 4 0x87a3a341a471a051 3 7 (49902999851959) box27686_11_gram817 box27686_11_gram818
private theorem box27686_11_gram816_checked : box27686_11_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram815_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram816_run box27686_11_gram816_left_eq box27686_11_gram816_right_eq box27686_11_gram817_checked box27686_11_gram818_checked

private def box27686_11_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram815_right.bind (run row27686Orientation.signs 3 0xa471a051a341))).map Grid.toRows)
private def box27686_11_gram819_run0 : Option (Grid 12) := box27686_11_gram819_run0Rows.map Grid.ofRows
private theorem box27686_11_gram819_run0_eq : (box27686_11_gram815_right.bind (run row27686Orientation.signs 3 0xa471a051a341)) = box27686_11_gram819_run0 := by decide +kernel

private theorem box27686_11_gram819_run : box27686_11_gram815_right.bind (run row27686Orientation.signs 3 0xa471a051a341) = box27686_11_gram819_run0 :=
  box27686_11_gram819_run0_eq

private def box27686_11_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram819_run0 0 0 3 7 (49902999851959) false).map Grid.toRows)
private def box27686_11_gram819_left : Option (Grid 12) := box27686_11_gram819_leftRows.map Grid.ofRows
private theorem box27686_11_gram819_left_eq : splitChild? row27686Orientation.signs box27686_11_gram819_run0 0 0 3 7 (49902999851959) false = box27686_11_gram819_left := by decide +kernel

private def box27686_11_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram819_run0 0 0 3 7 (49902999851959) true).map Grid.toRows)
private def box27686_11_gram819_right : Option (Grid 12) := box27686_11_gram819_rightRows.map Grid.ofRows
private theorem box27686_11_gram819_right_eq : splitChild? row27686Orientation.signs box27686_11_gram819_run0 0 0 3 7 (49902999851959) true = box27686_11_gram819_right := by decide +kernel

private def box27686_11_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram819_left.bind (run row27686Orientation.signs 14 0x8793984084a784938073974098a387a3a3414031a940a07343717031))).map Grid.toRows)
private def box27686_11_gram820_run0 : Option (Grid 12) := box27686_11_gram820_run0Rows.map Grid.ofRows
private theorem box27686_11_gram820_run0_eq : (box27686_11_gram819_left.bind (run row27686Orientation.signs 14 0x8793984084a784938073974098a387a3a3414031a940a07343717031)) = box27686_11_gram820_run0 := by decide +kernel

private theorem box27686_11_gram820_run : box27686_11_gram819_left.bind (run row27686Orientation.signs 14 0x8793984084a784938073974098a387a3a3414031a940a07343717031) = box27686_11_gram820_run0 :=
  box27686_11_gram820_run0_eq

private def box27686_11_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram820_run0 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram820_left : Option (Grid 12) := box27686_11_gram820_leftRows.map Grid.ofRows
private theorem box27686_11_gram820_left_eq : splitChild? row27686Orientation.signs box27686_11_gram820_run0 0 0 1 7 (-101108986783526) false = box27686_11_gram820_left := by decide +kernel

private def box27686_11_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram820_run0 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram820_right : Option (Grid 12) := box27686_11_gram820_rightRows.map Grid.ofRows
private theorem box27686_11_gram820_right_eq : splitChild? row27686Orientation.signs box27686_11_gram820_run0 0 0 1 7 (-101108986783526) true = box27686_11_gram820_right := by decide +kernel

private def box27686_11_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram820_left.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b573a2735273b78132a0b3a9b398b79497a375a38793b1938193a9839873a27391735371a341a4903270a94098409740a983a341403184a0a073807375a1a47143717031))).map Grid.toRows)
private def box27686_11_gram821_run0 : Option (Grid 12) := box27686_11_gram821_run0Rows.map Grid.ofRows
private theorem box27686_11_gram821_run0_eq : (box27686_11_gram820_left.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b573a2735273b78132a0b3a9b398b79497a375a38793b1938193a9839873a27391735371a341a4903270a94098409740a983a341403184a0a073807375a1a47143717031)) = box27686_11_gram821_run0 := by decide +kernel

private def box27686_11_gram821_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram821_run0.bind (run row27686Orientation.signs 5 0x52b6b2a3ba83b573a273))).map Grid.toRows)
private def box27686_11_gram821_run32 : Option (Grid 12) := box27686_11_gram821_run32Rows.map Grid.ofRows
private theorem box27686_11_gram821_run32_eq : (box27686_11_gram821_run0.bind (run row27686Orientation.signs 5 0x52b6b2a3ba83b573a273)) = box27686_11_gram821_run32 := by decide +kernel

private theorem box27686_11_gram821_run : box27686_11_gram820_left.bind (run row27686Orientation.signs 37 0x52b6b2a3ba83b573a2735273b78132a0b3a9b398b79497a375a38793b1938193a9839873a27391735371a341a4903270a94098409740a983a341403184a0a073807375a1a47143717031) = box27686_11_gram821_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b2a3ba83b573a2735273b78132a0b3a9b398b79497a375a38793b1938193a9839873a27391735371a341a4903270a94098409740a983a341403184a0a073807375a1a47143717031 box27686_11_gram821_run0_eq (box27686_11_gram821_run32_eq)

def box27686_11_gram821 : Tree 12 := .close 37 0x52b6b2a3ba83b573a2735273b78132a0b3a9b398b79497a375a38793b1938193a9839873a27391735371a341a4903270a94098409740a983a341403184a0a073807375a1a47143717031
private theorem box27686_11_gram821_checked : box27686_11_gram821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram820_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram821_run (by decide +kernel)

private def box27686_11_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram820_right.bind (run row27686Orientation.signs 14 0xa94090a3a983a073a3414031a940984084a78493a073a47143717031))).map Grid.toRows)
private def box27686_11_gram822_run0 : Option (Grid 12) := box27686_11_gram822_run0Rows.map Grid.ofRows
private theorem box27686_11_gram822_run0_eq : (box27686_11_gram820_right.bind (run row27686Orientation.signs 14 0xa94090a3a983a073a3414031a940984084a78493a073a47143717031)) = box27686_11_gram822_run0 := by decide +kernel

private theorem box27686_11_gram822_run : box27686_11_gram820_right.bind (run row27686Orientation.signs 14 0xa94090a3a983a073a3414031a940984084a78493a073a47143717031) = box27686_11_gram822_run0 :=
  box27686_11_gram822_run0_eq

private def box27686_11_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram822_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram822_left : Option (Grid 12) := box27686_11_gram822_leftRows.map Grid.ofRows
private theorem box27686_11_gram822_left_eq : splitChild? row27686Orientation.signs box27686_11_gram822_run0 0 0 1 10 (147729214248674) false = box27686_11_gram822_left := by decide +kernel

private def box27686_11_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram822_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram822_right : Option (Grid 12) := box27686_11_gram822_rightRows.map Grid.ofRows
private theorem box27686_11_gram822_right_eq : splitChild? row27686Orientation.signs box27686_11_gram822_run0 0 0 1 10 (147729214248674) true = box27686_11_gram822_right := by decide +kernel

private def box27686_11_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram822_left.bind (run row27686Orientation.signs 6 0xa094a493a983a471a051a341))).map Grid.toRows)
private def box27686_11_gram823_run0 : Option (Grid 12) := box27686_11_gram823_run0Rows.map Grid.ofRows
private theorem box27686_11_gram823_run0_eq : (box27686_11_gram822_left.bind (run row27686Orientation.signs 6 0xa094a493a983a471a051a341)) = box27686_11_gram823_run0 := by decide +kernel

private theorem box27686_11_gram823_run : box27686_11_gram822_left.bind (run row27686Orientation.signs 6 0xa094a493a983a471a051a341) = box27686_11_gram823_run0 :=
  box27686_11_gram823_run0_eq

def box27686_11_gram823 : Tree 12 := .close 6 0xa094a493a983a471a051a341
private theorem box27686_11_gram823_checked : box27686_11_gram823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram822_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram823_run (by decide +kernel)

private def box27686_11_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram822_right.bind (run row27686Orientation.signs 13 0x93a898a39873a341a940974087a390a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_11_gram824_run0 : Option (Grid 12) := box27686_11_gram824_run0Rows.map Grid.ofRows
private theorem box27686_11_gram824_run0_eq : (box27686_11_gram822_right.bind (run row27686Orientation.signs 13 0x93a898a39873a341a940974087a390a3a983a073a471a051a341)) = box27686_11_gram824_run0 := by decide +kernel

private theorem box27686_11_gram824_run : box27686_11_gram822_right.bind (run row27686Orientation.signs 13 0x93a898a39873a341a940974087a390a3a983a073a471a051a341) = box27686_11_gram824_run0 :=
  box27686_11_gram824_run0_eq

def box27686_11_gram824 : Tree 12 := .close 13 0x93a898a39873a341a940974087a390a3a983a073a471a051a341
private theorem box27686_11_gram824_checked : box27686_11_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram822_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram824_run (by decide +kernel)

def box27686_11_gram822 : Tree 12 := .split 14 0xa94090a3a983a073a3414031a940984084a78493a073a47143717031 1 10 (147729214248674) box27686_11_gram823 box27686_11_gram824
private theorem box27686_11_gram822_checked : box27686_11_gram822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram820_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram822_run box27686_11_gram822_left_eq box27686_11_gram822_right_eq box27686_11_gram823_checked box27686_11_gram824_checked

def box27686_11_gram820 : Tree 12 := .split 14 0x8793984084a784938073974098a387a3a3414031a940a07343717031 1 7 (-101108986783526) box27686_11_gram821 box27686_11_gram822
private theorem box27686_11_gram820_checked : box27686_11_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram819_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram820_run box27686_11_gram820_left_eq box27686_11_gram820_right_eq box27686_11_gram821_checked box27686_11_gram822_checked

private theorem box27686_11_gram825_run : box27686_11_gram819_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram819_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram819_right

private def box27686_11_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram819_right 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram825_left : Option (Grid 12) := box27686_11_gram825_leftRows.map Grid.ofRows
private theorem box27686_11_gram825_left_eq : splitChild? row27686Orientation.signs box27686_11_gram819_right 0 0 1 7 (-101108986783526) false = box27686_11_gram825_left := by decide +kernel

private def box27686_11_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram819_right 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram825_right : Option (Grid 12) := box27686_11_gram825_rightRows.map Grid.ofRows
private theorem box27686_11_gram825_right_eq : splitChild? row27686Orientation.signs box27686_11_gram819_right 0 0 1 7 (-101108986783526) true = box27686_11_gram825_right := by decide +kernel

private def box27686_11_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram825_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_11_gram826_run0 : Option (Grid 12) := box27686_11_gram826_run0Rows.map Grid.ofRows
private theorem box27686_11_gram826_run0_eq : (box27686_11_gram825_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_11_gram826_run0 := by decide +kernel

private theorem box27686_11_gram826_run : box27686_11_gram825_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_11_gram826_run0 :=
  box27686_11_gram826_run0_eq

def box27686_11_gram826 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_11_gram826_checked : box27686_11_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram825_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram826_run (by decide +kernel)

private def box27686_11_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram825_right.bind (run row27686Orientation.signs 15 0xa94098408493a07380734031984084a787a384938073a471a37143717031))).map Grid.toRows)
private def box27686_11_gram827_run0 : Option (Grid 12) := box27686_11_gram827_run0Rows.map Grid.ofRows
private theorem box27686_11_gram827_run0_eq : (box27686_11_gram825_right.bind (run row27686Orientation.signs 15 0xa94098408493a07380734031984084a787a384938073a471a37143717031)) = box27686_11_gram827_run0 := by decide +kernel

private theorem box27686_11_gram827_run : box27686_11_gram825_right.bind (run row27686Orientation.signs 15 0xa94098408493a07380734031984084a787a384938073a471a37143717031) = box27686_11_gram827_run0 :=
  box27686_11_gram827_run0_eq

private def box27686_11_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram827_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram827_left : Option (Grid 12) := box27686_11_gram827_leftRows.map Grid.ofRows
private theorem box27686_11_gram827_left_eq : splitChild? row27686Orientation.signs box27686_11_gram827_run0 0 0 1 10 (147729214248674) false = box27686_11_gram827_left := by decide +kernel

private def box27686_11_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram827_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram827_right : Option (Grid 12) := box27686_11_gram827_rightRows.map Grid.ofRows
private theorem box27686_11_gram827_right_eq : splitChild? row27686Orientation.signs box27686_11_gram827_run0 0 0 1 10 (147729214248674) true = box27686_11_gram827_right := by decide +kernel

private def box27686_11_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram827_left.bind (run row27686Orientation.signs 6 0xa09490a3a983a471a051a341))).map Grid.toRows)
private def box27686_11_gram828_run0 : Option (Grid 12) := box27686_11_gram828_run0Rows.map Grid.ofRows
private theorem box27686_11_gram828_run0_eq : (box27686_11_gram827_left.bind (run row27686Orientation.signs 6 0xa09490a3a983a471a051a341)) = box27686_11_gram828_run0 := by decide +kernel

private theorem box27686_11_gram828_run : box27686_11_gram827_left.bind (run row27686Orientation.signs 6 0xa09490a3a983a471a051a341) = box27686_11_gram828_run0 :=
  box27686_11_gram828_run0_eq

def box27686_11_gram828 : Tree 12 := .close 6 0xa09490a3a983a471a051a341
private theorem box27686_11_gram828_checked : box27686_11_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram827_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram828_run (by decide +kernel)

private def box27686_11_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram827_right.bind (run row27686Orientation.signs 13 0x93a898a3a9839873a341a940974087a390a3a983a073a471a341))).map Grid.toRows)
private def box27686_11_gram829_run0 : Option (Grid 12) := box27686_11_gram829_run0Rows.map Grid.ofRows
private theorem box27686_11_gram829_run0_eq : (box27686_11_gram827_right.bind (run row27686Orientation.signs 13 0x93a898a3a9839873a341a940974087a390a3a983a073a471a341)) = box27686_11_gram829_run0 := by decide +kernel

private theorem box27686_11_gram829_run : box27686_11_gram827_right.bind (run row27686Orientation.signs 13 0x93a898a3a9839873a341a940974087a390a3a983a073a471a341) = box27686_11_gram829_run0 :=
  box27686_11_gram829_run0_eq

def box27686_11_gram829 : Tree 12 := .close 13 0x93a898a3a9839873a341a940974087a390a3a983a073a471a341
private theorem box27686_11_gram829_checked : box27686_11_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram827_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram829_run (by decide +kernel)

def box27686_11_gram827 : Tree 12 := .split 15 0xa94098408493a07380734031984084a787a384938073a471a37143717031 1 10 (147729214248674) box27686_11_gram828 box27686_11_gram829
private theorem box27686_11_gram827_checked : box27686_11_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram825_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram827_run box27686_11_gram827_left_eq box27686_11_gram827_right_eq box27686_11_gram828_checked box27686_11_gram829_checked

def box27686_11_gram825 : Tree 12 := .split 0 0x0 1 7 (-101108986783526) box27686_11_gram826 box27686_11_gram827
private theorem box27686_11_gram825_checked : box27686_11_gram825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram819_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram825_run box27686_11_gram825_left_eq box27686_11_gram825_right_eq box27686_11_gram826_checked box27686_11_gram827_checked

def box27686_11_gram819 : Tree 12 := .split 3 0xa471a051a341 3 7 (49902999851959) box27686_11_gram820 box27686_11_gram825
private theorem box27686_11_gram819_checked : box27686_11_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram815_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram819_run box27686_11_gram819_left_eq box27686_11_gram819_right_eq box27686_11_gram820_checked box27686_11_gram825_checked

def box27686_11_gram815 : Tree 12 := .split 9 0x5041403143714351a94197419173a4715471 1 10 (136074157382387) box27686_11_gram816 box27686_11_gram819
theorem box27686_11_gram815_checked : box27686_11_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram814_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram815_run box27686_11_gram815_left_eq box27686_11_gram815_right_eq box27686_11_gram816_checked box27686_11_gram819_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
