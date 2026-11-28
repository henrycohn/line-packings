module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_0_gram518_run : box27686_0_gram486_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram486_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram486_right

private def box27686_0_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram486_right 0 0 1 7 (-84995899205687) false).map Grid.toRows)
private def box27686_0_gram518_left : Option (Grid 12) := box27686_0_gram518_leftRows.map Grid.ofRows
private theorem box27686_0_gram518_left_eq : splitChild? row27686Orientation.signs box27686_0_gram486_right 0 0 1 7 (-84995899205687) false = box27686_0_gram518_left := by decide +kernel

private def box27686_0_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram486_right 0 0 1 7 (-84995899205687) true).map Grid.toRows)
private def box27686_0_gram518_right : Option (Grid 12) := box27686_0_gram518_rightRows.map Grid.ofRows
private theorem box27686_0_gram518_right_eq : splitChild? row27686Orientation.signs box27686_0_gram486_right 0 0 1 7 (-84995899205687) true = box27686_0_gram518_right := by decide +kernel

private def box27686_0_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram518_left.bind (run row27686Orientation.signs 9 0x50414031849343714351a941a47154717031))).map Grid.toRows)
private def box27686_0_gram519_run0 : Option (Grid 12) := box27686_0_gram519_run0Rows.map Grid.ofRows
private theorem box27686_0_gram519_run0_eq : (box27686_0_gram518_left.bind (run row27686Orientation.signs 9 0x50414031849343714351a941a47154717031)) = box27686_0_gram519_run0 := by decide +kernel

private theorem box27686_0_gram519_run : box27686_0_gram518_left.bind (run row27686Orientation.signs 9 0x50414031849343714351a941a47154717031) = box27686_0_gram519_run0 :=
  box27686_0_gram519_run0_eq

private def box27686_0_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram519_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram519_left : Option (Grid 12) := box27686_0_gram519_leftRows.map Grid.ofRows
private theorem box27686_0_gram519_left_eq : splitChild? row27686Orientation.signs box27686_0_gram519_run0 0 0 1 10 (132586579960203) false = box27686_0_gram519_left := by decide +kernel

private def box27686_0_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram519_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram519_right : Option (Grid 12) := box27686_0_gram519_rightRows.map Grid.ofRows
private theorem box27686_0_gram519_right_eq : splitChild? row27686Orientation.signs box27686_0_gram519_run0 0 0 1 10 (132586579960203) true = box27686_0_gram519_right := by decide +kernel

private def box27686_0_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram519_left.bind (run row27686Orientation.signs 21 0x9081803181a7917481749783874184a08490984084a58573807387a187a3a0735471a34175a1a471a051))).map Grid.toRows)
private def box27686_0_gram520_run0 : Option (Grid 12) := box27686_0_gram520_run0Rows.map Grid.ofRows
private theorem box27686_0_gram520_run0_eq : (box27686_0_gram519_left.bind (run row27686Orientation.signs 21 0x9081803181a7917481749783874184a08490984084a58573807387a187a3a0735471a34175a1a471a051)) = box27686_0_gram520_run0 := by decide +kernel

private theorem box27686_0_gram520_run : box27686_0_gram519_left.bind (run row27686Orientation.signs 21 0x9081803181a7917481749783874184a08490984084a58573807387a187a3a0735471a34175a1a471a051) = box27686_0_gram520_run0 :=
  box27686_0_gram520_run0_eq

def box27686_0_gram520 : Tree 12 := .close 21 0x9081803181a7917481749783874184a08490984084a58573807387a187a3a0735471a34175a1a471a051
private theorem box27686_0_gram520_checked : box27686_0_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram519_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram520_run (by decide +kernel)

private def box27686_0_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram519_right.bind (run row27686Orientation.signs 6 0x97a387a3a341a940a471a051))).map Grid.toRows)
private def box27686_0_gram521_run0 : Option (Grid 12) := box27686_0_gram521_run0Rows.map Grid.ofRows
private theorem box27686_0_gram521_run0_eq : (box27686_0_gram519_right.bind (run row27686Orientation.signs 6 0x97a387a3a341a940a471a051)) = box27686_0_gram521_run0 := by decide +kernel

private theorem box27686_0_gram521_run : box27686_0_gram519_right.bind (run row27686Orientation.signs 6 0x97a387a3a341a940a471a051) = box27686_0_gram521_run0 :=
  box27686_0_gram521_run0_eq

private def box27686_0_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram521_run0 0 0 3 7 (45935119804611) false).map Grid.toRows)
private def box27686_0_gram521_left : Option (Grid 12) := box27686_0_gram521_leftRows.map Grid.ofRows
private theorem box27686_0_gram521_left_eq : splitChild? row27686Orientation.signs box27686_0_gram521_run0 0 0 3 7 (45935119804611) false = box27686_0_gram521_left := by decide +kernel

private def box27686_0_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram521_run0 0 0 3 7 (45935119804611) true).map Grid.toRows)
private def box27686_0_gram521_right : Option (Grid 12) := box27686_0_gram521_rightRows.map Grid.ofRows
private theorem box27686_0_gram521_right_eq : splitChild? row27686Orientation.signs box27686_0_gram521_run0 0 0 3 7 (45935119804611) true = box27686_0_gram521_right := by decide +kernel

private def box27686_0_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram521_left.bind (run row27686Orientation.signs 11 0x9840849398713270974084a787a38073914343717031))).map Grid.toRows)
private def box27686_0_gram522_run0 : Option (Grid 12) := box27686_0_gram522_run0Rows.map Grid.ofRows
private theorem box27686_0_gram522_run0_eq : (box27686_0_gram521_left.bind (run row27686Orientation.signs 11 0x9840849398713270974084a787a38073914343717031)) = box27686_0_gram522_run0 := by decide +kernel

private theorem box27686_0_gram522_run : box27686_0_gram521_left.bind (run row27686Orientation.signs 11 0x9840849398713270974084a787a38073914343717031) = box27686_0_gram522_run0 :=
  box27686_0_gram522_run0_eq

private def box27686_0_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram522_run0 0 0 1 10 (144484250148832) false).map Grid.toRows)
private def box27686_0_gram522_left : Option (Grid 12) := box27686_0_gram522_leftRows.map Grid.ofRows
private theorem box27686_0_gram522_left_eq : splitChild? row27686Orientation.signs box27686_0_gram522_run0 0 0 1 10 (144484250148832) false = box27686_0_gram522_left := by decide +kernel

private def box27686_0_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram522_run0 0 0 1 10 (144484250148832) true).map Grid.toRows)
private def box27686_0_gram522_right : Option (Grid 12) := box27686_0_gram522_rightRows.map Grid.ofRows
private theorem box27686_0_gram522_right_eq : splitChild? row27686Orientation.signs box27686_0_gram522_run0 0 0 1 10 (144484250148832) true = box27686_0_gram522_right := by decide +kernel

private def box27686_0_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram522_left.bind (run row27686Orientation.signs 11 0xa094a983a34198a0a49080a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_0_gram523_run0 : Option (Grid 12) := box27686_0_gram523_run0Rows.map Grid.ofRows
private theorem box27686_0_gram523_run0_eq : (box27686_0_gram522_left.bind (run row27686Orientation.signs 11 0xa094a983a34198a0a49080a3a983a073a471a051a341)) = box27686_0_gram523_run0 := by decide +kernel

private theorem box27686_0_gram523_run : box27686_0_gram522_left.bind (run row27686Orientation.signs 11 0xa094a983a34198a0a49080a3a983a073a471a051a341) = box27686_0_gram523_run0 :=
  box27686_0_gram523_run0_eq

def box27686_0_gram523 : Tree 12 := .close 11 0xa094a983a34198a0a49080a3a983a073a471a051a341
private theorem box27686_0_gram523_checked : box27686_0_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram522_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram523_run (by decide +kernel)

private def box27686_0_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram522_right.bind (run row27686Orientation.signs 32 0x21b661a5b165b2a3b193a273a341a62132a0a490b3a9b39843a761a59174a98397839873a273a341a62132a0a490a940984087a390a380a38493a983a2732173a073a34132a0a940984084a761a587a3a273a073a471a051a341))).map Grid.toRows)
private def box27686_0_gram524_run0 : Option (Grid 12) := box27686_0_gram524_run0Rows.map Grid.ofRows
private theorem box27686_0_gram524_run0_eq : (box27686_0_gram522_right.bind (run row27686Orientation.signs 32 0x21b661a5b165b2a3b193a273a341a62132a0a490b3a9b39843a761a59174a98397839873a273a341a62132a0a490a940984087a390a380a38493a983a2732173a073a34132a0a940984084a761a587a3a273a073a471a051a341)) = box27686_0_gram524_run0 := by decide +kernel

private def box27686_0_gram524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram524_run0.bind (run row27686Orientation.signs 13 0x21b661a5b165b2a3b193a273a341a62132a0a490b3a9b39843a7))).map Grid.toRows)
private def box27686_0_gram524_run32 : Option (Grid 12) := box27686_0_gram524_run32Rows.map Grid.ofRows
private theorem box27686_0_gram524_run32_eq : (box27686_0_gram524_run0.bind (run row27686Orientation.signs 13 0x21b661a5b165b2a3b193a273a341a62132a0a490b3a9b39843a7)) = box27686_0_gram524_run32 := by decide +kernel

private theorem box27686_0_gram524_run : box27686_0_gram522_right.bind (run row27686Orientation.signs 45 0x21b661a5b165b2a3b193a273a341a62132a0a490b3a9b39843a761a59174a98397839873a273a341a62132a0a490a940984087a390a380a38493a983a2732173a073a34132a0a940984084a761a587a3a273a073a471a051a341) = box27686_0_gram524_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x21b661a5b165b2a3b193a273a341a62132a0a490b3a9b39843a761a59174a98397839873a273a341a62132a0a490a940984087a390a380a38493a983a2732173a073a34132a0a940984084a761a587a3a273a073a471a051a341 box27686_0_gram524_run0_eq (box27686_0_gram524_run32_eq)

def box27686_0_gram524 : Tree 12 := .close 45 0x21b661a5b165b2a3b193a273a341a62132a0a490b3a9b39843a761a59174a98397839873a273a341a62132a0a490a940984087a390a380a38493a983a2732173a073a34132a0a940984084a761a587a3a273a073a471a051a341
private theorem box27686_0_gram524_checked : box27686_0_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram522_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram524_run (by decide +kernel)

def box27686_0_gram522 : Tree 12 := .split 11 0x9840849398713270974084a787a38073914343717031 1 10 (144484250148832) box27686_0_gram523 box27686_0_gram524
private theorem box27686_0_gram522_checked : box27686_0_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram521_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram522_run box27686_0_gram522_left_eq box27686_0_gram522_right_eq box27686_0_gram523_checked box27686_0_gram524_checked

private def box27686_0_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram521_right.bind (run row27686Orientation.signs 18 0xa490a98398a0a940984084a787a38493a983a073a3414031984084a78493807343717031))).map Grid.toRows)
private def box27686_0_gram525_run0 : Option (Grid 12) := box27686_0_gram525_run0Rows.map Grid.ofRows
private theorem box27686_0_gram525_run0_eq : (box27686_0_gram521_right.bind (run row27686Orientation.signs 18 0xa490a98398a0a940984084a787a38493a983a073a3414031984084a78493807343717031)) = box27686_0_gram525_run0 := by decide +kernel

private theorem box27686_0_gram525_run : box27686_0_gram521_right.bind (run row27686Orientation.signs 18 0xa490a98398a0a940984084a787a38493a983a073a3414031984084a78493807343717031) = box27686_0_gram525_run0 :=
  box27686_0_gram525_run0_eq

private def box27686_0_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram525_run0 0 0 1 10 (144484250148832) false).map Grid.toRows)
private def box27686_0_gram525_left : Option (Grid 12) := box27686_0_gram525_leftRows.map Grid.ofRows
private theorem box27686_0_gram525_left_eq : splitChild? row27686Orientation.signs box27686_0_gram525_run0 0 0 1 10 (144484250148832) false = box27686_0_gram525_left := by decide +kernel

private def box27686_0_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram525_run0 0 0 1 10 (144484250148832) true).map Grid.toRows)
private def box27686_0_gram525_right : Option (Grid 12) := box27686_0_gram525_rightRows.map Grid.ofRows
private theorem box27686_0_gram525_right_eq : splitChild? row27686Orientation.signs box27686_0_gram525_run0 0 0 1 10 (144484250148832) true = box27686_0_gram525_right := by decide +kernel

private def box27686_0_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram525_left.bind (run row27686Orientation.signs 5 0xa09490a3a983a471a341))).map Grid.toRows)
private def box27686_0_gram526_run0 : Option (Grid 12) := box27686_0_gram526_run0Rows.map Grid.ofRows
private theorem box27686_0_gram526_run0_eq : (box27686_0_gram525_left.bind (run row27686Orientation.signs 5 0xa09490a3a983a471a341)) = box27686_0_gram526_run0 := by decide +kernel

private theorem box27686_0_gram526_run : box27686_0_gram525_left.bind (run row27686Orientation.signs 5 0xa09490a3a983a471a341) = box27686_0_gram526_run0 :=
  box27686_0_gram526_run0_eq

def box27686_0_gram526 : Tree 12 := .close 5 0xa09490a3a983a471a341
private theorem box27686_0_gram526_checked : box27686_0_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram525_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram526_run (by decide +kernel)

private def box27686_0_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram525_right.bind (run row27686Orientation.signs 16 0xa194a174917497a3a9839173a341a49043a797a390a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_0_gram527_run0 : Option (Grid 12) := box27686_0_gram527_run0Rows.map Grid.ofRows
private theorem box27686_0_gram527_run0_eq : (box27686_0_gram525_right.bind (run row27686Orientation.signs 16 0xa194a174917497a3a9839173a341a49043a797a390a3a983a073a471a051a341)) = box27686_0_gram527_run0 := by decide +kernel

private theorem box27686_0_gram527_run : box27686_0_gram525_right.bind (run row27686Orientation.signs 16 0xa194a174917497a3a9839173a341a49043a797a390a3a983a073a471a051a341) = box27686_0_gram527_run0 :=
  box27686_0_gram527_run0_eq

def box27686_0_gram527 : Tree 12 := .close 16 0xa194a174917497a3a9839173a341a49043a797a390a3a983a073a471a051a341
private theorem box27686_0_gram527_checked : box27686_0_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram525_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram527_run (by decide +kernel)

def box27686_0_gram525 : Tree 12 := .split 18 0xa490a98398a0a940984084a787a38493a983a073a3414031984084a78493807343717031 1 10 (144484250148832) box27686_0_gram526 box27686_0_gram527
private theorem box27686_0_gram525_checked : box27686_0_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram521_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram525_run box27686_0_gram525_left_eq box27686_0_gram525_right_eq box27686_0_gram526_checked box27686_0_gram527_checked

def box27686_0_gram521 : Tree 12 := .split 6 0x97a387a3a341a940a471a051 3 7 (45935119804611) box27686_0_gram522 box27686_0_gram525
private theorem box27686_0_gram521_checked : box27686_0_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram519_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram521_run box27686_0_gram521_left_eq box27686_0_gram521_right_eq box27686_0_gram522_checked box27686_0_gram525_checked

def box27686_0_gram519 : Tree 12 := .split 9 0x50414031849343714351a941a47154717031 1 10 (132586579960203) box27686_0_gram520 box27686_0_gram521
private theorem box27686_0_gram519_checked : box27686_0_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram518_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram519_run box27686_0_gram519_left_eq box27686_0_gram519_right_eq box27686_0_gram520_checked box27686_0_gram521_checked

private def box27686_0_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram518_right.bind (run row27686Orientation.signs 10 0x9140403192304371a9419541437575a1a4715471))).map Grid.toRows)
private def box27686_0_gram528_run0 : Option (Grid 12) := box27686_0_gram528_run0Rows.map Grid.ofRows
private theorem box27686_0_gram528_run0_eq : (box27686_0_gram518_right.bind (run row27686Orientation.signs 10 0x9140403192304371a9419541437575a1a4715471)) = box27686_0_gram528_run0 := by decide +kernel

private theorem box27686_0_gram528_run : box27686_0_gram518_right.bind (run row27686Orientation.signs 10 0x9140403192304371a9419541437575a1a4715471) = box27686_0_gram528_run0 :=
  box27686_0_gram528_run0_eq

private def box27686_0_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram528_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram528_left : Option (Grid 12) := box27686_0_gram528_leftRows.map Grid.ofRows
private theorem box27686_0_gram528_left_eq : splitChild? row27686Orientation.signs box27686_0_gram528_run0 0 0 1 10 (132586579960203) false = box27686_0_gram528_left := by decide +kernel

private def box27686_0_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram528_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram528_right : Option (Grid 12) := box27686_0_gram528_rightRows.map Grid.ofRows
private theorem box27686_0_gram528_right_eq : splitChild? row27686Orientation.signs box27686_0_gram528_run0 0 0 1 10 (132586579960203) true = box27686_0_gram528_right := by decide +kernel

private def box27686_0_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram528_left.bind (run row27686Orientation.signs 6 0xa05150415471a34175a1a471))).map Grid.toRows)
private def box27686_0_gram529_run0 : Option (Grid 12) := box27686_0_gram529_run0Rows.map Grid.ofRows
private theorem box27686_0_gram529_run0_eq : (box27686_0_gram528_left.bind (run row27686Orientation.signs 6 0xa05150415471a34175a1a471)) = box27686_0_gram529_run0 := by decide +kernel

private theorem box27686_0_gram529_run : box27686_0_gram528_left.bind (run row27686Orientation.signs 6 0xa05150415471a34175a1a471) = box27686_0_gram529_run0 :=
  box27686_0_gram529_run0_eq

private def box27686_0_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram529_run0 0 0 3 7 (45935119804611) false).map Grid.toRows)
private def box27686_0_gram529_left : Option (Grid 12) := box27686_0_gram529_leftRows.map Grid.ofRows
private theorem box27686_0_gram529_left_eq : splitChild? row27686Orientation.signs box27686_0_gram529_run0 0 0 3 7 (45935119804611) false = box27686_0_gram529_left := by decide +kernel

private def box27686_0_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram529_run0 0 0 3 7 (45935119804611) true).map Grid.toRows)
private def box27686_0_gram529_right : Option (Grid 12) := box27686_0_gram529_rightRows.map Grid.ofRows
private theorem box27686_0_gram529_right_eq : splitChild? row27686Orientation.signs box27686_0_gram529_run0 0 0 3 7 (45935119804611) true = box27686_0_gram529_right := by decide +kernel

private def box27686_0_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram529_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b7818741849032709810b398b19884a7b79470949174b1938193978398739173807387a18091874197319031a4908490b39891748193978398739173807387a1a09197319031917497839173817387a187419783817387a18741817387418471874184a784938741a49098408493a98398a084a0a94098408493a9838473a073807387a198719741a341403187a39143a37143717031))).map Grid.toRows)
private def box27686_0_gram530_run0 : Option (Grid 12) := box27686_0_gram530_run0Rows.map Grid.ofRows
private theorem box27686_0_gram530_run0_eq : (box27686_0_gram529_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b7818741849032709810b398b19884a7b79470949174b1938193978398739173807387a18091874197319031a4908490b39891748193978398739173807387a1a09197319031917497839173817387a187419783817387a18741817387418471874184a784938741a49098408493a98398a084a0a94098408493a9838473a073807387a198719741a341403187a39143a37143717031)) = box27686_0_gram530_run0 := by decide +kernel

private def box27686_0_gram530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram530_run0.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b7818741849032709810b398b19884a7b79470949174b1938193978398739173807387a18091874197319031a4908490b39891748193978398739173807387a1a09197319031917497839173817387a1874197838173))).map Grid.toRows)
private def box27686_0_gram530_run32 : Option (Grid 12) := box27686_0_gram530_run32Rows.map Grid.ofRows
private theorem box27686_0_gram530_run32_eq : (box27686_0_gram530_run0.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b7818741849032709810b398b19884a7b79470949174b1938193978398739173807387a18091874197319031a4908490b39891748193978398739173807387a1a09197319031917497839173817387a1874197838173)) = box27686_0_gram530_run32 := by decide +kernel

private def box27686_0_gram530_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram530_run32.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a2735273ba81b7818741849032709810b398b19884a7b79470949174))).map Grid.toRows)
private def box27686_0_gram530_run64 : Option (Grid 12) := box27686_0_gram530_run64Rows.map Grid.ofRows
private theorem box27686_0_gram530_run64_eq : (box27686_0_gram530_run32.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a2735273ba81b7818741849032709810b398b19884a7b79470949174)) = box27686_0_gram530_run64 := by decide +kernel

private theorem box27686_0_gram530_run : box27686_0_gram529_left.bind (run row27686Orientation.signs 81 0x52b6b2a3b573a2735273ba81b7818741849032709810b398b19884a7b79470949174b1938193978398739173807387a18091874197319031a4908490b39891748193978398739173807387a1a09197319031917497839173817387a187419783817387a18741817387418471874184a784938741a49098408493a98398a084a0a94098408493a9838473a073807387a198719741a341403187a39143a37143717031) = box27686_0_gram530_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x52b6b2a3b573a2735273ba81b7818741849032709810b398b19884a7b79470949174b1938193978398739173807387a18091874197319031a4908490b39891748193978398739173807387a1a09197319031917497839173817387a187419783817387a18741817387418471874184a784938741a49098408493a98398a084a0a94098408493a9838473a073807387a198719741a341403187a39143a37143717031 box27686_0_gram530_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x52b6b2a3b573a2735273ba81b7818741849032709810b398b19884a7b79470949174b1938193978398739173807387a18091874197319031a4908490b39891748193978398739173807387a1a09197319031917497839173817387a1874197838173 box27686_0_gram530_run32_eq (box27686_0_gram530_run64_eq))

def box27686_0_gram530 : Tree 12 := .close 81 0x52b6b2a3b573a2735273ba81b7818741849032709810b398b19884a7b79470949174b1938193978398739173807387a18091874197319031a4908490b39891748193978398739173807387a1a09197319031917497839173817387a187419783817387a18741817387418471874184a784938741a49098408493a98398a084a0a94098408493a9838473a073807387a198719741a341403187a39143a37143717031
private theorem box27686_0_gram530_checked : box27686_0_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram529_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram530_run (by decide +kernel)

private def box27686_0_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram529_right.bind (run row27686Orientation.signs 30 0x7193978387a18741819091749783807387a1819391739840917484939783847198a084a0a94098408473807387a1403187a38493a073a37143717031))).map Grid.toRows)
private def box27686_0_gram531_run0 : Option (Grid 12) := box27686_0_gram531_run0Rows.map Grid.ofRows
private theorem box27686_0_gram531_run0_eq : (box27686_0_gram529_right.bind (run row27686Orientation.signs 30 0x7193978387a18741819091749783807387a1819391739840917484939783847198a084a0a94098408473807387a1403187a38493a073a37143717031)) = box27686_0_gram531_run0 := by decide +kernel

private theorem box27686_0_gram531_run : box27686_0_gram529_right.bind (run row27686Orientation.signs 30 0x7193978387a18741819091749783807387a1819391739840917484939783847198a084a0a94098408473807387a1403187a38493a073a37143717031) = box27686_0_gram531_run0 :=
  box27686_0_gram531_run0_eq

def box27686_0_gram531 : Tree 12 := .close 30 0x7193978387a18741819091749783807387a1819391739840917484939783847198a084a0a94098408473807387a1403187a38493a073a37143717031
private theorem box27686_0_gram531_checked : box27686_0_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram529_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram531_run (by decide +kernel)

def box27686_0_gram529 : Tree 12 := .split 6 0xa05150415471a34175a1a471 3 7 (45935119804611) box27686_0_gram530 box27686_0_gram531
private theorem box27686_0_gram529_checked : box27686_0_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram528_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram529_run box27686_0_gram529_left_eq box27686_0_gram529_right_eq box27686_0_gram530_checked box27686_0_gram531_checked

private def box27686_0_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram528_right.bind (run row27686Orientation.signs 4 0xa0515041547161a5))).map Grid.toRows)
private def box27686_0_gram532_run0 : Option (Grid 12) := box27686_0_gram532_run0Rows.map Grid.ofRows
private theorem box27686_0_gram532_run0_eq : (box27686_0_gram528_right.bind (run row27686Orientation.signs 4 0xa0515041547161a5)) = box27686_0_gram532_run0 := by decide +kernel

private theorem box27686_0_gram532_run : box27686_0_gram528_right.bind (run row27686Orientation.signs 4 0xa0515041547161a5) = box27686_0_gram532_run0 :=
  box27686_0_gram532_run0_eq

private def box27686_0_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram532_run0 0 0 3 7 (45935119804611) false).map Grid.toRows)
private def box27686_0_gram532_left : Option (Grid 12) := box27686_0_gram532_leftRows.map Grid.ofRows
private theorem box27686_0_gram532_left_eq : splitChild? row27686Orientation.signs box27686_0_gram532_run0 0 0 3 7 (45935119804611) false = box27686_0_gram532_left := by decide +kernel

private def box27686_0_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram532_run0 0 0 3 7 (45935119804611) true).map Grid.toRows)
private def box27686_0_gram532_right : Option (Grid 12) := box27686_0_gram532_rightRows.map Grid.ofRows
private theorem box27686_0_gram532_right_eq : splitChild? row27686Orientation.signs box27686_0_gram532_run0 0 0 3 7 (45935119804611) true = box27686_0_gram532_right := by decide +kernel

private def box27686_0_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram532_left.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_0_gram533_run0 : Option (Grid 12) := box27686_0_gram533_run0Rows.map Grid.ofRows
private theorem box27686_0_gram533_run0_eq : (box27686_0_gram532_left.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_0_gram533_run0 := by decide +kernel

private theorem box27686_0_gram533_run : box27686_0_gram532_left.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_0_gram533_run0 :=
  box27686_0_gram533_run0_eq

private def box27686_0_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram533_run0 0 0 1 7 (-73098229017058) false).map Grid.toRows)
private def box27686_0_gram533_left : Option (Grid 12) := box27686_0_gram533_leftRows.map Grid.ofRows
private theorem box27686_0_gram533_left_eq : splitChild? row27686Orientation.signs box27686_0_gram533_run0 0 0 1 7 (-73098229017058) false = box27686_0_gram533_left := by decide +kernel

private def box27686_0_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram533_run0 0 0 1 7 (-73098229017058) true).map Grid.toRows)
private def box27686_0_gram533_right : Option (Grid 12) := box27686_0_gram533_rightRows.map Grid.ofRows
private theorem box27686_0_gram533_right_eq : splitChild? row27686Orientation.signs box27686_0_gram533_run0 0 0 1 7 (-73098229017058) true = box27686_0_gram533_right := by decide +kernel

private def box27686_0_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram533_left.bind (run row27686Orientation.signs 32 0x9762769196719761762196b861a576a2a621862182a761a592a387938193a98398738273a621a94098409740914084a787a38493a27321738073a34140313270981087a380739143a471a371437197417031))).map Grid.toRows)
private def box27686_0_gram534_run0 : Option (Grid 12) := box27686_0_gram534_run0Rows.map Grid.ofRows
private theorem box27686_0_gram534_run0_eq : (box27686_0_gram533_left.bind (run row27686Orientation.signs 32 0x9762769196719761762196b861a576a2a621862182a761a592a387938193a98398738273a621a94098409740914084a787a38493a27321738073a34140313270981087a380739143a471a371437197417031)) = box27686_0_gram534_run0 := by decide +kernel

private def box27686_0_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram534_run0.bind (run row27686Orientation.signs 9 0x9762769196719761762196b861a576a2a621))).map Grid.toRows)
private def box27686_0_gram534_run32 : Option (Grid 12) := box27686_0_gram534_run32Rows.map Grid.ofRows
private theorem box27686_0_gram534_run32_eq : (box27686_0_gram534_run0.bind (run row27686Orientation.signs 9 0x9762769196719761762196b861a576a2a621)) = box27686_0_gram534_run32 := by decide +kernel

private theorem box27686_0_gram534_run : box27686_0_gram533_left.bind (run row27686Orientation.signs 41 0x9762769196719761762196b861a576a2a621862182a761a592a387938193a98398738273a621a94098409740914084a787a38493a27321738073a34140313270981087a380739143a471a371437197417031) = box27686_0_gram534_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x9762769196719761762196b861a576a2a621862182a761a592a387938193a98398738273a621a94098409740914084a787a38493a27321738073a34140313270981087a380739143a471a371437197417031 box27686_0_gram534_run0_eq (box27686_0_gram534_run32_eq)

def box27686_0_gram534 : Tree 12 := .close 41 0x9762769196719761762196b861a576a2a621862182a761a592a387938193a98398738273a621a94098409740914084a787a38493a27321738073a34140313270981087a380739143a471a371437197417031
private theorem box27686_0_gram534_checked : box27686_0_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram533_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram534_run (by decide +kernel)

private def box27686_0_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram533_right.bind (run row27686Orientation.signs 32 0xa283a273a382826186b998b661a59671a6218621762198409740914061a58493827321739731a621984061a58493807376a2a621321084a787a3a2732173a341403132709143a471a37143717031))).map Grid.toRows)
private def box27686_0_gram535_run0 : Option (Grid 12) := box27686_0_gram535_run0Rows.map Grid.ofRows
private theorem box27686_0_gram535_run0_eq : (box27686_0_gram533_right.bind (run row27686Orientation.signs 32 0xa283a273a382826186b998b661a59671a6218621762198409740914061a58493827321739731a621984061a58493807376a2a621321084a787a3a2732173a341403132709143a471a37143717031)) = box27686_0_gram535_run0 := by decide +kernel

private def box27686_0_gram535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram535_run0.bind (run row27686Orientation.signs 7 0xa283a273a382826186b998b661a5))).map Grid.toRows)
private def box27686_0_gram535_run32 : Option (Grid 12) := box27686_0_gram535_run32Rows.map Grid.ofRows
private theorem box27686_0_gram535_run32_eq : (box27686_0_gram535_run0.bind (run row27686Orientation.signs 7 0xa283a273a382826186b998b661a5)) = box27686_0_gram535_run32 := by decide +kernel

private theorem box27686_0_gram535_run : box27686_0_gram533_right.bind (run row27686Orientation.signs 39 0xa283a273a382826186b998b661a59671a6218621762198409740914061a58493827321739731a621984061a58493807376a2a621321084a787a3a2732173a341403132709143a471a37143717031) = box27686_0_gram535_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa283a273a382826186b998b661a59671a6218621762198409740914061a58493827321739731a621984061a58493807376a2a621321084a787a3a2732173a341403132709143a471a37143717031 box27686_0_gram535_run0_eq (box27686_0_gram535_run32_eq)

def box27686_0_gram535 : Tree 12 := .close 39 0xa283a273a382826186b998b661a59671a6218621762198409740914061a58493827321739731a621984061a58493807376a2a621321084a787a3a2732173a341403132709143a471a37143717031
private theorem box27686_0_gram535_checked : box27686_0_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram533_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram535_run (by decide +kernel)

def box27686_0_gram533 : Tree 12 := .split 2 0x87a3a341 1 7 (-73098229017058) box27686_0_gram534 box27686_0_gram535
private theorem box27686_0_gram533_checked : box27686_0_gram533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram532_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram533_run box27686_0_gram533_left_eq box27686_0_gram533_right_eq box27686_0_gram534_checked box27686_0_gram535_checked

private theorem box27686_0_gram536_run : box27686_0_gram532_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram532_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram532_right

private def box27686_0_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram532_right 0 0 1 7 (-73098229017058) false).map Grid.toRows)
private def box27686_0_gram536_left : Option (Grid 12) := box27686_0_gram536_leftRows.map Grid.ofRows
private theorem box27686_0_gram536_left_eq : splitChild? row27686Orientation.signs box27686_0_gram532_right 0 0 1 7 (-73098229017058) false = box27686_0_gram536_left := by decide +kernel

private def box27686_0_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram532_right 0 0 1 7 (-73098229017058) true).map Grid.toRows)
private def box27686_0_gram536_right : Option (Grid 12) := box27686_0_gram536_rightRows.map Grid.ofRows
private theorem box27686_0_gram536_right_eq : splitChild? row27686Orientation.signs box27686_0_gram532_right 0 0 1 7 (-73098229017058) true = box27686_0_gram536_right := by decide +kernel

private def box27686_0_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram536_left.bind (run row27686Orientation.signs 32 0x98b696a596719571a6218621984086b996b884a782a761a5769296728741a621862192a084a782a761a592a3879384938193a983978398738273807376a2a621a94098409740914084a787a38493a2732173a0738073a3414031327087a3914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_0_gram537_run0 : Option (Grid 12) := box27686_0_gram537_run0Rows.map Grid.ofRows
private theorem box27686_0_gram537_run0_eq : (box27686_0_gram536_left.bind (run row27686Orientation.signs 32 0x98b696a596719571a6218621984086b996b884a782a761a5769296728741a621862192a084a782a761a592a3879384938193a983978398738273807376a2a621a94098409740914084a787a38493a2732173a0738073a3414031327087a3914375a1a471a371437197417031)) = box27686_0_gram537_run0 := by decide +kernel

private def box27686_0_gram537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram537_run0.bind (run row27686Orientation.signs 22 0x98b696a596719571a6218621984086b996b884a782a761a5769296728741a621862192a084a782a761a592a3))).map Grid.toRows)
private def box27686_0_gram537_run32 : Option (Grid 12) := box27686_0_gram537_run32Rows.map Grid.ofRows
private theorem box27686_0_gram537_run32_eq : (box27686_0_gram537_run0.bind (run row27686Orientation.signs 22 0x98b696a596719571a6218621984086b996b884a782a761a5769296728741a621862192a084a782a761a592a3)) = box27686_0_gram537_run32 := by decide +kernel

private theorem box27686_0_gram537_run : box27686_0_gram536_left.bind (run row27686Orientation.signs 54 0x98b696a596719571a6218621984086b996b884a782a761a5769296728741a621862192a084a782a761a592a3879384938193a983978398738273807376a2a621a94098409740914084a787a38493a2732173a0738073a3414031327087a3914375a1a471a371437197417031) = box27686_0_gram537_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x98b696a596719571a6218621984086b996b884a782a761a5769296728741a621862192a084a782a761a592a3879384938193a983978398738273807376a2a621a94098409740914084a787a38493a2732173a0738073a3414031327087a3914375a1a471a371437197417031 box27686_0_gram537_run0_eq (box27686_0_gram537_run32_eq)

def box27686_0_gram537 : Tree 12 := .close 54 0x98b696a596719571a6218621984086b996b884a782a761a5769296728741a621862192a084a782a761a592a3879384938193a983978398738273807376a2a621a94098409740914084a787a38493a2732173a0738073a3414031327087a3914375a1a471a371437197417031
private theorem box27686_0_gram537_checked : box27686_0_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram536_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram537_run (by decide +kernel)

private def box27686_0_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram536_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967197318621762198409740914061a58273807376a284719031a621914084a761a5879384939871a621974087a3a273217363729741a34140313270914375a1a471a37143717031))).map Grid.toRows)
private def box27686_0_gram538_run0 : Option (Grid 12) := box27686_0_gram538_run0Rows.map Grid.ofRows
private theorem box27686_0_gram538_run0_eq : (box27686_0_gram536_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967197318621762198409740914061a58273807376a284719031a621914084a761a5879384939871a621974087a3a273217363729741a34140313270914375a1a471a37143717031)) = box27686_0_gram538_run0 := by decide +kernel

private def box27686_0_gram538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram538_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b663759671973186217621))).map Grid.toRows)
private def box27686_0_gram538_run32 : Option (Grid 12) := box27686_0_gram538_run32Rows.map Grid.ofRows
private theorem box27686_0_gram538_run32_eq : (box27686_0_gram538_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b663759671973186217621)) = box27686_0_gram538_run32 := by decide +kernel

private theorem box27686_0_gram538_run : box27686_0_gram536_right.bind (run row27686Orientation.signs 41 0x63b996b8b39898b66375967197318621762198409740914061a58273807376a284719031a621914084a761a5879384939871a621974087a3a273217363729741a34140313270914375a1a471a37143717031) = box27686_0_gram538_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b66375967197318621762198409740914061a58273807376a284719031a621914084a761a5879384939871a621974087a3a273217363729741a34140313270914375a1a471a37143717031 box27686_0_gram538_run0_eq (box27686_0_gram538_run32_eq)

def box27686_0_gram538 : Tree 12 := .close 41 0x63b996b8b39898b66375967197318621762198409740914061a58273807376a284719031a621914084a761a5879384939871a621974087a3a273217363729741a34140313270914375a1a471a37143717031
private theorem box27686_0_gram538_checked : box27686_0_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram536_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram538_run (by decide +kernel)

def box27686_0_gram536 : Tree 12 := .split 0 0x0 1 7 (-73098229017058) box27686_0_gram537 box27686_0_gram538
private theorem box27686_0_gram536_checked : box27686_0_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram532_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram536_run box27686_0_gram536_left_eq box27686_0_gram536_right_eq box27686_0_gram537_checked box27686_0_gram538_checked

def box27686_0_gram532 : Tree 12 := .split 4 0xa0515041547161a5 3 7 (45935119804611) box27686_0_gram533 box27686_0_gram536
private theorem box27686_0_gram532_checked : box27686_0_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram528_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram532_run box27686_0_gram532_left_eq box27686_0_gram532_right_eq box27686_0_gram533_checked box27686_0_gram536_checked

def box27686_0_gram528 : Tree 12 := .split 10 0x9140403192304371a9419541437575a1a4715471 1 10 (132586579960203) box27686_0_gram529 box27686_0_gram532
private theorem box27686_0_gram528_checked : box27686_0_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram518_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram528_run box27686_0_gram528_left_eq box27686_0_gram528_right_eq box27686_0_gram529_checked box27686_0_gram532_checked

def box27686_0_gram518 : Tree 12 := .split 0 0x0 1 7 (-84995899205687) box27686_0_gram519 box27686_0_gram528
theorem box27686_0_gram518_checked : box27686_0_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram486_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram518_run box27686_0_gram518_left_eq box27686_0_gram518_right_eq box27686_0_gram519_checked box27686_0_gram528_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
