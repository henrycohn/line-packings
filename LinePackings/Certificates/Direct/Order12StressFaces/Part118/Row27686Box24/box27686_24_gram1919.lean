module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1918_left.bind (run row27686Orientation.signs 17 0xa17554714351507375a15471a45184315431a175a97475a1a4714371873175317031))).map Grid.toRows)
private def box27686_24_gram1919_run0 : Option (Grid 12) := box27686_24_gram1919_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1919_run0_eq : (box27686_24_gram1918_left.bind (run row27686Orientation.signs 17 0xa17554714351507375a15471a45184315431a175a97475a1a4714371873175317031)) = box27686_24_gram1919_run0 := by decide +kernel

private theorem box27686_24_gram1919_run : box27686_24_gram1918_left.bind (run row27686Orientation.signs 17 0xa17554714351507375a15471a45184315431a175a97475a1a4714371873175317031) = box27686_24_gram1919_run0 :=
  box27686_24_gram1919_run0_eq

private def box27686_24_gram1919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1919_run0 0 0 1 10 (132510170395824) false).map Grid.toRows)
private def box27686_24_gram1919_left : Option (Grid 12) := box27686_24_gram1919_leftRows.map Grid.ofRows
private theorem box27686_24_gram1919_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1919_run0 0 0 1 10 (132510170395824) false = box27686_24_gram1919_left := by decide +kernel

private def box27686_24_gram1919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1919_run0 0 0 1 10 (132510170395824) true).map Grid.toRows)
private def box27686_24_gram1919_right : Option (Grid 12) := box27686_24_gram1919_rightRows.map Grid.ofRows
private theorem box27686_24_gram1919_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1919_run0 0 0 1 10 (132510170395824) true = box27686_24_gram1919_right := by decide +kernel

private def box27686_24_gram1920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1919_left.bind (run row27686Orientation.signs 31 0x93a8a39898a3a983a940a375a07353717351a341403198a0a94080a3a983a07353714351a3414031984084a7a375807375a154a1a47153714351a0514031))).map Grid.toRows)
private def box27686_24_gram1920_run0 : Option (Grid 12) := box27686_24_gram1920_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1920_run0_eq : (box27686_24_gram1919_left.bind (run row27686Orientation.signs 31 0x93a8a39898a3a983a940a375a07353717351a341403198a0a94080a3a983a07353714351a3414031984084a7a375807375a154a1a47153714351a0514031)) = box27686_24_gram1920_run0 := by decide +kernel

private theorem box27686_24_gram1920_run : box27686_24_gram1919_left.bind (run row27686Orientation.signs 31 0x93a8a39898a3a983a940a375a07353717351a341403198a0a94080a3a983a07353714351a3414031984084a7a375807375a154a1a47153714351a0514031) = box27686_24_gram1920_run0 :=
  box27686_24_gram1920_run0_eq

def box27686_24_gram1920 : Tree 12 := .close 31 0x93a8a39898a3a983a940a375a07353717351a341403198a0a94080a3a983a07353714351a3414031984084a7a375807375a154a1a47153714351a0514031
private theorem box27686_24_gram1920_checked : box27686_24_gram1920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1919_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1920_run (by decide +kernel)

private def box27686_24_gram1921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1919_right.bind (run row27686Orientation.signs 5 0x41a771a5a17575a1a451))).map Grid.toRows)
private def box27686_24_gram1921_run0 : Option (Grid 12) := box27686_24_gram1921_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1921_run0_eq : (box27686_24_gram1919_right.bind (run row27686Orientation.signs 5 0x41a771a5a17575a1a451)) = box27686_24_gram1921_run0 := by decide +kernel

private theorem box27686_24_gram1921_run : box27686_24_gram1919_right.bind (run row27686Orientation.signs 5 0x41a771a5a17575a1a451) = box27686_24_gram1921_run0 :=
  box27686_24_gram1921_run0_eq

def box27686_24_gram1921 : Tree 12 := .close 5 0x41a771a5a17575a1a451
private theorem box27686_24_gram1921_checked : box27686_24_gram1921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1919_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1921_run (by decide +kernel)

def box27686_24_gram1919 : Tree 12 := .split 17 0xa17554714351507375a15471a45184315431a175a97475a1a4714371873175317031 1 10 (132510170395824) box27686_24_gram1920 box27686_24_gram1921
theorem box27686_24_gram1919_checked : box27686_24_gram1919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1918_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1919_run box27686_24_gram1919_left_eq box27686_24_gram1919_right_eq box27686_24_gram1920_checked box27686_24_gram1921_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
