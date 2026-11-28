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
private theorem box27686_10_gram926_run : box27686_10_gram925_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram925_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram925_left

private def box27686_10_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram925_left 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram926_left : Option (Grid 12) := box27686_10_gram926_leftRows.map Grid.ofRows
private theorem box27686_10_gram926_left_eq : splitChild? row27686Orientation.signs box27686_10_gram925_left 0 0 1 7 (-89047139133546) false = box27686_10_gram926_left := by decide +kernel

private def box27686_10_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram925_left 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram926_right : Option (Grid 12) := box27686_10_gram926_rightRows.map Grid.ofRows
private theorem box27686_10_gram926_right_eq : splitChild? row27686Orientation.signs box27686_10_gram925_left 0 0 1 7 (-89047139133546) true = box27686_10_gram926_right := by decide +kernel

private def box27686_10_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram926_left.bind (run row27686Orientation.signs 6 0x5073a9744371973175317031))).map Grid.toRows)
private def box27686_10_gram927_run0 : Option (Grid 12) := box27686_10_gram927_run0Rows.map Grid.ofRows
private theorem box27686_10_gram927_run0_eq : (box27686_10_gram926_left.bind (run row27686Orientation.signs 6 0x5073a9744371973175317031)) = box27686_10_gram927_run0 := by decide +kernel

private theorem box27686_10_gram927_run : box27686_10_gram926_left.bind (run row27686Orientation.signs 6 0x5073a9744371973175317031) = box27686_10_gram927_run0 :=
  box27686_10_gram927_run0_eq

private def box27686_10_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram927_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram927_left : Option (Grid 12) := box27686_10_gram927_leftRows.map Grid.ofRows
private theorem box27686_10_gram927_left_eq : splitChild? row27686Orientation.signs box27686_10_gram927_run0 0 0 1 10 (135756195730783) false = box27686_10_gram927_left := by decide +kernel

private def box27686_10_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram927_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram927_right : Option (Grid 12) := box27686_10_gram927_rightRows.map Grid.ofRows
private theorem box27686_10_gram927_right_eq : splitChild? row27686Orientation.signs box27686_10_gram927_run0 0 0 1 10 (135756195730783) true = box27686_10_gram927_right := by decide +kernel

private def box27686_10_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram927_left.bind (run row27686Orientation.signs 7 0xa34140314351547175a1a471a051))).map Grid.toRows)
private def box27686_10_gram928_run0 : Option (Grid 12) := box27686_10_gram928_run0Rows.map Grid.ofRows
private theorem box27686_10_gram928_run0_eq : (box27686_10_gram927_left.bind (run row27686Orientation.signs 7 0xa34140314351547175a1a471a051)) = box27686_10_gram928_run0 := by decide +kernel

private theorem box27686_10_gram928_run : box27686_10_gram927_left.bind (run row27686Orientation.signs 7 0xa34140314351547175a1a471a051) = box27686_10_gram928_run0 :=
  box27686_10_gram928_run0_eq

private def box27686_10_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram928_run0 0 0 3 7 (73581334389453) false).map Grid.toRows)
private def box27686_10_gram928_left : Option (Grid 12) := box27686_10_gram928_leftRows.map Grid.ofRows
private theorem box27686_10_gram928_left_eq : splitChild? row27686Orientation.signs box27686_10_gram928_run0 0 0 3 7 (73581334389453) false = box27686_10_gram928_left := by decide +kernel

private def box27686_10_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram928_run0 0 0 3 7 (73581334389453) true).map Grid.toRows)
private def box27686_10_gram928_right : Option (Grid 12) := box27686_10_gram928_rightRows.map Grid.ofRows
private theorem box27686_10_gram928_right_eq : splitChild? row27686Orientation.signs box27686_10_gram928_run0 0 0 3 7 (73581334389453) true = box27686_10_gram928_right := by decide +kernel

private def box27686_10_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram928_left.bind (run row27686Orientation.signs 32 0x71a881a587a485a4a174819385739173874187a084a0a4908490a980984090a885a780a4a08491749783807387a084a0849087938493807398a087a09830a983807387a0a94098308073543187a09740a07380737031))).map Grid.toRows)
private def box27686_10_gram929_run0 : Option (Grid 12) := box27686_10_gram929_run0Rows.map Grid.ofRows
private theorem box27686_10_gram929_run0_eq : (box27686_10_gram928_left.bind (run row27686Orientation.signs 32 0x71a881a587a485a4a174819385739173874187a084a0a4908490a980984090a885a780a4a08491749783807387a084a0849087938493807398a087a09830a983807387a0a94098308073543187a09740a07380737031)) = box27686_10_gram929_run0 := by decide +kernel

private def box27686_10_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram929_run0.bind (run row27686Orientation.signs 11 0x71a881a587a485a4a174819385739173874187a084a0))).map Grid.toRows)
private def box27686_10_gram929_run32 : Option (Grid 12) := box27686_10_gram929_run32Rows.map Grid.ofRows
private theorem box27686_10_gram929_run32_eq : (box27686_10_gram929_run0.bind (run row27686Orientation.signs 11 0x71a881a587a485a4a174819385739173874187a084a0)) = box27686_10_gram929_run32 := by decide +kernel

private theorem box27686_10_gram929_run : box27686_10_gram928_left.bind (run row27686Orientation.signs 43 0x71a881a587a485a4a174819385739173874187a084a0a4908490a980984090a885a780a4a08491749783807387a084a0849087938493807398a087a09830a983807387a0a94098308073543187a09740a07380737031) = box27686_10_gram929_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x71a881a587a485a4a174819385739173874187a084a0a4908490a980984090a885a780a4a08491749783807387a084a0849087938493807398a087a09830a983807387a0a94098308073543187a09740a07380737031 box27686_10_gram929_run0_eq (box27686_10_gram929_run32_eq)

def box27686_10_gram929 : Tree 12 := .close 43 0x71a881a587a485a4a174819385739173874187a084a0a4908490a980984090a885a780a4a08491749783807387a084a0849087938493807398a087a09830a983807387a0a94098308073543187a09740a07380737031
private theorem box27686_10_gram929_checked : box27686_10_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram928_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram929_run (by decide +kernel)

private def box27686_10_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram928_right.bind (run row27686Orientation.signs 14 0xa094a98398a0a940984084a7a3758493a983a0738073873175317031))).map Grid.toRows)
private def box27686_10_gram930_run0 : Option (Grid 12) := box27686_10_gram930_run0Rows.map Grid.ofRows
private theorem box27686_10_gram930_run0_eq : (box27686_10_gram928_right.bind (run row27686Orientation.signs 14 0xa094a98398a0a940984084a7a3758493a983a0738073873175317031)) = box27686_10_gram930_run0 := by decide +kernel

private theorem box27686_10_gram930_run : box27686_10_gram928_right.bind (run row27686Orientation.signs 14 0xa094a98398a0a940984084a7a3758493a983a0738073873175317031) = box27686_10_gram930_run0 :=
  box27686_10_gram930_run0_eq

def box27686_10_gram930 : Tree 12 := .close 14 0xa094a98398a0a940984084a7a3758493a983a0738073873175317031
private theorem box27686_10_gram930_checked : box27686_10_gram930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram928_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram930_run (by decide +kernel)

def box27686_10_gram928 : Tree 12 := .split 7 0xa34140314351547175a1a471a051 3 7 (73581334389453) box27686_10_gram929 box27686_10_gram930
private theorem box27686_10_gram928_checked : box27686_10_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram927_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram928_run box27686_10_gram928_left_eq box27686_10_gram928_right_eq box27686_10_gram929_checked box27686_10_gram930_checked

private def box27686_10_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram927_right.bind (run row27686Orientation.signs 6 0xa751753171a575a1753171a5))).map Grid.toRows)
private def box27686_10_gram931_run0 : Option (Grid 12) := box27686_10_gram931_run0Rows.map Grid.ofRows
private theorem box27686_10_gram931_run0_eq : (box27686_10_gram927_right.bind (run row27686Orientation.signs 6 0xa751753171a575a1753171a5)) = box27686_10_gram931_run0 := by decide +kernel

private theorem box27686_10_gram931_run : box27686_10_gram927_right.bind (run row27686Orientation.signs 6 0xa751753171a575a1753171a5) = box27686_10_gram931_run0 :=
  box27686_10_gram931_run0_eq

def box27686_10_gram931 : Tree 12 := .close 6 0xa751753171a575a1753171a5
private theorem box27686_10_gram931_checked : box27686_10_gram931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram927_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram931_run (by decide +kernel)

def box27686_10_gram927 : Tree 12 := .split 6 0x5073a9744371973175317031 1 10 (135756195730783) box27686_10_gram928 box27686_10_gram931
private theorem box27686_10_gram927_checked : box27686_10_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram926_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram927_run box27686_10_gram927_left_eq box27686_10_gram927_right_eq box27686_10_gram928_checked box27686_10_gram931_checked

private def box27686_10_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram926_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031))).map Grid.toRows)
private def box27686_10_gram932_run0 : Option (Grid 12) := box27686_10_gram932_run0Rows.map Grid.ofRows
private theorem box27686_10_gram932_run0_eq : (box27686_10_gram926_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031)) = box27686_10_gram932_run0 := by decide +kernel

private theorem box27686_10_gram932_run : box27686_10_gram926_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031) = box27686_10_gram932_run0 :=
  box27686_10_gram932_run0_eq

private def box27686_10_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram932_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram932_left : Option (Grid 12) := box27686_10_gram932_leftRows.map Grid.ofRows
private theorem box27686_10_gram932_left_eq : splitChild? row27686Orientation.signs box27686_10_gram932_run0 0 0 1 10 (135756195730783) false = box27686_10_gram932_left := by decide +kernel

private def box27686_10_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram932_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram932_right : Option (Grid 12) := box27686_10_gram932_rightRows.map Grid.ofRows
private theorem box27686_10_gram932_right_eq : splitChild? row27686Orientation.signs box27686_10_gram932_run0 0 0 1 10 (135756195730783) true = box27686_10_gram932_right := by decide +kernel

private def box27686_10_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram932_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_10_gram933_run0 : Option (Grid 12) := box27686_10_gram933_run0Rows.map Grid.ofRows
private theorem box27686_10_gram933_run0_eq : (box27686_10_gram932_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_10_gram933_run0 := by decide +kernel

private theorem box27686_10_gram933_run : box27686_10_gram932_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_10_gram933_run0 :=
  box27686_10_gram933_run0_eq

private def box27686_10_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram933_run0 0 0 3 7 (73581334389453) false).map Grid.toRows)
private def box27686_10_gram933_left : Option (Grid 12) := box27686_10_gram933_leftRows.map Grid.ofRows
private theorem box27686_10_gram933_left_eq : splitChild? row27686Orientation.signs box27686_10_gram933_run0 0 0 3 7 (73581334389453) false = box27686_10_gram933_left := by decide +kernel

private def box27686_10_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram933_run0 0 0 3 7 (73581334389453) true).map Grid.toRows)
private def box27686_10_gram933_right : Option (Grid 12) := box27686_10_gram933_rightRows.map Grid.ofRows
private theorem box27686_10_gram933_right_eq : splitChild? row27686Orientation.signs box27686_10_gram933_run0 0 0 3 7 (73581334389453) true = box27686_10_gram933_right := by decide +kernel

private def box27686_10_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram933_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_10_gram934_run0 : Option (Grid 12) := box27686_10_gram934_run0Rows.map Grid.ofRows
private theorem box27686_10_gram934_run0_eq : (box27686_10_gram933_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_10_gram934_run0 := by decide +kernel

private theorem box27686_10_gram934_run : box27686_10_gram933_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_10_gram934_run0 :=
  box27686_10_gram934_run0_eq

private def box27686_10_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram934_run0 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram934_left : Option (Grid 12) := box27686_10_gram934_leftRows.map Grid.ofRows
private theorem box27686_10_gram934_left_eq : splitChild? row27686Orientation.signs box27686_10_gram934_run0 0 0 1 7 (-77369874984236) false = box27686_10_gram934_left := by decide +kernel

private def box27686_10_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram934_run0 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram934_right : Option (Grid 12) := box27686_10_gram934_rightRows.map Grid.ofRows
private theorem box27686_10_gram934_right_eq : splitChild? row27686Orientation.signs box27686_10_gram934_run0 0 0 1 7 (-77369874984236) true = box27686_10_gram934_right := by decide +kernel

private def box27686_10_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram934_left.bind (run row27686Orientation.signs 25 0x93a8a39898a3a983a341a480a940984080a4a08484938073987184a0974084a787a380a3a0739143a471a371437197317031))).map Grid.toRows)
private def box27686_10_gram935_run0 : Option (Grid 12) := box27686_10_gram935_run0Rows.map Grid.ofRows
private theorem box27686_10_gram935_run0_eq : (box27686_10_gram934_left.bind (run row27686Orientation.signs 25 0x93a8a39898a3a983a341a480a940984080a4a08484938073987184a0974084a787a380a3a0739143a471a371437197317031)) = box27686_10_gram935_run0 := by decide +kernel

private theorem box27686_10_gram935_run : box27686_10_gram934_left.bind (run row27686Orientation.signs 25 0x93a8a39898a3a983a341a480a940984080a4a08484938073987184a0974084a787a380a3a0739143a471a371437197317031) = box27686_10_gram935_run0 :=
  box27686_10_gram935_run0_eq

def box27686_10_gram935 : Tree 12 := .close 25 0x93a8a39898a3a983a341a480a940984080a4a08484938073987184a0974084a787a380a3a0739143a471a371437197317031
private theorem box27686_10_gram935_checked : box27686_10_gram935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram934_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram935_run (by decide +kernel)

private def box27686_10_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram934_right.bind (run row27686Orientation.signs 32 0x817487a18490984081939173807387a1809190319180984084a79174819397839873807387a1874184a0849381939873807398a0a9409740914087a3a0738073a341403187a39143a471a371437197317031))).map Grid.toRows)
private def box27686_10_gram936_run0 : Option (Grid 12) := box27686_10_gram936_run0Rows.map Grid.ofRows
private theorem box27686_10_gram936_run0_eq : (box27686_10_gram934_right.bind (run row27686Orientation.signs 32 0x817487a18490984081939173807387a1809190319180984084a79174819397839873807387a1874184a0849381939873807398a0a9409740914087a3a0738073a341403187a39143a471a371437197317031)) = box27686_10_gram936_run0 := by decide +kernel

private def box27686_10_gram936_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram936_run0.bind (run row27686Orientation.signs 9 0x817487a18490984081939173807387a18091))).map Grid.toRows)
private def box27686_10_gram936_run32 : Option (Grid 12) := box27686_10_gram936_run32Rows.map Grid.ofRows
private theorem box27686_10_gram936_run32_eq : (box27686_10_gram936_run0.bind (run row27686Orientation.signs 9 0x817487a18490984081939173807387a18091)) = box27686_10_gram936_run32 := by decide +kernel

private theorem box27686_10_gram936_run : box27686_10_gram934_right.bind (run row27686Orientation.signs 41 0x817487a18490984081939173807387a1809190319180984084a79174819397839873807387a1874184a0849381939873807398a0a9409740914087a3a0738073a341403187a39143a471a371437197317031) = box27686_10_gram936_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x817487a18490984081939173807387a1809190319180984084a79174819397839873807387a1874184a0849381939873807398a0a9409740914087a3a0738073a341403187a39143a471a371437197317031 box27686_10_gram936_run0_eq (box27686_10_gram936_run32_eq)

def box27686_10_gram936 : Tree 12 := .close 41 0x817487a18490984081939173807387a1809190319180984084a79174819397839873807387a1874184a0849381939873807398a0a9409740914087a3a0738073a341403187a39143a471a371437197317031
private theorem box27686_10_gram936_checked : box27686_10_gram936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram934_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram936_run (by decide +kernel)

def box27686_10_gram934 : Tree 12 := .split 2 0x40314371 1 7 (-77369874984236) box27686_10_gram935 box27686_10_gram936
private theorem box27686_10_gram934_checked : box27686_10_gram934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram933_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram934_run box27686_10_gram934_left_eq box27686_10_gram934_right_eq box27686_10_gram935_checked box27686_10_gram936_checked

private def box27686_10_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram933_right.bind (run row27686Orientation.signs 3 0x403197534371))).map Grid.toRows)
private def box27686_10_gram937_run0 : Option (Grid 12) := box27686_10_gram937_run0Rows.map Grid.ofRows
private theorem box27686_10_gram937_run0_eq : (box27686_10_gram933_right.bind (run row27686Orientation.signs 3 0x403197534371)) = box27686_10_gram937_run0 := by decide +kernel

private theorem box27686_10_gram937_run : box27686_10_gram933_right.bind (run row27686Orientation.signs 3 0x403197534371) = box27686_10_gram937_run0 :=
  box27686_10_gram937_run0_eq

private def box27686_10_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram937_run0 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram937_left : Option (Grid 12) := box27686_10_gram937_leftRows.map Grid.ofRows
private theorem box27686_10_gram937_left_eq : splitChild? row27686Orientation.signs box27686_10_gram937_run0 0 0 1 7 (-77369874984236) false = box27686_10_gram937_left := by decide +kernel

private def box27686_10_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram937_run0 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram937_right : Option (Grid 12) := box27686_10_gram937_rightRows.map Grid.ofRows
private theorem box27686_10_gram937_right_eq : splitChild? row27686Orientation.signs box27686_10_gram937_run0 0 0 1 7 (-77369874984236) true = box27686_10_gram937_right := by decide +kernel

private def box27686_10_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram937_left.bind (run row27686Orientation.signs 32 0x409884a7a48780a49873807387a1874187a084a09740849381938073403198a0a940984084a787a38493a9839173a0738073985395439143a4715471a371537143717031))).map Grid.toRows)
private def box27686_10_gram938_run0 : Option (Grid 12) := box27686_10_gram938_run0Rows.map Grid.ofRows
private theorem box27686_10_gram938_run0_eq : (box27686_10_gram937_left.bind (run row27686Orientation.signs 32 0x409884a7a48780a49873807387a1874187a084a09740849381938073403198a0a940984084a787a38493a9839173a0738073985395439143a4715471a371537143717031)) = box27686_10_gram938_run0 := by decide +kernel

private def box27686_10_gram938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram938_run0.bind (run row27686Orientation.signs 2 0x409884a7))).map Grid.toRows)
private def box27686_10_gram938_run32 : Option (Grid 12) := box27686_10_gram938_run32Rows.map Grid.ofRows
private theorem box27686_10_gram938_run32_eq : (box27686_10_gram938_run0.bind (run row27686Orientation.signs 2 0x409884a7)) = box27686_10_gram938_run32 := by decide +kernel

private theorem box27686_10_gram938_run : box27686_10_gram937_left.bind (run row27686Orientation.signs 34 0x409884a7a48780a49873807387a1874187a084a09740849381938073403198a0a940984084a787a38493a9839173a0738073985395439143a4715471a371537143717031) = box27686_10_gram938_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x409884a7a48780a49873807387a1874187a084a09740849381938073403198a0a940984084a787a38493a9839173a0738073985395439143a4715471a371537143717031 box27686_10_gram938_run0_eq (box27686_10_gram938_run32_eq)

def box27686_10_gram938 : Tree 12 := .close 34 0x409884a7a48780a49873807387a1874187a084a09740849381938073403198a0a940984084a787a38493a9839173a0738073985395439143a4715471a371537143717031
private theorem box27686_10_gram938_checked : box27686_10_gram938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram937_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram938_run (by decide +kernel)

private def box27686_10_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram937_right.bind (run row27686Orientation.signs 32 0x87a1874184a0849071a880a4a084819391738741903184a0a4908490a9809180984084a7a08491749783807387a1a48187418193984384a084938073403198a0a940984084a787a380a38493a0739143a471a37143717031))).map Grid.toRows)
private def box27686_10_gram939_run0 : Option (Grid 12) := box27686_10_gram939_run0Rows.map Grid.ofRows
private theorem box27686_10_gram939_run0_eq : (box27686_10_gram937_right.bind (run row27686Orientation.signs 32 0x87a1874184a0849071a880a4a084819391738741903184a0a4908490a9809180984084a7a08491749783807387a1a48187418193984384a084938073403198a0a940984084a787a380a38493a0739143a471a37143717031)) = box27686_10_gram939_run0 := by decide +kernel

private def box27686_10_gram939_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram939_run0.bind (run row27686Orientation.signs 12 0x87a1874184a0849071a880a4a084819391738741903184a0))).map Grid.toRows)
private def box27686_10_gram939_run32 : Option (Grid 12) := box27686_10_gram939_run32Rows.map Grid.ofRows
private theorem box27686_10_gram939_run32_eq : (box27686_10_gram939_run0.bind (run row27686Orientation.signs 12 0x87a1874184a0849071a880a4a084819391738741903184a0)) = box27686_10_gram939_run32 := by decide +kernel

private theorem box27686_10_gram939_run : box27686_10_gram937_right.bind (run row27686Orientation.signs 44 0x87a1874184a0849071a880a4a084819391738741903184a0a4908490a9809180984084a7a08491749783807387a1a48187418193984384a084938073403198a0a940984084a787a380a38493a0739143a471a37143717031) = box27686_10_gram939_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x87a1874184a0849071a880a4a084819391738741903184a0a4908490a9809180984084a7a08491749783807387a1a48187418193984384a084938073403198a0a940984084a787a380a38493a0739143a471a37143717031 box27686_10_gram939_run0_eq (box27686_10_gram939_run32_eq)

def box27686_10_gram939 : Tree 12 := .close 44 0x87a1874184a0849071a880a4a084819391738741903184a0a4908490a9809180984084a7a08491749783807387a1a48187418193984384a084938073403198a0a940984084a787a380a38493a0739143a471a37143717031
private theorem box27686_10_gram939_checked : box27686_10_gram939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram937_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram939_run (by decide +kernel)

def box27686_10_gram937 : Tree 12 := .split 3 0x403197534371 1 7 (-77369874984236) box27686_10_gram938 box27686_10_gram939
private theorem box27686_10_gram937_checked : box27686_10_gram937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram933_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram937_run box27686_10_gram937_left_eq box27686_10_gram937_right_eq box27686_10_gram938_checked box27686_10_gram939_checked

def box27686_10_gram933 : Tree 12 := .split 3 0xa051507375a1 3 7 (73581334389453) box27686_10_gram934 box27686_10_gram937
private theorem box27686_10_gram933_checked : box27686_10_gram933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram932_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram933_run box27686_10_gram933_left_eq box27686_10_gram933_right_eq box27686_10_gram934_checked box27686_10_gram937_checked

private def box27686_10_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram932_right.bind (run row27686Orientation.signs 2 0x923075a1))).map Grid.toRows)
private def box27686_10_gram940_run0 : Option (Grid 12) := box27686_10_gram940_run0Rows.map Grid.ofRows
private theorem box27686_10_gram940_run0_eq : (box27686_10_gram932_right.bind (run row27686Orientation.signs 2 0x923075a1)) = box27686_10_gram940_run0 := by decide +kernel

private theorem box27686_10_gram940_run : box27686_10_gram932_right.bind (run row27686Orientation.signs 2 0x923075a1) = box27686_10_gram940_run0 :=
  box27686_10_gram940_run0_eq

private def box27686_10_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram940_run0 0 0 3 7 (73581334389453) false).map Grid.toRows)
private def box27686_10_gram940_left : Option (Grid 12) := box27686_10_gram940_leftRows.map Grid.ofRows
private theorem box27686_10_gram940_left_eq : splitChild? row27686Orientation.signs box27686_10_gram940_run0 0 0 3 7 (73581334389453) false = box27686_10_gram940_left := by decide +kernel

private def box27686_10_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram940_run0 0 0 3 7 (73581334389453) true).map Grid.toRows)
private def box27686_10_gram940_right : Option (Grid 12) := box27686_10_gram940_rightRows.map Grid.ofRows
private theorem box27686_10_gram940_right_eq : splitChild? row27686Orientation.signs box27686_10_gram940_run0 0 0 3 7 (73581334389453) true = box27686_10_gram940_right := by decide +kernel

private theorem box27686_10_gram941_run : box27686_10_gram940_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram940_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram940_left

private def box27686_10_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram940_left 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram941_left : Option (Grid 12) := box27686_10_gram941_leftRows.map Grid.ofRows
private theorem box27686_10_gram941_left_eq : splitChild? row27686Orientation.signs box27686_10_gram940_left 0 0 1 7 (-77369874984236) false = box27686_10_gram941_left := by decide +kernel

private def box27686_10_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram940_left 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram941_right : Option (Grid 12) := box27686_10_gram941_rightRows.map Grid.ofRows
private theorem box27686_10_gram941_right_eq : splitChild? row27686Orientation.signs box27686_10_gram940_left 0 0 1 7 (-77369874984236) true = box27686_10_gram941_right := by decide +kernel

private def box27686_10_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram941_left.bind (run row27686Orientation.signs 15 0x849340313270984084a787a3849380735073a471a3715371437197317031))).map Grid.toRows)
private def box27686_10_gram942_run0 : Option (Grid 12) := box27686_10_gram942_run0Rows.map Grid.ofRows
private theorem box27686_10_gram942_run0_eq : (box27686_10_gram941_left.bind (run row27686Orientation.signs 15 0x849340313270984084a787a3849380735073a471a3715371437197317031)) = box27686_10_gram942_run0 := by decide +kernel

private theorem box27686_10_gram942_run : box27686_10_gram941_left.bind (run row27686Orientation.signs 15 0x849340313270984084a787a3849380735073a471a3715371437197317031) = box27686_10_gram942_run0 :=
  box27686_10_gram942_run0_eq

private def box27686_10_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram942_run0 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram942_left : Option (Grid 12) := box27686_10_gram942_leftRows.map Grid.ofRows
private theorem box27686_10_gram942_left_eq : splitChild? row27686Orientation.signs box27686_10_gram942_run0 0 0 1 10 (147433459880093) false = box27686_10_gram942_left := by decide +kernel

private def box27686_10_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram942_run0 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram942_right : Option (Grid 12) := box27686_10_gram942_rightRows.map Grid.ofRows
private theorem box27686_10_gram942_right_eq : splitChild? row27686Orientation.signs box27686_10_gram942_run0 0 0 1 10 (147433459880093) true = box27686_10_gram942_right := by decide +kernel

private def box27686_10_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram942_left.bind (run row27686Orientation.signs 13 0x93a898a3a983a341a940984084a787a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_10_gram943_run0 : Option (Grid 12) := box27686_10_gram943_run0Rows.map Grid.ofRows
private theorem box27686_10_gram943_run0_eq : (box27686_10_gram942_left.bind (run row27686Orientation.signs 13 0x93a898a3a983a341a940984084a787a380a3a073a471a051a341)) = box27686_10_gram943_run0 := by decide +kernel

private theorem box27686_10_gram943_run : box27686_10_gram942_left.bind (run row27686Orientation.signs 13 0x93a898a3a983a341a940984084a787a380a3a073a471a051a341) = box27686_10_gram943_run0 :=
  box27686_10_gram943_run0_eq

def box27686_10_gram943 : Tree 12 := .close 13 0x93a898a3a983a341a940984084a787a380a3a073a471a051a341
private theorem box27686_10_gram943_checked : box27686_10_gram943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram942_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram943_run (by decide +kernel)

private def box27686_10_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram942_right.bind (run row27686Orientation.signs 32 0x862182a086b996b882a796a561a595a387938193a9839873a273217380739672a341a621862192a082a032a0a9409740954082a732a761a587a390a380a387938193a983a2732173a0739143a4517051a34154314031a62132a021a0a94098409740914084a743a732a761a5a67587a380a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_10_gram944_run0 : Option (Grid 12) := box27686_10_gram944_run0Rows.map Grid.ofRows
private theorem box27686_10_gram944_run0_eq : (box27686_10_gram942_right.bind (run row27686Orientation.signs 32 0x862182a086b996b882a796a561a595a387938193a9839873a273217380739672a341a621862192a082a032a0a9409740954082a732a761a587a390a380a387938193a983a2732173a0739143a4517051a34154314031a62132a021a0a94098409740914084a743a732a761a5a67587a380a3a273a07375a1a471a051a341)) = box27686_10_gram944_run0 := by decide +kernel

private def box27686_10_gram944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram944_run0.bind (run row27686Orientation.signs 31 0x862182a086b996b882a796a561a595a387938193a9839873a273217380739672a341a621862192a082a032a0a9409740954082a732a761a587a390a380a3))).map Grid.toRows)
private def box27686_10_gram944_run32 : Option (Grid 12) := box27686_10_gram944_run32Rows.map Grid.ofRows
private theorem box27686_10_gram944_run32_eq : (box27686_10_gram944_run0.bind (run row27686Orientation.signs 31 0x862182a086b996b882a796a561a595a387938193a9839873a273217380739672a341a621862192a082a032a0a9409740954082a732a761a587a390a380a3)) = box27686_10_gram944_run32 := by decide +kernel

private theorem box27686_10_gram944_run : box27686_10_gram942_right.bind (run row27686Orientation.signs 63 0x862182a086b996b882a796a561a595a387938193a9839873a273217380739672a341a621862192a082a032a0a9409740954082a732a761a587a390a380a387938193a983a2732173a0739143a4517051a34154314031a62132a021a0a94098409740914084a743a732a761a5a67587a380a3a273a07375a1a471a051a341) = box27686_10_gram944_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x862182a086b996b882a796a561a595a387938193a9839873a273217380739672a341a621862192a082a032a0a9409740954082a732a761a587a390a380a387938193a983a2732173a0739143a4517051a34154314031a62132a021a0a94098409740914084a743a732a761a5a67587a380a3a273a07375a1a471a051a341 box27686_10_gram944_run0_eq (box27686_10_gram944_run32_eq)

def box27686_10_gram944 : Tree 12 := .close 63 0x862182a086b996b882a796a561a595a387938193a9839873a273217380739672a341a621862192a082a032a0a9409740954082a732a761a587a390a380a387938193a983a2732173a0739143a4517051a34154314031a62132a021a0a94098409740914084a743a732a761a5a67587a380a3a273a07375a1a471a051a341
private theorem box27686_10_gram944_checked : box27686_10_gram944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram942_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram944_run (by decide +kernel)

def box27686_10_gram942 : Tree 12 := .split 15 0x849340313270984084a787a3849380735073a471a3715371437197317031 1 10 (147433459880093) box27686_10_gram943 box27686_10_gram944
private theorem box27686_10_gram942_checked : box27686_10_gram942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram941_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram942_run box27686_10_gram942_left_eq box27686_10_gram942_right_eq box27686_10_gram943_checked box27686_10_gram944_checked

private def box27686_10_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram941_right.bind (run row27686Orientation.signs 9 0x2173a07332705073a471a371637143717031))).map Grid.toRows)
private def box27686_10_gram945_run0 : Option (Grid 12) := box27686_10_gram945_run0Rows.map Grid.ofRows
private theorem box27686_10_gram945_run0_eq : (box27686_10_gram941_right.bind (run row27686Orientation.signs 9 0x2173a07332705073a471a371637143717031)) = box27686_10_gram945_run0 := by decide +kernel

private theorem box27686_10_gram945_run : box27686_10_gram941_right.bind (run row27686Orientation.signs 9 0x2173a07332705073a471a371637143717031) = box27686_10_gram945_run0 :=
  box27686_10_gram945_run0_eq

private def box27686_10_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram945_run0 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram945_left : Option (Grid 12) := box27686_10_gram945_leftRows.map Grid.ofRows
private theorem box27686_10_gram945_left_eq : splitChild? row27686Orientation.signs box27686_10_gram945_run0 0 0 1 10 (147433459880093) false = box27686_10_gram945_left := by decide +kernel

private def box27686_10_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram945_run0 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram945_right : Option (Grid 12) := box27686_10_gram945_rightRows.map Grid.ofRows
private theorem box27686_10_gram945_right_eq : splitChild? row27686Orientation.signs box27686_10_gram945_run0 0 0 1 10 (147433459880093) true = box27686_10_gram945_right := by decide +kernel

private def box27686_10_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram945_left.bind (run row27686Orientation.signs 32 0x826186b996b896a561a59571a6218621a940914086b982a761a598a396a390a38193a653967263528741637221a0a94098408493a983827380739143769296728471a051a3415031403192a0a94098409740914043a797a387a392a3a983a273527376a25371a3414031a940984084a743a7a67587a380a3a27375a1a471a371a051a341))).map Grid.toRows)
private def box27686_10_gram946_run0 : Option (Grid 12) := box27686_10_gram946_run0Rows.map Grid.ofRows
private theorem box27686_10_gram946_run0_eq : (box27686_10_gram945_left.bind (run row27686Orientation.signs 32 0x826186b996b896a561a59571a6218621a940914086b982a761a598a396a390a38193a653967263528741637221a0a94098408493a983827380739143769296728471a051a3415031403192a0a94098409740914043a797a387a392a3a983a273527376a25371a3414031a940984084a743a7a67587a380a3a27375a1a471a371a051a341)) = box27686_10_gram946_run0 := by decide +kernel

private def box27686_10_gram946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram946_run0.bind (run row27686Orientation.signs 32 0x826186b996b896a561a59571a6218621a940914086b982a761a598a396a390a38193a653967263528741637221a0a94098408493a983827380739143769296728471a051))).map Grid.toRows)
private def box27686_10_gram946_run32 : Option (Grid 12) := box27686_10_gram946_run32Rows.map Grid.ofRows
private theorem box27686_10_gram946_run32_eq : (box27686_10_gram946_run0.bind (run row27686Orientation.signs 32 0x826186b996b896a561a59571a6218621a940914086b982a761a598a396a390a38193a653967263528741637221a0a94098408493a983827380739143769296728471a051)) = box27686_10_gram946_run32 := by decide +kernel

private def box27686_10_gram946_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram946_run32.bind (run row27686Orientation.signs 2 0x826186b9))).map Grid.toRows)
private def box27686_10_gram946_run64 : Option (Grid 12) := box27686_10_gram946_run64Rows.map Grid.ofRows
private theorem box27686_10_gram946_run64_eq : (box27686_10_gram946_run32.bind (run row27686Orientation.signs 2 0x826186b9)) = box27686_10_gram946_run64 := by decide +kernel

private theorem box27686_10_gram946_run : box27686_10_gram945_left.bind (run row27686Orientation.signs 66 0x826186b996b896a561a59571a6218621a940914086b982a761a598a396a390a38193a653967263528741637221a0a94098408493a983827380739143769296728471a051a3415031403192a0a94098409740914043a797a387a392a3a983a273527376a25371a3414031a940984084a743a7a67587a380a3a27375a1a471a371a051a341) = box27686_10_gram946_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x826186b996b896a561a59571a6218621a940914086b982a761a598a396a390a38193a653967263528741637221a0a94098408493a983827380739143769296728471a051a3415031403192a0a94098409740914043a797a387a392a3a983a273527376a25371a3414031a940984084a743a7a67587a380a3a27375a1a471a371a051a341 box27686_10_gram946_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x826186b996b896a561a59571a6218621a940914086b982a761a598a396a390a38193a653967263528741637221a0a94098408493a983827380739143769296728471a051 box27686_10_gram946_run32_eq (box27686_10_gram946_run64_eq))

def box27686_10_gram946 : Tree 12 := .close 66 0x826186b996b896a561a59571a6218621a940914086b982a761a598a396a390a38193a653967263528741637221a0a94098408493a983827380739143769296728471a051a3415031403192a0a94098409740914043a797a387a392a3a983a273527376a25371a3414031a940984084a743a7a67587a380a3a27375a1a471a371a051a341
private theorem box27686_10_gram946_checked : box27686_10_gram946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram945_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram946_run (by decide +kernel)

private def box27686_10_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram945_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a58193987382732173967182619741a6218621762132a09740914061a587a38193a273827321739143904376a29741a3414031a62132a09840914084a743a732a761a587a380a38493a2732173a0739043a3414031a62132a0984084a743a732a761a5a67587a380a3a27375a182a1a471a051a341))).map Grid.toRows)
private def box27686_10_gram947_run0 : Option (Grid 12) := box27686_10_gram947_run0Rows.map Grid.ofRows
private theorem box27686_10_gram947_run0_eq : (box27686_10_gram945_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a58193987382732173967182619741a6218621762132a09740914061a587a38193a273827321739143904376a29741a3414031a62132a09840914084a743a732a761a587a380a38493a2732173a0739043a3414031a62132a0984084a743a732a761a5a67587a380a3a27375a182a1a471a051a341)) = box27686_10_gram947_run0 := by decide +kernel

private def box27686_10_gram947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram947_run0.bind (run row27686Orientation.signs 31 0x862186b996b898b661a58193987382732173967182619741a6218621762132a09740914061a587a38193a273827321739143904376a29741a3414031a621))).map Grid.toRows)
private def box27686_10_gram947_run32 : Option (Grid 12) := box27686_10_gram947_run32Rows.map Grid.ofRows
private theorem box27686_10_gram947_run32_eq : (box27686_10_gram947_run0.bind (run row27686Orientation.signs 31 0x862186b996b898b661a58193987382732173967182619741a6218621762132a09740914061a587a38193a273827321739143904376a29741a3414031a621)) = box27686_10_gram947_run32 := by decide +kernel

private theorem box27686_10_gram947_run : box27686_10_gram945_right.bind (run row27686Orientation.signs 63 0x862186b996b898b661a58193987382732173967182619741a6218621762132a09740914061a587a38193a273827321739143904376a29741a3414031a62132a09840914084a743a732a761a587a380a38493a2732173a0739043a3414031a62132a0984084a743a732a761a5a67587a380a3a27375a182a1a471a051a341) = box27686_10_gram947_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x862186b996b898b661a58193987382732173967182619741a6218621762132a09740914061a587a38193a273827321739143904376a29741a3414031a62132a09840914084a743a732a761a587a380a38493a2732173a0739043a3414031a62132a0984084a743a732a761a5a67587a380a3a27375a182a1a471a051a341 box27686_10_gram947_run0_eq (box27686_10_gram947_run32_eq)

def box27686_10_gram947 : Tree 12 := .close 63 0x862186b996b898b661a58193987382732173967182619741a6218621762132a09740914061a587a38193a273827321739143904376a29741a3414031a62132a09840914084a743a732a761a587a380a38493a2732173a0739043a3414031a62132a0984084a743a732a761a5a67587a380a3a27375a182a1a471a051a341
private theorem box27686_10_gram947_checked : box27686_10_gram947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram945_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram947_run (by decide +kernel)

def box27686_10_gram945 : Tree 12 := .split 9 0x2173a07332705073a471a371637143717031 1 10 (147433459880093) box27686_10_gram946 box27686_10_gram947
private theorem box27686_10_gram945_checked : box27686_10_gram945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram941_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram945_run box27686_10_gram945_left_eq box27686_10_gram945_right_eq box27686_10_gram946_checked box27686_10_gram947_checked

def box27686_10_gram941 : Tree 12 := .split 0 0x0 1 7 (-77369874984236) box27686_10_gram942 box27686_10_gram945
private theorem box27686_10_gram941_checked : box27686_10_gram941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram940_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram941_run box27686_10_gram941_left_eq box27686_10_gram941_right_eq box27686_10_gram942_checked box27686_10_gram945_checked

private def box27686_10_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram940_right.bind (run row27686Orientation.signs 2 0x50739753))).map Grid.toRows)
private def box27686_10_gram948_run0 : Option (Grid 12) := box27686_10_gram948_run0Rows.map Grid.ofRows
private theorem box27686_10_gram948_run0_eq : (box27686_10_gram940_right.bind (run row27686Orientation.signs 2 0x50739753)) = box27686_10_gram948_run0 := by decide +kernel

private theorem box27686_10_gram948_run : box27686_10_gram940_right.bind (run row27686Orientation.signs 2 0x50739753) = box27686_10_gram948_run0 :=
  box27686_10_gram948_run0_eq

private def box27686_10_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram948_run0 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram948_left : Option (Grid 12) := box27686_10_gram948_leftRows.map Grid.ofRows
private theorem box27686_10_gram948_left_eq : splitChild? row27686Orientation.signs box27686_10_gram948_run0 0 0 1 7 (-77369874984236) false = box27686_10_gram948_left := by decide +kernel

private def box27686_10_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram948_run0 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram948_right : Option (Grid 12) := box27686_10_gram948_rightRows.map Grid.ofRows
private theorem box27686_10_gram948_right_eq : splitChild? row27686Orientation.signs box27686_10_gram948_run0 0 0 1 7 (-77369874984236) true = box27686_10_gram948_right := by decide +kernel

private def box27686_10_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram948_left.bind (run row27686Orientation.signs 22 0x93a898a3a983a34198a0a940984084a7a37587a3a073807375a1a4715371a051a3414031a175437175317031))).map Grid.toRows)
private def box27686_10_gram949_run0 : Option (Grid 12) := box27686_10_gram949_run0Rows.map Grid.ofRows
private theorem box27686_10_gram949_run0_eq : (box27686_10_gram948_left.bind (run row27686Orientation.signs 22 0x93a898a3a983a34198a0a940984084a7a37587a3a073807375a1a4715371a051a3414031a175437175317031)) = box27686_10_gram949_run0 := by decide +kernel

private theorem box27686_10_gram949_run : box27686_10_gram948_left.bind (run row27686Orientation.signs 22 0x93a898a3a983a34198a0a940984084a7a37587a3a073807375a1a4715371a051a3414031a175437175317031) = box27686_10_gram949_run0 :=
  box27686_10_gram949_run0_eq

def box27686_10_gram949 : Tree 12 := .close 22 0x93a898a3a983a34198a0a940984084a7a37587a3a073807375a1a4715371a051a3414031a175437175317031
private theorem box27686_10_gram949_checked : box27686_10_gram949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram948_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram949_run (by decide +kernel)

private def box27686_10_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram948_right.bind (run row27686Orientation.signs 9 0x5031327053714031807375a1637143717031))).map Grid.toRows)
private def box27686_10_gram950_run0 : Option (Grid 12) := box27686_10_gram950_run0Rows.map Grid.ofRows
private theorem box27686_10_gram950_run0_eq : (box27686_10_gram948_right.bind (run row27686Orientation.signs 9 0x5031327053714031807375a1637143717031)) = box27686_10_gram950_run0 := by decide +kernel

private theorem box27686_10_gram950_run : box27686_10_gram948_right.bind (run row27686Orientation.signs 9 0x5031327053714031807375a1637143717031) = box27686_10_gram950_run0 :=
  box27686_10_gram950_run0_eq

private def box27686_10_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram950_run0 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram950_left : Option (Grid 12) := box27686_10_gram950_leftRows.map Grid.ofRows
private theorem box27686_10_gram950_left_eq : splitChild? row27686Orientation.signs box27686_10_gram950_run0 0 0 1 10 (147433459880093) false = box27686_10_gram950_left := by decide +kernel

private def box27686_10_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram950_run0 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram950_right : Option (Grid 12) := box27686_10_gram950_rightRows.map Grid.ofRows
private theorem box27686_10_gram950_right_eq : splitChild? row27686Orientation.signs box27686_10_gram950_run0 0 0 1 10 (147433459880093) true = box27686_10_gram950_right := by decide +kernel

private def box27686_10_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram950_left.bind (run row27686Orientation.signs 32 0xb183b39861a5984087a1874184a082a7b79484938193807376539143637287a1874143a784938193a351a0515031403198a084a08073914353717051a94084a743a7a67587a375a1a471a371a051))).map Grid.toRows)
private def box27686_10_gram951_run0 : Option (Grid 12) := box27686_10_gram951_run0Rows.map Grid.ofRows
private theorem box27686_10_gram951_run0_eq : (box27686_10_gram950_left.bind (run row27686Orientation.signs 32 0xb183b39861a5984087a1874184a082a7b79484938193807376539143637287a1874143a784938193a351a0515031403198a084a08073914353717051a94084a743a7a67587a375a1a471a371a051)) = box27686_10_gram951_run0 := by decide +kernel

private def box27686_10_gram951_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram951_run0.bind (run row27686Orientation.signs 7 0xb183b39861a5984087a1874184a0))).map Grid.toRows)
private def box27686_10_gram951_run32 : Option (Grid 12) := box27686_10_gram951_run32Rows.map Grid.ofRows
private theorem box27686_10_gram951_run32_eq : (box27686_10_gram951_run0.bind (run row27686Orientation.signs 7 0xb183b39861a5984087a1874184a0)) = box27686_10_gram951_run32 := by decide +kernel

private theorem box27686_10_gram951_run : box27686_10_gram950_left.bind (run row27686Orientation.signs 39 0xb183b39861a5984087a1874184a082a7b79484938193807376539143637287a1874143a784938193a351a0515031403198a084a08073914353717051a94084a743a7a67587a375a1a471a371a051) = box27686_10_gram951_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb183b39861a5984087a1874184a082a7b79484938193807376539143637287a1874143a784938193a351a0515031403198a084a08073914353717051a94084a743a7a67587a375a1a471a371a051 box27686_10_gram951_run0_eq (box27686_10_gram951_run32_eq)

private def box27686_10_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram951_run32 0 0 3 7 (79592172854780) false).map Grid.toRows)
private def box27686_10_gram951_left : Option (Grid 12) := box27686_10_gram951_leftRows.map Grid.ofRows
private theorem box27686_10_gram951_left_eq : splitChild? row27686Orientation.signs box27686_10_gram951_run32 0 0 3 7 (79592172854780) false = box27686_10_gram951_left := by decide +kernel

private def box27686_10_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram951_run32 0 0 3 7 (79592172854780) true).map Grid.toRows)
private def box27686_10_gram951_right : Option (Grid 12) := box27686_10_gram951_rightRows.map Grid.ofRows
private theorem box27686_10_gram951_right_eq : splitChild? row27686Orientation.signs box27686_10_gram951_run32 0 0 3 7 (79592172854780) true = box27686_10_gram951_right := by decide +kernel

private def box27686_10_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram951_left.bind (run row27686Orientation.signs 32 0x806260526081826186b996b852b661a596a3b2a38193b573a2738273527321738073a6539143b7929672635287a1b281862192a082a021a03270a9409840974043a732a7b265b184b79384938193a9839783b573a27352738073914390436372b781a371437170313270))).map Grid.toRows)
private def box27686_10_gram952_run0 : Option (Grid 12) := box27686_10_gram952_run0Rows.map Grid.ofRows
private theorem box27686_10_gram952_run0_eq : (box27686_10_gram951_left.bind (run row27686Orientation.signs 32 0x806260526081826186b996b852b661a596a3b2a38193b573a2738273527321738073a6539143b7929672635287a1b281862192a082a021a03270a9409840974043a732a7b265b184b79384938193a9839783b573a27352738073914390436372b781a371437170313270)) = box27686_10_gram952_run0 := by decide +kernel

private def box27686_10_gram952_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram952_run0.bind (run row27686Orientation.signs 21 0x806260526081826186b996b852b661a596a3b2a38193b573a2738273527321738073a6539143b7929672))).map Grid.toRows)
private def box27686_10_gram952_run32 : Option (Grid 12) := box27686_10_gram952_run32Rows.map Grid.ofRows
private theorem box27686_10_gram952_run32_eq : (box27686_10_gram952_run0.bind (run row27686Orientation.signs 21 0x806260526081826186b996b852b661a596a3b2a38193b573a2738273527321738073a6539143b7929672)) = box27686_10_gram952_run32 := by decide +kernel

private theorem box27686_10_gram952_run : box27686_10_gram951_left.bind (run row27686Orientation.signs 53 0x806260526081826186b996b852b661a596a3b2a38193b573a2738273527321738073a6539143b7929672635287a1b281862192a082a021a03270a9409840974043a732a7b265b184b79384938193a9839783b573a27352738073914390436372b781a371437170313270) = box27686_10_gram952_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x806260526081826186b996b852b661a596a3b2a38193b573a2738273527321738073a6539143b7929672635287a1b281862192a082a021a03270a9409840974043a732a7b265b184b79384938193a9839783b573a27352738073914390436372b781a371437170313270 box27686_10_gram952_run0_eq (box27686_10_gram952_run32_eq)

def box27686_10_gram952 : Tree 12 := .close 53 0x806260526081826186b996b852b661a596a3b2a38193b573a2738273527321738073a6539143b7929672635287a1b281862192a082a021a03270a9409840974043a732a7b265b184b79384938193a9839783b573a27352738073914390436372b781a371437170313270
private theorem box27686_10_gram952_checked : box27686_10_gram952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram951_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram952_run (by decide +kernel)

private def box27686_10_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram951_right.bind (run row27686Orientation.signs 32 0x862182a086b996b882a761a596a38193a27321738073a65398439143635287a1a351862184a082a021a0a980327043a732a78193a273527380739143a37163715371437132717051753170313270))).map Grid.toRows)
private def box27686_10_gram953_run0 : Option (Grid 12) := box27686_10_gram953_run0Rows.map Grid.ofRows
private theorem box27686_10_gram953_run0_eq : (box27686_10_gram951_right.bind (run row27686Orientation.signs 32 0x862182a086b996b882a761a596a38193a27321738073a65398439143635287a1a351862184a082a021a0a980327043a732a78193a273527380739143a37163715371437132717051753170313270)) = box27686_10_gram953_run0 := by decide +kernel

private def box27686_10_gram953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram953_run0.bind (run row27686Orientation.signs 7 0x862182a086b996b882a761a596a3))).map Grid.toRows)
private def box27686_10_gram953_run32 : Option (Grid 12) := box27686_10_gram953_run32Rows.map Grid.ofRows
private theorem box27686_10_gram953_run32_eq : (box27686_10_gram953_run0.bind (run row27686Orientation.signs 7 0x862182a086b996b882a761a596a3)) = box27686_10_gram953_run32 := by decide +kernel

private theorem box27686_10_gram953_run : box27686_10_gram951_right.bind (run row27686Orientation.signs 39 0x862182a086b996b882a761a596a38193a27321738073a65398439143635287a1a351862184a082a021a0a980327043a732a78193a273527380739143a37163715371437132717051753170313270) = box27686_10_gram953_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x862182a086b996b882a761a596a38193a27321738073a65398439143635287a1a351862184a082a021a0a980327043a732a78193a273527380739143a37163715371437132717051753170313270 box27686_10_gram953_run0_eq (box27686_10_gram953_run32_eq)

def box27686_10_gram953 : Tree 12 := .close 39 0x862182a086b996b882a761a596a38193a27321738073a65398439143635287a1a351862184a082a021a0a980327043a732a78193a273527380739143a37163715371437132717051753170313270
private theorem box27686_10_gram953_checked : box27686_10_gram953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram951_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram953_run (by decide +kernel)

def box27686_10_gram951 : Tree 12 := .split 39 0xb183b39861a5984087a1874184a082a7b79484938193807376539143637287a1874143a784938193a351a0515031403198a084a08073914353717051a94084a743a7a67587a375a1a471a371a051 3 7 (79592172854780) box27686_10_gram952 box27686_10_gram953
private theorem box27686_10_gram951_checked : box27686_10_gram951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram950_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram951_run box27686_10_gram951_left_eq box27686_10_gram951_right_eq box27686_10_gram952_checked box27686_10_gram953_checked

private def box27686_10_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram950_right.bind (run row27686Orientation.signs 32 0x81628132826132a0213086b996b898b661a59675a27382739543a671a6218621762132a0984097409540213084a743a782a732a761a587a390a38193a27382739143a451a3517051a341543150314031a62132a0a9409840213043a732a761a58493a273904354715371a451a34154314031a62184a032a09840213084a743a732a761a5a67587a3a27375a1a471a371a051))).map Grid.toRows)
private def box27686_10_gram954_run0 : Option (Grid 12) := box27686_10_gram954_run0Rows.map Grid.ofRows
private theorem box27686_10_gram954_run0_eq : (box27686_10_gram950_right.bind (run row27686Orientation.signs 32 0x81628132826132a0213086b996b898b661a59675a27382739543a671a6218621762132a0984097409540213084a743a782a732a761a587a390a38193a27382739143a451a3517051a341543150314031a62132a0a9409840213043a732a761a58493a273904354715371a451a34154314031a62184a032a09840213084a743a732a761a5a67587a3a27375a1a471a371a051)) = box27686_10_gram954_run0 := by decide +kernel

private def box27686_10_gram954_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram954_run0.bind (run row27686Orientation.signs 32 0x81628132826132a0213086b996b898b661a59675a27382739543a671a6218621762132a0984097409540213084a743a782a732a761a587a390a38193a27382739143a451a3517051a341543150314031a621))).map Grid.toRows)
private def box27686_10_gram954_run32 : Option (Grid 12) := box27686_10_gram954_run32Rows.map Grid.ofRows
private theorem box27686_10_gram954_run32_eq : (box27686_10_gram954_run0.bind (run row27686Orientation.signs 32 0x81628132826132a0213086b996b898b661a59675a27382739543a671a6218621762132a0984097409540213084a743a782a732a761a587a390a38193a27382739143a451a3517051a341543150314031a621)) = box27686_10_gram954_run32 := by decide +kernel

private def box27686_10_gram954_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram954_run32.bind (run row27686Orientation.signs 9 0x81628132826132a0213086b996b898b661a5))).map Grid.toRows)
private def box27686_10_gram954_run64 : Option (Grid 12) := box27686_10_gram954_run64Rows.map Grid.ofRows
private theorem box27686_10_gram954_run64_eq : (box27686_10_gram954_run32.bind (run row27686Orientation.signs 9 0x81628132826132a0213086b996b898b661a5)) = box27686_10_gram954_run64 := by decide +kernel

private theorem box27686_10_gram954_run : box27686_10_gram950_right.bind (run row27686Orientation.signs 73 0x81628132826132a0213086b996b898b661a59675a27382739543a671a6218621762132a0984097409540213084a743a782a732a761a587a390a38193a27382739143a451a3517051a341543150314031a62132a0a9409840213043a732a761a58493a273904354715371a451a34154314031a62184a032a09840213084a743a732a761a5a67587a3a27375a1a471a371a051) = box27686_10_gram954_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x81628132826132a0213086b996b898b661a59675a27382739543a671a6218621762132a0984097409540213084a743a782a732a761a587a390a38193a27382739143a451a3517051a341543150314031a62132a0a9409840213043a732a761a58493a273904354715371a451a34154314031a62184a032a09840213084a743a732a761a5a67587a3a27375a1a471a371a051 box27686_10_gram954_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x81628132826132a0213086b996b898b661a59675a27382739543a671a6218621762132a0984097409540213084a743a782a732a761a587a390a38193a27382739143a451a3517051a341543150314031a621 box27686_10_gram954_run32_eq (box27686_10_gram954_run64_eq))

def box27686_10_gram954 : Tree 12 := .close 73 0x81628132826132a0213086b996b898b661a59675a27382739543a671a6218621762132a0984097409540213084a743a782a732a761a587a390a38193a27382739143a451a3517051a341543150314031a62132a0a9409840213043a732a761a58493a273904354715371a451a34154314031a62184a032a09840213084a743a732a761a5a67587a3a27375a1a471a371a051
private theorem box27686_10_gram954_checked : box27686_10_gram954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram950_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram954_run (by decide +kernel)

def box27686_10_gram950 : Tree 12 := .split 9 0x5031327053714031807375a1637143717031 1 10 (147433459880093) box27686_10_gram951 box27686_10_gram954
private theorem box27686_10_gram950_checked : box27686_10_gram950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram948_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram950_run box27686_10_gram950_left_eq box27686_10_gram950_right_eq box27686_10_gram951_checked box27686_10_gram954_checked

def box27686_10_gram948 : Tree 12 := .split 2 0x50739753 1 7 (-77369874984236) box27686_10_gram949 box27686_10_gram950
private theorem box27686_10_gram948_checked : box27686_10_gram948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram940_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram948_run box27686_10_gram948_left_eq box27686_10_gram948_right_eq box27686_10_gram949_checked box27686_10_gram950_checked

def box27686_10_gram940 : Tree 12 := .split 2 0x923075a1 3 7 (73581334389453) box27686_10_gram941 box27686_10_gram948
private theorem box27686_10_gram940_checked : box27686_10_gram940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram932_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram940_run box27686_10_gram940_left_eq box27686_10_gram940_right_eq box27686_10_gram941_checked box27686_10_gram948_checked

def box27686_10_gram932 : Tree 12 := .split 6 0x4351a9419541a47154717031 1 10 (135756195730783) box27686_10_gram933 box27686_10_gram940
private theorem box27686_10_gram932_checked : box27686_10_gram932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram926_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram932_run box27686_10_gram932_left_eq box27686_10_gram932_right_eq box27686_10_gram933_checked box27686_10_gram940_checked

def box27686_10_gram926 : Tree 12 := .split 0 0x0 1 7 (-89047139133546) box27686_10_gram927 box27686_10_gram932
theorem box27686_10_gram926_checked : box27686_10_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram925_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram926_run box27686_10_gram926_left_eq box27686_10_gram926_right_eq box27686_10_gram927_checked box27686_10_gram932_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
