module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box12.Bounds

/-! # Gram checks for row 27516 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27516_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram14_left.bind (run row27516Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27516_12_gram15_run0 : Option (Grid 12) := box27516_12_gram15_run0Rows.map Grid.ofRows
private theorem box27516_12_gram15_run0_eq : (box27516_12_gram14_left.bind (run row27516Orientation.signs 1 0x7194)) = box27516_12_gram15_run0 := by decide +kernel

private theorem box27516_12_gram15_run : box27516_12_gram14_left.bind (run row27516Orientation.signs 1 0x7194) = box27516_12_gram15_run0 :=
  box27516_12_gram15_run0_eq

private def box27516_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram15_run0 0 0 5 9 (-65679242456895) false).map Grid.toRows)
private def box27516_12_gram15_left : Option (Grid 12) := box27516_12_gram15_leftRows.map Grid.ofRows
private theorem box27516_12_gram15_left_eq : splitChild? row27516Orientation.signs box27516_12_gram15_run0 0 0 5 9 (-65679242456895) false = box27516_12_gram15_left := by decide +kernel

private def box27516_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram15_run0 0 0 5 9 (-65679242456895) true).map Grid.toRows)
private def box27516_12_gram15_right : Option (Grid 12) := box27516_12_gram15_rightRows.map Grid.ofRows
private theorem box27516_12_gram15_right_eq : splitChild? row27516Orientation.signs box27516_12_gram15_run0 0 0 5 9 (-65679242456895) true = box27516_12_gram15_right := by decide +kernel

private theorem box27516_12_gram16_run : box27516_12_gram15_left.bind (run row27516Orientation.signs 0 0x0) = box27516_12_gram15_left :=
  run_from_zero row27516Orientation.signs 0 box27516_12_gram15_left

private def box27516_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram15_left 0 0 1 9 (92357034943677) false).map Grid.toRows)
private def box27516_12_gram16_left : Option (Grid 12) := box27516_12_gram16_leftRows.map Grid.ofRows
private theorem box27516_12_gram16_left_eq : splitChild? row27516Orientation.signs box27516_12_gram15_left 0 0 1 9 (92357034943677) false = box27516_12_gram16_left := by decide +kernel

private def box27516_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram15_left 0 0 1 9 (92357034943677) true).map Grid.toRows)
private def box27516_12_gram16_right : Option (Grid 12) := box27516_12_gram16_rightRows.map Grid.ofRows
private theorem box27516_12_gram16_right_eq : splitChild? row27516Orientation.signs box27516_12_gram15_left 0 0 1 9 (92357034943677) true = box27516_12_gram16_right := by decide +kernel

private def box27516_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram16_left.bind (run row27516Orientation.signs 13 0x70628193762165b9639471946094918484934391409196419041))).map Grid.toRows)
private def box27516_12_gram17_run0 : Option (Grid 12) := box27516_12_gram17_run0Rows.map Grid.ofRows
private theorem box27516_12_gram17_run0_eq : (box27516_12_gram16_left.bind (run row27516Orientation.signs 13 0x70628193762165b9639471946094918484934391409196419041)) = box27516_12_gram17_run0 := by decide +kernel

private theorem box27516_12_gram17_run : box27516_12_gram16_left.bind (run row27516Orientation.signs 13 0x70628193762165b9639471946094918484934391409196419041) = box27516_12_gram17_run0 :=
  box27516_12_gram17_run0_eq

private def box27516_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram17_run0 0 0 5 9 (-85224782943114) false).map Grid.toRows)
private def box27516_12_gram17_left : Option (Grid 12) := box27516_12_gram17_leftRows.map Grid.ofRows
private theorem box27516_12_gram17_left_eq : splitChild? row27516Orientation.signs box27516_12_gram17_run0 0 0 5 9 (-85224782943114) false = box27516_12_gram17_left := by decide +kernel

private def box27516_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram17_run0 0 0 5 9 (-85224782943114) true).map Grid.toRows)
private def box27516_12_gram17_right : Option (Grid 12) := box27516_12_gram17_rightRows.map Grid.ofRows
private theorem box27516_12_gram17_right_eq : splitChild? row27516Orientation.signs box27516_12_gram17_run0 0 0 5 9 (-85224782943114) true = box27516_12_gram17_right := by decide +kernel

private def box27516_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram17_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_12_gram18_run0 : Option (Grid 12) := box27516_12_gram18_run0Rows.map Grid.ofRows
private theorem box27516_12_gram18_run0_eq : (box27516_12_gram17_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_12_gram18_run0 := by decide +kernel

private theorem box27516_12_gram18_run : box27516_12_gram17_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_12_gram18_run0 :=
  box27516_12_gram18_run0_eq

private def box27516_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram18_run0 0 0 1 9 (74575880914910) false).map Grid.toRows)
private def box27516_12_gram18_left : Option (Grid 12) := box27516_12_gram18_leftRows.map Grid.ofRows
private theorem box27516_12_gram18_left_eq : splitChild? row27516Orientation.signs box27516_12_gram18_run0 0 0 1 9 (74575880914910) false = box27516_12_gram18_left := by decide +kernel

private def box27516_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram18_run0 0 0 1 9 (74575880914910) true).map Grid.toRows)
private def box27516_12_gram18_right : Option (Grid 12) := box27516_12_gram18_rightRows.map Grid.ofRows
private theorem box27516_12_gram18_right_eq : splitChild? row27516Orientation.signs box27516_12_gram18_run0 0 0 1 9 (74575880914910) true = box27516_12_gram18_right := by decide +kernel

private def box27516_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram18_left.bind (run row27516Orientation.signs 28 0x408787a58593849370627691859153914391809187417590719075a881947194609491848493706276918591439150918741964190417190))).map Grid.toRows)
private def box27516_12_gram19_run0 : Option (Grid 12) := box27516_12_gram19_run0Rows.map Grid.ofRows
private theorem box27516_12_gram19_run0_eq : (box27516_12_gram18_left.bind (run row27516Orientation.signs 28 0x408787a58593849370627691859153914391809187417590719075a881947194609491848493706276918591439150918741964190417190)) = box27516_12_gram19_run0 := by decide +kernel

private theorem box27516_12_gram19_run : box27516_12_gram18_left.bind (run row27516Orientation.signs 28 0x408787a58593849370627691859153914391809187417590719075a881947194609491848493706276918591439150918741964190417190) = box27516_12_gram19_run0 :=
  box27516_12_gram19_run0_eq

def box27516_12_gram19 : Tree 12 := .close 28 0x408787a58593849370627691859153914391809187417590719075a881947194609491848493706276918591439150918741964190417190
private theorem box27516_12_gram19_checked : box27516_12_gram19.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box27516_12_gram19_run (by decide +kernel)

private def box27516_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram18_right.bind (run row27516Orientation.signs 17 0x70626394609476918741964173417190617470627691849140317190819386439031))).map Grid.toRows)
private def box27516_12_gram20_run0 : Option (Grid 12) := box27516_12_gram20_run0Rows.map Grid.ofRows
private theorem box27516_12_gram20_run0_eq : (box27516_12_gram18_right.bind (run row27516Orientation.signs 17 0x70626394609476918741964173417190617470627691849140317190819386439031)) = box27516_12_gram20_run0 := by decide +kernel

private theorem box27516_12_gram20_run : box27516_12_gram18_right.bind (run row27516Orientation.signs 17 0x70626394609476918741964173417190617470627691849140317190819386439031) = box27516_12_gram20_run0 :=
  box27516_12_gram20_run0_eq

private def box27516_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram20_run0 0 0 5 9 (-94997553186223) false).map Grid.toRows)
private def box27516_12_gram20_left : Option (Grid 12) := box27516_12_gram20_leftRows.map Grid.ofRows
private theorem box27516_12_gram20_left_eq : splitChild? row27516Orientation.signs box27516_12_gram20_run0 0 0 5 9 (-94997553186223) false = box27516_12_gram20_left := by decide +kernel

private def box27516_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram20_run0 0 0 5 9 (-94997553186223) true).map Grid.toRows)
private def box27516_12_gram20_right : Option (Grid 12) := box27516_12_gram20_rightRows.map Grid.ofRows
private theorem box27516_12_gram20_right_eq : splitChild? row27516Orientation.signs box27516_12_gram20_run0 0 0 5 9 (-94997553186223) true = box27516_12_gram20_right := by decide +kernel

private theorem box27516_12_gram21_run : box27516_12_gram20_left.bind (run row27516Orientation.signs 0 0x0) = box27516_12_gram20_left :=
  run_from_zero row27516Orientation.signs 0 box27516_12_gram20_left

private def box27516_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram20_left 0 0 1 9 (83466457929293) false).map Grid.toRows)
private def box27516_12_gram21_left : Option (Grid 12) := box27516_12_gram21_leftRows.map Grid.ofRows
private theorem box27516_12_gram21_left_eq : splitChild? row27516Orientation.signs box27516_12_gram20_left 0 0 1 9 (83466457929293) false = box27516_12_gram21_left := by decide +kernel

private def box27516_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram20_left 0 0 1 9 (83466457929293) true).map Grid.toRows)
private def box27516_12_gram21_right : Option (Grid 12) := box27516_12_gram21_rightRows.map Grid.ofRows
private theorem box27516_12_gram21_right_eq : splitChild? row27516Orientation.signs box27516_12_gram20_left 0 0 1 9 (83466457929293) true = box27516_12_gram21_right := by decide +kernel

private def box27516_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram21_left.bind (run row27516Orientation.signs 10 0x80a7a097a095a9858593a0835391809150919031))).map Grid.toRows)
private def box27516_12_gram22_run0 : Option (Grid 12) := box27516_12_gram22_run0Rows.map Grid.ofRows
private theorem box27516_12_gram22_run0_eq : (box27516_12_gram21_left.bind (run row27516Orientation.signs 10 0x80a7a097a095a9858593a0835391809150919031)) = box27516_12_gram22_run0 := by decide +kernel

private theorem box27516_12_gram22_run : box27516_12_gram21_left.bind (run row27516Orientation.signs 10 0x80a7a097a095a9858593a0835391809150919031) = box27516_12_gram22_run0 :=
  box27516_12_gram22_run0_eq

def box27516_12_gram22 : Tree 12 := .close 10 0x80a7a097a095a9858593a0835391809150919031
private theorem box27516_12_gram22_checked : box27516_12_gram22.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box27516_12_gram22_run (by decide +kernel)

private def box27516_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram21_right.bind (run row27516Orientation.signs 32 0x90a5a9835091506160212190612065b9a398a09860949261964192312190a9709740923061203210a0986094a983706276919281826196412180a97097406120a398a0956094a98370628261964186417190a970827021606120a3986094a0547062869176918491809196414031a4907190a9706174a0548193a08370627691549143918091509190317190))).map Grid.toRows)
private def box27516_12_gram23_run0 : Option (Grid 12) := box27516_12_gram23_run0Rows.map Grid.ofRows
private theorem box27516_12_gram23_run0_eq : (box27516_12_gram21_right.bind (run row27516Orientation.signs 32 0x90a5a9835091506160212190612065b9a398a09860949261964192312190a9709740923061203210a0986094a983706276919281826196412180a97097406120a398a0956094a98370628261964186417190a970827021606120a3986094a0547062869176918491809196414031a4907190a9706174a0548193a08370627691549143918091509190317190)) = box27516_12_gram23_run0 := by decide +kernel

private def box27516_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram23_run0.bind (run row27516Orientation.signs 32 0x90a5a9835091506160212190612065b9a398a09860949261964192312190a9709740923061203210a0986094a983706276919281826196412180a97097406120a398a0956094a98370628261))).map Grid.toRows)
private def box27516_12_gram23_run32 : Option (Grid 12) := box27516_12_gram23_run32Rows.map Grid.ofRows
private theorem box27516_12_gram23_run32_eq : (box27516_12_gram23_run0.bind (run row27516Orientation.signs 32 0x90a5a9835091506160212190612065b9a398a09860949261964192312190a9709740923061203210a0986094a983706276919281826196412180a97097406120a398a0956094a98370628261)) = box27516_12_gram23_run32 := by decide +kernel

private def box27516_12_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram23_run32.bind (run row27516Orientation.signs 6 0x90a5a9835091506160212190))).map Grid.toRows)
private def box27516_12_gram23_run64 : Option (Grid 12) := box27516_12_gram23_run64Rows.map Grid.ofRows
private theorem box27516_12_gram23_run64_eq : (box27516_12_gram23_run32.bind (run row27516Orientation.signs 6 0x90a5a9835091506160212190)) = box27516_12_gram23_run64 := by decide +kernel

private theorem box27516_12_gram23_run : box27516_12_gram21_right.bind (run row27516Orientation.signs 70 0x90a5a9835091506160212190612065b9a398a09860949261964192312190a9709740923061203210a0986094a983706276919281826196412180a97097406120a398a0956094a98370628261964186417190a970827021606120a3986094a0547062869176918491809196414031a4907190a9706174a0548193a08370627691549143918091509190317190) = box27516_12_gram23_run64 :=
  run_from_eq row27516Orientation.signs 32 38 0x90a5a9835091506160212190612065b9a398a09860949261964192312190a9709740923061203210a0986094a983706276919281826196412180a97097406120a398a0956094a98370628261964186417190a970827021606120a3986094a0547062869176918491809196414031a4907190a9706174a0548193a08370627691549143918091509190317190 box27516_12_gram23_run0_eq (run_from_eq row27516Orientation.signs 32 6 0x90a5a9835091506160212190612065b9a398a09860949261964192312190a9709740923061203210a0986094a983706276919281826196412180a97097406120a398a0956094a98370628261 box27516_12_gram23_run32_eq (box27516_12_gram23_run64_eq))

def box27516_12_gram23 : Tree 12 := .close 70 0x90a5a9835091506160212190612065b9a398a09860949261964192312190a9709740923061203210a0986094a983706276919281826196412180a97097406120a398a0956094a98370628261964186417190a970827021606120a3986094a0547062869176918491809196414031a4907190a9706174a0548193a08370627691549143918091509190317190
private theorem box27516_12_gram23_checked : box27516_12_gram23.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box27516_12_gram23_run (by decide +kernel)

def box27516_12_gram21 : Tree 12 := .split 0 0x0 1 9 (83466457929293) box27516_12_gram22 box27516_12_gram23
private theorem box27516_12_gram21_checked : box27516_12_gram21.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box27516_12_gram21_run box27516_12_gram21_left_eq box27516_12_gram21_right_eq box27516_12_gram22_checked box27516_12_gram23_checked

private def box27516_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram20_right.bind (run row27516Orientation.signs 21 0xb763b7536372b76276917190327097507350762053105097739570955091503175a8b395859385915391))).map Grid.toRows)
private def box27516_12_gram24_run0 : Option (Grid 12) := box27516_12_gram24_run0Rows.map Grid.ofRows
private theorem box27516_12_gram24_run0_eq : (box27516_12_gram20_right.bind (run row27516Orientation.signs 21 0xb763b7536372b76276917190327097507350762053105097739570955091503175a8b395859385915391)) = box27516_12_gram24_run0 := by decide +kernel

private theorem box27516_12_gram24_run : box27516_12_gram20_right.bind (run row27516Orientation.signs 21 0xb763b7536372b76276917190327097507350762053105097739570955091503175a8b395859385915391) = box27516_12_gram24_run0 :=
  box27516_12_gram24_run0_eq

def box27516_12_gram24 : Tree 12 := .close 21 0xb763b7536372b76276917190327097507350762053105097739570955091503175a8b395859385915391
private theorem box27516_12_gram24_checked : box27516_12_gram24.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box27516_12_gram24_run (by decide +kernel)

def box27516_12_gram20 : Tree 12 := .split 17 0x70626394609476918741964173417190617470627691849140317190819386439031 5 9 (-94997553186223) box27516_12_gram21 box27516_12_gram24
private theorem box27516_12_gram20_checked : box27516_12_gram20.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box27516_12_gram20_run box27516_12_gram20_left_eq box27516_12_gram20_right_eq box27516_12_gram21_checked box27516_12_gram24_checked

def box27516_12_gram18 : Tree 12 := .split 1 0x8593 1 9 (74575880914910) box27516_12_gram19 box27516_12_gram20
private theorem box27516_12_gram18_checked : box27516_12_gram18.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box27516_12_gram18_run box27516_12_gram18_left_eq box27516_12_gram18_right_eq box27516_12_gram19_checked box27516_12_gram20_checked

private theorem box27516_12_gram25_run : box27516_12_gram17_right.bind (run row27516Orientation.signs 0 0x0) = box27516_12_gram17_right :=
  run_from_zero row27516Orientation.signs 0 box27516_12_gram17_right

private def box27516_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram17_right 0 0 1 9 (74575880914910) false).map Grid.toRows)
private def box27516_12_gram25_left : Option (Grid 12) := box27516_12_gram25_leftRows.map Grid.ofRows
private theorem box27516_12_gram25_left_eq : splitChild? row27516Orientation.signs box27516_12_gram17_right 0 0 1 9 (74575880914910) false = box27516_12_gram25_left := by decide +kernel

private def box27516_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram17_right 0 0 1 9 (74575880914910) true).map Grid.toRows)
private def box27516_12_gram25_right : Option (Grid 12) := box27516_12_gram25_rightRows.map Grid.ofRows
private theorem box27516_12_gram25_right_eq : splitChild? row27516Orientation.signs box27516_12_gram17_right 0 0 1 9 (74575880914910) true = box27516_12_gram25_right := by decide +kernel

private def box27516_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram25_left.bind (run row27516Orientation.signs 12 0x10b5b195b095b16565b3b093659163915391509196419041))).map Grid.toRows)
private def box27516_12_gram26_run0 : Option (Grid 12) := box27516_12_gram26_run0Rows.map Grid.ofRows
private theorem box27516_12_gram26_run0_eq : (box27516_12_gram25_left.bind (run row27516Orientation.signs 12 0x10b5b195b095b16565b3b093659163915391509196419041)) = box27516_12_gram26_run0 := by decide +kernel

private theorem box27516_12_gram26_run : box27516_12_gram25_left.bind (run row27516Orientation.signs 12 0x10b5b195b095b16565b3b093659163915391509196419041) = box27516_12_gram26_run0 :=
  box27516_12_gram26_run0_eq

def box27516_12_gram26 : Tree 12 := .close 12 0x10b5b195b095b16565b3b093659163915391509196419041
private theorem box27516_12_gram26_checked : box27516_12_gram26.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box27516_12_gram26_run (by decide +kernel)

private def box27516_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram25_right.bind (run row27516Orientation.signs 16 0x85a787a5859187417590719075a8859381937062769153915091874190317190))).map Grid.toRows)
private def box27516_12_gram27_run0 : Option (Grid 12) := box27516_12_gram27_run0Rows.map Grid.ofRows
private theorem box27516_12_gram27_run0_eq : (box27516_12_gram25_right.bind (run row27516Orientation.signs 16 0x85a787a5859187417590719075a8859381937062769153915091874190317190)) = box27516_12_gram27_run0 := by decide +kernel

private theorem box27516_12_gram27_run : box27516_12_gram25_right.bind (run row27516Orientation.signs 16 0x85a787a5859187417590719075a8859381937062769153915091874190317190) = box27516_12_gram27_run0 :=
  box27516_12_gram27_run0_eq

def box27516_12_gram27 : Tree 12 := .close 16 0x85a787a5859187417590719075a8859381937062769153915091874190317190
private theorem box27516_12_gram27_checked : box27516_12_gram27.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box27516_12_gram27_run (by decide +kernel)

def box27516_12_gram25 : Tree 12 := .split 0 0x0 1 9 (74575880914910) box27516_12_gram26 box27516_12_gram27
private theorem box27516_12_gram25_checked : box27516_12_gram25.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box27516_12_gram25_run box27516_12_gram25_left_eq box27516_12_gram25_right_eq box27516_12_gram26_checked box27516_12_gram27_checked

def box27516_12_gram17 : Tree 12 := .split 13 0x70628193762165b9639471946094918484934391409196419041 5 9 (-85224782943114) box27516_12_gram18 box27516_12_gram25
private theorem box27516_12_gram17_checked : box27516_12_gram17.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box27516_12_gram17_run box27516_12_gram17_left_eq box27516_12_gram17_right_eq box27516_12_gram18_checked box27516_12_gram25_checked

private def box27516_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram16_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_12_gram28_run0 : Option (Grid 12) := box27516_12_gram28_run0Rows.map Grid.ofRows
private theorem box27516_12_gram28_run0_eq : (box27516_12_gram16_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_12_gram28_run0 := by decide +kernel

private theorem box27516_12_gram28_run : box27516_12_gram16_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_12_gram28_run0 :=
  box27516_12_gram28_run0_eq

private def box27516_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram28_run0 0 0 5 9 (-85224782943114) false).map Grid.toRows)
private def box27516_12_gram28_left : Option (Grid 12) := box27516_12_gram28_leftRows.map Grid.ofRows
private theorem box27516_12_gram28_left_eq : splitChild? row27516Orientation.signs box27516_12_gram28_run0 0 0 5 9 (-85224782943114) false = box27516_12_gram28_left := by decide +kernel

private def box27516_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram28_run0 0 0 5 9 (-85224782943114) true).map Grid.toRows)
private def box27516_12_gram28_right : Option (Grid 12) := box27516_12_gram28_rightRows.map Grid.ofRows
private theorem box27516_12_gram28_right_eq : splitChild? row27516Orientation.signs box27516_12_gram28_run0 0 0 5 9 (-85224782943114) true = box27516_12_gram28_right := by decide +kernel

private theorem box27516_12_gram29_run : box27516_12_gram28_left.bind (run row27516Orientation.signs 0 0x0) = box27516_12_gram28_left :=
  run_from_zero row27516Orientation.signs 0 box27516_12_gram28_left

private def box27516_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram28_left 0 0 1 9 (110910915256546) false).map Grid.toRows)
private def box27516_12_gram29_left : Option (Grid 12) := box27516_12_gram29_leftRows.map Grid.ofRows
private theorem box27516_12_gram29_left_eq : splitChild? row27516Orientation.signs box27516_12_gram28_left 0 0 1 9 (110910915256546) false = box27516_12_gram29_left := by decide +kernel

private def box27516_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram28_left 0 0 1 9 (110910915256546) true).map Grid.toRows)
private def box27516_12_gram29_right : Option (Grid 12) := box27516_12_gram29_rightRows.map Grid.ofRows
private theorem box27516_12_gram29_right_eq : splitChild? row27516Orientation.signs box27516_12_gram28_left 0 0 1 9 (110910915256546) true = box27516_12_gram29_right := by decide +kernel

private def box27516_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram29_left.bind (run row27516Orientation.signs 4 0x6094403143919031))).map Grid.toRows)
private def box27516_12_gram30_run0 : Option (Grid 12) := box27516_12_gram30_run0Rows.map Grid.ofRows
private theorem box27516_12_gram30_run0_eq : (box27516_12_gram29_left.bind (run row27516Orientation.signs 4 0x6094403143919031)) = box27516_12_gram30_run0 := by decide +kernel

private theorem box27516_12_gram30_run : box27516_12_gram29_left.bind (run row27516Orientation.signs 4 0x6094403143919031) = box27516_12_gram30_run0 :=
  box27516_12_gram30_run0_eq

private def box27516_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram30_run0 0 0 5 9 (-94997553186223) false).map Grid.toRows)
private def box27516_12_gram30_left : Option (Grid 12) := box27516_12_gram30_leftRows.map Grid.ofRows
private theorem box27516_12_gram30_left_eq : splitChild? row27516Orientation.signs box27516_12_gram30_run0 0 0 5 9 (-94997553186223) false = box27516_12_gram30_left := by decide +kernel

private def box27516_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram30_run0 0 0 5 9 (-94997553186223) true).map Grid.toRows)
private def box27516_12_gram30_right : Option (Grid 12) := box27516_12_gram30_rightRows.map Grid.ofRows
private theorem box27516_12_gram30_right_eq : splitChild? row27516Orientation.signs box27516_12_gram30_run0 0 0 5 9 (-94997553186223) true = box27516_12_gram30_right := by decide +kernel

private def box27516_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram30_left.bind (run row27516Orientation.signs 4 0x86b9b895b1958593))).map Grid.toRows)
private def box27516_12_gram31_run0 : Option (Grid 12) := box27516_12_gram31_run0Rows.map Grid.ofRows
private theorem box27516_12_gram31_run0_eq : (box27516_12_gram30_left.bind (run row27516Orientation.signs 4 0x86b9b895b1958593)) = box27516_12_gram31_run0 := by decide +kernel

private theorem box27516_12_gram31_run : box27516_12_gram30_left.bind (run row27516Orientation.signs 4 0x86b9b895b1958593) = box27516_12_gram31_run0 :=
  box27516_12_gram31_run0_eq

private def box27516_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram31_run0 0 0 1 9 (101633975100111) false).map Grid.toRows)
private def box27516_12_gram31_left : Option (Grid 12) := box27516_12_gram31_leftRows.map Grid.ofRows
private theorem box27516_12_gram31_left_eq : splitChild? row27516Orientation.signs box27516_12_gram31_run0 0 0 1 9 (101633975100111) false = box27516_12_gram31_left := by decide +kernel

private def box27516_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram31_run0 0 0 1 9 (101633975100111) true).map Grid.toRows)
private def box27516_12_gram31_right : Option (Grid 12) := box27516_12_gram31_rightRows.map Grid.ofRows
private theorem box27516_12_gram31_right_eq : splitChild? row27516Orientation.signs box27516_12_gram31_run0 0 0 1 9 (101633975100111) true = box27516_12_gram31_right := by decide +kernel

private def box27516_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram31_left.bind (run row27516Orientation.signs 32 0xba73ba5373b2b7925361b26192617341923163217190974021306120b210321065b9a398b0976094b7a3a983b763b76270627691b2613261b06196417341634171902180a97082609740823061203210a398a098b7a5ba9563946094a9837062869176918261964186416021759071902180a97092708270974082306120321075a8a3986094a9837062869176918741964171902180a97082709740823061203210a3986094706287419641609461747691964171902180a970827082306120321060947062769184918091874140317190216071946094a05484938193a0837062769154914391809150914091964190317190))).map Grid.toRows)
private def box27516_12_gram32_run0 : Option (Grid 12) := box27516_12_gram32_run0Rows.map Grid.ofRows
private theorem box27516_12_gram32_run0_eq : (box27516_12_gram31_left.bind (run row27516Orientation.signs 32 0xba73ba5373b2b7925361b26192617341923163217190974021306120b210321065b9a398b0976094b7a3a983b763b76270627691b2613261b06196417341634171902180a97082609740823061203210a398a098b7a5ba9563946094a9837062869176918261964186416021759071902180a97092708270974082306120321075a8a3986094a9837062869176918741964171902180a97082709740823061203210a3986094706287419641609461747691964171902180a970827082306120321060947062769184918091874140317190216071946094a05484938193a0837062769154914391809150914091964190317190)) = box27516_12_gram32_run0 := by decide +kernel

private def box27516_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram32_run0.bind (run row27516Orientation.signs 32 0xba73ba5373b2b7925361b26192617341923163217190974021306120b210321065b9a398b0976094b7a3a983b763b76270627691b2613261b06196417341634171902180a97082609740823061203210a398a098b7a5ba9563946094a9837062869176918261964186416021759071902180a97092708270974082306120321075a8a3986094a9837062869176918741964171902180a97082709740823061203210a39860947062874196416094617476919641))).map Grid.toRows)
private def box27516_12_gram32_run32 : Option (Grid 12) := box27516_12_gram32_run32Rows.map Grid.ofRows
private theorem box27516_12_gram32_run32_eq : (box27516_12_gram32_run0.bind (run row27516Orientation.signs 32 0xba73ba5373b2b7925361b26192617341923163217190974021306120b210321065b9a398b0976094b7a3a983b763b76270627691b2613261b06196417341634171902180a97082609740823061203210a398a098b7a5ba9563946094a9837062869176918261964186416021759071902180a97092708270974082306120321075a8a3986094a9837062869176918741964171902180a97082709740823061203210a39860947062874196416094617476919641)) = box27516_12_gram32_run32 := by decide +kernel

private def box27516_12_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram32_run32.bind (run row27516Orientation.signs 32 0xba73ba5373b2b7925361b26192617341923163217190974021306120b210321065b9a398b0976094b7a3a983b763b76270627691b2613261b06196417341634171902180a97082609740823061203210a398a098b7a5ba9563946094a9837062869176918261964186416021759071902180a970))).map Grid.toRows)
private def box27516_12_gram32_run64 : Option (Grid 12) := box27516_12_gram32_run64Rows.map Grid.ofRows
private theorem box27516_12_gram32_run64_eq : (box27516_12_gram32_run32.bind (run row27516Orientation.signs 32 0xba73ba5373b2b7925361b26192617341923163217190974021306120b210321065b9a398b0976094b7a3a983b763b76270627691b2613261b06196417341634171902180a97082609740823061203210a398a098b7a5ba9563946094a9837062869176918261964186416021759071902180a970)) = box27516_12_gram32_run64 := by decide +kernel

private def box27516_12_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram32_run64.bind (run row27516Orientation.signs 26 0xba73ba5373b2b7925361b26192617341923163217190974021306120b210321065b9a398b0976094b7a3a983b763b76270627691))).map Grid.toRows)
private def box27516_12_gram32_run96 : Option (Grid 12) := box27516_12_gram32_run96Rows.map Grid.ofRows
private theorem box27516_12_gram32_run96_eq : (box27516_12_gram32_run64.bind (run row27516Orientation.signs 26 0xba73ba5373b2b7925361b26192617341923163217190974021306120b210321065b9a398b0976094b7a3a983b763b76270627691)) = box27516_12_gram32_run96 := by decide +kernel

private theorem box27516_12_gram32_run : box27516_12_gram31_left.bind (run row27516Orientation.signs 122 0xba73ba5373b2b7925361b26192617341923163217190974021306120b210321065b9a398b0976094b7a3a983b763b76270627691b2613261b06196417341634171902180a97082609740823061203210a398a098b7a5ba9563946094a9837062869176918261964186416021759071902180a97092708270974082306120321075a8a3986094a9837062869176918741964171902180a97082709740823061203210a3986094706287419641609461747691964171902180a970827082306120321060947062769184918091874140317190216071946094a05484938193a0837062769154914391809150914091964190317190) = box27516_12_gram32_run96 :=
  run_from_eq row27516Orientation.signs 32 90 0xba73ba5373b2b7925361b26192617341923163217190974021306120b210321065b9a398b0976094b7a3a983b763b76270627691b2613261b06196417341634171902180a97082609740823061203210a398a098b7a5ba9563946094a9837062869176918261964186416021759071902180a97092708270974082306120321075a8a3986094a9837062869176918741964171902180a97082709740823061203210a3986094706287419641609461747691964171902180a970827082306120321060947062769184918091874140317190216071946094a05484938193a0837062769154914391809150914091964190317190 box27516_12_gram32_run0_eq (run_from_eq row27516Orientation.signs 32 58 0xba73ba5373b2b7925361b26192617341923163217190974021306120b210321065b9a398b0976094b7a3a983b763b76270627691b2613261b06196417341634171902180a97082609740823061203210a398a098b7a5ba9563946094a9837062869176918261964186416021759071902180a97092708270974082306120321075a8a3986094a9837062869176918741964171902180a97082709740823061203210a39860947062874196416094617476919641 box27516_12_gram32_run32_eq (run_from_eq row27516Orientation.signs 32 26 0xba73ba5373b2b7925361b26192617341923163217190974021306120b210321065b9a398b0976094b7a3a983b763b76270627691b2613261b06196417341634171902180a97082609740823061203210a398a098b7a5ba9563946094a9837062869176918261964186416021759071902180a970 box27516_12_gram32_run64_eq (box27516_12_gram32_run96_eq)))

def box27516_12_gram32 : Tree 12 := .close 122 0xba73ba5373b2b7925361b26192617341923163217190974021306120b210321065b9a398b0976094b7a3a983b763b76270627691b2613261b06196417341634171902180a97082609740823061203210a398a098b7a5ba9563946094a9837062869176918261964186416021759071902180a97092708270974082306120321075a8a3986094a9837062869176918741964171902180a97082709740823061203210a3986094706287419641609461747691964171902180a970827082306120321060947062769184918091874140317190216071946094a05484938193a0837062769154914391809150914091964190317190
private theorem box27516_12_gram32_checked : box27516_12_gram32.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box27516_12_gram32_run (by decide +kernel)

private def box27516_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram31_right.bind (run row27516Orientation.signs 32 0x321032b621b6b295639452b3b261926152619641923121906120321065b992b66094b2619641218082708740923082306120b2103210b095b09460947062769184918091b4814031719021605210b19560948193b093706296b1769143915091409190317190))).map Grid.toRows)
private def box27516_12_gram33_run0 : Option (Grid 12) := box27516_12_gram33_run0Rows.map Grid.ofRows
private theorem box27516_12_gram33_run0_eq : (box27516_12_gram31_right.bind (run row27516Orientation.signs 32 0x321032b621b6b295639452b3b261926152619641923121906120321065b992b66094b2619641218082708740923082306120b2103210b095b09460947062769184918091b4814031719021605210b19560948193b093706296b1769143915091409190317190)) = box27516_12_gram33_run0 := by decide +kernel

private def box27516_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram33_run0.bind (run row27516Orientation.signs 19 0x321032b621b6b295639452b3b261926152619641923121906120321065b992b66094b2619641))).map Grid.toRows)
private def box27516_12_gram33_run32 : Option (Grid 12) := box27516_12_gram33_run32Rows.map Grid.ofRows
private theorem box27516_12_gram33_run32_eq : (box27516_12_gram33_run0.bind (run row27516Orientation.signs 19 0x321032b621b6b295639452b3b261926152619641923121906120321065b992b66094b2619641)) = box27516_12_gram33_run32 := by decide +kernel

private theorem box27516_12_gram33_run : box27516_12_gram31_right.bind (run row27516Orientation.signs 51 0x321032b621b6b295639452b3b261926152619641923121906120321065b992b66094b2619641218082708740923082306120b2103210b095b09460947062769184918091b4814031719021605210b19560948193b093706296b1769143915091409190317190) = box27516_12_gram33_run32 :=
  run_from_eq row27516Orientation.signs 32 19 0x321032b621b6b295639452b3b261926152619641923121906120321065b992b66094b2619641218082708740923082306120b2103210b095b09460947062769184918091b4814031719021605210b19560948193b093706296b1769143915091409190317190 box27516_12_gram33_run0_eq (box27516_12_gram33_run32_eq)

def box27516_12_gram33 : Tree 12 := .close 51 0x321032b621b6b295639452b3b261926152619641923121906120321065b992b66094b2619641218082708740923082306120b2103210b095b09460947062769184918091b4814031719021605210b19560948193b093706296b1769143915091409190317190
private theorem box27516_12_gram33_checked : box27516_12_gram33.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box27516_12_gram33_run (by decide +kernel)

def box27516_12_gram31 : Tree 12 := .split 4 0x86b9b895b1958593 1 9 (101633975100111) box27516_12_gram32 box27516_12_gram33
private theorem box27516_12_gram31_checked : box27516_12_gram31.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box27516_12_gram31_run box27516_12_gram31_left_eq box27516_12_gram31_right_eq box27516_12_gram32_checked box27516_12_gram33_checked

private theorem box27516_12_gram34_run : box27516_12_gram30_right.bind (run row27516Orientation.signs 0 0x0) = box27516_12_gram30_right :=
  run_from_zero row27516Orientation.signs 0 box27516_12_gram30_right

private def box27516_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram30_right 0 0 1 9 (101633975100111) false).map Grid.toRows)
private def box27516_12_gram34_left : Option (Grid 12) := box27516_12_gram34_leftRows.map Grid.ofRows
private theorem box27516_12_gram34_left_eq : splitChild? row27516Orientation.signs box27516_12_gram30_right 0 0 1 9 (101633975100111) false = box27516_12_gram34_left := by decide +kernel

private def box27516_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram30_right 0 0 1 9 (101633975100111) true).map Grid.toRows)
private def box27516_12_gram34_right : Option (Grid 12) := box27516_12_gram34_rightRows.map Grid.ofRows
private theorem box27516_12_gram34_right_eq : splitChild? row27516Orientation.signs box27516_12_gram30_right 0 0 1 9 (101633975100111) true = box27516_12_gram34_right := by decide +kernel

private def box27516_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram34_left.bind (run row27516Orientation.signs 32 0x7062769197a07190a980762070a8a095a985609470627691859180915091874150314031719071946094859384938193a0837062769153914391964190317190))).map Grid.toRows)
private def box27516_12_gram35_run0 : Option (Grid 12) := box27516_12_gram35_run0Rows.map Grid.ofRows
private theorem box27516_12_gram35_run0_eq : (box27516_12_gram34_left.bind (run row27516Orientation.signs 32 0x7062769197a07190a980762070a8a095a985609470627691859180915091874150314031719071946094859384938193a0837062769153914391964190317190)) = box27516_12_gram35_run0 := by decide +kernel

private theorem box27516_12_gram35_run : box27516_12_gram34_left.bind (run row27516Orientation.signs 32 0x7062769197a07190a980762070a8a095a985609470627691859180915091874150314031719071946094859384938193a0837062769153914391964190317190) = box27516_12_gram35_run0 :=
  box27516_12_gram35_run0_eq

def box27516_12_gram35 : Tree 12 := .close 32 0x7062769197a07190a980762070a8a095a985609470627691859180915091874150314031719071946094859384938193a0837062769153914391964190317190
private theorem box27516_12_gram35_checked : box27516_12_gram35.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box27516_12_gram35_run (by decide +kernel)

private def box27516_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram34_right.bind (run row27516Orientation.signs 12 0x61206094964161206094964161206094403196b143919031))).map Grid.toRows)
private def box27516_12_gram36_run0 : Option (Grid 12) := box27516_12_gram36_run0Rows.map Grid.ofRows
private theorem box27516_12_gram36_run0_eq : (box27516_12_gram34_right.bind (run row27516Orientation.signs 12 0x61206094964161206094964161206094403196b143919031)) = box27516_12_gram36_run0 := by decide +kernel

private theorem box27516_12_gram36_run : box27516_12_gram34_right.bind (run row27516Orientation.signs 12 0x61206094964161206094964161206094403196b143919031) = box27516_12_gram36_run0 :=
  box27516_12_gram36_run0_eq

def box27516_12_gram36 : Tree 12 := .close 12 0x61206094964161206094964161206094403196b143919031
private theorem box27516_12_gram36_checked : box27516_12_gram36.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box27516_12_gram36_run (by decide +kernel)

def box27516_12_gram34 : Tree 12 := .split 0 0x0 1 9 (101633975100111) box27516_12_gram35 box27516_12_gram36
private theorem box27516_12_gram34_checked : box27516_12_gram34.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box27516_12_gram34_run box27516_12_gram34_left_eq box27516_12_gram34_right_eq box27516_12_gram35_checked box27516_12_gram36_checked

def box27516_12_gram30 : Tree 12 := .split 4 0x6094403143919031 5 9 (-94997553186223) box27516_12_gram31 box27516_12_gram34
private theorem box27516_12_gram30_checked : box27516_12_gram30.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box27516_12_gram30_run box27516_12_gram30_left_eq box27516_12_gram30_right_eq box27516_12_gram31_checked box27516_12_gram34_checked

private def box27516_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram29_right.bind (run row27516Orientation.signs 32 0xb3525361b261526132616521632121306120321065b95261326196316031632121606310321065b932b16391b261964163416021219092306120321092b66094b26196412160612060949641602121606120609440315210b19596b1439150919031))).map Grid.toRows)
private def box27516_12_gram37_run0 : Option (Grid 12) := box27516_12_gram37_run0Rows.map Grid.ofRows
private theorem box27516_12_gram37_run0_eq : (box27516_12_gram29_right.bind (run row27516Orientation.signs 32 0xb3525361b261526132616521632121306120321065b95261326196316031632121606310321065b932b16391b261964163416021219092306120321092b66094b26196412160612060949641602121606120609440315210b19596b1439150919031)) = box27516_12_gram37_run0 := by decide +kernel

private def box27516_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram37_run0.bind (run row27516Orientation.signs 17 0xb3525361b261526132616521632121306120321065b9526132619631603163212160))).map Grid.toRows)
private def box27516_12_gram37_run32 : Option (Grid 12) := box27516_12_gram37_run32Rows.map Grid.ofRows
private theorem box27516_12_gram37_run32_eq : (box27516_12_gram37_run0.bind (run row27516Orientation.signs 17 0xb3525361b261526132616521632121306120321065b9526132619631603163212160)) = box27516_12_gram37_run32 := by decide +kernel

private theorem box27516_12_gram37_run : box27516_12_gram29_right.bind (run row27516Orientation.signs 49 0xb3525361b261526132616521632121306120321065b95261326196316031632121606310321065b932b16391b261964163416021219092306120321092b66094b26196412160612060949641602121606120609440315210b19596b1439150919031) = box27516_12_gram37_run32 :=
  run_from_eq row27516Orientation.signs 32 17 0xb3525361b261526132616521632121306120321065b95261326196316031632121606310321065b932b16391b261964163416021219092306120321092b66094b26196412160612060949641602121606120609440315210b19596b1439150919031 box27516_12_gram37_run0_eq (box27516_12_gram37_run32_eq)

def box27516_12_gram37 : Tree 12 := .close 49 0xb3525361b261526132616521632121306120321065b95261326196316031632121606310321065b932b16391b261964163416021219092306120321092b66094b26196412160612060949641602121606120609440315210b19596b1439150919031
private theorem box27516_12_gram37_checked : box27516_12_gram37.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box27516_12_gram37_run (by decide +kernel)

def box27516_12_gram29 : Tree 12 := .split 0 0x0 1 9 (110910915256546) box27516_12_gram30 box27516_12_gram37
private theorem box27516_12_gram29_checked : box27516_12_gram29.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box27516_12_gram29_run box27516_12_gram29_left_eq box27516_12_gram29_right_eq box27516_12_gram30_checked box27516_12_gram37_checked

private theorem box27516_12_gram38_run : box27516_12_gram28_right.bind (run row27516Orientation.signs 0 0x0) = box27516_12_gram28_right :=
  run_from_zero row27516Orientation.signs 0 box27516_12_gram28_right

private def box27516_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram28_right 0 0 1 9 (110910915256546) false).map Grid.toRows)
private def box27516_12_gram38_left : Option (Grid 12) := box27516_12_gram38_leftRows.map Grid.ofRows
private theorem box27516_12_gram38_left_eq : splitChild? row27516Orientation.signs box27516_12_gram28_right 0 0 1 9 (110910915256546) false = box27516_12_gram38_left := by decide +kernel

private def box27516_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram28_right 0 0 1 9 (110910915256546) true).map Grid.toRows)
private def box27516_12_gram38_right : Option (Grid 12) := box27516_12_gram38_rightRows.map Grid.ofRows
private theorem box27516_12_gram38_right_eq : splitChild? row27516Orientation.signs box27516_12_gram28_right 0 0 1 9 (110910915256546) true = box27516_12_gram38_right := by decide +kernel

private def box27516_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram38_left.bind (run row27516Orientation.signs 18 0x8790706276917190706260947691809187414031719485938193a0835391439180919031))).map Grid.toRows)
private def box27516_12_gram39_run0 : Option (Grid 12) := box27516_12_gram39_run0Rows.map Grid.ofRows
private theorem box27516_12_gram39_run0_eq : (box27516_12_gram38_left.bind (run row27516Orientation.signs 18 0x8790706276917190706260947691809187414031719485938193a0835391439180919031)) = box27516_12_gram39_run0 := by decide +kernel

private theorem box27516_12_gram39_run : box27516_12_gram38_left.bind (run row27516Orientation.signs 18 0x8790706276917190706260947691809187414031719485938193a0835391439180919031) = box27516_12_gram39_run0 :=
  box27516_12_gram39_run0_eq

private def box27516_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram39_run0 0 0 5 9 (-75452012700005) false).map Grid.toRows)
private def box27516_12_gram39_left : Option (Grid 12) := box27516_12_gram39_leftRows.map Grid.ofRows
private theorem box27516_12_gram39_left_eq : splitChild? row27516Orientation.signs box27516_12_gram39_run0 0 0 5 9 (-75452012700005) false = box27516_12_gram39_left := by decide +kernel

private def box27516_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram39_run0 0 0 5 9 (-75452012700005) true).map Grid.toRows)
private def box27516_12_gram39_right : Option (Grid 12) := box27516_12_gram39_rightRows.map Grid.ofRows
private theorem box27516_12_gram39_right_eq : splitChild? row27516Orientation.signs box27516_12_gram39_run0 0 0 5 9 (-75452012700005) true = box27516_12_gram39_right := by decide +kernel

private def box27516_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram39_left.bind (run row27516Orientation.signs 25 0xa398a395a953a970a398a098a980a970a0957062a980a095609496545490a980a970a09550915031a9858593859154915391))).map Grid.toRows)
private def box27516_12_gram40_run0 : Option (Grid 12) := box27516_12_gram40_run0Rows.map Grid.ofRows
private theorem box27516_12_gram40_run0_eq : (box27516_12_gram39_left.bind (run row27516Orientation.signs 25 0xa398a395a953a970a398a098a980a970a0957062a980a095609496545490a980a970a09550915031a9858593859154915391)) = box27516_12_gram40_run0 := by decide +kernel

private theorem box27516_12_gram40_run : box27516_12_gram39_left.bind (run row27516Orientation.signs 25 0xa398a395a953a970a398a098a980a970a0957062a980a095609496545490a980a970a09550915031a9858593859154915391) = box27516_12_gram40_run0 :=
  box27516_12_gram40_run0_eq

def box27516_12_gram40 : Tree 12 := .close 25 0xa398a395a953a970a398a098a980a970a0957062a980a095609496545490a980a970a09550915031a9858593859154915391
private theorem box27516_12_gram40_checked : box27516_12_gram40.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box27516_12_gram40_run (by decide +kernel)

private def box27516_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram39_right.bind (run row27516Orientation.signs 14 0x75a8759885a797a587a57590a98075a8a095a9858593859153915091))).map Grid.toRows)
private def box27516_12_gram41_run0 : Option (Grid 12) := box27516_12_gram41_run0Rows.map Grid.ofRows
private theorem box27516_12_gram41_run0_eq : (box27516_12_gram39_right.bind (run row27516Orientation.signs 14 0x75a8759885a797a587a57590a98075a8a095a9858593859153915091)) = box27516_12_gram41_run0 := by decide +kernel

private theorem box27516_12_gram41_run : box27516_12_gram39_right.bind (run row27516Orientation.signs 14 0x75a8759885a797a587a57590a98075a8a095a9858593859153915091) = box27516_12_gram41_run0 :=
  box27516_12_gram41_run0_eq

def box27516_12_gram41 : Tree 12 := .close 14 0x75a8759885a797a587a57590a98075a8a095a9858593859153915091
private theorem box27516_12_gram41_checked : box27516_12_gram41.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box27516_12_gram41_run (by decide +kernel)

def box27516_12_gram39 : Tree 12 := .split 18 0x8790706276917190706260947691809187414031719485938193a0835391439180919031 5 9 (-75452012700005) box27516_12_gram40 box27516_12_gram41
private theorem box27516_12_gram39_checked : box27516_12_gram39.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box27516_12_gram39_run box27516_12_gram39_left_eq box27516_12_gram39_right_eq box27516_12_gram40_checked box27516_12_gram41_checked

private def box27516_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram38_right.bind (run row27516Orientation.signs 32 0x1093906196316321602121306120321032616031216063106391634160212160612060949641602121606120609496416021216061206094403196b143919031))).map Grid.toRows)
private def box27516_12_gram42_run0 : Option (Grid 12) := box27516_12_gram42_run0Rows.map Grid.ofRows
private theorem box27516_12_gram42_run0_eq : (box27516_12_gram38_right.bind (run row27516Orientation.signs 32 0x1093906196316321602121306120321032616031216063106391634160212160612060949641602121606120609496416021216061206094403196b143919031)) = box27516_12_gram42_run0 := by decide +kernel

private theorem box27516_12_gram42_run : box27516_12_gram38_right.bind (run row27516Orientation.signs 32 0x1093906196316321602121306120321032616031216063106391634160212160612060949641602121606120609496416021216061206094403196b143919031) = box27516_12_gram42_run0 :=
  box27516_12_gram42_run0_eq

def box27516_12_gram42 : Tree 12 := .close 32 0x1093906196316321602121306120321032616031216063106391634160212160612060949641602121606120609496416021216061206094403196b143919031
private theorem box27516_12_gram42_checked : box27516_12_gram42.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box27516_12_gram42_run (by decide +kernel)

def box27516_12_gram38 : Tree 12 := .split 0 0x0 1 9 (110910915256546) box27516_12_gram39 box27516_12_gram42
private theorem box27516_12_gram38_checked : box27516_12_gram38.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box27516_12_gram38_run box27516_12_gram38_left_eq box27516_12_gram38_right_eq box27516_12_gram39_checked box27516_12_gram42_checked

def box27516_12_gram28 : Tree 12 := .split 1 0x96b1 5 9 (-85224782943114) box27516_12_gram29 box27516_12_gram38
private theorem box27516_12_gram28_checked : box27516_12_gram28.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box27516_12_gram28_run box27516_12_gram28_left_eq box27516_12_gram28_right_eq box27516_12_gram29_checked box27516_12_gram38_checked

def box27516_12_gram16 : Tree 12 := .split 0 0x0 1 9 (92357034943677) box27516_12_gram17 box27516_12_gram28
private theorem box27516_12_gram16_checked : box27516_12_gram16.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box27516_12_gram16_run box27516_12_gram16_left_eq box27516_12_gram16_right_eq box27516_12_gram17_checked box27516_12_gram28_checked

private theorem box27516_12_gram43_run : box27516_12_gram15_right.bind (run row27516Orientation.signs 0 0x0) = box27516_12_gram15_right :=
  run_from_zero row27516Orientation.signs 0 box27516_12_gram15_right

private def box27516_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram15_right 0 0 1 9 (92357034943677) false).map Grid.toRows)
private def box27516_12_gram43_left : Option (Grid 12) := box27516_12_gram43_leftRows.map Grid.ofRows
private theorem box27516_12_gram43_left_eq : splitChild? row27516Orientation.signs box27516_12_gram15_right 0 0 1 9 (92357034943677) false = box27516_12_gram43_left := by decide +kernel

private def box27516_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram15_right 0 0 1 9 (92357034943677) true).map Grid.toRows)
private def box27516_12_gram43_right : Option (Grid 12) := box27516_12_gram43_rightRows.map Grid.ofRows
private theorem box27516_12_gram43_right_eq : splitChild? row27516Orientation.signs box27516_12_gram15_right 0 0 1 9 (92357034943677) true = box27516_12_gram43_right := by decide +kernel

private def box27516_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram43_left.bind (run row27516Orientation.signs 15 0x659195616590965065106094506160514031609465914391509196419041))).map Grid.toRows)
private def box27516_12_gram44_run0 : Option (Grid 12) := box27516_12_gram44_run0Rows.map Grid.ofRows
private theorem box27516_12_gram44_run0_eq : (box27516_12_gram43_left.bind (run row27516Orientation.signs 15 0x659195616590965065106094506160514031609465914391509196419041)) = box27516_12_gram44_run0 := by decide +kernel

private theorem box27516_12_gram44_run : box27516_12_gram43_left.bind (run row27516Orientation.signs 15 0x659195616590965065106094506160514031609465914391509196419041) = box27516_12_gram44_run0 :=
  box27516_12_gram44_run0_eq

def box27516_12_gram44 : Tree 12 := .close 15 0x659195616590965065106094506160514031609465914391509196419041
private theorem box27516_12_gram44_checked : box27516_12_gram44.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box27516_12_gram44_run (by decide +kernel)

private def box27516_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram43_right.bind (run row27516Orientation.signs 7 0x403160948193a08396b143919031))).map Grid.toRows)
private def box27516_12_gram45_run0 : Option (Grid 12) := box27516_12_gram45_run0Rows.map Grid.ofRows
private theorem box27516_12_gram45_run0_eq : (box27516_12_gram43_right.bind (run row27516Orientation.signs 7 0x403160948193a08396b143919031)) = box27516_12_gram45_run0 := by decide +kernel

private theorem box27516_12_gram45_run : box27516_12_gram43_right.bind (run row27516Orientation.signs 7 0x403160948193a08396b143919031) = box27516_12_gram45_run0 :=
  box27516_12_gram45_run0_eq

private def box27516_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram45_run0 0 0 5 9 (-46133701970677) false).map Grid.toRows)
private def box27516_12_gram45_left : Option (Grid 12) := box27516_12_gram45_leftRows.map Grid.ofRows
private theorem box27516_12_gram45_left_eq : splitChild? row27516Orientation.signs box27516_12_gram45_run0 0 0 5 9 (-46133701970677) false = box27516_12_gram45_left := by decide +kernel

private def box27516_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram45_run0 0 0 5 9 (-46133701970677) true).map Grid.toRows)
private def box27516_12_gram45_right : Option (Grid 12) := box27516_12_gram45_rightRows.map Grid.ofRows
private theorem box27516_12_gram45_right_eq : splitChild? row27516Orientation.signs box27516_12_gram45_run0 0 0 5 9 (-46133701970677) true = box27516_12_gram45_right := by decide +kernel

private theorem box27516_12_gram46_run : box27516_12_gram45_left.bind (run row27516Orientation.signs 0 0x0) = box27516_12_gram45_left :=
  run_from_zero row27516Orientation.signs 0 box27516_12_gram45_left

private def box27516_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram45_left 0 0 1 9 (110910915256546) false).map Grid.toRows)
private def box27516_12_gram46_left : Option (Grid 12) := box27516_12_gram46_leftRows.map Grid.ofRows
private theorem box27516_12_gram46_left_eq : splitChild? row27516Orientation.signs box27516_12_gram45_left 0 0 1 9 (110910915256546) false = box27516_12_gram46_left := by decide +kernel

private def box27516_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram45_left 0 0 1 9 (110910915256546) true).map Grid.toRows)
private def box27516_12_gram46_right : Option (Grid 12) := box27516_12_gram46_rightRows.map Grid.ofRows
private theorem box27516_12_gram46_right_eq : splitChild? row27516Orientation.signs box27516_12_gram45_left 0 0 1 9 (110910915256546) true = box27516_12_gram46_right := by decide +kernel

private def box27516_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram46_left.bind (run row27516Orientation.signs 32 0x908797a587a57095a985a9758593706253417590764075a887a560949654859370627691549180918741534140317590549071907194609481937062769154914391509190317190))).map Grid.toRows)
private def box27516_12_gram47_run0 : Option (Grid 12) := box27516_12_gram47_run0Rows.map Grid.ofRows
private theorem box27516_12_gram47_run0_eq : (box27516_12_gram46_left.bind (run row27516Orientation.signs 32 0x908797a587a57095a985a9758593706253417590764075a887a560949654859370627691549180918741534140317590549071907194609481937062769154914391509190317190)) = box27516_12_gram47_run0 := by decide +kernel

private def box27516_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram47_run0.bind (run row27516Orientation.signs 4 0x908797a587a57095))).map Grid.toRows)
private def box27516_12_gram47_run32 : Option (Grid 12) := box27516_12_gram47_run32Rows.map Grid.ofRows
private theorem box27516_12_gram47_run32_eq : (box27516_12_gram47_run0.bind (run row27516Orientation.signs 4 0x908797a587a57095)) = box27516_12_gram47_run32 := by decide +kernel

private theorem box27516_12_gram47_run : box27516_12_gram46_left.bind (run row27516Orientation.signs 36 0x908797a587a57095a985a9758593706253417590764075a887a560949654859370627691549180918741534140317590549071907194609481937062769154914391509190317190) = box27516_12_gram47_run32 :=
  run_from_eq row27516Orientation.signs 32 4 0x908797a587a57095a985a9758593706253417590764075a887a560949654859370627691549180918741534140317590549071907194609481937062769154914391509190317190 box27516_12_gram47_run0_eq (box27516_12_gram47_run32_eq)

def box27516_12_gram47 : Tree 12 := .close 36 0x908797a587a57095a985a9758593706253417590764075a887a560949654859370627691549180918741534140317590549071907194609481937062769154914391509190317190
private theorem box27516_12_gram47_checked : box27516_12_gram47.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box27516_12_gram47_run (by decide +kernel)

private def box27516_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram46_right.bind (run row27516Orientation.signs 32 0x1093906196316321602121306120321032616031216063106391634160212160612060949641602121606120609496416021216061206094403196b143919031))).map Grid.toRows)
private def box27516_12_gram48_run0 : Option (Grid 12) := box27516_12_gram48_run0Rows.map Grid.ofRows
private theorem box27516_12_gram48_run0_eq : (box27516_12_gram46_right.bind (run row27516Orientation.signs 32 0x1093906196316321602121306120321032616031216063106391634160212160612060949641602121606120609496416021216061206094403196b143919031)) = box27516_12_gram48_run0 := by decide +kernel

private theorem box27516_12_gram48_run : box27516_12_gram46_right.bind (run row27516Orientation.signs 32 0x1093906196316321602121306120321032616031216063106391634160212160612060949641602121606120609496416021216061206094403196b143919031) = box27516_12_gram48_run0 :=
  box27516_12_gram48_run0_eq

def box27516_12_gram48 : Tree 12 := .close 32 0x1093906196316321602121306120321032616031216063106391634160212160612060949641602121606120609496416021216061206094403196b143919031
private theorem box27516_12_gram48_checked : box27516_12_gram48.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box27516_12_gram48_run (by decide +kernel)

def box27516_12_gram46 : Tree 12 := .split 0 0x0 1 9 (110910915256546) box27516_12_gram47 box27516_12_gram48
private theorem box27516_12_gram46_checked : box27516_12_gram46.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box27516_12_gram46_run box27516_12_gram46_left_eq box27516_12_gram46_right_eq box27516_12_gram47_checked box27516_12_gram48_checked

private def box27516_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram45_right.bind (run row27516Orientation.signs 32 0x96b5618465b386b16350b89565b3854153416350546150616094618465b3706286b163507640b895b39596b4609465b386919681506185415341635086b9b495659463946094965486b163b154916051549085b9b895b19585935091))).map Grid.toRows)
private def box27516_12_gram49_run0 : Option (Grid 12) := box27516_12_gram49_run0Rows.map Grid.ofRows
private theorem box27516_12_gram49_run0_eq : (box27516_12_gram45_right.bind (run row27516Orientation.signs 32 0x96b5618465b386b16350b89565b3854153416350546150616094618465b3706286b163507640b895b39596b4609465b386919681506185415341635086b9b495659463946094965486b163b154916051549085b9b895b19585935091)) = box27516_12_gram49_run0 := by decide +kernel

private def box27516_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram49_run0.bind (run row27516Orientation.signs 14 0x96b5618465b386b16350b89565b38541534163505461506160946184))).map Grid.toRows)
private def box27516_12_gram49_run32 : Option (Grid 12) := box27516_12_gram49_run32Rows.map Grid.ofRows
private theorem box27516_12_gram49_run32_eq : (box27516_12_gram49_run0.bind (run row27516Orientation.signs 14 0x96b5618465b386b16350b89565b38541534163505461506160946184)) = box27516_12_gram49_run32 := by decide +kernel

private theorem box27516_12_gram49_run : box27516_12_gram45_right.bind (run row27516Orientation.signs 46 0x96b5618465b386b16350b89565b3854153416350546150616094618465b3706286b163507640b895b39596b4609465b386919681506185415341635086b9b495659463946094965486b163b154916051549085b9b895b19585935091) = box27516_12_gram49_run32 :=
  run_from_eq row27516Orientation.signs 32 14 0x96b5618465b386b16350b89565b3854153416350546150616094618465b3706286b163507640b895b39596b4609465b386919681506185415341635086b9b495659463946094965486b163b154916051549085b9b895b19585935091 box27516_12_gram49_run0_eq (box27516_12_gram49_run32_eq)

private def box27516_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram49_run32 0 0 1 9 (110910915256546) false).map Grid.toRows)
private def box27516_12_gram49_left : Option (Grid 12) := box27516_12_gram49_leftRows.map Grid.ofRows
private theorem box27516_12_gram49_left_eq : splitChild? row27516Orientation.signs box27516_12_gram49_run32 0 0 1 9 (110910915256546) false = box27516_12_gram49_left := by decide +kernel

private def box27516_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_12_gram49_run32 0 0 1 9 (110910915256546) true).map Grid.toRows)
private def box27516_12_gram49_right : Option (Grid 12) := box27516_12_gram49_rightRows.map Grid.ofRows
private theorem box27516_12_gram49_right_eq : splitChild? row27516Orientation.signs box27516_12_gram49_run32 0 0 1 9 (110910915256546) true = box27516_12_gram49_right := by decide +kernel

private def box27516_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram49_left.bind (run row27516Orientation.signs 7 0x8654859386916591549153919651))).map Grid.toRows)
private def box27516_12_gram50_run0 : Option (Grid 12) := box27516_12_gram50_run0Rows.map Grid.ofRows
private theorem box27516_12_gram50_run0_eq : (box27516_12_gram49_left.bind (run row27516Orientation.signs 7 0x8654859386916591549153919651)) = box27516_12_gram50_run0 := by decide +kernel

private theorem box27516_12_gram50_run : box27516_12_gram49_left.bind (run row27516Orientation.signs 7 0x8654859386916591549153919651) = box27516_12_gram50_run0 :=
  box27516_12_gram50_run0_eq

def box27516_12_gram50 : Tree 12 := .close 7 0x8654859386916591549153919651
private theorem box27516_12_gram50_checked : box27516_12_gram50.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box27516_12_gram50_run (by decide +kernel)

private def box27516_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_12_gram49_right.bind (run row27516Orientation.signs 17 0x80a7a09787a5a095a985859370625061534187907590764060945491439180919031))).map Grid.toRows)
private def box27516_12_gram51_run0 : Option (Grid 12) := box27516_12_gram51_run0Rows.map Grid.ofRows
private theorem box27516_12_gram51_run0_eq : (box27516_12_gram49_right.bind (run row27516Orientation.signs 17 0x80a7a09787a5a095a985859370625061534187907590764060945491439180919031)) = box27516_12_gram51_run0 := by decide +kernel

private theorem box27516_12_gram51_run : box27516_12_gram49_right.bind (run row27516Orientation.signs 17 0x80a7a09787a5a095a985859370625061534187907590764060945491439180919031) = box27516_12_gram51_run0 :=
  box27516_12_gram51_run0_eq

def box27516_12_gram51 : Tree 12 := .close 17 0x80a7a09787a5a095a985859370625061534187907590764060945491439180919031
private theorem box27516_12_gram51_checked : box27516_12_gram51.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box27516_12_gram51_run (by decide +kernel)

def box27516_12_gram49 : Tree 12 := .split 46 0x96b5618465b386b16350b89565b3854153416350546150616094618465b3706286b163507640b895b39596b4609465b386919681506185415341635086b9b495659463946094965486b163b154916051549085b9b895b19585935091 1 9 (110910915256546) box27516_12_gram50 box27516_12_gram51
private theorem box27516_12_gram49_checked : box27516_12_gram49.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram45_right = true :=
  Tree.checkToFrom_split_eq box27516_12_gram49_run box27516_12_gram49_left_eq box27516_12_gram49_right_eq box27516_12_gram50_checked box27516_12_gram51_checked

def box27516_12_gram45 : Tree 12 := .split 7 0x403160948193a08396b143919031 5 9 (-46133701970677) box27516_12_gram46 box27516_12_gram49
private theorem box27516_12_gram45_checked : box27516_12_gram45.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram43_right = true :=
  Tree.checkToFrom_split_eq box27516_12_gram45_run box27516_12_gram45_left_eq box27516_12_gram45_right_eq box27516_12_gram46_checked box27516_12_gram49_checked

def box27516_12_gram43 : Tree 12 := .split 0 0x0 1 9 (92357034943677) box27516_12_gram44 box27516_12_gram45
private theorem box27516_12_gram43_checked : box27516_12_gram43.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box27516_12_gram43_run box27516_12_gram43_left_eq box27516_12_gram43_right_eq box27516_12_gram44_checked box27516_12_gram45_checked

def box27516_12_gram15 : Tree 12 := .split 1 0x7194 5 9 (-65679242456895) box27516_12_gram16 box27516_12_gram43
theorem box27516_12_gram15_checked : box27516_12_gram15.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box27516_12_gram15_run box27516_12_gram15_left_eq box27516_12_gram15_right_eq box27516_12_gram16_checked box27516_12_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
