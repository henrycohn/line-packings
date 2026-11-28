module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box13.Bounds

/-! # Gram checks for row 12077 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_13_gram21_run : box12077_13_gram20_left.bind (run row12077Orientation.signs 0 0x0) = box12077_13_gram20_left :=
  run_from_zero row12077Orientation.signs 0 box12077_13_gram20_left

private def box12077_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram20_left 0 0 10 11 (-186300274118918) false).map Grid.toRows)
private def box12077_13_gram21_left : Option (Grid 12) := box12077_13_gram21_leftRows.map Grid.ofRows
private theorem box12077_13_gram21_left_eq : splitChild? row12077Orientation.signs box12077_13_gram20_left 0 0 10 11 (-186300274118918) false = box12077_13_gram21_left := by decide +kernel

private def box12077_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram20_left 0 0 10 11 (-186300274118918) true).map Grid.toRows)
private def box12077_13_gram21_right : Option (Grid 12) := box12077_13_gram21_rightRows.map Grid.ofRows
private theorem box12077_13_gram21_right_eq : splitChild? row12077Orientation.signs box12077_13_gram20_left 0 0 10 11 (-186300274118918) true = box12077_13_gram21_right := by decide +kernel

private def box12077_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram21_left.bind (run row12077Orientation.signs 2 0x84a6a6b8))).map Grid.toRows)
private def box12077_13_gram22_run0 : Option (Grid 12) := box12077_13_gram22_run0Rows.map Grid.ofRows
private theorem box12077_13_gram22_run0_eq : (box12077_13_gram21_left.bind (run row12077Orientation.signs 2 0x84a6a6b8)) = box12077_13_gram22_run0 := by decide +kernel

private theorem box12077_13_gram22_run : box12077_13_gram21_left.bind (run row12077Orientation.signs 2 0x84a6a6b8) = box12077_13_gram22_run0 :=
  box12077_13_gram22_run0_eq

private def box12077_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram22_run0 0 0 8 10 (-93328210768595) false).map Grid.toRows)
private def box12077_13_gram22_left : Option (Grid 12) := box12077_13_gram22_leftRows.map Grid.ofRows
private theorem box12077_13_gram22_left_eq : splitChild? row12077Orientation.signs box12077_13_gram22_run0 0 0 8 10 (-93328210768595) false = box12077_13_gram22_left := by decide +kernel

private def box12077_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram22_run0 0 0 8 10 (-93328210768595) true).map Grid.toRows)
private def box12077_13_gram22_right : Option (Grid 12) := box12077_13_gram22_rightRows.map Grid.ofRows
private theorem box12077_13_gram22_right_eq : splitChild? row12077Orientation.signs box12077_13_gram22_run0 0 0 8 10 (-93328210768595) true = box12077_13_gram22_right := by decide +kernel

private def box12077_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram22_left.bind (run row12077Orientation.signs 5 0xa68484b9a3b8b4a8a285))).map Grid.toRows)
private def box12077_13_gram23_run0 : Option (Grid 12) := box12077_13_gram23_run0Rows.map Grid.ofRows
private theorem box12077_13_gram23_run0_eq : (box12077_13_gram22_left.bind (run row12077Orientation.signs 5 0xa68484b9a3b8b4a8a285)) = box12077_13_gram23_run0 := by decide +kernel

private theorem box12077_13_gram23_run : box12077_13_gram22_left.bind (run row12077Orientation.signs 5 0xa68484b9a3b8b4a8a285) = box12077_13_gram23_run0 :=
  box12077_13_gram23_run0_eq

private def box12077_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram23_run0 0 0 10 11 (-197630129977246) false).map Grid.toRows)
private def box12077_13_gram23_left : Option (Grid 12) := box12077_13_gram23_leftRows.map Grid.ofRows
private theorem box12077_13_gram23_left_eq : splitChild? row12077Orientation.signs box12077_13_gram23_run0 0 0 10 11 (-197630129977246) false = box12077_13_gram23_left := by decide +kernel

private def box12077_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram23_run0 0 0 10 11 (-197630129977246) true).map Grid.toRows)
private def box12077_13_gram23_right : Option (Grid 12) := box12077_13_gram23_rightRows.map Grid.ofRows
private theorem box12077_13_gram23_right_eq : splitChild? row12077Orientation.signs box12077_13_gram23_run0 0 0 10 11 (-197630129977246) true = box12077_13_gram23_right := by decide +kernel

private def box12077_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram23_left.bind (run row12077Orientation.signs 32 0x936464a3a6434361a6b961a96198a9b7a3b7a1b7b1a791a6b19471946174a16476b391836183b1738163613097ba76a993b86398a9b7b3a76084819360324031326097ba93b8a9b7a3b7b3a793b643a66084403197ba63b8a9b7a3b7b3a743a674ba84b9a9b8a6b8a3b8b4a8a3b7b3a7))).map Grid.toRows)
private def box12077_13_gram24_run0 : Option (Grid 12) := box12077_13_gram24_run0Rows.map Grid.ofRows
private theorem box12077_13_gram24_run0_eq : (box12077_13_gram23_left.bind (run row12077Orientation.signs 32 0x936464a3a6434361a6b961a96198a9b7a3b7a1b7b1a791a6b19471946174a16476b391836183b1738163613097ba76a993b86398a9b7b3a76084819360324031326097ba93b8a9b7a3b7b3a793b643a66084403197ba63b8a9b7a3b7b3a743a674ba84b9a9b8a6b8a3b8b4a8a3b7b3a7)) = box12077_13_gram24_run0 := by decide +kernel

private def box12077_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram24_run0.bind (run row12077Orientation.signs 24 0x936464a3a6434361a6b961a96198a9b7a3b7a1b7b1a791a6b19471946174a16476b391836183b1738163613097ba76a9))).map Grid.toRows)
private def box12077_13_gram24_run32 : Option (Grid 12) := box12077_13_gram24_run32Rows.map Grid.ofRows
private theorem box12077_13_gram24_run32_eq : (box12077_13_gram24_run0.bind (run row12077Orientation.signs 24 0x936464a3a6434361a6b961a96198a9b7a3b7a1b7b1a791a6b19471946174a16476b391836183b1738163613097ba76a9)) = box12077_13_gram24_run32 := by decide +kernel

private theorem box12077_13_gram24_run : box12077_13_gram23_left.bind (run row12077Orientation.signs 56 0x936464a3a6434361a6b961a96198a9b7a3b7a1b7b1a791a6b19471946174a16476b391836183b1738163613097ba76a993b86398a9b7b3a76084819360324031326097ba93b8a9b7a3b7b3a793b643a66084403197ba63b8a9b7a3b7b3a743a674ba84b9a9b8a6b8a3b8b4a8a3b7b3a7) = box12077_13_gram24_run32 :=
  run_from_eq row12077Orientation.signs 32 24 0x936464a3a6434361a6b961a96198a9b7a3b7a1b7b1a791a6b19471946174a16476b391836183b1738163613097ba76a993b86398a9b7b3a76084819360324031326097ba93b8a9b7a3b7b3a793b643a66084403197ba63b8a9b7a3b7b3a743a674ba84b9a9b8a6b8a3b8b4a8a3b7b3a7 box12077_13_gram24_run0_eq (box12077_13_gram24_run32_eq)

def box12077_13_gram24 : Tree 12 := .close 56 0x936464a3a6434361a6b961a96198a9b7a3b7a1b7b1a791a6b19471946174a16476b391836183b1738163613097ba76a993b86398a9b7b3a76084819360324031326097ba93b8a9b7a3b7b3a793b643a66084403197ba63b8a9b7a3b7b3a743a674ba84b9a9b8a6b8a3b8b4a8a3b7b3a7
private theorem box12077_13_gram24_checked : box12077_13_gram24.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram24_run (by decide +kernel)

private def box12077_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram23_right.bind (run row12077Orientation.signs 12 0xa3b7b3a7a6b863b8a3b7b3a774baa6b9a9b8a9b7a3b7b3a7))).map Grid.toRows)
private def box12077_13_gram25_run0 : Option (Grid 12) := box12077_13_gram25_run0Rows.map Grid.ofRows
private theorem box12077_13_gram25_run0_eq : (box12077_13_gram23_right.bind (run row12077Orientation.signs 12 0xa3b7b3a7a6b863b8a3b7b3a774baa6b9a9b8a9b7a3b7b3a7)) = box12077_13_gram25_run0 := by decide +kernel

private theorem box12077_13_gram25_run : box12077_13_gram23_right.bind (run row12077Orientation.signs 12 0xa3b7b3a7a6b863b8a3b7b3a774baa6b9a9b8a9b7a3b7b3a7) = box12077_13_gram25_run0 :=
  box12077_13_gram25_run0_eq

private def box12077_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram25_run0 0 0 8 10 (-104269197212973) false).map Grid.toRows)
private def box12077_13_gram25_left : Option (Grid 12) := box12077_13_gram25_leftRows.map Grid.ofRows
private theorem box12077_13_gram25_left_eq : splitChild? row12077Orientation.signs box12077_13_gram25_run0 0 0 8 10 (-104269197212973) false = box12077_13_gram25_left := by decide +kernel

private def box12077_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram25_run0 0 0 8 10 (-104269197212973) true).map Grid.toRows)
private def box12077_13_gram25_right : Option (Grid 12) := box12077_13_gram25_rightRows.map Grid.ofRows
private theorem box12077_13_gram25_right_eq : splitChild? row12077Orientation.signs box12077_13_gram25_run0 0 0 8 10 (-104269197212973) true = box12077_13_gram25_right := by decide +kernel

private def box12077_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram25_left.bind (run row12077Orientation.signs 32 0x841081b9b1a791a7a19791a47194a1644063913260324361403161302130321021a963986198a1b7b1a743a6a285b194a194719481939183b17393b863b8a3b7b3a793a6817397ba87bab4a9a9b8a6b8a3b8))).map Grid.toRows)
private def box12077_13_gram26_run0 : Option (Grid 12) := box12077_13_gram26_run0Rows.map Grid.ofRows
private theorem box12077_13_gram26_run0_eq : (box12077_13_gram25_left.bind (run row12077Orientation.signs 32 0x841081b9b1a791a7a19791a47194a1644063913260324361403161302130321021a963986198a1b7b1a743a6a285b194a194719481939183b17393b863b8a3b7b3a793a6817397ba87bab4a9a9b8a6b8a3b8)) = box12077_13_gram26_run0 := by decide +kernel

private def box12077_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram26_run0.bind (run row12077Orientation.signs 9 0x841081b9b1a791a7a19791a47194a1644063))).map Grid.toRows)
private def box12077_13_gram26_run32 : Option (Grid 12) := box12077_13_gram26_run32Rows.map Grid.ofRows
private theorem box12077_13_gram26_run32_eq : (box12077_13_gram26_run0.bind (run row12077Orientation.signs 9 0x841081b9b1a791a7a19791a47194a1644063)) = box12077_13_gram26_run32 := by decide +kernel

private theorem box12077_13_gram26_run : box12077_13_gram25_left.bind (run row12077Orientation.signs 41 0x841081b9b1a791a7a19791a47194a1644063913260324361403161302130321021a963986198a1b7b1a743a6a285b194a194719481939183b17393b863b8a3b7b3a793a6817397ba87bab4a9a9b8a6b8a3b8) = box12077_13_gram26_run32 :=
  run_from_eq row12077Orientation.signs 32 9 0x841081b9b1a791a7a19791a47194a1644063913260324361403161302130321021a963986198a1b7b1a743a6a285b194a194719481939183b17393b863b8a3b7b3a793a6817397ba87bab4a9a9b8a6b8a3b8 box12077_13_gram26_run0_eq (box12077_13_gram26_run32_eq)

def box12077_13_gram26 : Tree 12 := .close 41 0x841081b9b1a791a7a19791a47194a1644063913260324361403161302130321021a963986198a1b7b1a743a6a285b194a194719481939183b17393b863b8a3b7b3a793a6817397ba87bab4a9a9b8a6b8a3b8
private theorem box12077_13_gram26_checked : box12077_13_gram26.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram26_run (by decide +kernel)

private def box12077_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram25_right.bind (run row12077Orientation.signs 32 0x632163a02150a63051302130321061b951b921a9a3b863b853b891b8a1b7b3a7b1a781a7a197a387a08791a6a285b194a19471946174a364a06474838073874381437043604350629132603240316130213051204310321070a860a86398219740a692868295729582657194a06491726032403121304320321095b865b893b8b5a8a0b72197a08793a643a6b5867295b08470646032403176b863b875a865a8a38743a6428665a397ba87ba74ba84b964b9b4a9a9b8a6b853a882a6a085))).map Grid.toRows)
private def box12077_13_gram27_run0 : Option (Grid 12) := box12077_13_gram27_run0Rows.map Grid.ofRows
private theorem box12077_13_gram27_run0_eq : (box12077_13_gram25_right.bind (run row12077Orientation.signs 32 0x632163a02150a63051302130321061b951b921a9a3b863b853b891b8a1b7b3a7b1a781a7a197a387a08791a6a285b194a19471946174a364a06474838073874381437043604350629132603240316130213051204310321070a860a86398219740a692868295729582657194a06491726032403121304320321095b865b893b8b5a8a0b72197a08793a643a6b5867295b08470646032403176b863b875a865a8a38743a6428665a397ba87ba74ba84b964b9b4a9a9b8a6b853a882a6a085)) = box12077_13_gram27_run0 := by decide +kernel

private def box12077_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram27_run0.bind (run row12077Orientation.signs 32 0x632163a02150a63051302130321061b951b921a9a3b863b853b891b8a1b7b3a7b1a781a7a197a387a08791a6a285b194a19471946174a364a06474838073874381437043604350629132603240316130213051204310321070a860a86398219740a692868295729582657194a06491726032403121304320321095b865b8))).map Grid.toRows)
private def box12077_13_gram27_run32 : Option (Grid 12) := box12077_13_gram27_run32Rows.map Grid.ofRows
private theorem box12077_13_gram27_run32_eq : (box12077_13_gram27_run0.bind (run row12077Orientation.signs 32 0x632163a02150a63051302130321061b951b921a9a3b863b853b891b8a1b7b3a7b1a781a7a197a387a08791a6a285b194a19471946174a364a06474838073874381437043604350629132603240316130213051204310321070a860a86398219740a692868295729582657194a06491726032403121304320321095b865b8)) = box12077_13_gram27_run32 := by decide +kernel

private def box12077_13_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram27_run32.bind (run row12077Orientation.signs 31 0x632163a02150a63051302130321061b951b921a9a3b863b853b891b8a1b7b3a7b1a781a7a197a387a08791a6a285b194a19471946174a364a06474838073))).map Grid.toRows)
private def box12077_13_gram27_run64 : Option (Grid 12) := box12077_13_gram27_run64Rows.map Grid.ofRows
private theorem box12077_13_gram27_run64_eq : (box12077_13_gram27_run32.bind (run row12077Orientation.signs 31 0x632163a02150a63051302130321061b951b921a9a3b863b853b891b8a1b7b3a7b1a781a7a197a387a08791a6a285b194a19471946174a364a06474838073)) = box12077_13_gram27_run64 := by decide +kernel

private theorem box12077_13_gram27_run : box12077_13_gram25_right.bind (run row12077Orientation.signs 95 0x632163a02150a63051302130321061b951b921a9a3b863b853b891b8a1b7b3a7b1a781a7a197a387a08791a6a285b194a19471946174a364a06474838073874381437043604350629132603240316130213051204310321070a860a86398219740a692868295729582657194a06491726032403121304320321095b865b893b8b5a8a0b72197a08793a643a6b5867295b08470646032403176b863b875a865a8a38743a6428665a397ba87ba74ba84b964b9b4a9a9b8a6b853a882a6a085) = box12077_13_gram27_run64 :=
  run_from_eq row12077Orientation.signs 32 63 0x632163a02150a63051302130321061b951b921a9a3b863b853b891b8a1b7b3a7b1a781a7a197a387a08791a6a285b194a19471946174a364a06474838073874381437043604350629132603240316130213051204310321070a860a86398219740a692868295729582657194a06491726032403121304320321095b865b893b8b5a8a0b72197a08793a643a6b5867295b08470646032403176b863b875a865a8a38743a6428665a397ba87ba74ba84b964b9b4a9a9b8a6b853a882a6a085 box12077_13_gram27_run0_eq (run_from_eq row12077Orientation.signs 32 31 0x632163a02150a63051302130321061b951b921a9a3b863b853b891b8a1b7b3a7b1a781a7a197a387a08791a6a285b194a19471946174a364a06474838073874381437043604350629132603240316130213051204310321070a860a86398219740a692868295729582657194a06491726032403121304320321095b865b8 box12077_13_gram27_run32_eq (box12077_13_gram27_run64_eq))

def box12077_13_gram27 : Tree 12 := .close 95 0x632163a02150a63051302130321061b951b921a9a3b863b853b891b8a1b7b3a7b1a781a7a197a387a08791a6a285b194a19471946174a364a06474838073874381437043604350629132603240316130213051204310321070a860a86398219740a692868295729582657194a06491726032403121304320321095b865b893b8b5a8a0b72197a08793a643a6b5867295b08470646032403176b863b875a865a8a38743a6428665a397ba87ba74ba84b964b9b4a9a9b8a6b853a882a6a085
private theorem box12077_13_gram27_checked : box12077_13_gram27.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram27_run (by decide +kernel)

def box12077_13_gram25 : Tree 12 := .split 12 0xa3b7b3a7a6b863b8a3b7b3a774baa6b9a9b8a9b7a3b7b3a7 8 10 (-104269197212973) box12077_13_gram26 box12077_13_gram27
private theorem box12077_13_gram25_checked : box12077_13_gram25.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram25_run box12077_13_gram25_left_eq box12077_13_gram25_right_eq box12077_13_gram26_checked box12077_13_gram27_checked

def box12077_13_gram23 : Tree 12 := .split 5 0xa68484b9a3b8b4a8a285 10 11 (-197630129977246) box12077_13_gram24 box12077_13_gram25
private theorem box12077_13_gram23_checked : box12077_13_gram23.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram23_run box12077_13_gram23_left_eq box12077_13_gram23_right_eq box12077_13_gram24_checked box12077_13_gram25_checked

private def box12077_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram22_right.bind (run row12077Orientation.signs 3 0x97b887baa085))).map Grid.toRows)
private def box12077_13_gram28_run0 : Option (Grid 12) := box12077_13_gram28_run0Rows.map Grid.ofRows
private theorem box12077_13_gram28_run0_eq : (box12077_13_gram22_right.bind (run row12077Orientation.signs 3 0x97b887baa085)) = box12077_13_gram28_run0 := by decide +kernel

private theorem box12077_13_gram28_run : box12077_13_gram22_right.bind (run row12077Orientation.signs 3 0x97b887baa085) = box12077_13_gram28_run0 :=
  box12077_13_gram28_run0_eq

private def box12077_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram28_run0 0 0 10 11 (-197630129977246) false).map Grid.toRows)
private def box12077_13_gram28_left : Option (Grid 12) := box12077_13_gram28_leftRows.map Grid.ofRows
private theorem box12077_13_gram28_left_eq : splitChild? row12077Orientation.signs box12077_13_gram28_run0 0 0 10 11 (-197630129977246) false = box12077_13_gram28_left := by decide +kernel

private def box12077_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram28_run0 0 0 10 11 (-197630129977246) true).map Grid.toRows)
private def box12077_13_gram28_right : Option (Grid 12) := box12077_13_gram28_rightRows.map Grid.ofRows
private theorem box12077_13_gram28_right_eq : splitChild? row12077Orientation.signs box12077_13_gram28_run0 0 0 10 11 (-197630129977246) true = box12077_13_gram28_right := by decide +kernel

private def box12077_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram28_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a9b7))).map Grid.toRows)
private def box12077_13_gram29_run0 : Option (Grid 12) := box12077_13_gram29_run0Rows.map Grid.ofRows
private theorem box12077_13_gram29_run0_eq : (box12077_13_gram28_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a9b7)) = box12077_13_gram29_run0 := by decide +kernel

private theorem box12077_13_gram29_run : box12077_13_gram28_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a9b7) = box12077_13_gram29_run0 :=
  box12077_13_gram29_run0_eq

private def box12077_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram29_run0 0 0 8 10 (-82387224324217) false).map Grid.toRows)
private def box12077_13_gram29_left : Option (Grid 12) := box12077_13_gram29_leftRows.map Grid.ofRows
private theorem box12077_13_gram29_left_eq : splitChild? row12077Orientation.signs box12077_13_gram29_run0 0 0 8 10 (-82387224324217) false = box12077_13_gram29_left := by decide +kernel

private def box12077_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram29_run0 0 0 8 10 (-82387224324217) true).map Grid.toRows)
private def box12077_13_gram29_right : Option (Grid 12) := box12077_13_gram29_rightRows.map Grid.ofRows
private theorem box12077_13_gram29_right_eq : splitChild? row12077Orientation.signs box12077_13_gram29_run0 0 0 8 10 (-82387224324217) true = box12077_13_gram29_right := by decide +kernel

private def box12077_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram29_left.bind (run row12077Orientation.signs 32 0x81b991b8b1a791a781a7b194a1947194918481747483b17381738743431040a66084a0644031432043a66032403163b8a0b8a3b7b3a7a08743a6b0847084403163b8a3b7b3a7a38743a6428697ba87ba74ba84b964b9b4a9a9b8a6b8a3b8))).map Grid.toRows)
private def box12077_13_gram30_run0 : Option (Grid 12) := box12077_13_gram30_run0Rows.map Grid.ofRows
private theorem box12077_13_gram30_run0_eq : (box12077_13_gram29_left.bind (run row12077Orientation.signs 32 0x81b991b8b1a791a781a7b194a1947194918481747483b17381738743431040a66084a0644031432043a66032403163b8a0b8a3b7b3a7a08743a6b0847084403163b8a3b7b3a7a38743a6428697ba87ba74ba84b964b9b4a9a9b8a6b8a3b8)) = box12077_13_gram30_run0 := by decide +kernel

private def box12077_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram30_run0.bind (run row12077Orientation.signs 15 0x81b991b8b1a791a781a7b194a1947194918481747483b173817387434310))).map Grid.toRows)
private def box12077_13_gram30_run32 : Option (Grid 12) := box12077_13_gram30_run32Rows.map Grid.ofRows
private theorem box12077_13_gram30_run32_eq : (box12077_13_gram30_run0.bind (run row12077Orientation.signs 15 0x81b991b8b1a791a781a7b194a1947194918481747483b173817387434310)) = box12077_13_gram30_run32 := by decide +kernel

private theorem box12077_13_gram30_run : box12077_13_gram29_left.bind (run row12077Orientation.signs 47 0x81b991b8b1a791a781a7b194a1947194918481747483b17381738743431040a66084a0644031432043a66032403163b8a0b8a3b7b3a7a08743a6b0847084403163b8a3b7b3a7a38743a6428697ba87ba74ba84b964b9b4a9a9b8a6b8a3b8) = box12077_13_gram30_run32 :=
  run_from_eq row12077Orientation.signs 32 15 0x81b991b8b1a791a781a7b194a1947194918481747483b17381738743431040a66084a0644031432043a66032403163b8a0b8a3b7b3a7a08743a6b0847084403163b8a3b7b3a7a38743a6428697ba87ba74ba84b964b9b4a9a9b8a6b8a3b8 box12077_13_gram30_run0_eq (box12077_13_gram30_run32_eq)

def box12077_13_gram30 : Tree 12 := .close 47 0x81b991b8b1a791a781a7b194a1947194918481747483b17381738743431040a66084a0644031432043a66032403163b8a0b8a3b7b3a7a08743a6b0847084403163b8a3b7b3a7a38743a6428697ba87ba74ba84b964b9b4a9a9b8a6b8a3b8
private theorem box12077_13_gram30_checked : box12077_13_gram30.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram30_run (by decide +kernel)

private def box12077_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram29_right.bind (run row12077Orientation.signs 10 0x312021979174729591a497ba74bab4a9a9b875a8))).map Grid.toRows)
private def box12077_13_gram31_run0 : Option (Grid 12) := box12077_13_gram31_run0Rows.map Grid.ofRows
private theorem box12077_13_gram31_run0_eq : (box12077_13_gram29_right.bind (run row12077Orientation.signs 10 0x312021979174729591a497ba74bab4a9a9b875a8)) = box12077_13_gram31_run0 := by decide +kernel

private theorem box12077_13_gram31_run : box12077_13_gram29_right.bind (run row12077Orientation.signs 10 0x312021979174729591a497ba74bab4a9a9b875a8) = box12077_13_gram31_run0 :=
  box12077_13_gram31_run0_eq

def box12077_13_gram31 : Tree 12 := .close 10 0x312021979174729591a497ba74bab4a9a9b875a8
private theorem box12077_13_gram31_checked : box12077_13_gram31.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram31_run (by decide +kernel)

def box12077_13_gram29 : Tree 12 := .split 3 0xa6b9a9b8a9b7 8 10 (-82387224324217) box12077_13_gram30 box12077_13_gram31
private theorem box12077_13_gram29_checked : box12077_13_gram29.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram29_run box12077_13_gram29_left_eq box12077_13_gram29_right_eq box12077_13_gram30_checked box12077_13_gram31_checked

private def box12077_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram28_right.bind (run row12077Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12077_13_gram32_run0 : Option (Grid 12) := box12077_13_gram32_run0Rows.map Grid.ofRows
private theorem box12077_13_gram32_run0_eq : (box12077_13_gram28_right.bind (run row12077Orientation.signs 1 0x87ba)) = box12077_13_gram32_run0 := by decide +kernel

private theorem box12077_13_gram32_run : box12077_13_gram28_right.bind (run row12077Orientation.signs 1 0x87ba) = box12077_13_gram32_run0 :=
  box12077_13_gram32_run0_eq

private def box12077_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram32_run0 0 0 8 10 (-82387224324217) false).map Grid.toRows)
private def box12077_13_gram32_left : Option (Grid 12) := box12077_13_gram32_leftRows.map Grid.ofRows
private theorem box12077_13_gram32_left_eq : splitChild? row12077Orientation.signs box12077_13_gram32_run0 0 0 8 10 (-82387224324217) false = box12077_13_gram32_left := by decide +kernel

private def box12077_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram32_run0 0 0 8 10 (-82387224324217) true).map Grid.toRows)
private def box12077_13_gram32_right : Option (Grid 12) := box12077_13_gram32_rightRows.map Grid.ofRows
private theorem box12077_13_gram32_right_eq : splitChild? row12077Orientation.signs box12077_13_gram32_run0 0 0 8 10 (-82387224324217) true = box12077_13_gram32_right := by decide +kernel

private def box12077_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram32_left.bind (run row12077Orientation.signs 29 0x873181b991b8b1a791a781a7b197b194a1947194917221303210219792b6b286b2958295729595b8b5a875a8b5a797ba87ba74bab4a9a9b875a8))).map Grid.toRows)
private def box12077_13_gram33_run0 : Option (Grid 12) := box12077_13_gram33_run0Rows.map Grid.ofRows
private theorem box12077_13_gram33_run0_eq : (box12077_13_gram32_left.bind (run row12077Orientation.signs 29 0x873181b991b8b1a791a781a7b197b194a1947194917221303210219792b6b286b2958295729595b8b5a875a8b5a797ba87ba74bab4a9a9b875a8)) = box12077_13_gram33_run0 := by decide +kernel

private theorem box12077_13_gram33_run : box12077_13_gram32_left.bind (run row12077Orientation.signs 29 0x873181b991b8b1a791a781a7b197b194a1947194917221303210219792b6b286b2958295729595b8b5a875a8b5a797ba87ba74bab4a9a9b875a8) = box12077_13_gram33_run0 :=
  box12077_13_gram33_run0_eq

def box12077_13_gram33 : Tree 12 := .close 29 0x873181b991b8b1a791a781a7b197b194a1947194917221303210219792b6b286b2958295729595b8b5a875a8b5a797ba87ba74bab4a9a9b875a8
private theorem box12077_13_gram33_checked : box12077_13_gram33.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram33_run (by decide +kernel)

private def box12077_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram32_right.bind (run row12077Orientation.signs 14 0x21977295917495b8b5a875a8b5a791a497ba87ba74bab4a9a9b875a8))).map Grid.toRows)
private def box12077_13_gram34_run0 : Option (Grid 12) := box12077_13_gram34_run0Rows.map Grid.ofRows
private theorem box12077_13_gram34_run0_eq : (box12077_13_gram32_right.bind (run row12077Orientation.signs 14 0x21977295917495b8b5a875a8b5a791a497ba87ba74bab4a9a9b875a8)) = box12077_13_gram34_run0 := by decide +kernel

private theorem box12077_13_gram34_run : box12077_13_gram32_right.bind (run row12077Orientation.signs 14 0x21977295917495b8b5a875a8b5a791a497ba87ba74bab4a9a9b875a8) = box12077_13_gram34_run0 :=
  box12077_13_gram34_run0_eq

def box12077_13_gram34 : Tree 12 := .close 14 0x21977295917495b8b5a875a8b5a791a497ba87ba74bab4a9a9b875a8
private theorem box12077_13_gram34_checked : box12077_13_gram34.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram34_run (by decide +kernel)

def box12077_13_gram32 : Tree 12 := .split 1 0x87ba 8 10 (-82387224324217) box12077_13_gram33 box12077_13_gram34
private theorem box12077_13_gram32_checked : box12077_13_gram32.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram32_run box12077_13_gram32_left_eq box12077_13_gram32_right_eq box12077_13_gram33_checked box12077_13_gram34_checked

def box12077_13_gram28 : Tree 12 := .split 3 0x97b887baa085 10 11 (-197630129977246) box12077_13_gram29 box12077_13_gram32
private theorem box12077_13_gram28_checked : box12077_13_gram28.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram28_run box12077_13_gram28_left_eq box12077_13_gram28_right_eq box12077_13_gram29_checked box12077_13_gram32_checked

def box12077_13_gram22 : Tree 12 := .split 2 0x84a6a6b8 8 10 (-93328210768595) box12077_13_gram23 box12077_13_gram28
private theorem box12077_13_gram22_checked : box12077_13_gram22.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram22_run box12077_13_gram22_left_eq box12077_13_gram22_right_eq box12077_13_gram23_checked box12077_13_gram28_checked

private theorem box12077_13_gram35_run : box12077_13_gram21_right.bind (run row12077Orientation.signs 0 0x0) = box12077_13_gram21_right :=
  run_from_zero row12077Orientation.signs 0 box12077_13_gram21_right

private def box12077_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram21_right 0 0 8 10 (-93328210768595) false).map Grid.toRows)
private def box12077_13_gram35_left : Option (Grid 12) := box12077_13_gram35_leftRows.map Grid.ofRows
private theorem box12077_13_gram35_left_eq : splitChild? row12077Orientation.signs box12077_13_gram21_right 0 0 8 10 (-93328210768595) false = box12077_13_gram35_left := by decide +kernel

private def box12077_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram21_right 0 0 8 10 (-93328210768595) true).map Grid.toRows)
private def box12077_13_gram35_right : Option (Grid 12) := box12077_13_gram35_rightRows.map Grid.ofRows
private theorem box12077_13_gram35_right_eq : splitChild? row12077Orientation.signs box12077_13_gram21_right 0 0 8 10 (-93328210768595) true = box12077_13_gram35_right := by decide +kernel

private def box12077_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram35_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285))).map Grid.toRows)
private def box12077_13_gram36_run0 : Option (Grid 12) := box12077_13_gram36_run0Rows.map Grid.ofRows
private theorem box12077_13_gram36_run0_eq : (box12077_13_gram35_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285)) = box12077_13_gram36_run0 := by decide +kernel

private theorem box12077_13_gram36_run : box12077_13_gram35_left.bind (run row12077Orientation.signs 3 0xa6b9a9b8a285) = box12077_13_gram36_run0 :=
  box12077_13_gram36_run0_eq

private def box12077_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram36_run0 0 0 10 11 (-174970418260590) false).map Grid.toRows)
private def box12077_13_gram36_left : Option (Grid 12) := box12077_13_gram36_leftRows.map Grid.ofRows
private theorem box12077_13_gram36_left_eq : splitChild? row12077Orientation.signs box12077_13_gram36_run0 0 0 10 11 (-174970418260590) false = box12077_13_gram36_left := by decide +kernel

private def box12077_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram36_run0 0 0 10 11 (-174970418260590) true).map Grid.toRows)
private def box12077_13_gram36_right : Option (Grid 12) := box12077_13_gram36_rightRows.map Grid.ofRows
private theorem box12077_13_gram36_right_eq : splitChild? row12077Orientation.signs box12077_13_gram36_run0 0 0 10 11 (-174970418260590) true = box12077_13_gram36_right := by decide +kernel

private def box12077_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram36_left.bind (run row12077Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12077_13_gram37_run0 : Option (Grid 12) := box12077_13_gram37_run0Rows.map Grid.ofRows
private theorem box12077_13_gram37_run0_eq : (box12077_13_gram36_left.bind (run row12077Orientation.signs 1 0x87ba)) = box12077_13_gram37_run0 := by decide +kernel

private theorem box12077_13_gram37_run : box12077_13_gram36_left.bind (run row12077Orientation.signs 1 0x87ba) = box12077_13_gram37_run0 :=
  box12077_13_gram37_run0_eq

private def box12077_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram37_run0 0 0 8 10 (-104269197212973) false).map Grid.toRows)
private def box12077_13_gram37_left : Option (Grid 12) := box12077_13_gram37_leftRows.map Grid.ofRows
private theorem box12077_13_gram37_left_eq : splitChild? row12077Orientation.signs box12077_13_gram37_run0 0 0 8 10 (-104269197212973) false = box12077_13_gram37_left := by decide +kernel

private def box12077_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram37_run0 0 0 8 10 (-104269197212973) true).map Grid.toRows)
private def box12077_13_gram37_right : Option (Grid 12) := box12077_13_gram37_rightRows.map Grid.ofRows
private theorem box12077_13_gram37_right_eq : splitChild? row12077Orientation.signs box12077_13_gram37_run0 0 0 8 10 (-104269197212973) true = box12077_13_gram37_right := by decide +kernel

private def box12077_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram37_left.bind (run row12077Orientation.signs 32 0xb1a7b194a194917491322130321093b8219792b693a6b286b2958295729595b8b5a875a8b5a7b3a7a38782a6918497ba87ba74ba84b9b4a9a9b8a6b8a3b875a8))).map Grid.toRows)
private def box12077_13_gram38_run0 : Option (Grid 12) := box12077_13_gram38_run0Rows.map Grid.ofRows
private theorem box12077_13_gram38_run0_eq : (box12077_13_gram37_left.bind (run row12077Orientation.signs 32 0xb1a7b194a194917491322130321093b8219792b693a6b286b2958295729595b8b5a875a8b5a7b3a7a38782a6918497ba87ba74ba84b9b4a9a9b8a6b8a3b875a8)) = box12077_13_gram38_run0 := by decide +kernel

private theorem box12077_13_gram38_run : box12077_13_gram37_left.bind (run row12077Orientation.signs 32 0xb1a7b194a194917491322130321093b8219792b693a6b286b2958295729595b8b5a875a8b5a7b3a7a38782a6918497ba87ba74ba84b9b4a9a9b8a6b8a3b875a8) = box12077_13_gram38_run0 :=
  box12077_13_gram38_run0_eq

def box12077_13_gram38 : Tree 12 := .close 32 0xb1a7b194a194917491322130321093b8219792b693a6b286b2958295729595b8b5a875a8b5a7b3a7a38782a6918497ba87ba74ba84b9b4a9a9b8a6b8a3b875a8
private theorem box12077_13_gram38_checked : box12077_13_gram38.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram38_run (by decide +kernel)

private def box12077_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram37_right.bind (run row12077Orientation.signs 29 0xb1a7b194a1949174913221303210219792b693a6b286b29582957295917295b8b5a875a8b5a7a38782a6729597ba87ba74bab4a9a9b8a6b875a8))).map Grid.toRows)
private def box12077_13_gram39_run0 : Option (Grid 12) := box12077_13_gram39_run0Rows.map Grid.ofRows
private theorem box12077_13_gram39_run0_eq : (box12077_13_gram37_right.bind (run row12077Orientation.signs 29 0xb1a7b194a1949174913221303210219792b693a6b286b29582957295917295b8b5a875a8b5a7a38782a6729597ba87ba74bab4a9a9b8a6b875a8)) = box12077_13_gram39_run0 := by decide +kernel

private theorem box12077_13_gram39_run : box12077_13_gram37_right.bind (run row12077Orientation.signs 29 0xb1a7b194a1949174913221303210219792b693a6b286b29582957295917295b8b5a875a8b5a7a38782a6729597ba87ba74bab4a9a9b8a6b875a8) = box12077_13_gram39_run0 :=
  box12077_13_gram39_run0_eq

def box12077_13_gram39 : Tree 12 := .close 29 0xb1a7b194a1949174913221303210219792b693a6b286b29582957295917295b8b5a875a8b5a7a38782a6729597ba87ba74bab4a9a9b8a6b875a8
private theorem box12077_13_gram39_checked : box12077_13_gram39.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram39_run (by decide +kernel)

def box12077_13_gram37 : Tree 12 := .split 1 0x87ba 8 10 (-104269197212973) box12077_13_gram38 box12077_13_gram39
private theorem box12077_13_gram37_checked : box12077_13_gram37.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram37_run box12077_13_gram37_left_eq box12077_13_gram37_right_eq box12077_13_gram38_checked box12077_13_gram39_checked

private def box12077_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram36_right.bind (run row12077Orientation.signs 32 0x105351a25392a1925192a291a94193212130321091ba51b921a9a1b7b1a7b1a491a4a194719491baa1b7b1a7b194a194719491a2b132213032102197b1a6a194719491a261a22130321021977295a285a19491722130321072a9219792b682b6b2957295a28572a992b6b286b295829595b8b5a8b58665a8b3a774a6658275a882a6a3765183817397ba87ba74bab4a9a9b8a6b853a8a3b7))).map Grid.toRows)
private def box12077_13_gram40_run0 : Option (Grid 12) := box12077_13_gram40_run0Rows.map Grid.ofRows
private theorem box12077_13_gram40_run0_eq : (box12077_13_gram36_right.bind (run row12077Orientation.signs 32 0x105351a25392a1925192a291a94193212130321091ba51b921a9a1b7b1a7b1a491a4a194719491baa1b7b1a7b194a194719491a2b132213032102197b1a6a194719491a261a22130321021977295a285a19491722130321072a9219792b682b6b2957295a28572a992b6b286b295829595b8b5a8b58665a8b3a774a6658275a882a6a3765183817397ba87ba74bab4a9a9b8a6b853a8a3b7)) = box12077_13_gram40_run0 := by decide +kernel

private def box12077_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram40_run0.bind (run row12077Orientation.signs 32 0x105351a25392a1925192a291a94193212130321091ba51b921a9a1b7b1a7b1a491a4a194719491baa1b7b1a7b194a194719491a2b132213032102197b1a6a194719491a261a22130321021977295a285a194917221303210))).map Grid.toRows)
private def box12077_13_gram40_run32 : Option (Grid 12) := box12077_13_gram40_run32Rows.map Grid.ofRows
private theorem box12077_13_gram40_run32_eq : (box12077_13_gram40_run0.bind (run row12077Orientation.signs 32 0x105351a25392a1925192a291a94193212130321091ba51b921a9a1b7b1a7b1a491a4a194719491baa1b7b1a7b194a194719491a2b132213032102197b1a6a194719491a261a22130321021977295a285a194917221303210)) = box12077_13_gram40_run32 := by decide +kernel

private def box12077_13_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram40_run32.bind (run row12077Orientation.signs 12 0x105351a25392a1925192a291a94193212130321091ba51b9))).map Grid.toRows)
private def box12077_13_gram40_run64 : Option (Grid 12) := box12077_13_gram40_run64Rows.map Grid.ofRows
private theorem box12077_13_gram40_run64_eq : (box12077_13_gram40_run32.bind (run row12077Orientation.signs 12 0x105351a25392a1925192a291a94193212130321091ba51b9)) = box12077_13_gram40_run64 := by decide +kernel

private theorem box12077_13_gram40_run : box12077_13_gram36_right.bind (run row12077Orientation.signs 76 0x105351a25392a1925192a291a94193212130321091ba51b921a9a1b7b1a7b1a491a4a194719491baa1b7b1a7b194a194719491a2b132213032102197b1a6a194719491a261a22130321021977295a285a19491722130321072a9219792b682b6b2957295a28572a992b6b286b295829595b8b5a8b58665a8b3a774a6658275a882a6a3765183817397ba87ba74bab4a9a9b8a6b853a8a3b7) = box12077_13_gram40_run64 :=
  run_from_eq row12077Orientation.signs 32 44 0x105351a25392a1925192a291a94193212130321091ba51b921a9a1b7b1a7b1a491a4a194719491baa1b7b1a7b194a194719491a2b132213032102197b1a6a194719491a261a22130321021977295a285a19491722130321072a9219792b682b6b2957295a28572a992b6b286b295829595b8b5a8b58665a8b3a774a6658275a882a6a3765183817397ba87ba74bab4a9a9b8a6b853a8a3b7 box12077_13_gram40_run0_eq (run_from_eq row12077Orientation.signs 32 12 0x105351a25392a1925192a291a94193212130321091ba51b921a9a1b7b1a7b1a491a4a194719491baa1b7b1a7b194a194719491a2b132213032102197b1a6a194719491a261a22130321021977295a285a194917221303210 box12077_13_gram40_run32_eq (box12077_13_gram40_run64_eq))

def box12077_13_gram40 : Tree 12 := .close 76 0x105351a25392a1925192a291a94193212130321091ba51b921a9a1b7b1a7b1a491a4a194719491baa1b7b1a7b194a194719491a2b132213032102197b1a6a194719491a261a22130321021977295a285a19491722130321072a9219792b682b6b2957295a28572a992b6b286b295829595b8b5a8b58665a8b3a774a6658275a882a6a3765183817397ba87ba74bab4a9a9b8a6b853a8a3b7
private theorem box12077_13_gram40_checked : box12077_13_gram40.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram40_run (by decide +kernel)

def box12077_13_gram36 : Tree 12 := .split 3 0xa6b9a9b8a285 10 11 (-174970418260590) box12077_13_gram37 box12077_13_gram40
private theorem box12077_13_gram36_checked : box12077_13_gram36.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram36_run box12077_13_gram36_left_eq box12077_13_gram36_right_eq box12077_13_gram37_checked box12077_13_gram40_checked

private def box12077_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram35_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085))).map Grid.toRows)
private def box12077_13_gram41_run0 : Option (Grid 12) := box12077_13_gram41_run0Rows.map Grid.ofRows
private theorem box12077_13_gram41_run0_eq : (box12077_13_gram35_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085)) = box12077_13_gram41_run0 := by decide +kernel

private theorem box12077_13_gram41_run : box12077_13_gram35_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a085) = box12077_13_gram41_run0 :=
  box12077_13_gram41_run0_eq

private def box12077_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram41_run0 0 0 10 11 (-174970418260590) false).map Grid.toRows)
private def box12077_13_gram41_left : Option (Grid 12) := box12077_13_gram41_leftRows.map Grid.ofRows
private theorem box12077_13_gram41_left_eq : splitChild? row12077Orientation.signs box12077_13_gram41_run0 0 0 10 11 (-174970418260590) false = box12077_13_gram41_left := by decide +kernel

private def box12077_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram41_run0 0 0 10 11 (-174970418260590) true).map Grid.toRows)
private def box12077_13_gram41_right : Option (Grid 12) := box12077_13_gram41_rightRows.map Grid.ofRows
private theorem box12077_13_gram41_right_eq : splitChild? row12077Orientation.signs box12077_13_gram41_run0 0 0 10 11 (-174970418260590) true = box12077_13_gram41_right := by decide +kernel

private def box12077_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram41_left.bind (run row12077Orientation.signs 3 0xb5a775a887ba))).map Grid.toRows)
private def box12077_13_gram42_run0 : Option (Grid 12) := box12077_13_gram42_run0Rows.map Grid.ofRows
private theorem box12077_13_gram42_run0_eq : (box12077_13_gram41_left.bind (run row12077Orientation.signs 3 0xb5a775a887ba)) = box12077_13_gram42_run0 := by decide +kernel

private theorem box12077_13_gram42_run : box12077_13_gram41_left.bind (run row12077Orientation.signs 3 0xb5a775a887ba) = box12077_13_gram42_run0 :=
  box12077_13_gram42_run0_eq

private def box12077_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram42_run0 0 0 8 10 (-82387224324217) false).map Grid.toRows)
private def box12077_13_gram42_left : Option (Grid 12) := box12077_13_gram42_leftRows.map Grid.ofRows
private theorem box12077_13_gram42_left_eq : splitChild? row12077Orientation.signs box12077_13_gram42_run0 0 0 8 10 (-82387224324217) false = box12077_13_gram42_left := by decide +kernel

private def box12077_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram42_run0 0 0 8 10 (-82387224324217) true).map Grid.toRows)
private def box12077_13_gram42_right : Option (Grid 12) := box12077_13_gram42_rightRows.map Grid.ofRows
private theorem box12077_13_gram42_right_eq : splitChild? row12077Orientation.signs box12077_13_gram42_run0 0 0 8 10 (-82387224324217) true = box12077_13_gram42_right := by decide +kernel

private def box12077_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram42_left.bind (run row12077Orientation.signs 32 0x643161a961b863a86198b1a791a781a7b19743a6a19471949172213032102197a38792b6b286b2957295826597ba87ba74ba65b964b9b4a9a9b8a6b895b8b5a875a8))).map Grid.toRows)
private def box12077_13_gram43_run0 : Option (Grid 12) := box12077_13_gram43_run0Rows.map Grid.ofRows
private theorem box12077_13_gram43_run0_eq : (box12077_13_gram42_left.bind (run row12077Orientation.signs 32 0x643161a961b863a86198b1a791a781a7b19743a6a19471949172213032102197a38792b6b286b2957295826597ba87ba74ba65b964b9b4a9a9b8a6b895b8b5a875a8)) = box12077_13_gram43_run0 := by decide +kernel

private def box12077_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram43_run0.bind (run row12077Orientation.signs 1 0x6431))).map Grid.toRows)
private def box12077_13_gram43_run32 : Option (Grid 12) := box12077_13_gram43_run32Rows.map Grid.ofRows
private theorem box12077_13_gram43_run32_eq : (box12077_13_gram43_run0.bind (run row12077Orientation.signs 1 0x6431)) = box12077_13_gram43_run32 := by decide +kernel

private theorem box12077_13_gram43_run : box12077_13_gram42_left.bind (run row12077Orientation.signs 33 0x643161a961b863a86198b1a791a781a7b19743a6a19471949172213032102197a38792b6b286b2957295826597ba87ba74ba65b964b9b4a9a9b8a6b895b8b5a875a8) = box12077_13_gram43_run32 :=
  run_from_eq row12077Orientation.signs 32 1 0x643161a961b863a86198b1a791a781a7b19743a6a19471949172213032102197a38792b6b286b2957295826597ba87ba74ba65b964b9b4a9a9b8a6b895b8b5a875a8 box12077_13_gram43_run0_eq (box12077_13_gram43_run32_eq)

def box12077_13_gram43 : Tree 12 := .close 33 0x643161a961b863a86198b1a791a781a7b19743a6a19471949172213032102197a38792b6b286b2957295826597ba87ba74ba65b964b9b4a9a9b8a6b895b8b5a875a8
private theorem box12077_13_gram43_checked : box12077_13_gram43.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram43_run (by decide +kernel)

private def box12077_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram42_right.bind (run row12077Orientation.signs 14 0x619491746174613076a863a8a38791a497ba87ba74bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_13_gram44_run0 : Option (Grid 12) := box12077_13_gram44_run0Rows.map Grid.ofRows
private theorem box12077_13_gram44_run0_eq : (box12077_13_gram42_right.bind (run row12077Orientation.signs 14 0x619491746174613076a863a8a38791a497ba87ba74bab4a9a9b8a6b8)) = box12077_13_gram44_run0 := by decide +kernel

private theorem box12077_13_gram44_run : box12077_13_gram42_right.bind (run row12077Orientation.signs 14 0x619491746174613076a863a8a38791a497ba87ba74bab4a9a9b8a6b8) = box12077_13_gram44_run0 :=
  box12077_13_gram44_run0_eq

def box12077_13_gram44 : Tree 12 := .close 14 0x619491746174613076a863a8a38791a497ba87ba74bab4a9a9b8a6b8
private theorem box12077_13_gram44_checked : box12077_13_gram44.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram44_run (by decide +kernel)

def box12077_13_gram42 : Tree 12 := .split 3 0xb5a775a887ba 8 10 (-82387224324217) box12077_13_gram43 box12077_13_gram44
private theorem box12077_13_gram42_checked : box12077_13_gram42.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram42_run box12077_13_gram42_left_eq box12077_13_gram42_right_eq box12077_13_gram43_checked box12077_13_gram44_checked

private def box12077_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram41_right.bind (run row12077Orientation.signs 32 0xa94191baa1b9b1a9b1a791a7a194719491a7b1a4a1947194b1739172723021307064603240313260432060a892b6b2957295a064403143204031432042b9a0b7b3a7a08792b643a6b286b29582958265b0847064403165b995b8b5a863a8b5a743a6a37676a875a863a8a387a37697ba87ba74ba84b964b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_13_gram45_run0 : Option (Grid 12) := box12077_13_gram45_run0Rows.map Grid.ofRows
private theorem box12077_13_gram45_run0_eq : (box12077_13_gram41_right.bind (run row12077Orientation.signs 32 0xa94191baa1b9b1a9b1a791a7a194719491a7b1a4a1947194b1739172723021307064603240313260432060a892b6b2957295a064403143204031432042b9a0b7b3a7a08792b643a6b286b29582958265b0847064403165b995b8b5a863a8b5a743a6a37676a875a863a8a387a37697ba87ba74ba84b964b9b4a9a9b8a6b8)) = box12077_13_gram45_run0 := by decide +kernel

private def box12077_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram45_run0.bind (run row12077Orientation.signs 31 0xa94191baa1b9b1a9b1a791a7a194719491a7b1a4a1947194b1739172723021307064603240313260432060a892b6b2957295a064403143204031432042b9))).map Grid.toRows)
private def box12077_13_gram45_run32 : Option (Grid 12) := box12077_13_gram45_run32Rows.map Grid.ofRows
private theorem box12077_13_gram45_run32_eq : (box12077_13_gram45_run0.bind (run row12077Orientation.signs 31 0xa94191baa1b9b1a9b1a791a7a194719491a7b1a4a1947194b1739172723021307064603240313260432060a892b6b2957295a064403143204031432042b9)) = box12077_13_gram45_run32 := by decide +kernel

private theorem box12077_13_gram45_run : box12077_13_gram41_right.bind (run row12077Orientation.signs 63 0xa94191baa1b9b1a9b1a791a7a194719491a7b1a4a1947194b1739172723021307064603240313260432060a892b6b2957295a064403143204031432042b9a0b7b3a7a08792b643a6b286b29582958265b0847064403165b995b8b5a863a8b5a743a6a37676a875a863a8a387a37697ba87ba74ba84b964b9b4a9a9b8a6b8) = box12077_13_gram45_run32 :=
  run_from_eq row12077Orientation.signs 32 31 0xa94191baa1b9b1a9b1a791a7a194719491a7b1a4a1947194b1739172723021307064603240313260432060a892b6b2957295a064403143204031432042b9a0b7b3a7a08792b643a6b286b29582958265b0847064403165b995b8b5a863a8b5a743a6a37676a875a863a8a387a37697ba87ba74ba84b964b9b4a9a9b8a6b8 box12077_13_gram45_run0_eq (box12077_13_gram45_run32_eq)

def box12077_13_gram45 : Tree 12 := .close 63 0xa94191baa1b9b1a9b1a791a7a194719491a7b1a4a1947194b1739172723021307064603240313260432060a892b6b2957295a064403143204031432042b9a0b7b3a7a08792b643a6b286b29582958265b0847064403165b995b8b5a863a8b5a743a6a37676a875a863a8a387a37697ba87ba74ba84b964b9b4a9a9b8a6b8
private theorem box12077_13_gram45_checked : box12077_13_gram45.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram45_run (by decide +kernel)

def box12077_13_gram41 : Tree 12 := .split 3 0xa6b9a9b8a085 10 11 (-174970418260590) box12077_13_gram42 box12077_13_gram45
private theorem box12077_13_gram41_checked : box12077_13_gram41.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram41_run box12077_13_gram41_left_eq box12077_13_gram41_right_eq box12077_13_gram42_checked box12077_13_gram45_checked

def box12077_13_gram35 : Tree 12 := .split 0 0x0 8 10 (-93328210768595) box12077_13_gram36 box12077_13_gram41
private theorem box12077_13_gram35_checked : box12077_13_gram35.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram35_run box12077_13_gram35_left_eq box12077_13_gram35_right_eq box12077_13_gram36_checked box12077_13_gram41_checked

def box12077_13_gram21 : Tree 12 := .split 0 0x0 10 11 (-186300274118918) box12077_13_gram22 box12077_13_gram35
theorem box12077_13_gram21_checked : box12077_13_gram21.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram21_run box12077_13_gram21_left_eq box12077_13_gram21_right_eq box12077_13_gram22_checked box12077_13_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
