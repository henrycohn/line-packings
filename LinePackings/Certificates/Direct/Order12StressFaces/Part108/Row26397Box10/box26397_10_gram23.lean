module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box10.Bounds

/-! # Gram checks for row 26397 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26397_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram22_left.bind (run row26397Orientation.signs 1 0x2140))).map Grid.toRows)
private def box26397_10_gram23_run0 : Option (Grid 12) := box26397_10_gram23_run0Rows.map Grid.ofRows
private theorem box26397_10_gram23_run0_eq : (box26397_10_gram22_left.bind (run row26397Orientation.signs 1 0x2140)) = box26397_10_gram23_run0 := by decide +kernel

private theorem box26397_10_gram23_run : box26397_10_gram22_left.bind (run row26397Orientation.signs 1 0x2140) = box26397_10_gram23_run0 :=
  box26397_10_gram23_run0_eq

private def box26397_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram23_run0 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box26397_10_gram23_left : Option (Grid 12) := box26397_10_gram23_leftRows.map Grid.ofRows
private theorem box26397_10_gram23_left_eq : splitChild? row26397Orientation.signs box26397_10_gram23_run0 0 0 4 7 (-70267208676881) false = box26397_10_gram23_left := by decide +kernel

private def box26397_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram23_run0 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box26397_10_gram23_right : Option (Grid 12) := box26397_10_gram23_rightRows.map Grid.ofRows
private theorem box26397_10_gram23_right_eq : splitChild? row26397Orientation.signs box26397_10_gram23_run0 0 0 4 7 (-70267208676881) true = box26397_10_gram23_right := by decide +kernel

private def box26397_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram23_left.bind (run row26397Orientation.signs 1 0xa784))).map Grid.toRows)
private def box26397_10_gram24_run0 : Option (Grid 12) := box26397_10_gram24_run0Rows.map Grid.ofRows
private theorem box26397_10_gram24_run0_eq : (box26397_10_gram23_left.bind (run row26397Orientation.signs 1 0xa784)) = box26397_10_gram24_run0 := by decide +kernel

private theorem box26397_10_gram24_run : box26397_10_gram23_left.bind (run row26397Orientation.signs 1 0xa784) = box26397_10_gram24_run0 :=
  box26397_10_gram24_run0_eq

private def box26397_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram24_run0 0 0 2 4 (-140595359942025) false).map Grid.toRows)
private def box26397_10_gram24_left : Option (Grid 12) := box26397_10_gram24_leftRows.map Grid.ofRows
private theorem box26397_10_gram24_left_eq : splitChild? row26397Orientation.signs box26397_10_gram24_run0 0 0 2 4 (-140595359942025) false = box26397_10_gram24_left := by decide +kernel

private def box26397_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram24_run0 0 0 2 4 (-140595359942025) true).map Grid.toRows)
private def box26397_10_gram24_right : Option (Grid 12) := box26397_10_gram24_rightRows.map Grid.ofRows
private theorem box26397_10_gram24_right_eq : splitChild? row26397Orientation.signs box26397_10_gram24_run0 0 0 2 4 (-140595359942025) true = box26397_10_gram24_right := by decide +kernel

private def box26397_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram24_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_10_gram25_run0 : Option (Grid 12) := box26397_10_gram25_run0Rows.map Grid.ofRows
private theorem box26397_10_gram25_run0_eq : (box26397_10_gram24_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_10_gram25_run0 := by decide +kernel

private theorem box26397_10_gram25_run : box26397_10_gram24_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_10_gram25_run0 :=
  box26397_10_gram25_run0_eq

def box26397_10_gram25 : Tree 12 := .close 1 0x4120
private theorem box26397_10_gram25_checked : box26397_10_gram25.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram25_run (by decide +kernel)

private theorem box26397_10_gram26_run : box26397_10_gram24_right.bind (run row26397Orientation.signs 0 0x0) = box26397_10_gram24_right :=
  run_from_zero row26397Orientation.signs 0 box26397_10_gram24_right

private def box26397_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram24_right 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box26397_10_gram26_left : Option (Grid 12) := box26397_10_gram26_leftRows.map Grid.ofRows
private theorem box26397_10_gram26_left_eq : splitChild? row26397Orientation.signs box26397_10_gram24_right 0 0 4 7 (-93197953583197) false = box26397_10_gram26_left := by decide +kernel

private def box26397_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram24_right 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box26397_10_gram26_right : Option (Grid 12) := box26397_10_gram26_rightRows.map Grid.ofRows
private theorem box26397_10_gram26_right_eq : splitChild? row26397Orientation.signs box26397_10_gram24_right 0 0 4 7 (-93197953583197) true = box26397_10_gram26_right := by decide +kernel

private def box26397_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram26_left.bind (run row26397Orientation.signs 7 0xb1659164a297a784967492747642))).map Grid.toRows)
private def box26397_10_gram27_run0 : Option (Grid 12) := box26397_10_gram27_run0Rows.map Grid.ofRows
private theorem box26397_10_gram27_run0_eq : (box26397_10_gram26_left.bind (run row26397Orientation.signs 7 0xb1659164a297a784967492747642)) = box26397_10_gram27_run0 := by decide +kernel

private theorem box26397_10_gram27_run : box26397_10_gram26_left.bind (run row26397Orientation.signs 7 0xb1659164a297a784967492747642) = box26397_10_gram27_run0 :=
  box26397_10_gram27_run0_eq

private def box26397_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram27_run0 0 0 2 4 (-123583310315127) false).map Grid.toRows)
private def box26397_10_gram27_left : Option (Grid 12) := box26397_10_gram27_leftRows.map Grid.ofRows
private theorem box26397_10_gram27_left_eq : splitChild? row26397Orientation.signs box26397_10_gram27_run0 0 0 2 4 (-123583310315127) false = box26397_10_gram27_left := by decide +kernel

private def box26397_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram27_run0 0 0 2 4 (-123583310315127) true).map Grid.toRows)
private def box26397_10_gram27_right : Option (Grid 12) := box26397_10_gram27_rightRows.map Grid.ofRows
private theorem box26397_10_gram27_right_eq : splitChild? row26397Orientation.signs box26397_10_gram27_run0 0 0 2 4 (-123583310315127) true = box26397_10_gram27_right := by decide +kernel

private def box26397_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram27_left.bind (run row26397Orientation.signs 32 0x40a9a4b884b7b49790b6a096b476b076a6b590b470b4b794b0946094967476b165b1b761b951b041a04161b7a1b5b1a56593a132ba97b176a1b5a784a253a243b043a0427132a4b8b9a898b7ba97b387b176b9a5ba74b974b9647364a693a29352939841a4906340914084b7b476a04290427132b4719041a6976394719460949674927473647164a29376427042a432913232402140))).map Grid.toRows)
private def box26397_10_gram28_run0 : Option (Grid 12) := box26397_10_gram28_run0Rows.map Grid.ofRows
private theorem box26397_10_gram28_run0_eq : (box26397_10_gram27_left.bind (run row26397Orientation.signs 32 0x40a9a4b884b7b49790b6a096b476b076a6b590b470b4b794b0946094967476b165b1b761b951b041a04161b7a1b5b1a56593a132ba97b176a1b5a784a253a243b043a0427132a4b8b9a898b7ba97b387b176b9a5ba74b974b9647364a693a29352939841a4906340914084b7b476a04290427132b4719041a6976394719460949674927473647164a29376427042a432913232402140)) = box26397_10_gram28_run0 := by decide +kernel

private def box26397_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram28_run0.bind (run row26397Orientation.signs 32 0x40a9a4b884b7b49790b6a096b476b076a6b590b470b4b794b0946094967476b165b1b761b951b041a04161b7a1b5b1a56593a132ba97b176a1b5a784a253a243b043a0427132a4b8b9a898b7ba97b387b176b9a5ba74))).map Grid.toRows)
private def box26397_10_gram28_run32 : Option (Grid 12) := box26397_10_gram28_run32Rows.map Grid.ofRows
private theorem box26397_10_gram28_run32_eq : (box26397_10_gram28_run0.bind (run row26397Orientation.signs 32 0x40a9a4b884b7b49790b6a096b476b076a6b590b470b4b794b0946094967476b165b1b761b951b041a04161b7a1b5b1a56593a132ba97b176a1b5a784a253a243b043a0427132a4b8b9a898b7ba97b387b176b9a5ba74)) = box26397_10_gram28_run32 := by decide +kernel

private def box26397_10_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram28_run32.bind (run row26397Orientation.signs 11 0x40a9a4b884b7b49790b6a096b476b076a6b590b470b4))).map Grid.toRows)
private def box26397_10_gram28_run64 : Option (Grid 12) := box26397_10_gram28_run64Rows.map Grid.ofRows
private theorem box26397_10_gram28_run64_eq : (box26397_10_gram28_run32.bind (run row26397Orientation.signs 11 0x40a9a4b884b7b49790b6a096b476b076a6b590b470b4)) = box26397_10_gram28_run64 := by decide +kernel

private theorem box26397_10_gram28_run : box26397_10_gram27_left.bind (run row26397Orientation.signs 75 0x40a9a4b884b7b49790b6a096b476b076a6b590b470b4b794b0946094967476b165b1b761b951b041a04161b7a1b5b1a56593a132ba97b176a1b5a784a253a243b043a0427132a4b8b9a898b7ba97b387b176b9a5ba74b974b9647364a693a29352939841a4906340914084b7b476a04290427132b4719041a6976394719460949674927473647164a29376427042a432913232402140) = box26397_10_gram28_run64 :=
  run_from_eq row26397Orientation.signs 32 43 0x40a9a4b884b7b49790b6a096b476b076a6b590b470b4b794b0946094967476b165b1b761b951b041a04161b7a1b5b1a56593a132ba97b176a1b5a784a253a243b043a0427132a4b8b9a898b7ba97b387b176b9a5ba74b974b9647364a693a29352939841a4906340914084b7b476a04290427132b4719041a6976394719460949674927473647164a29376427042a432913232402140 box26397_10_gram28_run0_eq (run_from_eq row26397Orientation.signs 32 11 0x40a9a4b884b7b49790b6a096b476b076a6b590b470b4b794b0946094967476b165b1b761b951b041a04161b7a1b5b1a56593a132ba97b176a1b5a784a253a243b043a0427132a4b8b9a898b7ba97b387b176b9a5ba74 box26397_10_gram28_run32_eq (box26397_10_gram28_run64_eq))

def box26397_10_gram28 : Tree 12 := .close 75 0x40a9a4b884b7b49790b6a096b476b076a6b590b470b4b794b0946094967476b165b1b761b951b041a04161b7a1b5b1a56593a132ba97b176a1b5a784a253a243b043a0427132a4b8b9a898b7ba97b387b176b9a5ba74b974b9647364a693a29352939841a4906340914084b7b476a04290427132b4719041a6976394719460949674927473647164a29376427042a432913232402140
private theorem box26397_10_gram28_checked : box26397_10_gram28.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram28_run (by decide +kernel)

private def box26397_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram27_right.bind (run row26397Orientation.signs 19 0xb964b476a29352937581b4717132321071942194736490429132321063942194927471647642))).map Grid.toRows)
private def box26397_10_gram29_run0 : Option (Grid 12) := box26397_10_gram29_run0Rows.map Grid.ofRows
private theorem box26397_10_gram29_run0_eq : (box26397_10_gram27_right.bind (run row26397Orientation.signs 19 0xb964b476a29352937581b4717132321071942194736490429132321063942194927471647642)) = box26397_10_gram29_run0 := by decide +kernel

private theorem box26397_10_gram29_run : box26397_10_gram27_right.bind (run row26397Orientation.signs 19 0xb964b476a29352937581b4717132321071942194736490429132321063942194927471647642) = box26397_10_gram29_run0 :=
  box26397_10_gram29_run0_eq

private def box26397_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram29_run0 0 0 4 7 (-104663326036355) false).map Grid.toRows)
private def box26397_10_gram29_left : Option (Grid 12) := box26397_10_gram29_leftRows.map Grid.ofRows
private theorem box26397_10_gram29_left_eq : splitChild? row26397Orientation.signs box26397_10_gram29_run0 0 0 4 7 (-104663326036355) false = box26397_10_gram29_left := by decide +kernel

private def box26397_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram29_run0 0 0 4 7 (-104663326036355) true).map Grid.toRows)
private def box26397_10_gram29_right : Option (Grid 12) := box26397_10_gram29_rightRows.map Grid.ofRows
private theorem box26397_10_gram29_right_eq : splitChild? row26397Orientation.signs box26397_10_gram29_run0 0 0 4 7 (-104663326036355) true = box26397_10_gram29_right := by decide +kernel

private def box26397_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram29_left.bind (run row26397Orientation.signs 15 0xb497b796b9a5ba74b974953232403210a497b4762194a784967492747642))).map Grid.toRows)
private def box26397_10_gram30_run0 : Option (Grid 12) := box26397_10_gram30_run0Rows.map Grid.ofRows
private theorem box26397_10_gram30_run0_eq : (box26397_10_gram29_left.bind (run row26397Orientation.signs 15 0xb497b796b9a5ba74b974953232403210a497b4762194a784967492747642)) = box26397_10_gram30_run0 := by decide +kernel

private theorem box26397_10_gram30_run : box26397_10_gram29_left.bind (run row26397Orientation.signs 15 0xb497b796b9a5ba74b974953232403210a497b4762194a784967492747642) = box26397_10_gram30_run0 :=
  box26397_10_gram30_run0_eq

def box26397_10_gram30 : Tree 12 := .close 15 0xb497b796b9a5ba74b974953232403210a497b4762194a784967492747642
private theorem box26397_10_gram30_checked : box26397_10_gram30.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram30_run (by decide +kernel)

private def box26397_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram29_right.bind (run row26397Orientation.signs 32 0xa096a6b5a0b490b4b094a094b064a043a04265b16571a490614075b9a4b8ba97b497b176b9a5b1a5a784b043a043a0426042953275328432a13282713240714061403210a4b8ba97b9a5ba74b97490747364a2935293607270429532a43263402140321084b7b387b476639421947094967492747642))).map Grid.toRows)
private def box26397_10_gram31_run0 : Option (Grid 12) := box26397_10_gram31_run0Rows.map Grid.ofRows
private theorem box26397_10_gram31_run0_eq : (box26397_10_gram29_right.bind (run row26397Orientation.signs 32 0xa096a6b5a0b490b4b094a094b064a043a04265b16571a490614075b9a4b8ba97b497b176b9a5b1a5a784b043a043a0426042953275328432a13282713240714061403210a4b8ba97b9a5ba74b97490747364a2935293607270429532a43263402140321084b7b387b476639421947094967492747642)) = box26397_10_gram31_run0 := by decide +kernel

private def box26397_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram31_run0.bind (run row26397Orientation.signs 27 0xa096a6b5a0b490b4b094a094b064a043a04265b16571a490614075b9a4b8ba97b497b176b9a5b1a5a784b043a043a042604295327532))).map Grid.toRows)
private def box26397_10_gram31_run32 : Option (Grid 12) := box26397_10_gram31_run32Rows.map Grid.ofRows
private theorem box26397_10_gram31_run32_eq : (box26397_10_gram31_run0.bind (run row26397Orientation.signs 27 0xa096a6b5a0b490b4b094a094b064a043a04265b16571a490614075b9a4b8ba97b497b176b9a5b1a5a784b043a043a042604295327532)) = box26397_10_gram31_run32 := by decide +kernel

private theorem box26397_10_gram31_run : box26397_10_gram29_right.bind (run row26397Orientation.signs 59 0xa096a6b5a0b490b4b094a094b064a043a04265b16571a490614075b9a4b8ba97b497b176b9a5b1a5a784b043a043a0426042953275328432a13282713240714061403210a4b8ba97b9a5ba74b97490747364a2935293607270429532a43263402140321084b7b387b476639421947094967492747642) = box26397_10_gram31_run32 :=
  run_from_eq row26397Orientation.signs 32 27 0xa096a6b5a0b490b4b094a094b064a043a04265b16571a490614075b9a4b8ba97b497b176b9a5b1a5a784b043a043a0426042953275328432a13282713240714061403210a4b8ba97b9a5ba74b97490747364a2935293607270429532a43263402140321084b7b387b476639421947094967492747642 box26397_10_gram31_run0_eq (box26397_10_gram31_run32_eq)

def box26397_10_gram31 : Tree 12 := .close 59 0xa096a6b5a0b490b4b094a094b064a043a04265b16571a490614075b9a4b8ba97b497b176b9a5b1a5a784b043a043a0426042953275328432a13282713240714061403210a4b8ba97b9a5ba74b97490747364a2935293607270429532a43263402140321084b7b387b476639421947094967492747642
private theorem box26397_10_gram31_checked : box26397_10_gram31.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box26397_10_gram31_run (by decide +kernel)

def box26397_10_gram29 : Tree 12 := .split 19 0xb964b476a29352937581b4717132321071942194736490429132321063942194927471647642 4 7 (-104663326036355) box26397_10_gram30 box26397_10_gram31
private theorem box26397_10_gram29_checked : box26397_10_gram29.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram29_run box26397_10_gram29_left_eq box26397_10_gram29_right_eq box26397_10_gram30_checked box26397_10_gram31_checked

def box26397_10_gram27 : Tree 12 := .split 7 0xb1659164a297a784967492747642 2 4 (-123583310315127) box26397_10_gram28 box26397_10_gram29
private theorem box26397_10_gram27_checked : box26397_10_gram27.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box26397_10_gram27_run box26397_10_gram27_left_eq box26397_10_gram27_right_eq box26397_10_gram28_checked box26397_10_gram29_checked

private def box26397_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram26_right.bind (run row26397Orientation.signs 2 0xa2979274))).map Grid.toRows)
private def box26397_10_gram32_run0 : Option (Grid 12) := box26397_10_gram32_run0Rows.map Grid.ofRows
private theorem box26397_10_gram32_run0_eq : (box26397_10_gram26_right.bind (run row26397Orientation.signs 2 0xa2979274)) = box26397_10_gram32_run0 := by decide +kernel

private theorem box26397_10_gram32_run : box26397_10_gram26_right.bind (run row26397Orientation.signs 2 0xa2979274) = box26397_10_gram32_run0 :=
  box26397_10_gram32_run0_eq

private def box26397_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram32_run0 0 0 2 4 (-123583310315127) false).map Grid.toRows)
private def box26397_10_gram32_left : Option (Grid 12) := box26397_10_gram32_leftRows.map Grid.ofRows
private theorem box26397_10_gram32_left_eq : splitChild? row26397Orientation.signs box26397_10_gram32_run0 0 0 2 4 (-123583310315127) false = box26397_10_gram32_left := by decide +kernel

private def box26397_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram32_run0 0 0 2 4 (-123583310315127) true).map Grid.toRows)
private def box26397_10_gram32_right : Option (Grid 12) := box26397_10_gram32_rightRows.map Grid.ofRows
private theorem box26397_10_gram32_right_eq : splitChild? row26397Orientation.signs box26397_10_gram32_run0 0 0 2 4 (-123583310315127) true = box26397_10_gram32_right := by decide +kernel

private def box26397_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram32_left.bind (run row26397Orientation.signs 16 0xb964b476b471713073646340b165639471949674764270426042913232402140))).map Grid.toRows)
private def box26397_10_gram33_run0 : Option (Grid 12) := box26397_10_gram33_run0Rows.map Grid.ofRows
private theorem box26397_10_gram33_run0_eq : (box26397_10_gram32_left.bind (run row26397Orientation.signs 16 0xb964b476b471713073646340b165639471949674764270426042913232402140)) = box26397_10_gram33_run0 := by decide +kernel

private theorem box26397_10_gram33_run : box26397_10_gram32_left.bind (run row26397Orientation.signs 16 0xb964b476b471713073646340b165639471949674764270426042913232402140) = box26397_10_gram33_run0 :=
  box26397_10_gram33_run0_eq

private def box26397_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram33_run0 0 0 4 7 (-81732581130039) false).map Grid.toRows)
private def box26397_10_gram33_left : Option (Grid 12) := box26397_10_gram33_leftRows.map Grid.ofRows
private theorem box26397_10_gram33_left_eq : splitChild? row26397Orientation.signs box26397_10_gram33_run0 0 0 4 7 (-81732581130039) false = box26397_10_gram33_left := by decide +kernel

private def box26397_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram33_run0 0 0 4 7 (-81732581130039) true).map Grid.toRows)
private def box26397_10_gram33_right : Option (Grid 12) := box26397_10_gram33_rightRows.map Grid.ofRows
private theorem box26397_10_gram33_right_eq : splitChild? row26397Orientation.signs box26397_10_gram33_run0 0 0 4 7 (-81732581130039) true = box26397_10_gram33_right := by decide +kernel

private def box26397_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram33_left.bind (run row26397Orientation.signs 29 0x6041602121b661b5b1a5ba74a132a490b17661b5b274b17490746593a293a0429042a43271326340a297b47663946094a7849674927473647642))).map Grid.toRows)
private def box26397_10_gram34_run0 : Option (Grid 12) := box26397_10_gram34_run0Rows.map Grid.ofRows
private theorem box26397_10_gram34_run0_eq : (box26397_10_gram33_left.bind (run row26397Orientation.signs 29 0x6041602121b661b5b1a5ba74a132a490b17661b5b274b17490746593a293a0429042a43271326340a297b47663946094a7849674927473647642)) = box26397_10_gram34_run0 := by decide +kernel

private theorem box26397_10_gram34_run : box26397_10_gram33_left.bind (run row26397Orientation.signs 29 0x6041602121b661b5b1a5ba74a132a490b17661b5b274b17490746593a293a0429042a43271326340a297b47663946094a7849674927473647642) = box26397_10_gram34_run0 :=
  box26397_10_gram34_run0_eq

def box26397_10_gram34 : Tree 12 := .close 29 0x6041602121b661b5b1a5ba74a132a490b17661b5b274b17490746593a293a0429042a43271326340a297b47663946094a7849674927473647642
private theorem box26397_10_gram34_checked : box26397_10_gram34.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram34_run (by decide +kernel)

private def box26397_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram33_right.bind (run row26397Orientation.signs 32 0xa1828132a2b182a1ba818271b261a26161b7a29771b6a6b5a1b5b1a5ba936593a13265b1a2b1a761b261b951b341a6b8ba97a1b5b1a5ba74a7b381328671b951a490b3408297b176b043a042a432a13281327132914098b78297b387b974b07490747364a2939072634098b7a697b476639471946094b9749674b27492747642))).map Grid.toRows)
private def box26397_10_gram35_run0 : Option (Grid 12) := box26397_10_gram35_run0Rows.map Grid.ofRows
private theorem box26397_10_gram35_run0_eq : (box26397_10_gram33_right.bind (run row26397Orientation.signs 32 0xa1828132a2b182a1ba818271b261a26161b7a29771b6a6b5a1b5b1a5ba936593a13265b1a2b1a761b261b951b341a6b8ba97a1b5b1a5ba74a7b381328671b951a490b3408297b176b043a042a432a13281327132914098b78297b387b974b07490747364a2939072634098b7a697b476639471946094b9749674b27492747642)) = box26397_10_gram35_run0 := by decide +kernel

private def box26397_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram35_run0.bind (run row26397Orientation.signs 32 0xa1828132a2b182a1ba818271b261a26161b7a29771b6a6b5a1b5b1a5ba936593a13265b1a2b1a761b261b951b341a6b8ba97a1b5b1a5ba74a7b381328671b951))).map Grid.toRows)
private def box26397_10_gram35_run32 : Option (Grid 12) := box26397_10_gram35_run32Rows.map Grid.ofRows
private theorem box26397_10_gram35_run32_eq : (box26397_10_gram35_run0.bind (run row26397Orientation.signs 32 0xa1828132a2b182a1ba818271b261a26161b7a29771b6a6b5a1b5b1a5ba936593a13265b1a2b1a761b261b951b341a6b8ba97a1b5b1a5ba74a7b381328671b951)) = box26397_10_gram35_run32 := by decide +kernel

private theorem box26397_10_gram35_run : box26397_10_gram33_right.bind (run row26397Orientation.signs 64 0xa1828132a2b182a1ba818271b261a26161b7a29771b6a6b5a1b5b1a5ba936593a13265b1a2b1a761b261b951b341a6b8ba97a1b5b1a5ba74a7b381328671b951a490b3408297b176b043a042a432a13281327132914098b78297b387b974b07490747364a2939072634098b7a697b476639471946094b9749674b27492747642) = box26397_10_gram35_run32 :=
  run_from_eq row26397Orientation.signs 32 32 0xa1828132a2b182a1ba818271b261a26161b7a29771b6a6b5a1b5b1a5ba936593a13265b1a2b1a761b261b951b341a6b8ba97a1b5b1a5ba74a7b381328671b951a490b3408297b176b043a042a432a13281327132914098b78297b387b974b07490747364a2939072634098b7a697b476639471946094b9749674b27492747642 box26397_10_gram35_run0_eq (box26397_10_gram35_run32_eq)

def box26397_10_gram35 : Tree 12 := .close 64 0xa1828132a2b182a1ba818271b261a26161b7a29771b6a6b5a1b5b1a5ba936593a13265b1a2b1a761b261b951b341a6b8ba97a1b5b1a5ba74a7b381328671b951a490b3408297b176b043a042a432a13281327132914098b78297b387b974b07490747364a2939072634098b7a697b476639471946094b9749674b27492747642
private theorem box26397_10_gram35_checked : box26397_10_gram35.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box26397_10_gram35_run (by decide +kernel)

def box26397_10_gram33 : Tree 12 := .split 16 0xb964b476b471713073646340b165639471949674764270426042913232402140 4 7 (-81732581130039) box26397_10_gram34 box26397_10_gram35
private theorem box26397_10_gram33_checked : box26397_10_gram33.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box26397_10_gram33_run box26397_10_gram33_left_eq box26397_10_gram33_right_eq box26397_10_gram34_checked box26397_10_gram35_checked

private def box26397_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram32_right.bind (run row26397Orientation.signs 17 0x70949072709490727094907270949072709490727094916490649674927476427042))).map Grid.toRows)
private def box26397_10_gram36_run0 : Option (Grid 12) := box26397_10_gram36_run0Rows.map Grid.ofRows
private theorem box26397_10_gram36_run0_eq : (box26397_10_gram32_right.bind (run row26397Orientation.signs 17 0x70949072709490727094907270949072709490727094916490649674927476427042)) = box26397_10_gram36_run0 := by decide +kernel

private theorem box26397_10_gram36_run : box26397_10_gram32_right.bind (run row26397Orientation.signs 17 0x70949072709490727094907270949072709490727094916490649674927476427042) = box26397_10_gram36_run0 :=
  box26397_10_gram36_run0_eq

private def box26397_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram36_run0 0 0 4 7 (-81732581130039) false).map Grid.toRows)
private def box26397_10_gram36_left : Option (Grid 12) := box26397_10_gram36_leftRows.map Grid.ofRows
private theorem box26397_10_gram36_left_eq : splitChild? row26397Orientation.signs box26397_10_gram36_run0 0 0 4 7 (-81732581130039) false = box26397_10_gram36_left := by decide +kernel

private def box26397_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram36_run0 0 0 4 7 (-81732581130039) true).map Grid.toRows)
private def box26397_10_gram36_right : Option (Grid 12) := box26397_10_gram36_rightRows.map Grid.ofRows
private theorem box26397_10_gram36_right_eq : splitChild? row26397Orientation.signs box26397_10_gram36_run0 0 0 4 7 (-81732581130039) true = box26397_10_gram36_right := by decide +kernel

private def box26397_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram36_left.bind (run row26397Orientation.signs 26 0x604161b565936340b17661b5b1746593604263407140713060727042b4767094736490729042b471639471949674927471647642))).map Grid.toRows)
private def box26397_10_gram37_run0 : Option (Grid 12) := box26397_10_gram37_run0Rows.map Grid.ofRows
private theorem box26397_10_gram37_run0_eq : (box26397_10_gram36_left.bind (run row26397Orientation.signs 26 0x604161b565936340b17661b5b1746593604263407140713060727042b4767094736490729042b471639471949674927471647642)) = box26397_10_gram37_run0 := by decide +kernel

private theorem box26397_10_gram37_run : box26397_10_gram36_left.bind (run row26397Orientation.signs 26 0x604161b565936340b17661b5b1746593604263407140713060727042b4767094736490729042b471639471949674927471647642) = box26397_10_gram37_run0 :=
  box26397_10_gram37_run0_eq

def box26397_10_gram37 : Tree 12 := .close 26 0x604161b565936340b17661b5b1746593604263407140713060727042b4767094736490729042b471639471949674927471647642
private theorem box26397_10_gram37_checked : box26397_10_gram37.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram37_run (by decide +kernel)

private def box26397_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram36_right.bind (run row26397Orientation.signs 12 0x98419140913070949074b9649072b4767094927490727642))).map Grid.toRows)
private def box26397_10_gram38_run0 : Option (Grid 12) := box26397_10_gram38_run0Rows.map Grid.ofRows
private theorem box26397_10_gram38_run0_eq : (box26397_10_gram36_right.bind (run row26397Orientation.signs 12 0x98419140913070949074b9649072b4767094927490727642)) = box26397_10_gram38_run0 := by decide +kernel

private theorem box26397_10_gram38_run : box26397_10_gram36_right.bind (run row26397Orientation.signs 12 0x98419140913070949074b9649072b4767094927490727642) = box26397_10_gram38_run0 :=
  box26397_10_gram38_run0_eq

private def box26397_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram38_run0 0 0 2 4 (-115077285501678) false).map Grid.toRows)
private def box26397_10_gram38_left : Option (Grid 12) := box26397_10_gram38_leftRows.map Grid.ofRows
private theorem box26397_10_gram38_left_eq : splitChild? row26397Orientation.signs box26397_10_gram38_run0 0 0 2 4 (-115077285501678) false = box26397_10_gram38_left := by decide +kernel

private def box26397_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram38_run0 0 0 2 4 (-115077285501678) true).map Grid.toRows)
private def box26397_10_gram38_right : Option (Grid 12) := box26397_10_gram38_rightRows.map Grid.ofRows
private theorem box26397_10_gram38_right_eq : splitChild? row26397Orientation.signs box26397_10_gram38_run0 0 0 2 4 (-115077285501678) true = box26397_10_gram38_right := by decide +kernel

private def box26397_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram38_left.bind (run row26397Orientation.signs 26 0xb041b1a5a194ba93a4b8b9a8ba97a1b5a7b3ba73b951b340b14098b7b387b165b974b07473646593b043634084b7b47663947642))).map Grid.toRows)
private def box26397_10_gram39_run0 : Option (Grid 12) := box26397_10_gram39_run0Rows.map Grid.ofRows
private theorem box26397_10_gram39_run0_eq : (box26397_10_gram38_left.bind (run row26397Orientation.signs 26 0xb041b1a5a194ba93a4b8b9a8ba97a1b5a7b3ba73b951b340b14098b7b387b165b974b07473646593b043634084b7b47663947642)) = box26397_10_gram39_run0 := by decide +kernel

private theorem box26397_10_gram39_run : box26397_10_gram38_left.bind (run row26397Orientation.signs 26 0xb041b1a5a194ba93a4b8b9a8ba97a1b5a7b3ba73b951b340b14098b7b387b165b974b07473646593b043634084b7b47663947642) = box26397_10_gram39_run0 :=
  box26397_10_gram39_run0_eq

def box26397_10_gram39 : Tree 12 := .close 26 0xb041b1a5a194ba93a4b8b9a8ba97a1b5a7b3ba73b951b340b14098b7b387b165b974b07473646593b043634084b7b47663947642
private theorem box26397_10_gram39_checked : box26397_10_gram39.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram39_run (by decide +kernel)

private def box26397_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram38_right.bind (run row26397Orientation.signs 2 0x72407042))).map Grid.toRows)
private def box26397_10_gram40_run0 : Option (Grid 12) := box26397_10_gram40_run0Rows.map Grid.ofRows
private theorem box26397_10_gram40_run0_eq : (box26397_10_gram38_right.bind (run row26397Orientation.signs 2 0x72407042)) = box26397_10_gram40_run0 := by decide +kernel

private theorem box26397_10_gram40_run : box26397_10_gram38_right.bind (run row26397Orientation.signs 2 0x72407042) = box26397_10_gram40_run0 :=
  box26397_10_gram40_run0_eq

def box26397_10_gram40 : Tree 12 := .close 2 0x72407042
private theorem box26397_10_gram40_checked : box26397_10_gram40.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box26397_10_gram40_run (by decide +kernel)

def box26397_10_gram38 : Tree 12 := .split 12 0x98419140913070949074b9649072b4767094927490727642 2 4 (-115077285501678) box26397_10_gram39 box26397_10_gram40
private theorem box26397_10_gram38_checked : box26397_10_gram38.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram36_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram38_run box26397_10_gram38_left_eq box26397_10_gram38_right_eq box26397_10_gram39_checked box26397_10_gram40_checked

def box26397_10_gram36 : Tree 12 := .split 17 0x70949072709490727094907270949072709490727094916490649674927476427042 4 7 (-81732581130039) box26397_10_gram37 box26397_10_gram38
private theorem box26397_10_gram36_checked : box26397_10_gram36.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram36_run box26397_10_gram36_left_eq box26397_10_gram36_right_eq box26397_10_gram37_checked box26397_10_gram38_checked

def box26397_10_gram32 : Tree 12 := .split 2 0xa2979274 2 4 (-123583310315127) box26397_10_gram33 box26397_10_gram36
private theorem box26397_10_gram32_checked : box26397_10_gram32.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram32_run box26397_10_gram32_left_eq box26397_10_gram32_right_eq box26397_10_gram33_checked box26397_10_gram36_checked

def box26397_10_gram26 : Tree 12 := .split 0 0x0 4 7 (-93197953583197) box26397_10_gram27 box26397_10_gram32
private theorem box26397_10_gram26_checked : box26397_10_gram26.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram26_run box26397_10_gram26_left_eq box26397_10_gram26_right_eq box26397_10_gram27_checked box26397_10_gram32_checked

def box26397_10_gram24 : Tree 12 := .split 1 0xa784 2 4 (-140595359942025) box26397_10_gram25 box26397_10_gram26
private theorem box26397_10_gram24_checked : box26397_10_gram24.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box26397_10_gram24_run box26397_10_gram24_left_eq box26397_10_gram24_right_eq box26397_10_gram25_checked box26397_10_gram26_checked

private theorem box26397_10_gram41_run : box26397_10_gram23_right.bind (run row26397Orientation.signs 0 0x0) = box26397_10_gram23_right :=
  run_from_zero row26397Orientation.signs 0 box26397_10_gram23_right

private def box26397_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram23_right 0 0 2 4 (-140595359942025) false).map Grid.toRows)
private def box26397_10_gram41_left : Option (Grid 12) := box26397_10_gram41_leftRows.map Grid.ofRows
private theorem box26397_10_gram41_left_eq : splitChild? row26397Orientation.signs box26397_10_gram23_right 0 0 2 4 (-140595359942025) false = box26397_10_gram41_left := by decide +kernel

private def box26397_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram23_right 0 0 2 4 (-140595359942025) true).map Grid.toRows)
private def box26397_10_gram41_right : Option (Grid 12) := box26397_10_gram41_rightRows.map Grid.ofRows
private theorem box26397_10_gram41_right_eq : splitChild? row26397Orientation.signs box26397_10_gram23_right 0 0 2 4 (-140595359942025) true = box26397_10_gram41_right := by decide +kernel

private def box26397_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram41_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_10_gram42_run0 : Option (Grid 12) := box26397_10_gram42_run0Rows.map Grid.ofRows
private theorem box26397_10_gram42_run0_eq : (box26397_10_gram41_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_10_gram42_run0 := by decide +kernel

private theorem box26397_10_gram42_run : box26397_10_gram41_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_10_gram42_run0 :=
  box26397_10_gram42_run0_eq

def box26397_10_gram42 : Tree 12 := .close 1 0x4120
private theorem box26397_10_gram42_checked : box26397_10_gram42.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram42_run (by decide +kernel)

private theorem box26397_10_gram43_run : box26397_10_gram41_right.bind (run row26397Orientation.signs 0 0x0) = box26397_10_gram41_right :=
  run_from_zero row26397Orientation.signs 0 box26397_10_gram41_right

private def box26397_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram41_right 0 0 4 7 (-47336463770566) false).map Grid.toRows)
private def box26397_10_gram43_left : Option (Grid 12) := box26397_10_gram43_leftRows.map Grid.ofRows
private theorem box26397_10_gram43_left_eq : splitChild? row26397Orientation.signs box26397_10_gram41_right 0 0 4 7 (-47336463770566) false = box26397_10_gram43_left := by decide +kernel

private def box26397_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram41_right 0 0 4 7 (-47336463770566) true).map Grid.toRows)
private def box26397_10_gram43_right : Option (Grid 12) := box26397_10_gram43_rightRows.map Grid.ofRows
private theorem box26397_10_gram43_right_eq : splitChild? row26397Orientation.signs box26397_10_gram41_right 0 0 4 7 (-47336463770566) true = box26397_10_gram43_right := by decide +kernel

private def box26397_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram43_left.bind (run row26397Orientation.signs 2 0xa2979274))).map Grid.toRows)
private def box26397_10_gram44_run0 : Option (Grid 12) := box26397_10_gram44_run0Rows.map Grid.ofRows
private theorem box26397_10_gram44_run0_eq : (box26397_10_gram43_left.bind (run row26397Orientation.signs 2 0xa2979274)) = box26397_10_gram44_run0 := by decide +kernel

private theorem box26397_10_gram44_run : box26397_10_gram43_left.bind (run row26397Orientation.signs 2 0xa2979274) = box26397_10_gram44_run0 :=
  box26397_10_gram44_run0_eq

private def box26397_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram44_run0 0 0 2 4 (-123583310315127) false).map Grid.toRows)
private def box26397_10_gram44_left : Option (Grid 12) := box26397_10_gram44_leftRows.map Grid.ofRows
private theorem box26397_10_gram44_left_eq : splitChild? row26397Orientation.signs box26397_10_gram44_run0 0 0 2 4 (-123583310315127) false = box26397_10_gram44_left := by decide +kernel

private def box26397_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram44_run0 0 0 2 4 (-123583310315127) true).map Grid.toRows)
private def box26397_10_gram44_right : Option (Grid 12) := box26397_10_gram44_rightRows.map Grid.ofRows
private theorem box26397_10_gram44_right_eq : splitChild? row26397Orientation.signs box26397_10_gram44_run0 0 0 2 4 (-123583310315127) true = box26397_10_gram44_right := by decide +kernel

private def box26397_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram44_left.bind (run row26397Orientation.signs 12 0xb964b043a1326340b47663949674a2937642704232402140))).map Grid.toRows)
private def box26397_10_gram45_run0 : Option (Grid 12) := box26397_10_gram45_run0Rows.map Grid.ofRows
private theorem box26397_10_gram45_run0_eq : (box26397_10_gram44_left.bind (run row26397Orientation.signs 12 0xb964b043a1326340b47663949674a2937642704232402140)) = box26397_10_gram45_run0 := by decide +kernel

private theorem box26397_10_gram45_run : box26397_10_gram44_left.bind (run row26397Orientation.signs 12 0xb964b043a1326340b47663949674a2937642704232402140) = box26397_10_gram45_run0 :=
  box26397_10_gram45_run0_eq

private def box26397_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram45_run0 0 0 4 7 (-58801836223724) false).map Grid.toRows)
private def box26397_10_gram45_left : Option (Grid 12) := box26397_10_gram45_leftRows.map Grid.ofRows
private theorem box26397_10_gram45_left_eq : splitChild? row26397Orientation.signs box26397_10_gram45_run0 0 0 4 7 (-58801836223724) false = box26397_10_gram45_left := by decide +kernel

private def box26397_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram45_run0 0 0 4 7 (-58801836223724) true).map Grid.toRows)
private def box26397_10_gram45_right : Option (Grid 12) := box26397_10_gram45_rightRows.map Grid.ofRows
private theorem box26397_10_gram45_right_eq : splitChild? row26397Orientation.signs box26397_10_gram45_run0 0 0 4 7 (-58801836223724) true = box26397_10_gram45_right := by decide +kernel

private def box26397_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram45_left.bind (run row26397Orientation.signs 32 0xb041b1a5ba93a132b9a8ba97a297a1b5a7b3ba73b951b340b1409140913098b7b165b97498746574b074907473646593a293907284b7b4766394967492747642))).map Grid.toRows)
private def box26397_10_gram46_run0 : Option (Grid 12) := box26397_10_gram46_run0Rows.map Grid.ofRows
private theorem box26397_10_gram46_run0_eq : (box26397_10_gram45_left.bind (run row26397Orientation.signs 32 0xb041b1a5ba93a132b9a8ba97a297a1b5a7b3ba73b951b340b1409140913098b7b165b97498746574b074907473646593a293907284b7b4766394967492747642)) = box26397_10_gram46_run0 := by decide +kernel

private theorem box26397_10_gram46_run : box26397_10_gram45_left.bind (run row26397Orientation.signs 32 0xb041b1a5ba93a132b9a8ba97a297a1b5a7b3ba73b951b340b1409140913098b7b165b97498746574b074907473646593a293907284b7b4766394967492747642) = box26397_10_gram46_run0 :=
  box26397_10_gram46_run0_eq

def box26397_10_gram46 : Tree 12 := .close 32 0xb041b1a5ba93a132b9a8ba97a297a1b5a7b3ba73b951b340b1409140913098b7b165b97498746574b074907473646593a293907284b7b4766394967492747642
private theorem box26397_10_gram46_checked : box26397_10_gram46.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram46_run (by decide +kernel)

private def box26397_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram45_right.bind (run row26397Orientation.signs 20 0xb041b1a5ba93a132ba97a297b974b074a7b3a293ba81b3407340b140b4769274b074736476427042))).map Grid.toRows)
private def box26397_10_gram47_run0 : Option (Grid 12) := box26397_10_gram47_run0Rows.map Grid.ofRows
private theorem box26397_10_gram47_run0_eq : (box26397_10_gram45_right.bind (run row26397Orientation.signs 20 0xb041b1a5ba93a132ba97a297b974b074a7b3a293ba81b3407340b140b4769274b074736476427042)) = box26397_10_gram47_run0 := by decide +kernel

private theorem box26397_10_gram47_run : box26397_10_gram45_right.bind (run row26397Orientation.signs 20 0xb041b1a5ba93a132ba97a297b974b074a7b3a293ba81b3407340b140b4769274b074736476427042) = box26397_10_gram47_run0 :=
  box26397_10_gram47_run0_eq

def box26397_10_gram47 : Tree 12 := .close 20 0xb041b1a5ba93a132ba97a297b974b074a7b3a293ba81b3407340b140b4769274b074736476427042
private theorem box26397_10_gram47_checked : box26397_10_gram47.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box26397_10_gram47_run (by decide +kernel)

def box26397_10_gram45 : Tree 12 := .split 12 0xb964b043a1326340b47663949674a2937642704232402140 4 7 (-58801836223724) box26397_10_gram46 box26397_10_gram47
private theorem box26397_10_gram45_checked : box26397_10_gram45.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box26397_10_gram45_run box26397_10_gram45_left_eq box26397_10_gram45_right_eq box26397_10_gram46_checked box26397_10_gram47_checked

private def box26397_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram44_right.bind (run row26397Orientation.signs 4 0xb964b47696747642))).map Grid.toRows)
private def box26397_10_gram48_run0 : Option (Grid 12) := box26397_10_gram48_run0Rows.map Grid.ofRows
private theorem box26397_10_gram48_run0_eq : (box26397_10_gram44_right.bind (run row26397Orientation.signs 4 0xb964b47696747642)) = box26397_10_gram48_run0 := by decide +kernel

private theorem box26397_10_gram48_run : box26397_10_gram44_right.bind (run row26397Orientation.signs 4 0xb964b47696747642) = box26397_10_gram48_run0 :=
  box26397_10_gram48_run0_eq

private def box26397_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram48_run0 0 0 4 7 (-58801836223724) false).map Grid.toRows)
private def box26397_10_gram48_left : Option (Grid 12) := box26397_10_gram48_leftRows.map Grid.ofRows
private theorem box26397_10_gram48_left_eq : splitChild? row26397Orientation.signs box26397_10_gram48_run0 0 0 4 7 (-58801836223724) false = box26397_10_gram48_left := by decide +kernel

private def box26397_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram48_run0 0 0 4 7 (-58801836223724) true).map Grid.toRows)
private def box26397_10_gram48_right : Option (Grid 12) := box26397_10_gram48_rightRows.map Grid.ofRows
private theorem box26397_10_gram48_right_eq : splitChild? row26397Orientation.signs box26397_10_gram48_run0 0 0 4 7 (-58801836223724) true = box26397_10_gram48_right := by decide +kernel

private def box26397_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram48_left.bind (run row26397Orientation.signs 4 0x70b4b043b476a784))).map Grid.toRows)
private def box26397_10_gram49_run0 : Option (Grid 12) := box26397_10_gram49_run0Rows.map Grid.ofRows
private theorem box26397_10_gram49_run0_eq : (box26397_10_gram48_left.bind (run row26397Orientation.signs 4 0x70b4b043b476a784)) = box26397_10_gram49_run0 := by decide +kernel

private theorem box26397_10_gram49_run : box26397_10_gram48_left.bind (run row26397Orientation.signs 4 0x70b4b043b476a784) = box26397_10_gram49_run0 :=
  box26397_10_gram49_run0_eq

private def box26397_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram49_run0 0 0 2 4 (-115077285501678) false).map Grid.toRows)
private def box26397_10_gram49_left : Option (Grid 12) := box26397_10_gram49_leftRows.map Grid.ofRows
private theorem box26397_10_gram49_left_eq : splitChild? row26397Orientation.signs box26397_10_gram49_run0 0 0 2 4 (-115077285501678) false = box26397_10_gram49_left := by decide +kernel

private def box26397_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram49_run0 0 0 2 4 (-115077285501678) true).map Grid.toRows)
private def box26397_10_gram49_right : Option (Grid 12) := box26397_10_gram49_rightRows.map Grid.ofRows
private theorem box26397_10_gram49_right_eq : splitChild? row26397Orientation.signs box26397_10_gram49_run0 0 0 2 4 (-115077285501678) true = box26397_10_gram49_right := by decide +kernel

private def box26397_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram49_left.bind (run row26397Orientation.signs 32 0xa261a231a6b8a297a1b561b5a693659386716340ba9771946094a7b3ba73b951b340b14091409130b974b07490747364b0439072a697b476b1656394967492746074764232402140))).map Grid.toRows)
private def box26397_10_gram50_run0 : Option (Grid 12) := box26397_10_gram50_run0Rows.map Grid.ofRows
private theorem box26397_10_gram50_run0_eq : (box26397_10_gram49_left.bind (run row26397Orientation.signs 32 0xa261a231a6b8a297a1b561b5a693659386716340ba9771946094a7b3ba73b951b340b14091409130b974b07490747364b0439072a697b476b1656394967492746074764232402140)) = box26397_10_gram50_run0 := by decide +kernel

private def box26397_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram50_run0.bind (run row26397Orientation.signs 4 0xa261a231a6b8a297))).map Grid.toRows)
private def box26397_10_gram50_run32 : Option (Grid 12) := box26397_10_gram50_run32Rows.map Grid.ofRows
private theorem box26397_10_gram50_run32_eq : (box26397_10_gram50_run0.bind (run row26397Orientation.signs 4 0xa261a231a6b8a297)) = box26397_10_gram50_run32 := by decide +kernel

private theorem box26397_10_gram50_run : box26397_10_gram49_left.bind (run row26397Orientation.signs 36 0xa261a231a6b8a297a1b561b5a693659386716340ba9771946094a7b3ba73b951b340b14091409130b974b07490747364b0439072a697b476b1656394967492746074764232402140) = box26397_10_gram50_run32 :=
  run_from_eq row26397Orientation.signs 32 4 0xa261a231a6b8a297a1b561b5a693659386716340ba9771946094a7b3ba73b951b340b14091409130b974b07490747364b0439072a697b476b1656394967492746074764232402140 box26397_10_gram50_run0_eq (box26397_10_gram50_run32_eq)

def box26397_10_gram50 : Tree 12 := .close 36 0xa261a231a6b8a297a1b561b5a693659386716340ba9771946094a7b3ba73b951b340b14091409130b974b07490747364b0439072a697b476b1656394967492746074764232402140
private theorem box26397_10_gram50_checked : box26397_10_gram50.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram50_run (by decide +kernel)

private def box26397_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram49_right.bind (run row26397Orientation.signs 3 0x907490727042))).map Grid.toRows)
private def box26397_10_gram51_run0 : Option (Grid 12) := box26397_10_gram51_run0Rows.map Grid.ofRows
private theorem box26397_10_gram51_run0_eq : (box26397_10_gram49_right.bind (run row26397Orientation.signs 3 0x907490727042)) = box26397_10_gram51_run0 := by decide +kernel

private theorem box26397_10_gram51_run : box26397_10_gram49_right.bind (run row26397Orientation.signs 3 0x907490727042) = box26397_10_gram51_run0 :=
  box26397_10_gram51_run0_eq

def box26397_10_gram51 : Tree 12 := .close 3 0x907490727042
private theorem box26397_10_gram51_checked : box26397_10_gram51.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box26397_10_gram51_run (by decide +kernel)

def box26397_10_gram49 : Tree 12 := .split 4 0x70b4b043b476a784 2 4 (-115077285501678) box26397_10_gram50 box26397_10_gram51
private theorem box26397_10_gram49_checked : box26397_10_gram49.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram48_left = true :=
  Tree.checkToFrom_split_eq box26397_10_gram49_run box26397_10_gram49_left_eq box26397_10_gram49_right_eq box26397_10_gram50_checked box26397_10_gram51_checked

private def box26397_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram48_right.bind (run row26397Orientation.signs 16 0xa297a7b3b0747364a293b0438043b34084b7b976b476639496749274b0747642))).map Grid.toRows)
private def box26397_10_gram52_run0 : Option (Grid 12) := box26397_10_gram52_run0Rows.map Grid.ofRows
private theorem box26397_10_gram52_run0_eq : (box26397_10_gram48_right.bind (run row26397Orientation.signs 16 0xa297a7b3b0747364a293b0438043b34084b7b976b476639496749274b0747642)) = box26397_10_gram52_run0 := by decide +kernel

private theorem box26397_10_gram52_run : box26397_10_gram48_right.bind (run row26397Orientation.signs 16 0xa297a7b3b0747364a293b0438043b34084b7b976b476639496749274b0747642) = box26397_10_gram52_run0 :=
  box26397_10_gram52_run0_eq

private def box26397_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram52_run0 0 0 2 4 (-115077285501678) false).map Grid.toRows)
private def box26397_10_gram52_left : Option (Grid 12) := box26397_10_gram52_leftRows.map Grid.ofRows
private theorem box26397_10_gram52_left_eq : splitChild? row26397Orientation.signs box26397_10_gram52_run0 0 0 2 4 (-115077285501678) false = box26397_10_gram52_left := by decide +kernel

private def box26397_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram52_run0 0 0 2 4 (-115077285501678) true).map Grid.toRows)
private def box26397_10_gram52_right : Option (Grid 12) := box26397_10_gram52_rightRows.map Grid.ofRows
private theorem box26397_10_gram52_right_eq : splitChild? row26397Orientation.signs box26397_10_gram52_run0 0 0 2 4 (-115077285501678) true = box26397_10_gram52_right := by decide +kernel

private def box26397_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram52_left.bind (run row26397Orientation.signs 28 0xa32121a8a2978297a1b5ba93b340b140b9a898b7ba97b9749874b074a7b3a293b043ba81b340b14084b7b476927473647642a13232402140))).map Grid.toRows)
private def box26397_10_gram53_run0 : Option (Grid 12) := box26397_10_gram53_run0Rows.map Grid.ofRows
private theorem box26397_10_gram53_run0_eq : (box26397_10_gram52_left.bind (run row26397Orientation.signs 28 0xa32121a8a2978297a1b5ba93b340b140b9a898b7ba97b9749874b074a7b3a293b043ba81b340b14084b7b476927473647642a13232402140)) = box26397_10_gram53_run0 := by decide +kernel

private theorem box26397_10_gram53_run : box26397_10_gram52_left.bind (run row26397Orientation.signs 28 0xa32121a8a2978297a1b5ba93b340b140b9a898b7ba97b9749874b074a7b3a293b043ba81b340b14084b7b476927473647642a13232402140) = box26397_10_gram53_run0 :=
  box26397_10_gram53_run0_eq

def box26397_10_gram53 : Tree 12 := .close 28 0xa32121a8a2978297a1b5ba93b340b140b9a898b7ba97b9749874b074a7b3a293b043ba81b340b14084b7b476927473647642a13232402140
private theorem box26397_10_gram53_checked : box26397_10_gram53.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram52_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram53_run (by decide +kernel)

private def box26397_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram52_right.bind (run row26397Orientation.signs 3 0x10b8b0747042))).map Grid.toRows)
private def box26397_10_gram54_run0 : Option (Grid 12) := box26397_10_gram54_run0Rows.map Grid.ofRows
private theorem box26397_10_gram54_run0_eq : (box26397_10_gram52_right.bind (run row26397Orientation.signs 3 0x10b8b0747042)) = box26397_10_gram54_run0 := by decide +kernel

private theorem box26397_10_gram54_run : box26397_10_gram52_right.bind (run row26397Orientation.signs 3 0x10b8b0747042) = box26397_10_gram54_run0 :=
  box26397_10_gram54_run0_eq

def box26397_10_gram54 : Tree 12 := .close 3 0x10b8b0747042
private theorem box26397_10_gram54_checked : box26397_10_gram54.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box26397_10_gram54_run (by decide +kernel)

def box26397_10_gram52 : Tree 12 := .split 16 0xa297a7b3b0747364a293b0438043b34084b7b976b476639496749274b0747642 2 4 (-115077285501678) box26397_10_gram53 box26397_10_gram54
private theorem box26397_10_gram52_checked : box26397_10_gram52.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram48_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram52_run box26397_10_gram52_left_eq box26397_10_gram52_right_eq box26397_10_gram53_checked box26397_10_gram54_checked

def box26397_10_gram48 : Tree 12 := .split 4 0xb964b47696747642 4 7 (-58801836223724) box26397_10_gram49 box26397_10_gram52
private theorem box26397_10_gram48_checked : box26397_10_gram48.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram48_run box26397_10_gram48_left_eq box26397_10_gram48_right_eq box26397_10_gram49_checked box26397_10_gram52_checked

def box26397_10_gram44 : Tree 12 := .split 2 0xa2979274 2 4 (-123583310315127) box26397_10_gram45 box26397_10_gram48
private theorem box26397_10_gram44_checked : box26397_10_gram44.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box26397_10_gram44_run box26397_10_gram44_left_eq box26397_10_gram44_right_eq box26397_10_gram45_checked box26397_10_gram48_checked

private theorem box26397_10_gram55_run : box26397_10_gram43_right.bind (run row26397Orientation.signs 0 0x0) = box26397_10_gram43_right :=
  run_from_zero row26397Orientation.signs 0 box26397_10_gram43_right

private def box26397_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram43_right 0 0 2 4 (-123583310315127) false).map Grid.toRows)
private def box26397_10_gram55_left : Option (Grid 12) := box26397_10_gram55_leftRows.map Grid.ofRows
private theorem box26397_10_gram55_left_eq : splitChild? row26397Orientation.signs box26397_10_gram43_right 0 0 2 4 (-123583310315127) false = box26397_10_gram55_left := by decide +kernel

private def box26397_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram43_right 0 0 2 4 (-123583310315127) true).map Grid.toRows)
private def box26397_10_gram55_right : Option (Grid 12) := box26397_10_gram55_rightRows.map Grid.ofRows
private theorem box26397_10_gram55_right_eq : splitChild? row26397Orientation.signs box26397_10_gram43_right 0 0 2 4 (-123583310315127) true = box26397_10_gram55_right := by decide +kernel

private def box26397_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram55_left.bind (run row26397Orientation.signs 16 0xb940b074b964a293b04390729642b47692747364764270426042632132402140))).map Grid.toRows)
private def box26397_10_gram56_run0 : Option (Grid 12) := box26397_10_gram56_run0Rows.map Grid.ofRows
private theorem box26397_10_gram56_run0_eq : (box26397_10_gram55_left.bind (run row26397Orientation.signs 16 0xb940b074b964a293b04390729642b47692747364764270426042632132402140)) = box26397_10_gram56_run0 := by decide +kernel

private theorem box26397_10_gram56_run : box26397_10_gram55_left.bind (run row26397Orientation.signs 16 0xb940b074b964a293b04390729642b47692747364764270426042632132402140) = box26397_10_gram56_run0 :=
  box26397_10_gram56_run0_eq

private def box26397_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram56_run0 0 0 4 7 (-35871091317408) false).map Grid.toRows)
private def box26397_10_gram56_left : Option (Grid 12) := box26397_10_gram56_leftRows.map Grid.ofRows
private theorem box26397_10_gram56_left_eq : splitChild? row26397Orientation.signs box26397_10_gram56_run0 0 0 4 7 (-35871091317408) false = box26397_10_gram56_left := by decide +kernel

private def box26397_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram56_run0 0 0 4 7 (-35871091317408) true).map Grid.toRows)
private def box26397_10_gram56_right : Option (Grid 12) := box26397_10_gram56_rightRows.map Grid.ofRows
private theorem box26397_10_gram56_right_eq : splitChild? row26397Orientation.signs box26397_10_gram56_run0 0 0 4 7 (-35871091317408) true = box26397_10_gram56_right := by decide +kernel

private def box26397_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram56_left.bind (run row26397Orientation.signs 21 0xa271a761a231a697a297a1b5b1746174a7b3ba93ba81b340b14071407130b976b476b974967473647642))).map Grid.toRows)
private def box26397_10_gram57_run0 : Option (Grid 12) := box26397_10_gram57_run0Rows.map Grid.ofRows
private theorem box26397_10_gram57_run0_eq : (box26397_10_gram56_left.bind (run row26397Orientation.signs 21 0xa271a761a231a697a297a1b5b1746174a7b3ba93ba81b340b14071407130b976b476b974967473647642)) = box26397_10_gram57_run0 := by decide +kernel

private theorem box26397_10_gram57_run : box26397_10_gram56_left.bind (run row26397Orientation.signs 21 0xa271a761a231a697a297a1b5b1746174a7b3ba93ba81b340b14071407130b976b476b974967473647642) = box26397_10_gram57_run0 :=
  box26397_10_gram57_run0_eq

def box26397_10_gram57 : Tree 12 := .close 21 0xa271a761a231a697a297a1b5b1746174a7b3ba93ba81b340b14071407130b976b476b974967473647642
private theorem box26397_10_gram57_checked : box26397_10_gram57.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram56_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram57_run (by decide +kernel)

private def box26397_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram56_right.bind (run row26397Orientation.signs 30 0x746276a1a671a631a3216321a6b8a697a1b5b1746174ba93a1328671b340634071407130a297b976b476b9749674b0746074a7937642714270427340))).map Grid.toRows)
private def box26397_10_gram58_run0 : Option (Grid 12) := box26397_10_gram58_run0Rows.map Grid.ofRows
private theorem box26397_10_gram58_run0_eq : (box26397_10_gram56_right.bind (run row26397Orientation.signs 30 0x746276a1a671a631a3216321a6b8a697a1b5b1746174ba93a1328671b340634071407130a297b976b476b9749674b0746074a7937642714270427340)) = box26397_10_gram58_run0 := by decide +kernel

private theorem box26397_10_gram58_run : box26397_10_gram56_right.bind (run row26397Orientation.signs 30 0x746276a1a671a631a3216321a6b8a697a1b5b1746174ba93a1328671b340634071407130a297b976b476b9749674b0746074a7937642714270427340) = box26397_10_gram58_run0 :=
  box26397_10_gram58_run0_eq

def box26397_10_gram58 : Tree 12 := .close 30 0x746276a1a671a631a3216321a6b8a697a1b5b1746174ba93a1328671b340634071407130a297b976b476b9749674b0746074a7937642714270427340
private theorem box26397_10_gram58_checked : box26397_10_gram58.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram56_right = true :=
  Tree.checkToFrom_close_eq box26397_10_gram58_run (by decide +kernel)

def box26397_10_gram56 : Tree 12 := .split 16 0xb940b074b964a293b04390729642b47692747364764270426042632132402140 4 7 (-35871091317408) box26397_10_gram57 box26397_10_gram58
private theorem box26397_10_gram56_checked : box26397_10_gram56.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram55_left = true :=
  Tree.checkToFrom_split_eq box26397_10_gram56_run box26397_10_gram56_left_eq box26397_10_gram56_right_eq box26397_10_gram57_checked box26397_10_gram58_checked

private def box26397_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram55_right.bind (run row26397Orientation.signs 9 0x75a9a79373b4b340b074b043b47692747642))).map Grid.toRows)
private def box26397_10_gram59_run0 : Option (Grid 12) := box26397_10_gram59_run0Rows.map Grid.ofRows
private theorem box26397_10_gram59_run0_eq : (box26397_10_gram55_right.bind (run row26397Orientation.signs 9 0x75a9a79373b4b340b074b043b47692747642)) = box26397_10_gram59_run0 := by decide +kernel

private theorem box26397_10_gram59_run : box26397_10_gram55_right.bind (run row26397Orientation.signs 9 0x75a9a79373b4b340b074b043b47692747642) = box26397_10_gram59_run0 :=
  box26397_10_gram59_run0_eq

private def box26397_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram59_run0 0 0 4 7 (-35871091317408) false).map Grid.toRows)
private def box26397_10_gram59_left : Option (Grid 12) := box26397_10_gram59_leftRows.map Grid.ofRows
private theorem box26397_10_gram59_left_eq : splitChild? row26397Orientation.signs box26397_10_gram59_run0 0 0 4 7 (-35871091317408) false = box26397_10_gram59_left := by decide +kernel

private def box26397_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram59_run0 0 0 4 7 (-35871091317408) true).map Grid.toRows)
private def box26397_10_gram59_right : Option (Grid 12) := box26397_10_gram59_rightRows.map Grid.ofRows
private theorem box26397_10_gram59_right_eq : splitChild? row26397Orientation.signs box26397_10_gram59_run0 0 0 4 7 (-35871091317408) true = box26397_10_gram59_right := by decide +kernel

private def box26397_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram59_left.bind (run row26397Orientation.signs 17 0xb16565b175a9b165a79365b1b16573b4b340b14070b4b074b043804384b7b4767642))).map Grid.toRows)
private def box26397_10_gram60_run0 : Option (Grid 12) := box26397_10_gram60_run0Rows.map Grid.ofRows
private theorem box26397_10_gram60_run0_eq : (box26397_10_gram59_left.bind (run row26397Orientation.signs 17 0xb16565b175a9b165a79365b1b16573b4b340b14070b4b074b043804384b7b4767642)) = box26397_10_gram60_run0 := by decide +kernel

private theorem box26397_10_gram60_run : box26397_10_gram59_left.bind (run row26397Orientation.signs 17 0xb16565b175a9b165a79365b1b16573b4b340b14070b4b074b043804384b7b4767642) = box26397_10_gram60_run0 :=
  box26397_10_gram60_run0_eq

private def box26397_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram60_run0 0 0 2 4 (-115077285501678) false).map Grid.toRows)
private def box26397_10_gram60_left : Option (Grid 12) := box26397_10_gram60_leftRows.map Grid.ofRows
private theorem box26397_10_gram60_left_eq : splitChild? row26397Orientation.signs box26397_10_gram60_run0 0 0 2 4 (-115077285501678) false = box26397_10_gram60_left := by decide +kernel

private def box26397_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram60_run0 0 0 2 4 (-115077285501678) true).map Grid.toRows)
private def box26397_10_gram60_right : Option (Grid 12) := box26397_10_gram60_rightRows.map Grid.ofRows
private theorem box26397_10_gram60_right_eq : splitChild? row26397Orientation.signs box26397_10_gram60_run0 0 0 2 4 (-115077285501678) true = box26397_10_gram60_right := by decide +kernel

private def box26397_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram60_left.bind (run row26397Orientation.signs 16 0xb7517541753154b0b7407340b14071407130b476b07450939072764271427042))).map Grid.toRows)
private def box26397_10_gram61_run0 : Option (Grid 12) := box26397_10_gram61_run0Rows.map Grid.ofRows
private theorem box26397_10_gram61_run0_eq : (box26397_10_gram60_left.bind (run row26397Orientation.signs 16 0xb7517541753154b0b7407340b14071407130b476b07450939072764271427042)) = box26397_10_gram61_run0 := by decide +kernel

private theorem box26397_10_gram61_run : box26397_10_gram60_left.bind (run row26397Orientation.signs 16 0xb7517541753154b0b7407340b14071407130b476b07450939072764271427042) = box26397_10_gram61_run0 :=
  box26397_10_gram61_run0_eq

def box26397_10_gram61 : Tree 12 := .close 16 0xb7517541753154b0b7407340b14071407130b476b07450939072764271427042
private theorem box26397_10_gram61_checked : box26397_10_gram61.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram61_run (by decide +kernel)

private def box26397_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram60_right.bind (run row26397Orientation.signs 3 0x10b8b0747042))).map Grid.toRows)
private def box26397_10_gram62_run0 : Option (Grid 12) := box26397_10_gram62_run0Rows.map Grid.ofRows
private theorem box26397_10_gram62_run0_eq : (box26397_10_gram60_right.bind (run row26397Orientation.signs 3 0x10b8b0747042)) = box26397_10_gram62_run0 := by decide +kernel

private theorem box26397_10_gram62_run : box26397_10_gram60_right.bind (run row26397Orientation.signs 3 0x10b8b0747042) = box26397_10_gram62_run0 :=
  box26397_10_gram62_run0_eq

def box26397_10_gram62 : Tree 12 := .close 3 0x10b8b0747042
private theorem box26397_10_gram62_checked : box26397_10_gram62.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box26397_10_gram62_run (by decide +kernel)

def box26397_10_gram60 : Tree 12 := .split 17 0xb16565b175a9b165a79365b1b16573b4b340b14070b4b074b043804384b7b4767642 2 4 (-115077285501678) box26397_10_gram61 box26397_10_gram62
private theorem box26397_10_gram60_checked : box26397_10_gram60.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box26397_10_gram60_run box26397_10_gram60_left_eq box26397_10_gram60_right_eq box26397_10_gram61_checked box26397_10_gram62_checked

private def box26397_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram59_right.bind (run row26397Orientation.signs 24 0x50b4b094509495b354b3b9a3ba53b04350b154717531b940b3407340b14071407130b4765476b974b074907276427042))).map Grid.toRows)
private def box26397_10_gram63_run0 : Option (Grid 12) := box26397_10_gram63_run0Rows.map Grid.ofRows
private theorem box26397_10_gram63_run0_eq : (box26397_10_gram59_right.bind (run row26397Orientation.signs 24 0x50b4b094509495b354b3b9a3ba53b04350b154717531b940b3407340b14071407130b4765476b974b074907276427042)) = box26397_10_gram63_run0 := by decide +kernel

private theorem box26397_10_gram63_run : box26397_10_gram59_right.bind (run row26397Orientation.signs 24 0x50b4b094509495b354b3b9a3ba53b04350b154717531b940b3407340b14071407130b4765476b974b074907276427042) = box26397_10_gram63_run0 :=
  box26397_10_gram63_run0_eq

def box26397_10_gram63 : Tree 12 := .close 24 0x50b4b094509495b354b3b9a3ba53b04350b154717531b940b3407340b14071407130b4765476b974b074907276427042
private theorem box26397_10_gram63_checked : box26397_10_gram63.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box26397_10_gram63_run (by decide +kernel)

def box26397_10_gram59 : Tree 12 := .split 9 0x75a9a79373b4b340b074b043b47692747642 4 7 (-35871091317408) box26397_10_gram60 box26397_10_gram63
private theorem box26397_10_gram59_checked : box26397_10_gram59.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram55_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram59_run box26397_10_gram59_left_eq box26397_10_gram59_right_eq box26397_10_gram60_checked box26397_10_gram63_checked

def box26397_10_gram55 : Tree 12 := .split 0 0x0 2 4 (-123583310315127) box26397_10_gram56 box26397_10_gram59
private theorem box26397_10_gram55_checked : box26397_10_gram55.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram43_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram55_run box26397_10_gram55_left_eq box26397_10_gram55_right_eq box26397_10_gram56_checked box26397_10_gram59_checked

def box26397_10_gram43 : Tree 12 := .split 0 0x0 4 7 (-47336463770566) box26397_10_gram44 box26397_10_gram55
private theorem box26397_10_gram43_checked : box26397_10_gram43.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram41_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram43_run box26397_10_gram43_left_eq box26397_10_gram43_right_eq box26397_10_gram44_checked box26397_10_gram55_checked

def box26397_10_gram41 : Tree 12 := .split 0 0x0 2 4 (-140595359942025) box26397_10_gram42 box26397_10_gram43
private theorem box26397_10_gram41_checked : box26397_10_gram41.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram41_run box26397_10_gram41_left_eq box26397_10_gram41_right_eq box26397_10_gram42_checked box26397_10_gram43_checked

def box26397_10_gram23 : Tree 12 := .split 1 0x2140 4 7 (-70267208676881) box26397_10_gram24 box26397_10_gram41
theorem box26397_10_gram23_checked : box26397_10_gram23.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box26397_10_gram23_run box26397_10_gram23_left_eq box26397_10_gram23_right_eq box26397_10_gram24_checked box26397_10_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
