module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box11.Bounds

/-! # Gram checks for row 26397 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26397_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram23_left.bind (run row26397Orientation.signs 1 0xa784))).map Grid.toRows)
private def box26397_11_gram24_run0 : Option (Grid 12) := box26397_11_gram24_run0Rows.map Grid.ofRows
private theorem box26397_11_gram24_run0_eq : (box26397_11_gram23_left.bind (run row26397Orientation.signs 1 0xa784)) = box26397_11_gram24_run0 := by decide +kernel

private theorem box26397_11_gram24_run : box26397_11_gram23_left.bind (run row26397Orientation.signs 1 0xa784) = box26397_11_gram24_run0 :=
  box26397_11_gram24_run0_eq

private def box26397_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram24_run0 0 0 2 4 (-139520220135409) false).map Grid.toRows)
private def box26397_11_gram24_left : Option (Grid 12) := box26397_11_gram24_leftRows.map Grid.ofRows
private theorem box26397_11_gram24_left_eq : splitChild? row26397Orientation.signs box26397_11_gram24_run0 0 0 2 4 (-139520220135409) false = box26397_11_gram24_left := by decide +kernel

private def box26397_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram24_run0 0 0 2 4 (-139520220135409) true).map Grid.toRows)
private def box26397_11_gram24_right : Option (Grid 12) := box26397_11_gram24_rightRows.map Grid.ofRows
private theorem box26397_11_gram24_right_eq : splitChild? row26397Orientation.signs box26397_11_gram24_run0 0 0 2 4 (-139520220135409) true = box26397_11_gram24_right := by decide +kernel

private def box26397_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram24_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_11_gram25_run0 : Option (Grid 12) := box26397_11_gram25_run0Rows.map Grid.ofRows
private theorem box26397_11_gram25_run0_eq : (box26397_11_gram24_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_11_gram25_run0 := by decide +kernel

private theorem box26397_11_gram25_run : box26397_11_gram24_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_11_gram25_run0 :=
  box26397_11_gram25_run0_eq

def box26397_11_gram25 : Tree 12 := .close 1 0x4120
private theorem box26397_11_gram25_checked : box26397_11_gram25.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram25_run (by decide +kernel)

private theorem box26397_11_gram26_run : box26397_11_gram24_right.bind (run row26397Orientation.signs 0 0x0) = box26397_11_gram24_right :=
  run_from_zero row26397Orientation.signs 0 box26397_11_gram24_right

private def box26397_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram24_right 0 0 4 7 (-94017899261327) false).map Grid.toRows)
private def box26397_11_gram26_left : Option (Grid 12) := box26397_11_gram26_leftRows.map Grid.ofRows
private theorem box26397_11_gram26_left_eq : splitChild? row26397Orientation.signs box26397_11_gram24_right 0 0 4 7 (-94017899261327) false = box26397_11_gram26_left := by decide +kernel

private def box26397_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram24_right 0 0 4 7 (-94017899261327) true).map Grid.toRows)
private def box26397_11_gram26_right : Option (Grid 12) := box26397_11_gram26_rightRows.map Grid.ofRows
private theorem box26397_11_gram26_right_eq : splitChild? row26397Orientation.signs box26397_11_gram24_right 0 0 4 7 (-94017899261327) true = box26397_11_gram26_right := by decide +kernel

private def box26397_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram26_left.bind (run row26397Orientation.signs 5 0xb1655293a297a7849274))).map Grid.toRows)
private def box26397_11_gram27_run0 : Option (Grid 12) := box26397_11_gram27_run0Rows.map Grid.ofRows
private theorem box26397_11_gram27_run0_eq : (box26397_11_gram26_left.bind (run row26397Orientation.signs 5 0xb1655293a297a7849274)) = box26397_11_gram27_run0 := by decide +kernel

private theorem box26397_11_gram27_run : box26397_11_gram26_left.bind (run row26397Orientation.signs 5 0xb1655293a297a7849274) = box26397_11_gram27_run0 :=
  box26397_11_gram27_run0_eq

private def box26397_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram27_run0 0 0 2 4 (-122887341488158) false).map Grid.toRows)
private def box26397_11_gram27_left : Option (Grid 12) := box26397_11_gram27_leftRows.map Grid.ofRows
private theorem box26397_11_gram27_left_eq : splitChild? row26397Orientation.signs box26397_11_gram27_run0 0 0 2 4 (-122887341488158) false = box26397_11_gram27_left := by decide +kernel

private def box26397_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram27_run0 0 0 2 4 (-122887341488158) true).map Grid.toRows)
private def box26397_11_gram27_right : Option (Grid 12) := box26397_11_gram27_rightRows.map Grid.ofRows
private theorem box26397_11_gram27_right_eq : splitChild? row26397Orientation.signs box26397_11_gram27_run0 0 0 2 4 (-122887341488158) true = box26397_11_gram27_right := by decide +kernel

private def box26397_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram27_left.bind (run row26397Orientation.signs 32 0x60b960b7b096b076b9a590b470b4b0946094967476b1b761b951b041b94095405410b1a5a132a2b150b1b261b041ba97a1b5b1a5b043a132a2b1b261b951b341ba97b1a5a132b95195405410a1b5b1a5a253a1325021a240ba97b176a1b5a7845293a0437132a4b8b9a898b7ba97b9a5ba74b974b274b96473649841a4906340914084b7b4766094a293a0429042b471904163947194967492747164a29376427042a4325432913232402140))).map Grid.toRows)
private def box26397_11_gram28_run0 : Option (Grid 12) := box26397_11_gram28_run0Rows.map Grid.ofRows
private theorem box26397_11_gram28_run0_eq : (box26397_11_gram27_left.bind (run row26397Orientation.signs 32 0x60b960b7b096b076b9a590b470b4b0946094967476b1b761b951b041b94095405410b1a5a132a2b150b1b261b041ba97a1b5b1a5b043a132a2b1b261b951b341ba97b1a5a132b95195405410a1b5b1a5a253a1325021a240ba97b176a1b5a7845293a0437132a4b8b9a898b7ba97b9a5ba74b974b274b96473649841a4906340914084b7b4766094a293a0429042b471904163947194967492747164a29376427042a4325432913232402140)) = box26397_11_gram28_run0 := by decide +kernel

private def box26397_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram28_run0.bind (run row26397Orientation.signs 32 0x60b960b7b096b076b9a590b470b4b0946094967476b1b761b951b041b94095405410b1a5a132a2b150b1b261b041ba97a1b5b1a5b043a132a2b1b261b951b341ba97b1a5a132b95195405410a1b5b1a5a253a1325021a240ba97b176a1b5a7845293a0437132a4b8b9a898b7))).map Grid.toRows)
private def box26397_11_gram28_run32 : Option (Grid 12) := box26397_11_gram28_run32Rows.map Grid.ofRows
private theorem box26397_11_gram28_run32_eq : (box26397_11_gram28_run0.bind (run row26397Orientation.signs 32 0x60b960b7b096b076b9a590b470b4b0946094967476b1b761b951b041b94095405410b1a5a132a2b150b1b261b041ba97a1b5b1a5b043a132a2b1b261b951b341ba97b1a5a132b95195405410a1b5b1a5a253a1325021a240ba97b176a1b5a7845293a0437132a4b8b9a898b7)) = box26397_11_gram28_run32 := by decide +kernel

private def box26397_11_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram28_run32.bind (run row26397Orientation.signs 22 0x60b960b7b096b076b9a590b470b4b0946094967476b1b761b951b041b94095405410b1a5a132a2b150b1b261))).map Grid.toRows)
private def box26397_11_gram28_run64 : Option (Grid 12) := box26397_11_gram28_run64Rows.map Grid.ofRows
private theorem box26397_11_gram28_run64_eq : (box26397_11_gram28_run32.bind (run row26397Orientation.signs 22 0x60b960b7b096b076b9a590b470b4b0946094967476b1b761b951b041b94095405410b1a5a132a2b150b1b261)) = box26397_11_gram28_run64 := by decide +kernel

private theorem box26397_11_gram28_run : box26397_11_gram27_left.bind (run row26397Orientation.signs 86 0x60b960b7b096b076b9a590b470b4b0946094967476b1b761b951b041b94095405410b1a5a132a2b150b1b261b041ba97a1b5b1a5b043a132a2b1b261b951b341ba97b1a5a132b95195405410a1b5b1a5a253a1325021a240ba97b176a1b5a7845293a0437132a4b8b9a898b7ba97b9a5ba74b974b274b96473649841a4906340914084b7b4766094a293a0429042b471904163947194967492747164a29376427042a4325432913232402140) = box26397_11_gram28_run64 :=
  run_from_eq row26397Orientation.signs 32 54 0x60b960b7b096b076b9a590b470b4b0946094967476b1b761b951b041b94095405410b1a5a132a2b150b1b261b041ba97a1b5b1a5b043a132a2b1b261b951b341ba97b1a5a132b95195405410a1b5b1a5a253a1325021a240ba97b176a1b5a7845293a0437132a4b8b9a898b7ba97b9a5ba74b974b274b96473649841a4906340914084b7b4766094a293a0429042b471904163947194967492747164a29376427042a4325432913232402140 box26397_11_gram28_run0_eq (run_from_eq row26397Orientation.signs 32 22 0x60b960b7b096b076b9a590b470b4b0946094967476b1b761b951b041b94095405410b1a5a132a2b150b1b261b041ba97a1b5b1a5b043a132a2b1b261b951b341ba97b1a5a132b95195405410a1b5b1a5a253a1325021a240ba97b176a1b5a7845293a0437132a4b8b9a898b7 box26397_11_gram28_run32_eq (box26397_11_gram28_run64_eq))

def box26397_11_gram28 : Tree 12 := .close 86 0x60b960b7b096b076b9a590b470b4b0946094967476b1b761b951b041b94095405410b1a5a132a2b150b1b261b041ba97a1b5b1a5b043a132a2b1b261b951b341ba97b1a5a132b95195405410a1b5b1a5a253a1325021a240ba97b176a1b5a7845293a0437132a4b8b9a898b7ba97b9a5ba74b974b274b96473649841a4906340914084b7b4766094a293a0429042b471904163947194967492747164a29376427042a4325432913232402140
private theorem box26397_11_gram28_checked : box26397_11_gram28.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram28_run (by decide +kernel)

private def box26397_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram27_right.bind (run row26397Orientation.signs 21 0xb964b4767581b47190417194a29352939132713271203210219470947364904291326394967492747642))).map Grid.toRows)
private def box26397_11_gram29_run0 : Option (Grid 12) := box26397_11_gram29_run0Rows.map Grid.ofRows
private theorem box26397_11_gram29_run0_eq : (box26397_11_gram27_right.bind (run row26397Orientation.signs 21 0xb964b4767581b47190417194a29352939132713271203210219470947364904291326394967492747642)) = box26397_11_gram29_run0 := by decide +kernel

private theorem box26397_11_gram29_run : box26397_11_gram27_right.bind (run row26397Orientation.signs 21 0xb964b4767581b47190417194a29352939132713271203210219470947364904291326394967492747642) = box26397_11_gram29_run0 :=
  box26397_11_gram29_run0_eq

private def box26397_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram29_run0 0 0 4 7 (-105438220737365) false).map Grid.toRows)
private def box26397_11_gram29_left : Option (Grid 12) := box26397_11_gram29_leftRows.map Grid.ofRows
private theorem box26397_11_gram29_left_eq : splitChild? row26397Orientation.signs box26397_11_gram29_run0 0 0 4 7 (-105438220737365) false = box26397_11_gram29_left := by decide +kernel

private def box26397_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram29_run0 0 0 4 7 (-105438220737365) true).map Grid.toRows)
private def box26397_11_gram29_right : Option (Grid 12) := box26397_11_gram29_rightRows.map Grid.ofRows
private theorem box26397_11_gram29_right_eq : splitChild? row26397Orientation.signs box26397_11_gram29_run0 0 0 4 7 (-105438220737365) true = box26397_11_gram29_right := by decide +kernel

private def box26397_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram29_left.bind (run row26397Orientation.signs 19 0xb2949274b26474b9b497b796b9a5ba74b974953232403210a497b4762194a784967492747642))).map Grid.toRows)
private def box26397_11_gram30_run0 : Option (Grid 12) := box26397_11_gram30_run0Rows.map Grid.ofRows
private theorem box26397_11_gram30_run0_eq : (box26397_11_gram29_left.bind (run row26397Orientation.signs 19 0xb2949274b26474b9b497b796b9a5ba74b974953232403210a497b4762194a784967492747642)) = box26397_11_gram30_run0 := by decide +kernel

private theorem box26397_11_gram30_run : box26397_11_gram29_left.bind (run row26397Orientation.signs 19 0xb2949274b26474b9b497b796b9a5ba74b974953232403210a497b4762194a784967492747642) = box26397_11_gram30_run0 :=
  box26397_11_gram30_run0_eq

def box26397_11_gram30 : Tree 12 := .close 19 0xb2949274b26474b9b497b796b9a5ba74b974953232403210a497b4762194a784967492747642
private theorem box26397_11_gram30_checked : box26397_11_gram30.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram30_run (by decide +kernel)

private def box26397_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram29_right.bind (run row26397Orientation.signs 32 0xa096a6b590b4a0949674a04276b165b16571b041a04175b9a4b871b6a1b5b9a5b1a5a293953275328432a132a4903240ba97b176a1b5a784326463406140a4b8b9a8ba97ba73a253a04260428271b3407140b9a898b7b076ba74b9749874b07490747364a2935293b04360727042a4326340321084b7b387b4766394219470949674927473647642))).map Grid.toRows)
private def box26397_11_gram31_run0 : Option (Grid 12) := box26397_11_gram31_run0Rows.map Grid.ofRows
private theorem box26397_11_gram31_run0_eq : (box26397_11_gram29_right.bind (run row26397Orientation.signs 32 0xa096a6b590b4a0949674a04276b165b16571b041a04175b9a4b871b6a1b5b9a5b1a5a293953275328432a132a4903240ba97b176a1b5a784326463406140a4b8b9a8ba97ba73a253a04260428271b3407140b9a898b7b076ba74b9749874b07490747364a2935293b04360727042a4326340321084b7b387b4766394219470949674927473647642)) = box26397_11_gram31_run0 := by decide +kernel

private def box26397_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram31_run0.bind (run row26397Orientation.signs 32 0xa096a6b590b4a0949674a04276b165b16571b041a04175b9a4b871b6a1b5b9a5b1a5a293953275328432a132a4903240ba97b176a1b5a784326463406140a4b8b9a8ba97ba73a253))).map Grid.toRows)
private def box26397_11_gram31_run32 : Option (Grid 12) := box26397_11_gram31_run32Rows.map Grid.ofRows
private theorem box26397_11_gram31_run32_eq : (box26397_11_gram31_run0.bind (run row26397Orientation.signs 32 0xa096a6b590b4a0949674a04276b165b16571b041a04175b9a4b871b6a1b5b9a5b1a5a293953275328432a132a4903240ba97b176a1b5a784326463406140a4b8b9a8ba97ba73a253)) = box26397_11_gram31_run32 := by decide +kernel

private def box26397_11_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram31_run32.bind (run row26397Orientation.signs 4 0xa096a6b590b4a094))).map Grid.toRows)
private def box26397_11_gram31_run64 : Option (Grid 12) := box26397_11_gram31_run64Rows.map Grid.ofRows
private theorem box26397_11_gram31_run64_eq : (box26397_11_gram31_run32.bind (run row26397Orientation.signs 4 0xa096a6b590b4a094)) = box26397_11_gram31_run64 := by decide +kernel

private theorem box26397_11_gram31_run : box26397_11_gram29_right.bind (run row26397Orientation.signs 68 0xa096a6b590b4a0949674a04276b165b16571b041a04175b9a4b871b6a1b5b9a5b1a5a293953275328432a132a4903240ba97b176a1b5a784326463406140a4b8b9a8ba97ba73a253a04260428271b3407140b9a898b7b076ba74b9749874b07490747364a2935293b04360727042a4326340321084b7b387b4766394219470949674927473647642) = box26397_11_gram31_run64 :=
  run_from_eq row26397Orientation.signs 32 36 0xa096a6b590b4a0949674a04276b165b16571b041a04175b9a4b871b6a1b5b9a5b1a5a293953275328432a132a4903240ba97b176a1b5a784326463406140a4b8b9a8ba97ba73a253a04260428271b3407140b9a898b7b076ba74b9749874b07490747364a2935293b04360727042a4326340321084b7b387b4766394219470949674927473647642 box26397_11_gram31_run0_eq (run_from_eq row26397Orientation.signs 32 4 0xa096a6b590b4a0949674a04276b165b16571b041a04175b9a4b871b6a1b5b9a5b1a5a293953275328432a132a4903240ba97b176a1b5a784326463406140a4b8b9a8ba97ba73a253 box26397_11_gram31_run32_eq (box26397_11_gram31_run64_eq))

def box26397_11_gram31 : Tree 12 := .close 68 0xa096a6b590b4a0949674a04276b165b16571b041a04175b9a4b871b6a1b5b9a5b1a5a293953275328432a132a4903240ba97b176a1b5a784326463406140a4b8b9a8ba97ba73a253a04260428271b3407140b9a898b7b076ba74b9749874b07490747364a2935293b04360727042a4326340321084b7b387b4766394219470949674927473647642
private theorem box26397_11_gram31_checked : box26397_11_gram31.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram31_run (by decide +kernel)

def box26397_11_gram29 : Tree 12 := .split 21 0xb964b4767581b47190417194a29352939132713271203210219470947364904291326394967492747642 4 7 (-105438220737365) box26397_11_gram30 box26397_11_gram31
private theorem box26397_11_gram29_checked : box26397_11_gram29.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram29_run box26397_11_gram29_left_eq box26397_11_gram29_right_eq box26397_11_gram30_checked box26397_11_gram31_checked

def box26397_11_gram27 : Tree 12 := .split 5 0xb1655293a297a7849274 2 4 (-122887341488158) box26397_11_gram28 box26397_11_gram29
private theorem box26397_11_gram27_checked : box26397_11_gram27.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box26397_11_gram27_run box26397_11_gram27_left_eq box26397_11_gram27_right_eq box26397_11_gram28_checked box26397_11_gram29_checked

private def box26397_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram26_right.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_11_gram32_run0 : Option (Grid 12) := box26397_11_gram32_run0Rows.map Grid.ofRows
private theorem box26397_11_gram32_run0_eq : (box26397_11_gram26_right.bind (run row26397Orientation.signs 1 0x9274)) = box26397_11_gram32_run0 := by decide +kernel

private theorem box26397_11_gram32_run : box26397_11_gram26_right.bind (run row26397Orientation.signs 1 0x9274) = box26397_11_gram32_run0 :=
  box26397_11_gram32_run0_eq

private def box26397_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram32_run0 0 0 2 4 (-122887341488158) false).map Grid.toRows)
private def box26397_11_gram32_left : Option (Grid 12) := box26397_11_gram32_leftRows.map Grid.ofRows
private theorem box26397_11_gram32_left_eq : splitChild? row26397Orientation.signs box26397_11_gram32_run0 0 0 2 4 (-122887341488158) false = box26397_11_gram32_left := by decide +kernel

private def box26397_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram32_run0 0 0 2 4 (-122887341488158) true).map Grid.toRows)
private def box26397_11_gram32_right : Option (Grid 12) := box26397_11_gram32_rightRows.map Grid.ofRows
private theorem box26397_11_gram32_right_eq : splitChild? row26397Orientation.signs box26397_11_gram32_run0 0 0 2 4 (-122887341488158) true = box26397_11_gram32_right := by decide +kernel

private def box26397_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram32_left.bind (run row26397Orientation.signs 12 0x90416340b165639471949674716476426042913232402140))).map Grid.toRows)
private def box26397_11_gram33_run0 : Option (Grid 12) := box26397_11_gram33_run0Rows.map Grid.ofRows
private theorem box26397_11_gram33_run0_eq : (box26397_11_gram32_left.bind (run row26397Orientation.signs 12 0x90416340b165639471949674716476426042913232402140)) = box26397_11_gram33_run0 := by decide +kernel

private theorem box26397_11_gram33_run : box26397_11_gram32_left.bind (run row26397Orientation.signs 12 0x90416340b165639471949674716476426042913232402140) = box26397_11_gram33_run0 :=
  box26397_11_gram33_run0_eq

private def box26397_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram33_run0 0 0 4 7 (-82597577785289) false).map Grid.toRows)
private def box26397_11_gram33_left : Option (Grid 12) := box26397_11_gram33_leftRows.map Grid.ofRows
private theorem box26397_11_gram33_left_eq : splitChild? row26397Orientation.signs box26397_11_gram33_run0 0 0 4 7 (-82597577785289) false = box26397_11_gram33_left := by decide +kernel

private def box26397_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram33_run0 0 0 4 7 (-82597577785289) true).map Grid.toRows)
private def box26397_11_gram33_right : Option (Grid 12) := box26397_11_gram33_rightRows.map Grid.ofRows
private theorem box26397_11_gram33_right_eq : splitChild? row26397Orientation.signs box26397_11_gram33_run0 0 0 4 7 (-82597577785289) true = box26397_11_gram33_right := by decide +kernel

private def box26397_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram33_left.bind (run row26397Orientation.signs 32 0xb051b041b17661b5b1a5ba93a132a261b951a6b8b176a1b561b5b1a5ba74b342a13286715021a490b176b974b2749174b964a6936593a2935293b043a0429042a43271326340a697a297b476639471946094a7849674927473647642b471))).map Grid.toRows)
private def box26397_11_gram34_run0 : Option (Grid 12) := box26397_11_gram34_run0Rows.map Grid.ofRows
private theorem box26397_11_gram34_run0_eq : (box26397_11_gram33_left.bind (run row26397Orientation.signs 32 0xb051b041b17661b5b1a5ba93a132a261b951a6b8b176a1b561b5b1a5ba74b342a13286715021a490b176b974b2749174b964a6936593a2935293b043a0429042a43271326340a697a297b476639471946094a7849674927473647642b471)) = box26397_11_gram34_run0 := by decide +kernel

private def box26397_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram34_run0.bind (run row26397Orientation.signs 15 0xb051b041b17661b5b1a5ba93a132a261b951a6b8b176a1b561b5b1a5ba74))).map Grid.toRows)
private def box26397_11_gram34_run32 : Option (Grid 12) := box26397_11_gram34_run32Rows.map Grid.ofRows
private theorem box26397_11_gram34_run32_eq : (box26397_11_gram34_run0.bind (run row26397Orientation.signs 15 0xb051b041b17661b5b1a5ba93a132a261b951a6b8b176a1b561b5b1a5ba74)) = box26397_11_gram34_run32 := by decide +kernel

private theorem box26397_11_gram34_run : box26397_11_gram33_left.bind (run row26397Orientation.signs 47 0xb051b041b17661b5b1a5ba93a132a261b951a6b8b176a1b561b5b1a5ba74b342a13286715021a490b176b974b2749174b964a6936593a2935293b043a0429042a43271326340a697a297b476639471946094a7849674927473647642b471) = box26397_11_gram34_run32 :=
  run_from_eq row26397Orientation.signs 32 15 0xb051b041b17661b5b1a5ba93a132a261b951a6b8b176a1b561b5b1a5ba74b342a13286715021a490b176b974b2749174b964a6936593a2935293b043a0429042a43271326340a697a297b476639471946094a7849674927473647642b471 box26397_11_gram34_run0_eq (box26397_11_gram34_run32_eq)

def box26397_11_gram34 : Tree 12 := .close 47 0xb051b041b17661b5b1a5ba93a132a261b951a6b8b176a1b561b5b1a5ba74b342a13286715021a490b176b974b2749174b964a6936593a2935293b043a0429042a43271326340a697a297b476639471946094a7849674927473647642b471
private theorem box26397_11_gram34_checked : box26397_11_gram34.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram34_run (by decide +kernel)

private def box26397_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram33_right.bind (run row26397Orientation.signs 32 0xb051b041b14050b9b1a590b4ba93b951b041b1a5ba93b951b340a1b5b1a5ba74b174a793b043a1327132a4909140b974b0749074b9647364a293a0429042a432a297b387b476639496749274736476427042))).map Grid.toRows)
private def box26397_11_gram35_run0 : Option (Grid 12) := box26397_11_gram35_run0Rows.map Grid.ofRows
private theorem box26397_11_gram35_run0_eq : (box26397_11_gram33_right.bind (run row26397Orientation.signs 32 0xb051b041b14050b9b1a590b4ba93b951b041b1a5ba93b951b340a1b5b1a5ba74b174a793b043a1327132a4909140b974b0749074b9647364a293a0429042a432a297b387b476639496749274736476427042)) = box26397_11_gram35_run0 := by decide +kernel

private def box26397_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram35_run0.bind (run row26397Orientation.signs 9 0xb051b041b14050b9b1a590b4ba93b951b041))).map Grid.toRows)
private def box26397_11_gram35_run32 : Option (Grid 12) := box26397_11_gram35_run32Rows.map Grid.ofRows
private theorem box26397_11_gram35_run32_eq : (box26397_11_gram35_run0.bind (run row26397Orientation.signs 9 0xb051b041b14050b9b1a590b4ba93b951b041)) = box26397_11_gram35_run32 := by decide +kernel

private theorem box26397_11_gram35_run : box26397_11_gram33_right.bind (run row26397Orientation.signs 41 0xb051b041b14050b9b1a590b4ba93b951b041b1a5ba93b951b340a1b5b1a5ba74b174a793b043a1327132a4909140b974b0749074b9647364a293a0429042a432a297b387b476639496749274736476427042) = box26397_11_gram35_run32 :=
  run_from_eq row26397Orientation.signs 32 9 0xb051b041b14050b9b1a590b4ba93b951b041b1a5ba93b951b340a1b5b1a5ba74b174a793b043a1327132a4909140b974b0749074b9647364a293a0429042a432a297b387b476639496749274736476427042 box26397_11_gram35_run0_eq (box26397_11_gram35_run32_eq)

def box26397_11_gram35 : Tree 12 := .close 41 0xb051b041b14050b9b1a590b4ba93b951b041b1a5ba93b951b340a1b5b1a5ba74b174a793b043a1327132a4909140b974b0749074b9647364a293a0429042a432a297b387b476639496749274736476427042
private theorem box26397_11_gram35_checked : box26397_11_gram35.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram35_run (by decide +kernel)

def box26397_11_gram33 : Tree 12 := .split 12 0x90416340b165639471949674716476426042913232402140 4 7 (-82597577785289) box26397_11_gram34 box26397_11_gram35
private theorem box26397_11_gram33_checked : box26397_11_gram33.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box26397_11_gram33_run box26397_11_gram33_left_eq box26397_11_gram33_right_eq box26397_11_gram34_checked box26397_11_gram35_checked

private def box26397_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram32_right.bind (run row26397Orientation.signs 5 0x91649064967476427042))).map Grid.toRows)
private def box26397_11_gram36_run0 : Option (Grid 12) := box26397_11_gram36_run0Rows.map Grid.ofRows
private theorem box26397_11_gram36_run0_eq : (box26397_11_gram32_right.bind (run row26397Orientation.signs 5 0x91649064967476427042)) = box26397_11_gram36_run0 := by decide +kernel

private theorem box26397_11_gram36_run : box26397_11_gram32_right.bind (run row26397Orientation.signs 5 0x91649064967476427042) = box26397_11_gram36_run0 :=
  box26397_11_gram36_run0_eq

private def box26397_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram36_run0 0 0 4 7 (-82597577785289) false).map Grid.toRows)
private def box26397_11_gram36_left : Option (Grid 12) := box26397_11_gram36_leftRows.map Grid.ofRows
private theorem box26397_11_gram36_left_eq : splitChild? row26397Orientation.signs box26397_11_gram36_run0 0 0 4 7 (-82597577785289) false = box26397_11_gram36_left := by decide +kernel

private def box26397_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram36_run0 0 0 4 7 (-82597577785289) true).map Grid.toRows)
private def box26397_11_gram36_right : Option (Grid 12) := box26397_11_gram36_rightRows.map Grid.ofRows
private theorem box26397_11_gram36_right_eq : splitChild? row26397Orientation.signs box26397_11_gram36_run0 0 0 4 7 (-82597577785289) true = box26397_11_gram36_right := by decide +kernel

private def box26397_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram36_left.bind (run row26397Orientation.signs 32 0xb1a771b6a1b5b1a5a794a194a761a490a4b8ba97a1b5a4328432a761a0613240a6b8b9a8ba97b176a1b53264a793ba63a042867163406140a6b8b9a8b387b1747364a693a293ba7360428671827198413290b34063409140714061407130b07690746072704298b77094b974b0749074b964b387b4767094736491649072b4718471a697a2976394719470949674927471647642))).map Grid.toRows)
private def box26397_11_gram37_run0 : Option (Grid 12) := box26397_11_gram37_run0Rows.map Grid.ofRows
private theorem box26397_11_gram37_run0_eq : (box26397_11_gram36_left.bind (run row26397Orientation.signs 32 0xb1a771b6a1b5b1a5a794a194a761a490a4b8ba97a1b5a4328432a761a0613240a6b8b9a8ba97b176a1b53264a793ba63a042867163406140a6b8b9a8b387b1747364a693a293ba7360428671827198413290b34063409140714061407130b07690746072704298b77094b974b0749074b964b387b4767094736491649072b4718471a697a2976394719470949674927471647642)) = box26397_11_gram37_run0 := by decide +kernel

private def box26397_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram37_run0.bind (run row26397Orientation.signs 32 0xb1a771b6a1b5b1a5a794a194a761a490a4b8ba97a1b5a4328432a761a0613240a6b8b9a8ba97b176a1b53264a793ba63a042867163406140a6b8b9a8b387b1747364a693a293ba7360428671827198413290b340))).map Grid.toRows)
private def box26397_11_gram37_run32 : Option (Grid 12) := box26397_11_gram37_run32Rows.map Grid.ofRows
private theorem box26397_11_gram37_run32_eq : (box26397_11_gram37_run0.bind (run row26397Orientation.signs 32 0xb1a771b6a1b5b1a5a794a194a761a490a4b8ba97a1b5a4328432a761a0613240a6b8b9a8ba97b176a1b53264a793ba63a042867163406140a6b8b9a8b387b1747364a693a293ba7360428671827198413290b340)) = box26397_11_gram37_run32 := by decide +kernel

private def box26397_11_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram37_run32.bind (run row26397Orientation.signs 10 0xb1a771b6a1b5b1a5a794a194a761a490a4b8ba97))).map Grid.toRows)
private def box26397_11_gram37_run64 : Option (Grid 12) := box26397_11_gram37_run64Rows.map Grid.ofRows
private theorem box26397_11_gram37_run64_eq : (box26397_11_gram37_run32.bind (run row26397Orientation.signs 10 0xb1a771b6a1b5b1a5a794a194a761a490a4b8ba97)) = box26397_11_gram37_run64 := by decide +kernel

private theorem box26397_11_gram37_run : box26397_11_gram36_left.bind (run row26397Orientation.signs 74 0xb1a771b6a1b5b1a5a794a194a761a490a4b8ba97a1b5a4328432a761a0613240a6b8b9a8ba97b176a1b53264a793ba63a042867163406140a6b8b9a8b387b1747364a693a293ba7360428671827198413290b34063409140714061407130b07690746072704298b77094b974b0749074b964b387b4767094736491649072b4718471a697a2976394719470949674927471647642) = box26397_11_gram37_run64 :=
  run_from_eq row26397Orientation.signs 32 42 0xb1a771b6a1b5b1a5a794a194a761a490a4b8ba97a1b5a4328432a761a0613240a6b8b9a8ba97b176a1b53264a793ba63a042867163406140a6b8b9a8b387b1747364a693a293ba7360428671827198413290b34063409140714061407130b07690746072704298b77094b974b0749074b964b387b4767094736491649072b4718471a697a2976394719470949674927471647642 box26397_11_gram37_run0_eq (run_from_eq row26397Orientation.signs 32 10 0xb1a771b6a1b5b1a5a794a194a761a490a4b8ba97a1b5a4328432a761a0613240a6b8b9a8ba97b176a1b53264a793ba63a042867163406140a6b8b9a8b387b1747364a693a293ba7360428671827198413290b340 box26397_11_gram37_run32_eq (box26397_11_gram37_run64_eq))

def box26397_11_gram37 : Tree 12 := .close 74 0xb1a771b6a1b5b1a5a794a194a761a490a4b8ba97a1b5a4328432a761a0613240a6b8b9a8ba97b176a1b53264a793ba63a042867163406140a6b8b9a8b387b1747364a693a293ba7360428671827198413290b34063409140714061407130b07690746072704298b77094b974b0749074b964b387b4767094736491649072b4718471a697a2976394719470949674927471647642
private theorem box26397_11_gram37_checked : box26397_11_gram37.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram37_run (by decide +kernel)

private def box26397_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram36_right.bind (run row26397Orientation.signs 14 0x914091307094907490727094b96452939072b4766394709492747642))).map Grid.toRows)
private def box26397_11_gram38_run0 : Option (Grid 12) := box26397_11_gram38_run0Rows.map Grid.ofRows
private theorem box26397_11_gram38_run0_eq : (box26397_11_gram36_right.bind (run row26397Orientation.signs 14 0x914091307094907490727094b96452939072b4766394709492747642)) = box26397_11_gram38_run0 := by decide +kernel

private theorem box26397_11_gram38_run : box26397_11_gram36_right.bind (run row26397Orientation.signs 14 0x914091307094907490727094b96452939072b4766394709492747642) = box26397_11_gram38_run0 :=
  box26397_11_gram38_run0_eq

private def box26397_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram38_run0 0 0 2 4 (-114570902164533) false).map Grid.toRows)
private def box26397_11_gram38_left : Option (Grid 12) := box26397_11_gram38_leftRows.map Grid.ofRows
private theorem box26397_11_gram38_left_eq : splitChild? row26397Orientation.signs box26397_11_gram38_run0 0 0 2 4 (-114570902164533) false = box26397_11_gram38_left := by decide +kernel

private def box26397_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram38_run0 0 0 2 4 (-114570902164533) true).map Grid.toRows)
private def box26397_11_gram38_right : Option (Grid 12) := box26397_11_gram38_rightRows.map Grid.ofRows
private theorem box26397_11_gram38_right_eq : splitChild? row26397Orientation.signs box26397_11_gram38_run0 0 0 2 4 (-114570902164533) true = box26397_11_gram38_right := by decide +kernel

private def box26397_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram38_left.bind (run row26397Orientation.signs 32 0xb051b041b14050b9b1a590b4b041ba97b1a5a194ba93a4b8b9a8ba97a1b5a7b3ba73b340b140b9a898b7b387b9749874b0747364ba73b043b34284b7b387b47663949674b27473647642))).map Grid.toRows)
private def box26397_11_gram39_run0 : Option (Grid 12) := box26397_11_gram39_run0Rows.map Grid.ofRows
private theorem box26397_11_gram39_run0_eq : (box26397_11_gram38_left.bind (run row26397Orientation.signs 32 0xb051b041b14050b9b1a590b4b041ba97b1a5a194ba93a4b8b9a8ba97a1b5a7b3ba73b340b140b9a898b7b387b9749874b0747364ba73b043b34284b7b387b47663949674b27473647642)) = box26397_11_gram39_run0 := by decide +kernel

private def box26397_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram39_run0.bind (run row26397Orientation.signs 5 0xb051b041b14050b9b1a5))).map Grid.toRows)
private def box26397_11_gram39_run32 : Option (Grid 12) := box26397_11_gram39_run32Rows.map Grid.ofRows
private theorem box26397_11_gram39_run32_eq : (box26397_11_gram39_run0.bind (run row26397Orientation.signs 5 0xb051b041b14050b9b1a5)) = box26397_11_gram39_run32 := by decide +kernel

private theorem box26397_11_gram39_run : box26397_11_gram38_left.bind (run row26397Orientation.signs 37 0xb051b041b14050b9b1a590b4b041ba97b1a5a194ba93a4b8b9a8ba97a1b5a7b3ba73b340b140b9a898b7b387b9749874b0747364ba73b043b34284b7b387b47663949674b27473647642) = box26397_11_gram39_run32 :=
  run_from_eq row26397Orientation.signs 32 5 0xb051b041b14050b9b1a590b4b041ba97b1a5a194ba93a4b8b9a8ba97a1b5a7b3ba73b340b140b9a898b7b387b9749874b0747364ba73b043b34284b7b387b47663949674b27473647642 box26397_11_gram39_run0_eq (box26397_11_gram39_run32_eq)

def box26397_11_gram39 : Tree 12 := .close 37 0xb051b041b14050b9b1a590b4b041ba97b1a5a194ba93a4b8b9a8ba97a1b5a7b3ba73b340b140b9a898b7b387b9749874b0747364ba73b043b34284b7b387b47663949674b27473647642
private theorem box26397_11_gram39_checked : box26397_11_gram39.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram39_run (by decide +kernel)

private def box26397_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram38_right.bind (run row26397Orientation.signs 26 0xb17575b4b794b19475325491b951954175313240b140914071403210b476b1657194219465749274b07490747364764270427420))).map Grid.toRows)
private def box26397_11_gram40_run0 : Option (Grid 12) := box26397_11_gram40_run0Rows.map Grid.ofRows
private theorem box26397_11_gram40_run0_eq : (box26397_11_gram38_right.bind (run row26397Orientation.signs 26 0xb17575b4b794b19475325491b951954175313240b140914071403210b476b1657194219465749274b07490747364764270427420)) = box26397_11_gram40_run0 := by decide +kernel

private theorem box26397_11_gram40_run : box26397_11_gram38_right.bind (run row26397Orientation.signs 26 0xb17575b4b794b19475325491b951954175313240b140914071403210b476b1657194219465749274b07490747364764270427420) = box26397_11_gram40_run0 :=
  box26397_11_gram40_run0_eq

def box26397_11_gram40 : Tree 12 := .close 26 0xb17575b4b794b19475325491b951954175313240b140914071403210b476b1657194219465749274b07490747364764270427420
private theorem box26397_11_gram40_checked : box26397_11_gram40.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram40_run (by decide +kernel)

def box26397_11_gram38 : Tree 12 := .split 14 0x914091307094907490727094b96452939072b4766394709492747642 2 4 (-114570902164533) box26397_11_gram39 box26397_11_gram40
private theorem box26397_11_gram38_checked : box26397_11_gram38.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram38_run box26397_11_gram38_left_eq box26397_11_gram38_right_eq box26397_11_gram39_checked box26397_11_gram40_checked

def box26397_11_gram36 : Tree 12 := .split 5 0x91649064967476427042 4 7 (-82597577785289) box26397_11_gram37 box26397_11_gram38
private theorem box26397_11_gram36_checked : box26397_11_gram36.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram36_run box26397_11_gram36_left_eq box26397_11_gram36_right_eq box26397_11_gram37_checked box26397_11_gram38_checked

def box26397_11_gram32 : Tree 12 := .split 1 0x9274 2 4 (-122887341488158) box26397_11_gram33 box26397_11_gram36
private theorem box26397_11_gram32_checked : box26397_11_gram32.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram32_run box26397_11_gram32_left_eq box26397_11_gram32_right_eq box26397_11_gram33_checked box26397_11_gram36_checked

def box26397_11_gram26 : Tree 12 := .split 0 0x0 4 7 (-94017899261327) box26397_11_gram27 box26397_11_gram32
private theorem box26397_11_gram26_checked : box26397_11_gram26.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram26_run box26397_11_gram26_left_eq box26397_11_gram26_right_eq box26397_11_gram27_checked box26397_11_gram32_checked

def box26397_11_gram24 : Tree 12 := .split 1 0xa784 2 4 (-139520220135409) box26397_11_gram25 box26397_11_gram26
theorem box26397_11_gram24_checked : box26397_11_gram24.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box26397_11_gram24_run box26397_11_gram24_left_eq box26397_11_gram24_right_eq box26397_11_gram25_checked box26397_11_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
