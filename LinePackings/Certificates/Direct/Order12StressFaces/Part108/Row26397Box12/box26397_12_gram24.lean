module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box12.Bounds

/-! # Gram checks for row 26397 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26397_12_gram24_run : box26397_12_gram23_left.bind (run row26397Orientation.signs 0 0x0) = box26397_12_gram23_left :=
  run_from_zero row26397Orientation.signs 0 box26397_12_gram23_left

private def box26397_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram23_left 0 0 2 4 (-138434504506736) false).map Grid.toRows)
private def box26397_12_gram24_left : Option (Grid 12) := box26397_12_gram24_leftRows.map Grid.ofRows
private theorem box26397_12_gram24_left_eq : splitChild? row26397Orientation.signs box26397_12_gram23_left 0 0 2 4 (-138434504506736) false = box26397_12_gram24_left := by decide +kernel

private def box26397_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram23_left 0 0 2 4 (-138434504506736) true).map Grid.toRows)
private def box26397_12_gram24_right : Option (Grid 12) := box26397_12_gram24_rightRows.map Grid.ofRows
private theorem box26397_12_gram24_right_eq : splitChild? row26397Orientation.signs box26397_12_gram23_left 0 0 2 4 (-138434504506736) true = box26397_12_gram24_right := by decide +kernel

private def box26397_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram24_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_12_gram25_run0 : Option (Grid 12) := box26397_12_gram25_run0Rows.map Grid.ofRows
private theorem box26397_12_gram25_run0_eq : (box26397_12_gram24_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_12_gram25_run0 := by decide +kernel

private theorem box26397_12_gram25_run : box26397_12_gram24_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_12_gram25_run0 :=
  box26397_12_gram25_run0_eq

def box26397_12_gram25 : Tree 12 := .close 1 0x4120
private theorem box26397_12_gram25_checked : box26397_12_gram25.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram25_run (by decide +kernel)

private theorem box26397_12_gram26_run : box26397_12_gram24_right.bind (run row26397Orientation.signs 0 0x0) = box26397_12_gram24_right :=
  run_from_zero row26397Orientation.signs 0 box26397_12_gram24_right

private def box26397_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram24_right 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box26397_12_gram26_left : Option (Grid 12) := box26397_12_gram26_leftRows.map Grid.ofRows
private theorem box26397_12_gram26_left_eq : splitChild? row26397Orientation.signs box26397_12_gram24_right 0 0 4 7 (-94839057151027) false = box26397_12_gram26_left := by decide +kernel

private def box26397_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram24_right 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box26397_12_gram26_right : Option (Grid 12) := box26397_12_gram26_rightRows.map Grid.ofRows
private theorem box26397_12_gram26_right_eq : splitChild? row26397Orientation.signs box26397_12_gram24_right 0 0 4 7 (-94839057151027) true = box26397_12_gram26_right := by decide +kernel

private def box26397_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram26_left.bind (run row26397Orientation.signs 4 0x5293a297a7849274))).map Grid.toRows)
private def box26397_12_gram27_run0 : Option (Grid 12) := box26397_12_gram27_run0Rows.map Grid.ofRows
private theorem box26397_12_gram27_run0_eq : (box26397_12_gram26_left.bind (run row26397Orientation.signs 4 0x5293a297a7849274)) = box26397_12_gram27_run0 := by decide +kernel

private theorem box26397_12_gram27_run : box26397_12_gram26_left.bind (run row26397Orientation.signs 4 0x5293a297a7849274) = box26397_12_gram27_run0 :=
  box26397_12_gram27_run0_eq

private def box26397_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram27_run0 0 0 2 4 (-122182428553712) false).map Grid.toRows)
private def box26397_12_gram27_left : Option (Grid 12) := box26397_12_gram27_leftRows.map Grid.ofRows
private theorem box26397_12_gram27_left_eq : splitChild? row26397Orientation.signs box26397_12_gram27_run0 0 0 2 4 (-122182428553712) false = box26397_12_gram27_left := by decide +kernel

private def box26397_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram27_run0 0 0 2 4 (-122182428553712) true).map Grid.toRows)
private def box26397_12_gram27_right : Option (Grid 12) := box26397_12_gram27_rightRows.map Grid.ofRows
private theorem box26397_12_gram27_right_eq : splitChild? row26397Orientation.signs box26397_12_gram27_run0 0 0 2 4 (-122182428553712) true = box26397_12_gram27_right := by decide +kernel

private def box26397_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram27_left.bind (run row26397Orientation.signs 32 0x541050215293a1b5ba97b9a5ba74b974b964a490954063405410b476a0429042b4715021639471946094967492747164a29352937642a4325432913232402140))).map Grid.toRows)
private def box26397_12_gram28_run0 : Option (Grid 12) := box26397_12_gram28_run0Rows.map Grid.ofRows
private theorem box26397_12_gram28_run0_eq : (box26397_12_gram27_left.bind (run row26397Orientation.signs 32 0x541050215293a1b5ba97b9a5ba74b974b964a490954063405410b476a0429042b4715021639471946094967492747164a29352937642a4325432913232402140)) = box26397_12_gram28_run0 := by decide +kernel

private theorem box26397_12_gram28_run : box26397_12_gram27_left.bind (run row26397Orientation.signs 32 0x541050215293a1b5ba97b9a5ba74b974b964a490954063405410b476a0429042b4715021639471946094967492747164a29352937642a4325432913232402140) = box26397_12_gram28_run0 :=
  box26397_12_gram28_run0_eq

private def box26397_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram28_run0 0 0 4 7 (-106214206428788) false).map Grid.toRows)
private def box26397_12_gram28_left : Option (Grid 12) := box26397_12_gram28_leftRows.map Grid.ofRows
private theorem box26397_12_gram28_left_eq : splitChild? row26397Orientation.signs box26397_12_gram28_run0 0 0 4 7 (-106214206428788) false = box26397_12_gram28_left := by decide +kernel

private def box26397_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram28_run0 0 0 4 7 (-106214206428788) true).map Grid.toRows)
private def box26397_12_gram28_right : Option (Grid 12) := box26397_12_gram28_rightRows.map Grid.ofRows
private theorem box26397_12_gram28_right_eq : splitChild? row26397Orientation.signs box26397_12_gram28_run0 0 0 4 7 (-106214206428788) true = box26397_12_gram28_right := by decide +kernel

private def box26397_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram28_left.bind (run row26397Orientation.signs 14 0xb7a9b7a8ba97b9a5a794a784b9749540a4b884b7b476907476427042))).map Grid.toRows)
private def box26397_12_gram29_run0 : Option (Grid 12) := box26397_12_gram29_run0Rows.map Grid.ofRows
private theorem box26397_12_gram29_run0_eq : (box26397_12_gram28_left.bind (run row26397Orientation.signs 14 0xb7a9b7a8ba97b9a5a794a784b9749540a4b884b7b476907476427042)) = box26397_12_gram29_run0 := by decide +kernel

private theorem box26397_12_gram29_run : box26397_12_gram28_left.bind (run row26397Orientation.signs 14 0xb7a9b7a8ba97b9a5a794a784b9749540a4b884b7b476907476427042) = box26397_12_gram29_run0 :=
  box26397_12_gram29_run0_eq

def box26397_12_gram29 : Tree 12 := .close 14 0xb7a9b7a8ba97b9a5a794a784b9749540a4b884b7b476907476427042
private theorem box26397_12_gram29_checked : box26397_12_gram29.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram29_run (by decide +kernel)

private def box26397_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram28_right.bind (run row26397Orientation.signs 19 0xb094b951b0419540b176b1a5a1949174b04390427132a4b884b7ba97b476b974927473647642))).map Grid.toRows)
private def box26397_12_gram30_run0 : Option (Grid 12) := box26397_12_gram30_run0Rows.map Grid.ofRows
private theorem box26397_12_gram30_run0_eq : (box26397_12_gram28_right.bind (run row26397Orientation.signs 19 0xb094b951b0419540b176b1a5a1949174b04390427132a4b884b7ba97b476b974927473647642)) = box26397_12_gram30_run0 := by decide +kernel

private theorem box26397_12_gram30_run : box26397_12_gram28_right.bind (run row26397Orientation.signs 19 0xb094b951b0419540b176b1a5a1949174b04390427132a4b884b7ba97b476b974927473647642) = box26397_12_gram30_run0 :=
  box26397_12_gram30_run0_eq

def box26397_12_gram30 : Tree 12 := .close 19 0xb094b951b0419540b176b1a5a1949174b04390427132a4b884b7ba97b476b974927473647642
private theorem box26397_12_gram30_checked : box26397_12_gram30.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box26397_12_gram30_run (by decide +kernel)

def box26397_12_gram28 : Tree 12 := .split 32 0x541050215293a1b5ba97b9a5ba74b974b964a490954063405410b476a0429042b4715021639471946094967492747164a29352937642a4325432913232402140 4 7 (-106214206428788) box26397_12_gram29 box26397_12_gram30
private theorem box26397_12_gram28_checked : box26397_12_gram28.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box26397_12_gram28_run box26397_12_gram28_left_eq box26397_12_gram28_right_eq box26397_12_gram29_checked box26397_12_gram30_checked

private def box26397_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram27_right.bind (run row26397Orientation.signs 18 0xb964b476a042b471a2937132712032107194219470947364904291326394967492747642))).map Grid.toRows)
private def box26397_12_gram31_run0 : Option (Grid 12) := box26397_12_gram31_run0Rows.map Grid.ofRows
private theorem box26397_12_gram31_run0_eq : (box26397_12_gram27_right.bind (run row26397Orientation.signs 18 0xb964b476a042b471a2937132712032107194219470947364904291326394967492747642)) = box26397_12_gram31_run0 := by decide +kernel

private theorem box26397_12_gram31_run : box26397_12_gram27_right.bind (run row26397Orientation.signs 18 0xb964b476a042b471a2937132712032107194219470947364904291326394967492747642) = box26397_12_gram31_run0 :=
  box26397_12_gram31_run0_eq

private def box26397_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram31_run0 0 0 4 7 (-106214206428788) false).map Grid.toRows)
private def box26397_12_gram31_left : Option (Grid 12) := box26397_12_gram31_leftRows.map Grid.ofRows
private theorem box26397_12_gram31_left_eq : splitChild? row26397Orientation.signs box26397_12_gram31_run0 0 0 4 7 (-106214206428788) false = box26397_12_gram31_left := by decide +kernel

private def box26397_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram31_run0 0 0 4 7 (-106214206428788) true).map Grid.toRows)
private def box26397_12_gram31_right : Option (Grid 12) := box26397_12_gram31_rightRows.map Grid.ofRows
private theorem box26397_12_gram31_right_eq : splitChild? row26397Orientation.signs box26397_12_gram31_run0 0 0 4 7 (-106214206428788) true = box26397_12_gram31_right := by decide +kernel

private def box26397_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram31_left.bind (run row26397Orientation.signs 23 0x429792b6b296b9a5b274b2649532ba97b497b9a5ba74b9745293953232403210a497b4762194a784967492747642))).map Grid.toRows)
private def box26397_12_gram32_run0 : Option (Grid 12) := box26397_12_gram32_run0Rows.map Grid.ofRows
private theorem box26397_12_gram32_run0_eq : (box26397_12_gram31_left.bind (run row26397Orientation.signs 23 0x429792b6b296b9a5b274b2649532ba97b497b9a5ba74b9745293953232403210a497b4762194a784967492747642)) = box26397_12_gram32_run0 := by decide +kernel

private theorem box26397_12_gram32_run : box26397_12_gram31_left.bind (run row26397Orientation.signs 23 0x429792b6b296b9a5b274b2649532ba97b497b9a5ba74b9745293953232403210a497b4762194a784967492747642) = box26397_12_gram32_run0 :=
  box26397_12_gram32_run0_eq

def box26397_12_gram32 : Tree 12 := .close 23 0x429792b6b296b9a5b274b2649532ba97b497b9a5ba74b9745293953232403210a497b4762194a784967492747642
private theorem box26397_12_gram32_checked : box26397_12_gram32.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram32_run (by decide +kernel)

private def box26397_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram31_right.bind (run row26397Orientation.signs 32 0xb951b96095baba97b9a5b1a595a3a132b761a761b041b9609560a3b8ba97a6b5a1b5b1a56593509365b150b1b041b960b340b3a9b9a898b7ba97a1b5b1a5a132b041b960b9a898b7ba97b1a5a253a132b041b960b9a898b7b1a5a293a132b061b960b387a1b5b1a573643264b06163406140ba97b076a1b5b1a5a7846042a1327140a4b8b9a8ba97ba74a253607270429841a4909140b9a898b77094ba74b9749874b0749074a29352939042321084b7a497b4762194967492747642))).map Grid.toRows)
private def box26397_12_gram33_run0 : Option (Grid 12) := box26397_12_gram33_run0Rows.map Grid.ofRows
private theorem box26397_12_gram33_run0_eq : (box26397_12_gram31_right.bind (run row26397Orientation.signs 32 0xb951b96095baba97b9a5b1a595a3a132b761a761b041b9609560a3b8ba97a6b5a1b5b1a56593509365b150b1b041b960b340b3a9b9a898b7ba97a1b5b1a5a132b041b960b9a898b7ba97b1a5a253a132b041b960b9a898b7b1a5a293a132b061b960b387a1b5b1a573643264b06163406140ba97b076a1b5b1a5a7846042a1327140a4b8b9a8ba97ba74a253607270429841a4909140b9a898b77094ba74b9749874b0749074a29352939042321084b7a497b4762194967492747642)) = box26397_12_gram33_run0 := by decide +kernel

private def box26397_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram33_run0.bind (run row26397Orientation.signs 32 0xb951b96095baba97b9a5b1a595a3a132b761a761b041b9609560a3b8ba97a6b5a1b5b1a56593509365b150b1b041b960b340b3a9b9a898b7ba97a1b5b1a5a132b041b960b9a898b7ba97b1a5a253a132b041b960b9a898b7b1a5a293a132b061b960b387a1b5b1a573643264b06163406140ba97b076a1b5b1a5a784))).map Grid.toRows)
private def box26397_12_gram33_run32 : Option (Grid 12) := box26397_12_gram33_run32Rows.map Grid.ofRows
private theorem box26397_12_gram33_run32_eq : (box26397_12_gram33_run0.bind (run row26397Orientation.signs 32 0xb951b96095baba97b9a5b1a595a3a132b761a761b041b9609560a3b8ba97a6b5a1b5b1a56593509365b150b1b041b960b340b3a9b9a898b7ba97a1b5b1a5a132b041b960b9a898b7ba97b1a5a253a132b041b960b9a898b7b1a5a293a132b061b960b387a1b5b1a573643264b06163406140ba97b076a1b5b1a5a784)) = box26397_12_gram33_run32 := by decide +kernel

private def box26397_12_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram33_run32.bind (run row26397Orientation.signs 30 0xb951b96095baba97b9a5b1a595a3a132b761a761b041b9609560a3b8ba97a6b5a1b5b1a56593509365b150b1b041b960b340b3a9b9a898b7ba97a1b5))).map Grid.toRows)
private def box26397_12_gram33_run64 : Option (Grid 12) := box26397_12_gram33_run64Rows.map Grid.ofRows
private theorem box26397_12_gram33_run64_eq : (box26397_12_gram33_run32.bind (run row26397Orientation.signs 30 0xb951b96095baba97b9a5b1a595a3a132b761a761b041b9609560a3b8ba97a6b5a1b5b1a56593509365b150b1b041b960b340b3a9b9a898b7ba97a1b5)) = box26397_12_gram33_run64 := by decide +kernel

private theorem box26397_12_gram33_run : box26397_12_gram31_right.bind (run row26397Orientation.signs 94 0xb951b96095baba97b9a5b1a595a3a132b761a761b041b9609560a3b8ba97a6b5a1b5b1a56593509365b150b1b041b960b340b3a9b9a898b7ba97a1b5b1a5a132b041b960b9a898b7ba97b1a5a253a132b041b960b9a898b7b1a5a293a132b061b960b387a1b5b1a573643264b06163406140ba97b076a1b5b1a5a7846042a1327140a4b8b9a8ba97ba74a253607270429841a4909140b9a898b77094ba74b9749874b0749074a29352939042321084b7a497b4762194967492747642) = box26397_12_gram33_run64 :=
  run_from_eq row26397Orientation.signs 32 62 0xb951b96095baba97b9a5b1a595a3a132b761a761b041b9609560a3b8ba97a6b5a1b5b1a56593509365b150b1b041b960b340b3a9b9a898b7ba97a1b5b1a5a132b041b960b9a898b7ba97b1a5a253a132b041b960b9a898b7b1a5a293a132b061b960b387a1b5b1a573643264b06163406140ba97b076a1b5b1a5a7846042a1327140a4b8b9a8ba97ba74a253607270429841a4909140b9a898b77094ba74b9749874b0749074a29352939042321084b7a497b4762194967492747642 box26397_12_gram33_run0_eq (run_from_eq row26397Orientation.signs 32 30 0xb951b96095baba97b9a5b1a595a3a132b761a761b041b9609560a3b8ba97a6b5a1b5b1a56593509365b150b1b041b960b340b3a9b9a898b7ba97a1b5b1a5a132b041b960b9a898b7ba97b1a5a253a132b041b960b9a898b7b1a5a293a132b061b960b387a1b5b1a573643264b06163406140ba97b076a1b5b1a5a784 box26397_12_gram33_run32_eq (box26397_12_gram33_run64_eq))

def box26397_12_gram33 : Tree 12 := .close 94 0xb951b96095baba97b9a5b1a595a3a132b761a761b041b9609560a3b8ba97a6b5a1b5b1a56593509365b150b1b041b960b340b3a9b9a898b7ba97a1b5b1a5a132b041b960b9a898b7ba97b1a5a253a132b041b960b9a898b7b1a5a293a132b061b960b387a1b5b1a573643264b06163406140ba97b076a1b5b1a5a7846042a1327140a4b8b9a8ba97ba74a253607270429841a4909140b9a898b77094ba74b9749874b0749074a29352939042321084b7a497b4762194967492747642
private theorem box26397_12_gram33_checked : box26397_12_gram33.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box26397_12_gram33_run (by decide +kernel)

def box26397_12_gram31 : Tree 12 := .split 18 0xb964b476a042b471a2937132712032107194219470947364904291326394967492747642 4 7 (-106214206428788) box26397_12_gram32 box26397_12_gram33
private theorem box26397_12_gram31_checked : box26397_12_gram31.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram31_run box26397_12_gram31_left_eq box26397_12_gram31_right_eq box26397_12_gram32_checked box26397_12_gram33_checked

def box26397_12_gram27 : Tree 12 := .split 4 0x5293a297a7849274 2 4 (-122182428553712) box26397_12_gram28 box26397_12_gram31
private theorem box26397_12_gram27_checked : box26397_12_gram27.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box26397_12_gram27_run box26397_12_gram27_left_eq box26397_12_gram27_right_eq box26397_12_gram28_checked box26397_12_gram31_checked

private def box26397_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram26_right.bind (run row26397Orientation.signs 3 0xa29792747042))).map Grid.toRows)
private def box26397_12_gram34_run0 : Option (Grid 12) := box26397_12_gram34_run0Rows.map Grid.ofRows
private theorem box26397_12_gram34_run0_eq : (box26397_12_gram26_right.bind (run row26397Orientation.signs 3 0xa29792747042)) = box26397_12_gram34_run0 := by decide +kernel

private theorem box26397_12_gram34_run : box26397_12_gram26_right.bind (run row26397Orientation.signs 3 0xa29792747042) = box26397_12_gram34_run0 :=
  box26397_12_gram34_run0_eq

private def box26397_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram34_run0 0 0 2 4 (-122182428553712) false).map Grid.toRows)
private def box26397_12_gram34_left : Option (Grid 12) := box26397_12_gram34_leftRows.map Grid.ofRows
private theorem box26397_12_gram34_left_eq : splitChild? row26397Orientation.signs box26397_12_gram34_run0 0 0 2 4 (-122182428553712) false = box26397_12_gram34_left := by decide +kernel

private def box26397_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram34_run0 0 0 2 4 (-122182428553712) true).map Grid.toRows)
private def box26397_12_gram34_right : Option (Grid 12) := box26397_12_gram34_rightRows.map Grid.ofRows
private theorem box26397_12_gram34_right_eq : splitChild? row26397Orientation.signs box26397_12_gram34_run0 0 0 2 4 (-122182428553712) true = box26397_12_gram34_right := by decide +kernel

private def box26397_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram34_left.bind (run row26397Orientation.signs 22 0xb964b476b4717194a042a43254329140a2935293904291329041634063949674927476426042913232402140))).map Grid.toRows)
private def box26397_12_gram35_run0 : Option (Grid 12) := box26397_12_gram35_run0Rows.map Grid.ofRows
private theorem box26397_12_gram35_run0_eq : (box26397_12_gram34_left.bind (run row26397Orientation.signs 22 0xb964b476b4717194a042a43254329140a2935293904291329041634063949674927476426042913232402140)) = box26397_12_gram35_run0 := by decide +kernel

private theorem box26397_12_gram35_run : box26397_12_gram34_left.bind (run row26397Orientation.signs 22 0xb964b476b4717194a042a43254329140a2935293904291329041634063949674927476426042913232402140) = box26397_12_gram35_run0 :=
  box26397_12_gram35_run0_eq

private def box26397_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram35_run0 0 0 4 7 (-83463907873266) false).map Grid.toRows)
private def box26397_12_gram35_left : Option (Grid 12) := box26397_12_gram35_leftRows.map Grid.ofRows
private theorem box26397_12_gram35_left_eq : splitChild? row26397Orientation.signs box26397_12_gram35_run0 0 0 4 7 (-83463907873266) false = box26397_12_gram35_left := by decide +kernel

private def box26397_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram35_run0 0 0 4 7 (-83463907873266) true).map Grid.toRows)
private def box26397_12_gram35_right : Option (Grid 12) := box26397_12_gram35_rightRows.map Grid.ofRows
private theorem box26397_12_gram35_right_eq : splitChild? row26397Orientation.signs box26397_12_gram35_run0 0 0 4 7 (-83463907873266) true = box26397_12_gram35_right := by decide +kernel

private def box26397_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram35_left.bind (run row26397Orientation.signs 32 0xb17661b5b1a5b794b1946593a13276b1a2b1b471b261b95163419540541061b7ba97a297a1b5b1a5a132a7b1a2b150b1b261b041ba97a1b5b1a5a784a132a4b8b9a8ba97b176a1b591746174a25371325021b9a898b7b176b97498747364a2935293ba73b043b34290427132634084b7b387b476639471946094a7849674b274927473647642))).map Grid.toRows)
private def box26397_12_gram36_run0 : Option (Grid 12) := box26397_12_gram36_run0Rows.map Grid.ofRows
private theorem box26397_12_gram36_run0_eq : (box26397_12_gram35_left.bind (run row26397Orientation.signs 32 0xb17661b5b1a5b794b1946593a13276b1a2b1b471b261b95163419540541061b7ba97a297a1b5b1a5a132a7b1a2b150b1b261b041ba97a1b5b1a5a784a132a4b8b9a8ba97b176a1b591746174a25371325021b9a898b7b176b97498747364a2935293ba73b043b34290427132634084b7b387b476639471946094a7849674b274927473647642)) = box26397_12_gram36_run0 := by decide +kernel

private def box26397_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram36_run0.bind (run row26397Orientation.signs 32 0xb17661b5b1a5b794b1946593a13276b1a2b1b471b261b95163419540541061b7ba97a297a1b5b1a5a132a7b1a2b150b1b261b041ba97a1b5b1a5a784a132a4b8b9a8ba97b176))).map Grid.toRows)
private def box26397_12_gram36_run32 : Option (Grid 12) := box26397_12_gram36_run32Rows.map Grid.ofRows
private theorem box26397_12_gram36_run32_eq : (box26397_12_gram36_run0.bind (run row26397Orientation.signs 32 0xb17661b5b1a5b794b1946593a13276b1a2b1b471b261b95163419540541061b7ba97a297a1b5b1a5a132a7b1a2b150b1b261b041ba97a1b5b1a5a784a132a4b8b9a8ba97b176)) = box26397_12_gram36_run32 := by decide +kernel

private def box26397_12_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram36_run32.bind (run row26397Orientation.signs 3 0xb17661b5b1a5))).map Grid.toRows)
private def box26397_12_gram36_run64 : Option (Grid 12) := box26397_12_gram36_run64Rows.map Grid.ofRows
private theorem box26397_12_gram36_run64_eq : (box26397_12_gram36_run32.bind (run row26397Orientation.signs 3 0xb17661b5b1a5)) = box26397_12_gram36_run64 := by decide +kernel

private theorem box26397_12_gram36_run : box26397_12_gram35_left.bind (run row26397Orientation.signs 67 0xb17661b5b1a5b794b1946593a13276b1a2b1b471b261b95163419540541061b7ba97a297a1b5b1a5a132a7b1a2b150b1b261b041ba97a1b5b1a5a784a132a4b8b9a8ba97b176a1b591746174a25371325021b9a898b7b176b97498747364a2935293ba73b043b34290427132634084b7b387b476639471946094a7849674b274927473647642) = box26397_12_gram36_run64 :=
  run_from_eq row26397Orientation.signs 32 35 0xb17661b5b1a5b794b1946593a13276b1a2b1b471b261b95163419540541061b7ba97a297a1b5b1a5a132a7b1a2b150b1b261b041ba97a1b5b1a5a784a132a4b8b9a8ba97b176a1b591746174a25371325021b9a898b7b176b97498747364a2935293ba73b043b34290427132634084b7b387b476639471946094a7849674b274927473647642 box26397_12_gram36_run0_eq (run_from_eq row26397Orientation.signs 32 3 0xb17661b5b1a5b794b1946593a13276b1a2b1b471b261b95163419540541061b7ba97a297a1b5b1a5a132a7b1a2b150b1b261b041ba97a1b5b1a5a784a132a4b8b9a8ba97b176 box26397_12_gram36_run32_eq (box26397_12_gram36_run64_eq))

def box26397_12_gram36 : Tree 12 := .close 67 0xb17661b5b1a5b794b1946593a13276b1a2b1b471b261b95163419540541061b7ba97a297a1b5b1a5a132a7b1a2b150b1b261b041ba97a1b5b1a5a784a132a4b8b9a8ba97b176a1b591746174a25371325021b9a898b7b176b97498747364a2935293ba73b043b34290427132634084b7b387b476639471946094a7849674b274927473647642
private theorem box26397_12_gram36_checked : box26397_12_gram36.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram36_run (by decide +kernel)

private def box26397_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram35_right.bind (run row26397Orientation.signs 32 0x409790b570b4b97450b195a1b471b761b951b0419540b14071405410a1b5b1a570b4a132a2b150b1b261b041ba97a297a1b5b1a5ba93b043a132a7b1a2b1b261b951b341a1b5b1a5ba93b340b9a8ba97ba74b174a793b043a1327132b9a898b7b387ba74b974b274b0747364a29350939841a4909140b4766394719496749274907476427042))).map Grid.toRows)
private def box26397_12_gram37_run0 : Option (Grid 12) := box26397_12_gram37_run0Rows.map Grid.ofRows
private theorem box26397_12_gram37_run0_eq : (box26397_12_gram35_right.bind (run row26397Orientation.signs 32 0x409790b570b4b97450b195a1b471b761b951b0419540b14071405410a1b5b1a570b4a132a2b150b1b261b041ba97a297a1b5b1a5ba93b043a132a7b1a2b1b261b951b341a1b5b1a5ba93b340b9a8ba97ba74b174a793b043a1327132b9a898b7b387ba74b974b274b0747364a29350939841a4909140b4766394719496749274907476427042)) = box26397_12_gram37_run0 := by decide +kernel

private def box26397_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram37_run0.bind (run row26397Orientation.signs 32 0x409790b570b4b97450b195a1b471b761b951b0419540b14071405410a1b5b1a570b4a132a2b150b1b261b041ba97a297a1b5b1a5ba93b043a132a7b1a2b1b261b951b341a1b5))).map Grid.toRows)
private def box26397_12_gram37_run32 : Option (Grid 12) := box26397_12_gram37_run32Rows.map Grid.ofRows
private theorem box26397_12_gram37_run32_eq : (box26397_12_gram37_run0.bind (run row26397Orientation.signs 32 0x409790b570b4b97450b195a1b471b761b951b0419540b14071405410a1b5b1a570b4a132a2b150b1b261b041ba97a297a1b5b1a5ba93b043a132a7b1a2b1b261b951b341a1b5)) = box26397_12_gram37_run32 := by decide +kernel

private def box26397_12_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram37_run32.bind (run row26397Orientation.signs 3 0x409790b570b4))).map Grid.toRows)
private def box26397_12_gram37_run64 : Option (Grid 12) := box26397_12_gram37_run64Rows.map Grid.ofRows
private theorem box26397_12_gram37_run64_eq : (box26397_12_gram37_run32.bind (run row26397Orientation.signs 3 0x409790b570b4)) = box26397_12_gram37_run64 := by decide +kernel

private theorem box26397_12_gram37_run : box26397_12_gram35_right.bind (run row26397Orientation.signs 67 0x409790b570b4b97450b195a1b471b761b951b0419540b14071405410a1b5b1a570b4a132a2b150b1b261b041ba97a297a1b5b1a5ba93b043a132a7b1a2b1b261b951b341a1b5b1a5ba93b340b9a8ba97ba74b174a793b043a1327132b9a898b7b387ba74b974b274b0747364a29350939841a4909140b4766394719496749274907476427042) = box26397_12_gram37_run64 :=
  run_from_eq row26397Orientation.signs 32 35 0x409790b570b4b97450b195a1b471b761b951b0419540b14071405410a1b5b1a570b4a132a2b150b1b261b041ba97a297a1b5b1a5ba93b043a132a7b1a2b1b261b951b341a1b5b1a5ba93b340b9a8ba97ba74b174a793b043a1327132b9a898b7b387ba74b974b274b0747364a29350939841a4909140b4766394719496749274907476427042 box26397_12_gram37_run0_eq (run_from_eq row26397Orientation.signs 32 3 0x409790b570b4b97450b195a1b471b761b951b0419540b14071405410a1b5b1a570b4a132a2b150b1b261b041ba97a297a1b5b1a5ba93b043a132a7b1a2b1b261b951b341a1b5 box26397_12_gram37_run32_eq (box26397_12_gram37_run64_eq))

def box26397_12_gram37 : Tree 12 := .close 67 0x409790b570b4b97450b195a1b471b761b951b0419540b14071405410a1b5b1a570b4a132a2b150b1b261b041ba97a297a1b5b1a5ba93b043a132a7b1a2b1b261b951b341a1b5b1a5ba93b340b9a8ba97ba74b174a793b043a1327132b9a898b7b387ba74b974b274b0747364a29350939841a4909140b4766394719496749274907476427042
private theorem box26397_12_gram37_checked : box26397_12_gram37.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box26397_12_gram37_run (by decide +kernel)

def box26397_12_gram35 : Tree 12 := .split 22 0xb964b476b4717194a042a43254329140a2935293904291329041634063949674927476426042913232402140 4 7 (-83463907873266) box26397_12_gram36 box26397_12_gram37
private theorem box26397_12_gram35_checked : box26397_12_gram35.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box26397_12_gram35_run box26397_12_gram35_left_eq box26397_12_gram35_right_eq box26397_12_gram36_checked box26397_12_gram37_checked

private def box26397_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram34_right.bind (run row26397Orientation.signs 5 0x91649064639496747642))).map Grid.toRows)
private def box26397_12_gram38_run0 : Option (Grid 12) := box26397_12_gram38_run0Rows.map Grid.ofRows
private theorem box26397_12_gram38_run0_eq : (box26397_12_gram34_right.bind (run row26397Orientation.signs 5 0x91649064639496747642)) = box26397_12_gram38_run0 := by decide +kernel

private theorem box26397_12_gram38_run : box26397_12_gram34_right.bind (run row26397Orientation.signs 5 0x91649064639496747642) = box26397_12_gram38_run0 :=
  box26397_12_gram38_run0_eq

private def box26397_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram38_run0 0 0 4 7 (-83463907873266) false).map Grid.toRows)
private def box26397_12_gram38_left : Option (Grid 12) := box26397_12_gram38_leftRows.map Grid.ofRows
private theorem box26397_12_gram38_left_eq : splitChild? row26397Orientation.signs box26397_12_gram38_run0 0 0 4 7 (-83463907873266) false = box26397_12_gram38_left := by decide +kernel

private def box26397_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram38_run0 0 0 4 7 (-83463907873266) true).map Grid.toRows)
private def box26397_12_gram38_right : Option (Grid 12) := box26397_12_gram38_rightRows.map Grid.ofRows
private theorem box26397_12_gram38_right_eq : splitChild? row26397Orientation.signs box26397_12_gram38_run0 0 0 4 7 (-83463907873266) true = box26397_12_gram38_right := by decide +kernel

private def box26397_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram38_left.bind (run row26397Orientation.signs 21 0xba73b340b074b964a2935293b043b4767094736491649042b471b3876394719496749274736471647642))).map Grid.toRows)
private def box26397_12_gram39_run0 : Option (Grid 12) := box26397_12_gram39_run0Rows.map Grid.ofRows
private theorem box26397_12_gram39_run0_eq : (box26397_12_gram38_left.bind (run row26397Orientation.signs 21 0xba73b340b074b964a2935293b043b4767094736491649042b471b3876394719496749274736471647642)) = box26397_12_gram39_run0 := by decide +kernel

private theorem box26397_12_gram39_run : box26397_12_gram38_left.bind (run row26397Orientation.signs 21 0xba73b340b074b964a2935293b043b4767094736491649042b471b3876394719496749274736471647642) = box26397_12_gram39_run0 :=
  box26397_12_gram39_run0_eq

private def box26397_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram39_run0 0 0 2 4 (-114056390577200) false).map Grid.toRows)
private def box26397_12_gram39_left : Option (Grid 12) := box26397_12_gram39_leftRows.map Grid.ofRows
private theorem box26397_12_gram39_left_eq : splitChild? row26397Orientation.signs box26397_12_gram39_run0 0 0 2 4 (-114056390577200) false = box26397_12_gram39_left := by decide +kernel

private def box26397_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram39_run0 0 0 2 4 (-114056390577200) true).map Grid.toRows)
private def box26397_12_gram39_right : Option (Grid 12) := box26397_12_gram39_rightRows.map Grid.ofRows
private theorem box26397_12_gram39_right_eq : splitChild? row26397Orientation.signs box26397_12_gram39_run0 0 0 2 4 (-114056390577200) true = box26397_12_gram39_right := by decide +kernel

private def box26397_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram39_left.bind (run row26397Orientation.signs 32 0xb051b0415021b176b1a5ba935293a1323240714061403210b9a898b7a1b5ba74b974b174a7b3a293a253b342704260427132984132416021a49091402140b476b27621947094b27492749074736452937642a0429042a43291323240))).map Grid.toRows)
private def box26397_12_gram40_run0 : Option (Grid 12) := box26397_12_gram40_run0Rows.map Grid.ofRows
private theorem box26397_12_gram40_run0_eq : (box26397_12_gram39_left.bind (run row26397Orientation.signs 32 0xb051b0415021b176b1a5ba935293a1323240714061403210b9a898b7a1b5ba74b974b174a7b3a293a253b342704260427132984132416021a49091402140b476b27621947094b27492749074736452937642a0429042a43291323240)) = box26397_12_gram40_run0 := by decide +kernel

private def box26397_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram40_run0.bind (run row26397Orientation.signs 14 0xb051b0415021b176b1a5ba935293a1323240714061403210b9a898b7))).map Grid.toRows)
private def box26397_12_gram40_run32 : Option (Grid 12) := box26397_12_gram40_run32Rows.map Grid.ofRows
private theorem box26397_12_gram40_run32_eq : (box26397_12_gram40_run0.bind (run row26397Orientation.signs 14 0xb051b0415021b176b1a5ba935293a1323240714061403210b9a898b7)) = box26397_12_gram40_run32 := by decide +kernel

private theorem box26397_12_gram40_run : box26397_12_gram39_left.bind (run row26397Orientation.signs 46 0xb051b0415021b176b1a5ba935293a1323240714061403210b9a898b7a1b5ba74b974b174a7b3a293a253b342704260427132984132416021a49091402140b476b27621947094b27492749074736452937642a0429042a43291323240) = box26397_12_gram40_run32 :=
  run_from_eq row26397Orientation.signs 32 14 0xb051b0415021b176b1a5ba935293a1323240714061403210b9a898b7a1b5ba74b974b174a7b3a293a253b342704260427132984132416021a49091402140b476b27621947094b27492749074736452937642a0429042a43291323240 box26397_12_gram40_run0_eq (box26397_12_gram40_run32_eq)

def box26397_12_gram40 : Tree 12 := .close 46 0xb051b0415021b176b1a5ba935293a1323240714061403210b9a898b7a1b5ba74b974b174a7b3a293a253b342704260427132984132416021a49091402140b476b27621947094b27492749074736452937642a0429042a43291323240
private theorem box26397_12_gram40_checked : box26397_12_gram40.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram40_run (by decide +kernel)

private def box26397_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram39_right.bind (run row26397Orientation.signs 31 0x61b5657175b9b9a8ba97b176b9a57594b97495a3a79393427342983295327532549175818271324091407140614071303210219492749074607276427042))).map Grid.toRows)
private def box26397_12_gram41_run0 : Option (Grid 12) := box26397_12_gram41_run0Rows.map Grid.ofRows
private theorem box26397_12_gram41_run0_eq : (box26397_12_gram39_right.bind (run row26397Orientation.signs 31 0x61b5657175b9b9a8ba97b176b9a57594b97495a3a79393427342983295327532549175818271324091407140614071303210219492749074607276427042)) = box26397_12_gram41_run0 := by decide +kernel

private theorem box26397_12_gram41_run : box26397_12_gram39_right.bind (run row26397Orientation.signs 31 0x61b5657175b9b9a8ba97b176b9a57594b97495a3a79393427342983295327532549175818271324091407140614071303210219492749074607276427042) = box26397_12_gram41_run0 :=
  box26397_12_gram41_run0_eq

def box26397_12_gram41 : Tree 12 := .close 31 0x61b5657175b9b9a8ba97b176b9a57594b97495a3a79393427342983295327532549175818271324091407140614071303210219492749074607276427042
private theorem box26397_12_gram41_checked : box26397_12_gram41.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box26397_12_gram41_run (by decide +kernel)

def box26397_12_gram39 : Tree 12 := .split 21 0xba73b340b074b964a2935293b043b4767094736491649042b471b3876394719496749274736471647642 2 4 (-114056390577200) box26397_12_gram40 box26397_12_gram41
private theorem box26397_12_gram39_checked : box26397_12_gram39.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box26397_12_gram39_run box26397_12_gram39_left_eq box26397_12_gram39_right_eq box26397_12_gram40_checked box26397_12_gram41_checked

private def box26397_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram38_right.bind (run row26397Orientation.signs 15 0x7094b074b964b0439072b476b47171306394719470949674927473647642))).map Grid.toRows)
private def box26397_12_gram42_run0 : Option (Grid 12) := box26397_12_gram42_run0Rows.map Grid.ofRows
private theorem box26397_12_gram42_run0_eq : (box26397_12_gram38_right.bind (run row26397Orientation.signs 15 0x7094b074b964b0439072b476b47171306394719470949674927473647642)) = box26397_12_gram42_run0 := by decide +kernel

private theorem box26397_12_gram42_run : box26397_12_gram38_right.bind (run row26397Orientation.signs 15 0x7094b074b964b0439072b476b47171306394719470949674927473647642) = box26397_12_gram42_run0 :=
  box26397_12_gram42_run0_eq

private def box26397_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram42_run0 0 0 2 4 (-114056390577200) false).map Grid.toRows)
private def box26397_12_gram42_left : Option (Grid 12) := box26397_12_gram42_leftRows.map Grid.ofRows
private theorem box26397_12_gram42_left_eq : splitChild? row26397Orientation.signs box26397_12_gram42_run0 0 0 2 4 (-114056390577200) false = box26397_12_gram42_left := by decide +kernel

private def box26397_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram42_run0 0 0 2 4 (-114056390577200) true).map Grid.toRows)
private def box26397_12_gram42_right : Option (Grid 12) := box26397_12_gram42_rightRows.map Grid.ofRows
private theorem box26397_12_gram42_right_eq : splitChild? row26397Orientation.signs box26397_12_gram42_run0 0 0 2 4 (-114056390577200) true = box26397_12_gram42_right := by decide +kernel

private def box26397_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram42_left.bind (run row26397Orientation.signs 32 0xa1b5ba97a043a042a4b8b9a8ba97a297a793ba73b3409140b9a898b7b9749874b07490747364ba73b0439072b342a432913284b7b387b476b27663949674b27492747364a293764232402140))).map Grid.toRows)
private def box26397_12_gram43_run0 : Option (Grid 12) := box26397_12_gram43_run0Rows.map Grid.ofRows
private theorem box26397_12_gram43_run0_eq : (box26397_12_gram42_left.bind (run row26397Orientation.signs 32 0xa1b5ba97a043a042a4b8b9a8ba97a297a793ba73b3409140b9a898b7b9749874b07490747364ba73b0439072b342a432913284b7b387b476b27663949674b27492747364a293764232402140)) = box26397_12_gram43_run0 := by decide +kernel

private def box26397_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram43_run0.bind (run row26397Orientation.signs 6 0xa1b5ba97a043a042a4b8b9a8))).map Grid.toRows)
private def box26397_12_gram43_run32 : Option (Grid 12) := box26397_12_gram43_run32Rows.map Grid.ofRows
private theorem box26397_12_gram43_run32_eq : (box26397_12_gram43_run0.bind (run row26397Orientation.signs 6 0xa1b5ba97a043a042a4b8b9a8)) = box26397_12_gram43_run32 := by decide +kernel

private theorem box26397_12_gram43_run : box26397_12_gram42_left.bind (run row26397Orientation.signs 38 0xa1b5ba97a043a042a4b8b9a8ba97a297a793ba73b3409140b9a898b7b9749874b07490747364ba73b0439072b342a432913284b7b387b476b27663949674b27492747364a293764232402140) = box26397_12_gram43_run32 :=
  run_from_eq row26397Orientation.signs 32 6 0xa1b5ba97a043a042a4b8b9a8ba97a297a793ba73b3409140b9a898b7b9749874b07490747364ba73b0439072b342a432913284b7b387b476b27663949674b27492747364a293764232402140 box26397_12_gram43_run0_eq (box26397_12_gram43_run32_eq)

private def box26397_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram43_run32 0 0 4 7 (-77776333234385) false).map Grid.toRows)
private def box26397_12_gram43_left : Option (Grid 12) := box26397_12_gram43_leftRows.map Grid.ofRows
private theorem box26397_12_gram43_left_eq : splitChild? row26397Orientation.signs box26397_12_gram43_run32 0 0 4 7 (-77776333234385) false = box26397_12_gram43_left := by decide +kernel

private def box26397_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram43_run32 0 0 4 7 (-77776333234385) true).map Grid.toRows)
private def box26397_12_gram43_right : Option (Grid 12) := box26397_12_gram43_rightRows.map Grid.ofRows
private theorem box26397_12_gram43_right_eq : splitChild? row26397Orientation.signs box26397_12_gram43_run32 0 0 4 7 (-77776333234385) true = box26397_12_gram43_right := by decide +kernel

private def box26397_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram43_left.bind (run row26397Orientation.signs 32 0xb942b2a1b471b261a261ba51b9519541a69091407140b176a1b5b1a5a294a1947194b1746174ba9370926092b34290427132a49091403210a6b8a4b8b9a898b784b78697b387b4762194b9749874b2749274907473647642))).map Grid.toRows)
private def box26397_12_gram44_run0 : Option (Grid 12) := box26397_12_gram44_run0Rows.map Grid.ofRows
private theorem box26397_12_gram44_run0_eq : (box26397_12_gram43_left.bind (run row26397Orientation.signs 32 0xb942b2a1b471b261a261ba51b9519541a69091407140b176a1b5b1a5a294a1947194b1746174ba9370926092b34290427132a49091403210a6b8a4b8b9a898b784b78697b387b4762194b9749874b2749274907473647642)) = box26397_12_gram44_run0 := by decide +kernel

private def box26397_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram44_run0.bind (run row26397Orientation.signs 12 0xb942b2a1b471b261a261ba51b9519541a69091407140b176))).map Grid.toRows)
private def box26397_12_gram44_run32 : Option (Grid 12) := box26397_12_gram44_run32Rows.map Grid.ofRows
private theorem box26397_12_gram44_run32_eq : (box26397_12_gram44_run0.bind (run row26397Orientation.signs 12 0xb942b2a1b471b261a261ba51b9519541a69091407140b176)) = box26397_12_gram44_run32 := by decide +kernel

private theorem box26397_12_gram44_run : box26397_12_gram43_left.bind (run row26397Orientation.signs 44 0xb942b2a1b471b261a261ba51b9519541a69091407140b176a1b5b1a5a294a1947194b1746174ba9370926092b34290427132a49091403210a6b8a4b8b9a898b784b78697b387b4762194b9749874b2749274907473647642) = box26397_12_gram44_run32 :=
  run_from_eq row26397Orientation.signs 32 12 0xb942b2a1b471b261a261ba51b9519541a69091407140b176a1b5b1a5a294a1947194b1746174ba9370926092b34290427132a49091403210a6b8a4b8b9a898b784b78697b387b4762194b9749874b2749274907473647642 box26397_12_gram44_run0_eq (box26397_12_gram44_run32_eq)

def box26397_12_gram44 : Tree 12 := .close 44 0xb942b2a1b471b261a261ba51b9519541a69091407140b176a1b5b1a5a294a1947194b1746174ba9370926092b34290427132a49091403210a6b8a4b8b9a898b784b78697b387b4762194b9749874b2749274907473647642
private theorem box26397_12_gram44_checked : box26397_12_gram44.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram44_run (by decide +kernel)

private def box26397_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram43_right.bind (run row26397Orientation.signs 29 0xb095b09450b195a1b951b041b176a1b5b1a5a1947194b974b1746174ba93b3409140a4b8b9a898b784b7b387b4767194b9749874b07490747642))).map Grid.toRows)
private def box26397_12_gram45_run0 : Option (Grid 12) := box26397_12_gram45_run0Rows.map Grid.ofRows
private theorem box26397_12_gram45_run0_eq : (box26397_12_gram43_right.bind (run row26397Orientation.signs 29 0xb095b09450b195a1b951b041b176a1b5b1a5a1947194b974b1746174ba93b3409140a4b8b9a898b784b7b387b4767194b9749874b07490747642)) = box26397_12_gram45_run0 := by decide +kernel

private theorem box26397_12_gram45_run : box26397_12_gram43_right.bind (run row26397Orientation.signs 29 0xb095b09450b195a1b951b041b176a1b5b1a5a1947194b974b1746174ba93b3409140a4b8b9a898b784b7b387b4767194b9749874b07490747642) = box26397_12_gram45_run0 :=
  box26397_12_gram45_run0_eq

def box26397_12_gram45 : Tree 12 := .close 29 0xb095b09450b195a1b951b041b176a1b5b1a5a1947194b974b1746174ba93b3409140a4b8b9a898b784b7b387b4767194b9749874b07490747642
private theorem box26397_12_gram45_checked : box26397_12_gram45.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box26397_12_gram45_run (by decide +kernel)

def box26397_12_gram43 : Tree 12 := .split 38 0xa1b5ba97a043a042a4b8b9a8ba97a297a793ba73b3409140b9a898b7b9749874b07490747364ba73b0439072b342a432913284b7b387b476b27663949674b27492747364a293764232402140 4 7 (-77776333234385) box26397_12_gram44 box26397_12_gram45
private theorem box26397_12_gram43_checked : box26397_12_gram43.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram42_left = true :=
  Tree.checkToFrom_split_eq box26397_12_gram43_run box26397_12_gram43_left_eq box26397_12_gram43_right_eq box26397_12_gram44_checked box26397_12_gram45_checked

private def box26397_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram42_right.bind (run row26397Orientation.signs 32 0xb1a5b1949174ba93a132b9519541324091407140b476b176a1b5b1652194b9746574b1746174907495a36593a293ba73764270423290b3409340634092409140714071307420b387b476709460949674927490747364709276429042))).map Grid.toRows)
private def box26397_12_gram46_run0 : Option (Grid 12) := box26397_12_gram46_run0Rows.map Grid.ofRows
private theorem box26397_12_gram46_run0_eq : (box26397_12_gram42_right.bind (run row26397Orientation.signs 32 0xb1a5b1949174ba93a132b9519541324091407140b476b176a1b5b1652194b9746574b1746174907495a36593a293ba73764270423290b3409340634092409140714071307420b387b476709460949674927490747364709276429042)) = box26397_12_gram46_run0 := by decide +kernel

private def box26397_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram46_run0.bind (run row26397Orientation.signs 14 0xb1a5b1949174ba93a132b9519541324091407140b476b176a1b5b165))).map Grid.toRows)
private def box26397_12_gram46_run32 : Option (Grid 12) := box26397_12_gram46_run32Rows.map Grid.ofRows
private theorem box26397_12_gram46_run32_eq : (box26397_12_gram46_run0.bind (run row26397Orientation.signs 14 0xb1a5b1949174ba93a132b9519541324091407140b476b176a1b5b165)) = box26397_12_gram46_run32 := by decide +kernel

private theorem box26397_12_gram46_run : box26397_12_gram42_right.bind (run row26397Orientation.signs 46 0xb1a5b1949174ba93a132b9519541324091407140b476b176a1b5b1652194b9746574b1746174907495a36593a293ba73764270423290b3409340634092409140714071307420b387b476709460949674927490747364709276429042) = box26397_12_gram46_run32 :=
  run_from_eq row26397Orientation.signs 32 14 0xb1a5b1949174ba93a132b9519541324091407140b476b176a1b5b1652194b9746574b1746174907495a36593a293ba73764270423290b3409340634092409140714071307420b387b476709460949674927490747364709276429042 box26397_12_gram46_run0_eq (box26397_12_gram46_run32_eq)

def box26397_12_gram46 : Tree 12 := .close 46 0xb1a5b1949174ba93a132b9519541324091407140b476b176a1b5b1652194b9746574b1746174907495a36593a293ba73764270423290b3409340634092409140714071307420b387b476709460949674927490747364709276429042
private theorem box26397_12_gram46_checked : box26397_12_gram46.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box26397_12_gram46_run (by decide +kernel)

def box26397_12_gram42 : Tree 12 := .split 15 0x7094b074b964b0439072b476b47171306394719470949674927473647642 2 4 (-114056390577200) box26397_12_gram43 box26397_12_gram46
private theorem box26397_12_gram42_checked : box26397_12_gram42.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram42_run box26397_12_gram42_left_eq box26397_12_gram42_right_eq box26397_12_gram43_checked box26397_12_gram46_checked

def box26397_12_gram38 : Tree 12 := .split 5 0x91649064639496747642 4 7 (-83463907873266) box26397_12_gram39 box26397_12_gram42
private theorem box26397_12_gram38_checked : box26397_12_gram38.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram38_run box26397_12_gram38_left_eq box26397_12_gram38_right_eq box26397_12_gram39_checked box26397_12_gram42_checked

def box26397_12_gram34 : Tree 12 := .split 3 0xa29792747042 2 4 (-122182428553712) box26397_12_gram35 box26397_12_gram38
private theorem box26397_12_gram34_checked : box26397_12_gram34.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram34_run box26397_12_gram34_left_eq box26397_12_gram34_right_eq box26397_12_gram35_checked box26397_12_gram38_checked

def box26397_12_gram26 : Tree 12 := .split 0 0x0 4 7 (-94839057151027) box26397_12_gram27 box26397_12_gram34
private theorem box26397_12_gram26_checked : box26397_12_gram26.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram26_run box26397_12_gram26_left_eq box26397_12_gram26_right_eq box26397_12_gram27_checked box26397_12_gram34_checked

def box26397_12_gram24 : Tree 12 := .split 0 0x0 2 4 (-138434504506736) box26397_12_gram25 box26397_12_gram26
theorem box26397_12_gram24_checked : box26397_12_gram24.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box26397_12_gram24_run box26397_12_gram24_left_eq box26397_12_gram24_right_eq box26397_12_gram25_checked box26397_12_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
