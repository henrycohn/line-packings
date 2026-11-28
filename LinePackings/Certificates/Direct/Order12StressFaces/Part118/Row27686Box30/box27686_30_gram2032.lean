module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram2032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2031_left.bind (run row27686Orientation.signs 7 0x403143a787a175a1a471a3713271))).map Grid.toRows)
private def box27686_30_gram2032_run0 : Option (Grid 12) := box27686_30_gram2032_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2032_run0_eq : (box27686_30_gram2031_left.bind (run row27686Orientation.signs 7 0x403143a787a175a1a471a3713271)) = box27686_30_gram2032_run0 := by decide +kernel

private theorem box27686_30_gram2032_run : box27686_30_gram2031_left.bind (run row27686Orientation.signs 7 0x403143a787a175a1a471a3713271) = box27686_30_gram2032_run0 :=
  box27686_30_gram2032_run0_eq

private def box27686_30_gram2032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2032_run0 0 0 3 7 (109795548201526) false).map Grid.toRows)
private def box27686_30_gram2032_left : Option (Grid 12) := box27686_30_gram2032_leftRows.map Grid.ofRows
private theorem box27686_30_gram2032_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2032_run0 0 0 3 7 (109795548201526) false = box27686_30_gram2032_left := by decide +kernel

private def box27686_30_gram2032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2032_run0 0 0 3 7 (109795548201526) true).map Grid.toRows)
private def box27686_30_gram2032_right : Option (Grid 12) := box27686_30_gram2032_rightRows.map Grid.ofRows
private theorem box27686_30_gram2032_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2032_run0 0 0 3 7 (109795548201526) true = box27686_30_gram2032_right := by decide +kernel

private def box27686_30_gram2033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2032_left.bind (run row27686Orientation.signs 24 0x984080737653637287a1a27184a021a08490a081a271327021308173a0738073765363726072a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram2033_run0 : Option (Grid 12) := box27686_30_gram2033_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2033_run0_eq : (box27686_30_gram2032_left.bind (run row27686Orientation.signs 24 0x984080737653637287a1a27184a021a08490a081a271327021308173a0738073765363726072a3715371437170313270)) = box27686_30_gram2033_run0 := by decide +kernel

private theorem box27686_30_gram2033_run : box27686_30_gram2032_left.bind (run row27686Orientation.signs 24 0x984080737653637287a1a27184a021a08490a081a271327021308173a0738073765363726072a3715371437170313270) = box27686_30_gram2033_run0 :=
  box27686_30_gram2033_run0_eq

private def box27686_30_gram2033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2033_run0 0 0 1 10 (91626854615041) false).map Grid.toRows)
private def box27686_30_gram2033_left : Option (Grid 12) := box27686_30_gram2033_leftRows.map Grid.ofRows
private theorem box27686_30_gram2033_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2033_run0 0 0 1 10 (91626854615041) false = box27686_30_gram2033_left := by decide +kernel

private def box27686_30_gram2033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2033_run0 0 0 1 10 (91626854615041) true).map Grid.toRows)
private def box27686_30_gram2033_right : Option (Grid 12) := box27686_30_gram2033_rightRows.map Grid.ofRows
private theorem box27686_30_gram2033_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2033_run0 0 0 1 10 (91626854615041) true = box27686_30_gram2033_right := by decide +kernel

private def box27686_30_gram2034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2033_left.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b898b696758675617595418541762121a08490a940984096b86175978386739173817380739753637287a185a1a081a271954185419031762184a021a0849098409783917381738073765390436372615287a152a1a08163715371a2715271403184a021a0849043a761a5a675a98397838173a07380737653637287a175a154a1a081a471a371a27121a0))).map Grid.toRows)
private def box27686_30_gram2034_run0 : Option (Grid 12) := box27686_30_gram2034_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2034_run0_eq : (box27686_30_gram2033_left.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b898b696758675617595418541762121a08490a940984096b86175978386739173817380739753637287a185a1a081a271954185419031762184a021a0849098409783917381738073765390436372615287a152a1a08163715371a2715271403184a021a0849043a761a5a675a98397838173a07380737653637287a175a154a1a081a471a371a27121a0)) = box27686_30_gram2034_run0 := by decide +kernel

private def box27686_30_gram2034_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2034_run0.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b898b696758675617595418541762121a08490a940984096b86175978386739173817380739753637287a185a1a081a271954185419031762184a021a08490984097839173817380737653))).map Grid.toRows)
private def box27686_30_gram2034_run32 : Option (Grid 12) := box27686_30_gram2034_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2034_run32_eq : (box27686_30_gram2034_run0.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b898b696758675617595418541762121a08490a940984096b86175978386739173817380739753637287a185a1a081a271954185419031762184a021a08490984097839173817380737653)) = box27686_30_gram2034_run32 := by decide +kernel

private def box27686_30_gram2034_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2034_run32.bind (run row27686Orientation.signs 11 0x76217680618086b960a996b898b69675867561759541))).map Grid.toRows)
private def box27686_30_gram2034_run64 : Option (Grid 12) := box27686_30_gram2034_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2034_run64_eq : (box27686_30_gram2034_run32.bind (run row27686Orientation.signs 11 0x76217680618086b960a996b898b69675867561759541)) = box27686_30_gram2034_run64 := by decide +kernel

private theorem box27686_30_gram2034_run : box27686_30_gram2033_left.bind (run row27686Orientation.signs 75 0x76217680618086b960a996b898b696758675617595418541762121a08490a940984096b86175978386739173817380739753637287a185a1a081a271954185419031762184a021a0849098409783917381738073765390436372615287a152a1a08163715371a2715271403184a021a0849043a761a5a675a98397838173a07380737653637287a175a154a1a081a471a371a27121a0) = box27686_30_gram2034_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x76217680618086b960a996b898b696758675617595418541762121a08490a940984096b86175978386739173817380739753637287a185a1a081a271954185419031762184a021a0849098409783917381738073765390436372615287a152a1a08163715371a2715271403184a021a0849043a761a5a675a98397838173a07380737653637287a175a154a1a081a471a371a27121a0 box27686_30_gram2034_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x76217680618086b960a996b898b696758675617595418541762121a08490a940984096b86175978386739173817380739753637287a185a1a081a271954185419031762184a021a08490984097839173817380737653 box27686_30_gram2034_run32_eq (box27686_30_gram2034_run64_eq))

def box27686_30_gram2034 : Tree 12 := .close 75 0x76217680618086b960a996b898b696758675617595418541762121a08490a940984096b86175978386739173817380739753637287a185a1a081a271954185419031762184a021a0849098409783917381738073765390436372615287a152a1a08163715371a2715271403184a021a0849043a761a5a675a98397838173a07380737653637287a175a154a1a081a471a371a27121a0
private theorem box27686_30_gram2034_checked : box27686_30_gram2034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2033_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2034_run (by decide +kernel)

private def box27686_30_gram2035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2033_right.bind (run row27686Orientation.signs 21 0x76536372615252a1527121a076536372a27121a076536372a27121a0a08153718173a07375a1a371a271))).map Grid.toRows)
private def box27686_30_gram2035_run0 : Option (Grid 12) := box27686_30_gram2035_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2035_run0_eq : (box27686_30_gram2033_right.bind (run row27686Orientation.signs 21 0x76536372615252a1527121a076536372a27121a076536372a27121a0a08153718173a07375a1a371a271)) = box27686_30_gram2035_run0 := by decide +kernel

private theorem box27686_30_gram2035_run : box27686_30_gram2033_right.bind (run row27686Orientation.signs 21 0x76536372615252a1527121a076536372a27121a076536372a27121a0a08153718173a07375a1a371a271) = box27686_30_gram2035_run0 :=
  box27686_30_gram2035_run0_eq

private def box27686_30_gram2035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2035_run0 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2035_left : Option (Grid 12) := box27686_30_gram2035_leftRows.map Grid.ofRows
private theorem box27686_30_gram2035_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2035_run0 0 0 1 7 (-46305293228487) false = box27686_30_gram2035_left := by decide +kernel

private def box27686_30_gram2035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2035_run0 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2035_right : Option (Grid 12) := box27686_30_gram2035_rightRows.map Grid.ofRows
private theorem box27686_30_gram2035_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2035_run0 0 0 1 7 (-46305293228487) true = box27686_30_gram2035_right := by decide +kernel

private def box27686_30_gram2036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2035_left.bind (run row27686Orientation.signs 32 0x98b69675867597839753984387a185a153719541762184a0213096b861a5a6756175867385738173984391436352763287a175a184a154a1a471547163715371437152713271))).map Grid.toRows)
private def box27686_30_gram2036_run0 : Option (Grid 12) := box27686_30_gram2036_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2036_run0_eq : (box27686_30_gram2035_left.bind (run row27686Orientation.signs 32 0x98b69675867597839753984387a185a153719541762184a0213096b861a5a6756175867385738173984391436352763287a175a184a154a1a471547163715371437152713271)) = box27686_30_gram2036_run0 := by decide +kernel

private def box27686_30_gram2036_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2036_run0.bind (run row27686Orientation.signs 3 0x98b696758675))).map Grid.toRows)
private def box27686_30_gram2036_run32 : Option (Grid 12) := box27686_30_gram2036_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2036_run32_eq : (box27686_30_gram2036_run0.bind (run row27686Orientation.signs 3 0x98b696758675)) = box27686_30_gram2036_run32 := by decide +kernel

private theorem box27686_30_gram2036_run : box27686_30_gram2035_left.bind (run row27686Orientation.signs 35 0x98b69675867597839753984387a185a153719541762184a0213096b861a5a6756175867385738173984391436352763287a175a184a154a1a471547163715371437152713271) = box27686_30_gram2036_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b69675867597839753984387a185a153719541762184a0213096b861a5a6756175867385738173984391436352763287a175a184a154a1a471547163715371437152713271 box27686_30_gram2036_run0_eq (box27686_30_gram2036_run32_eq)

def box27686_30_gram2036 : Tree 12 := .close 35 0x98b69675867597839753984387a185a153719541762184a0213096b861a5a6756175867385738173984391436352763287a175a184a154a1a471547163715371437152713271
private theorem box27686_30_gram2036_checked : box27686_30_gram2036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2035_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2036_run (by decide +kernel)

private def box27686_30_gram2037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2035_right.bind (run row27686Orientation.signs 26 0x98b6967597839753984386719541762184a021a096b861758673a07398439143635275a15471a371637153714371527170317621))).map Grid.toRows)
private def box27686_30_gram2037_run0 : Option (Grid 12) := box27686_30_gram2037_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2037_run0_eq : (box27686_30_gram2035_right.bind (run row27686Orientation.signs 26 0x98b6967597839753984386719541762184a021a096b861758673a07398439143635275a15471a371637153714371527170317621)) = box27686_30_gram2037_run0 := by decide +kernel

private theorem box27686_30_gram2037_run : box27686_30_gram2035_right.bind (run row27686Orientation.signs 26 0x98b6967597839753984386719541762184a021a096b861758673a07398439143635275a15471a371637153714371527170317621) = box27686_30_gram2037_run0 :=
  box27686_30_gram2037_run0_eq

def box27686_30_gram2037 : Tree 12 := .close 26 0x98b6967597839753984386719541762184a021a096b861758673a07398439143635275a15471a371637153714371527170317621
private theorem box27686_30_gram2037_checked : box27686_30_gram2037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2035_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2037_run (by decide +kernel)

def box27686_30_gram2035 : Tree 12 := .split 21 0x76536372615252a1527121a076536372a27121a076536372a27121a0a08153718173a07375a1a371a271 1 7 (-46305293228487) box27686_30_gram2036 box27686_30_gram2037
private theorem box27686_30_gram2035_checked : box27686_30_gram2035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2033_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2035_run box27686_30_gram2035_left_eq box27686_30_gram2035_right_eq box27686_30_gram2036_checked box27686_30_gram2037_checked

def box27686_30_gram2033 : Tree 12 := .split 24 0x984080737653637287a1a27184a021a08490a081a271327021308173a0738073765363726072a3715371437170313270 1 10 (91626854615041) box27686_30_gram2034 box27686_30_gram2035
private theorem box27686_30_gram2033_checked : box27686_30_gram2033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2032_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2033_run box27686_30_gram2033_left_eq box27686_30_gram2033_right_eq box27686_30_gram2034_checked box27686_30_gram2035_checked

private def box27686_30_gram2038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2032_right.bind (run row27686Orientation.signs 32 0xb1977653b781b183b3989840b793b1939783b3988173807387a1a081a27184a0984021308173914390436372a081403184a084903270983043a7a07380739043a371537143713271973187317031))).map Grid.toRows)
private def box27686_30_gram2038_run0 : Option (Grid 12) := box27686_30_gram2038_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2038_run0_eq : (box27686_30_gram2032_right.bind (run row27686Orientation.signs 32 0xb1977653b781b183b3989840b793b1939783b3988173807387a1a081a27184a0984021308173914390436372a081403184a084903270983043a7a07380739043a371537143713271973187317031)) = box27686_30_gram2038_run0 := by decide +kernel

private def box27686_30_gram2038_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2038_run0.bind (run row27686Orientation.signs 7 0xb1977653b781b183b3989840b793))).map Grid.toRows)
private def box27686_30_gram2038_run32 : Option (Grid 12) := box27686_30_gram2038_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2038_run32_eq : (box27686_30_gram2038_run0.bind (run row27686Orientation.signs 7 0xb1977653b781b183b3989840b793)) = box27686_30_gram2038_run32 := by decide +kernel

private theorem box27686_30_gram2038_run : box27686_30_gram2032_right.bind (run row27686Orientation.signs 39 0xb1977653b781b183b3989840b793b1939783b3988173807387a1a081a27184a0984021308173914390436372a081403184a084903270983043a7a07380739043a371537143713271973187317031) = box27686_30_gram2038_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb1977653b781b183b3989840b793b1939783b3988173807387a1a081a27184a0984021308173914390436372a081403184a084903270983043a7a07380739043a371537143713271973187317031 box27686_30_gram2038_run0_eq (box27686_30_gram2038_run32_eq)

private def box27686_30_gram2038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2038_run32 0 0 1 10 (91626854615041) false).map Grid.toRows)
private def box27686_30_gram2038_left : Option (Grid 12) := box27686_30_gram2038_leftRows.map Grid.ofRows
private theorem box27686_30_gram2038_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2038_run32 0 0 1 10 (91626854615041) false = box27686_30_gram2038_left := by decide +kernel

private def box27686_30_gram2038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2038_run32 0 0 1 10 (91626854615041) true).map Grid.toRows)
private def box27686_30_gram2038_right : Option (Grid 12) := box27686_30_gram2038_rightRows.map Grid.ofRows
private theorem box27686_30_gram2038_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2038_run32 0 0 1 10 (91626854615041) true = box27686_30_gram2038_right := by decide +kernel

private def box27686_30_gram2039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2038_left.bind (run row27686Orientation.signs 32 0x21b6b296b28621869675867561756182b281826195418541762192a021a0a94086b996b8b197967586756175978391838673827381739753b79287a185a1b781b281a0814081957163715371a27195418541973192319031762184a092a082a021a08490a980a9409840b19761a5a6759783918382738173a073807376536372615287a175a184a154a152a1b781a081a471a371a27121a0))).map Grid.toRows)
private def box27686_30_gram2039_run0 : Option (Grid 12) := box27686_30_gram2039_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2039_run0_eq : (box27686_30_gram2038_left.bind (run row27686Orientation.signs 32 0x21b6b296b28621869675867561756182b281826195418541762192a021a0a94086b996b8b197967586756175978391838673827381739753b79287a185a1b781b281a0814081957163715371a27195418541973192319031762184a092a082a021a08490a980a9409840b19761a5a6759783918382738173a073807376536372615287a175a184a154a152a1b781a081a471a371a27121a0)) = box27686_30_gram2039_run0 := by decide +kernel

private def box27686_30_gram2039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2039_run0.bind (run row27686Orientation.signs 32 0x21b6b296b28621869675867561756182b281826195418541762192a021a0a94086b996b8b197967586756175978391838673827381739753b79287a185a1b781b281a0814081957163715371a27195418541973192319031))).map Grid.toRows)
private def box27686_30_gram2039_run32 : Option (Grid 12) := box27686_30_gram2039_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2039_run32_eq : (box27686_30_gram2039_run0.bind (run row27686Orientation.signs 32 0x21b6b296b28621869675867561756182b281826195418541762192a021a0a94086b996b8b197967586756175978391838673827381739753b79287a185a1b781b281a0814081957163715371a27195418541973192319031)) = box27686_30_gram2039_run32 := by decide +kernel

private def box27686_30_gram2039_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2039_run32.bind (run row27686Orientation.signs 12 0x21b6b296b28621869675867561756182b281826195418541))).map Grid.toRows)
private def box27686_30_gram2039_run64 : Option (Grid 12) := box27686_30_gram2039_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2039_run64_eq : (box27686_30_gram2039_run32.bind (run row27686Orientation.signs 12 0x21b6b296b28621869675867561756182b281826195418541)) = box27686_30_gram2039_run64 := by decide +kernel

private theorem box27686_30_gram2039_run : box27686_30_gram2038_left.bind (run row27686Orientation.signs 76 0x21b6b296b28621869675867561756182b281826195418541762192a021a0a94086b996b8b197967586756175978391838673827381739753b79287a185a1b781b281a0814081957163715371a27195418541973192319031762184a092a082a021a08490a980a9409840b19761a5a6759783918382738173a073807376536372615287a175a184a154a152a1b781a081a471a371a27121a0) = box27686_30_gram2039_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x21b6b296b28621869675867561756182b281826195418541762192a021a0a94086b996b8b197967586756175978391838673827381739753b79287a185a1b781b281a0814081957163715371a27195418541973192319031762184a092a082a021a08490a980a9409840b19761a5a6759783918382738173a073807376536372615287a175a184a154a152a1b781a081a471a371a27121a0 box27686_30_gram2039_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x21b6b296b28621869675867561756182b281826195418541762192a021a0a94086b996b8b197967586756175978391838673827381739753b79287a185a1b781b281a0814081957163715371a27195418541973192319031 box27686_30_gram2039_run32_eq (box27686_30_gram2039_run64_eq))

def box27686_30_gram2039 : Tree 12 := .close 76 0x21b6b296b28621869675867561756182b281826195418541762192a021a0a94086b996b8b197967586756175978391838673827381739753b79287a185a1b781b281a0814081957163715371a27195418541973192319031762184a092a082a021a08490a980a9409840b19761a5a6759783918382738173a073807376536372615287a175a184a154a152a1b781a081a471a371a27121a0
private theorem box27686_30_gram2039_checked : box27686_30_gram2039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2038_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2039_run (by decide +kernel)

private def box27686_30_gram2040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2038_right.bind (run row27686Orientation.signs 32 0x826186b996b896758675617597838621762121a0984082738073975376539043615287a185a152a15371a271527195418541403184a021a0849043a7a07375a154a1a471a371a271))).map Grid.toRows)
private def box27686_30_gram2040_run0 : Option (Grid 12) := box27686_30_gram2040_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2040_run0_eq : (box27686_30_gram2038_right.bind (run row27686Orientation.signs 32 0x826186b996b896758675617597838621762121a0984082738073975376539043615287a185a152a15371a271527195418541403184a021a0849043a7a07375a154a1a471a371a271)) = box27686_30_gram2040_run0 := by decide +kernel

private def box27686_30_gram2040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2040_run0.bind (run row27686Orientation.signs 4 0x826186b996b89675))).map Grid.toRows)
private def box27686_30_gram2040_run32 : Option (Grid 12) := box27686_30_gram2040_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2040_run32_eq : (box27686_30_gram2040_run0.bind (run row27686Orientation.signs 4 0x826186b996b89675)) = box27686_30_gram2040_run32 := by decide +kernel

private theorem box27686_30_gram2040_run : box27686_30_gram2038_right.bind (run row27686Orientation.signs 36 0x826186b996b896758675617597838621762121a0984082738073975376539043615287a185a152a15371a271527195418541403184a021a0849043a7a07375a154a1a471a371a271) = box27686_30_gram2040_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x826186b996b896758675617597838621762121a0984082738073975376539043615287a185a152a15371a271527195418541403184a021a0849043a7a07375a154a1a471a371a271 box27686_30_gram2040_run0_eq (box27686_30_gram2040_run32_eq)

def box27686_30_gram2040 : Tree 12 := .close 36 0x826186b996b896758675617597838621762121a0984082738073975376539043615287a185a152a15371a271527195418541403184a021a0849043a7a07375a154a1a471a371a271
private theorem box27686_30_gram2040_checked : box27686_30_gram2040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2038_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2040_run (by decide +kernel)

def box27686_30_gram2038 : Tree 12 := .split 39 0xb1977653b781b183b3989840b793b1939783b3988173807387a1a081a27184a0984021308173914390436372a081403184a084903270983043a7a07380739043a371537143713271973187317031 1 10 (91626854615041) box27686_30_gram2039 box27686_30_gram2040
private theorem box27686_30_gram2038_checked : box27686_30_gram2038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2032_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2038_run box27686_30_gram2038_left_eq box27686_30_gram2038_right_eq box27686_30_gram2039_checked box27686_30_gram2040_checked

def box27686_30_gram2032 : Tree 12 := .split 7 0x403143a787a175a1a471a3713271 3 7 (109795548201526) box27686_30_gram2033 box27686_30_gram2038
theorem box27686_30_gram2032_checked : box27686_30_gram2032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2031_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2032_run box27686_30_gram2032_left_eq box27686_30_gram2032_right_eq box27686_30_gram2033_checked box27686_30_gram2038_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
