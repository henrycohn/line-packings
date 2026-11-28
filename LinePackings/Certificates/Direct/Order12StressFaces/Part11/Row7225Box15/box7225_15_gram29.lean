module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box15.Bounds

/-! # Gram checks for row 7225 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box7225_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram28_left.bind (run row7225Orientation.signs 3 0x758351636053))).map Grid.toRows)
private def box7225_15_gram29_run0 : Option (Grid 12) := box7225_15_gram29_run0Rows.map Grid.ofRows
private theorem box7225_15_gram29_run0_eq : (box7225_15_gram28_left.bind (run row7225Orientation.signs 3 0x758351636053)) = box7225_15_gram29_run0 := by decide +kernel

private theorem box7225_15_gram29_run : box7225_15_gram28_left.bind (run row7225Orientation.signs 3 0x758351636053) = box7225_15_gram29_run0 :=
  box7225_15_gram29_run0_eq

private def box7225_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram29_run0 0 0 3 10 (-70192286104452) false).map Grid.toRows)
private def box7225_15_gram29_left : Option (Grid 12) := box7225_15_gram29_leftRows.map Grid.ofRows
private theorem box7225_15_gram29_left_eq : splitChild? row7225Orientation.signs box7225_15_gram29_run0 0 0 3 10 (-70192286104452) false = box7225_15_gram29_left := by decide +kernel

private def box7225_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram29_run0 0 0 3 10 (-70192286104452) true).map Grid.toRows)
private def box7225_15_gram29_right : Option (Grid 12) := box7225_15_gram29_rightRows.map Grid.ofRows
private theorem box7225_15_gram29_right_eq : splitChild? row7225Orientation.signs box7225_15_gram29_run0 0 0 3 10 (-70192286104452) true = box7225_15_gram29_right := by decide +kernel

private def box7225_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram29_left.bind (run row7225Orientation.signs 9 0xa37575a37583875353a787a5a38575a3a873))).map Grid.toRows)
private def box7225_15_gram30_run0 : Option (Grid 12) := box7225_15_gram30_run0Rows.map Grid.ofRows
private theorem box7225_15_gram30_run0_eq : (box7225_15_gram29_left.bind (run row7225Orientation.signs 9 0xa37575a37583875353a787a5a38575a3a873)) = box7225_15_gram30_run0 := by decide +kernel

private theorem box7225_15_gram30_run : box7225_15_gram29_left.bind (run row7225Orientation.signs 9 0xa37575a37583875353a787a5a38575a3a873) = box7225_15_gram30_run0 :=
  box7225_15_gram30_run0_eq

def box7225_15_gram30 : Tree 12 := .close 9 0xa37575a37583875353a787a5a38575a3a873
private theorem box7225_15_gram30_checked : box7225_15_gram30.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram30_run (by decide +kernel)

private theorem box7225_15_gram31_run : box7225_15_gram29_right.bind (run row7225Orientation.signs 0 0x0) = box7225_15_gram29_right :=
  run_from_zero row7225Orientation.signs 0 box7225_15_gram29_right

private def box7225_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram29_right 0 0 0 5 (130545262103215) false).map Grid.toRows)
private def box7225_15_gram31_left : Option (Grid 12) := box7225_15_gram31_leftRows.map Grid.ofRows
private theorem box7225_15_gram31_left_eq : splitChild? row7225Orientation.signs box7225_15_gram29_right 0 0 0 5 (130545262103215) false = box7225_15_gram31_left := by decide +kernel

private def box7225_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram29_right 0 0 0 5 (130545262103215) true).map Grid.toRows)
private def box7225_15_gram31_right : Option (Grid 12) := box7225_15_gram31_rightRows.map Grid.ofRows
private theorem box7225_15_gram31_right_eq : splitChild? row7225Orientation.signs box7225_15_gram29_right 0 0 0 5 (130545262103215) true = box7225_15_gram31_right := by decide +kernel

private theorem box7225_15_gram32_run : box7225_15_gram31_left.bind (run row7225Orientation.signs 0 0x0) = box7225_15_gram31_left :=
  run_from_zero row7225Orientation.signs 0 box7225_15_gram31_left

private def box7225_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram31_left 0 0 3 5 (-97309804089542) false).map Grid.toRows)
private def box7225_15_gram32_left : Option (Grid 12) := box7225_15_gram32_leftRows.map Grid.ofRows
private theorem box7225_15_gram32_left_eq : splitChild? row7225Orientation.signs box7225_15_gram31_left 0 0 3 5 (-97309804089542) false = box7225_15_gram32_left := by decide +kernel

private def box7225_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram31_left 0 0 3 5 (-97309804089542) true).map Grid.toRows)
private def box7225_15_gram32_right : Option (Grid 12) := box7225_15_gram32_rightRows.map Grid.ofRows
private theorem box7225_15_gram32_right_eq : splitChild? row7225Orientation.signs box7225_15_gram31_left 0 0 3 5 (-97309804089542) true = box7225_15_gram32_right := by decide +kernel

private def box7225_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram32_left.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_15_gram33_run0 : Option (Grid 12) := box7225_15_gram33_run0Rows.map Grid.ofRows
private theorem box7225_15_gram33_run0_eq : (box7225_15_gram32_left.bind (run row7225Orientation.signs 1 0x5130)) = box7225_15_gram33_run0 := by decide +kernel

private theorem box7225_15_gram33_run : box7225_15_gram32_left.bind (run row7225Orientation.signs 1 0x5130) = box7225_15_gram33_run0 :=
  box7225_15_gram33_run0_eq

def box7225_15_gram33 : Tree 12 := .close 1 0x5130
private theorem box7225_15_gram33_checked : box7225_15_gram33.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram33_run (by decide +kernel)

private def box7225_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram32_right.bind (run row7225Orientation.signs 12 0x403143104031431040314310403143104051b18781536153))).map Grid.toRows)
private def box7225_15_gram34_run0 : Option (Grid 12) := box7225_15_gram34_run0Rows.map Grid.ofRows
private theorem box7225_15_gram34_run0_eq : (box7225_15_gram32_right.bind (run row7225Orientation.signs 12 0x403143104031431040314310403143104051b18781536153)) = box7225_15_gram34_run0 := by decide +kernel

private theorem box7225_15_gram34_run : box7225_15_gram32_right.bind (run row7225Orientation.signs 12 0x403143104031431040314310403143104051b18781536153) = box7225_15_gram34_run0 :=
  box7225_15_gram34_run0_eq

private def box7225_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram34_run0 0 0 3 10 (-50034329029027) false).map Grid.toRows)
private def box7225_15_gram34_left : Option (Grid 12) := box7225_15_gram34_leftRows.map Grid.ofRows
private theorem box7225_15_gram34_left_eq : splitChild? row7225Orientation.signs box7225_15_gram34_run0 0 0 3 10 (-50034329029027) false = box7225_15_gram34_left := by decide +kernel

private def box7225_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram34_run0 0 0 3 10 (-50034329029027) true).map Grid.toRows)
private def box7225_15_gram34_right : Option (Grid 12) := box7225_15_gram34_rightRows.map Grid.ofRows
private theorem box7225_15_gram34_right_eq : splitChild? row7225Orientation.signs box7225_15_gram34_run0 0 0 3 10 (-50034329029027) true = box7225_15_gram34_right := by decide +kernel

private def box7225_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram34_left.bind (run row7225Orientation.signs 32 0x864184b0b45064b840b8b8a784a654a6ba86b08664b5a685b865a865b05465a36083a873a673867380738763706376b1b561b194403176214321b480425084a691a6b586b086a96464a354a3a9838073a653b071403165214321217064504250321054a693a6b165a65372518431403165214321217064504210321054a6b58654868163a65372514251652164802170725096b8b8a784a6718370836083a87386738073a1637251a63187a375a364a3a673a853a1536431))).map Grid.toRows)
private def box7225_15_gram35_run0 : Option (Grid 12) := box7225_15_gram35_run0Rows.map Grid.ofRows
private theorem box7225_15_gram35_run0_eq : (box7225_15_gram34_left.bind (run row7225Orientation.signs 32 0x864184b0b45064b840b8b8a784a654a6ba86b08664b5a685b865a865b05465a36083a873a673867380738763706376b1b561b194403176214321b480425084a691a6b586b086a96464a354a3a9838073a653b071403165214321217064504250321054a693a6b165a65372518431403165214321217064504210321054a6b58654868163a65372514251652164802170725096b8b8a784a6718370836083a87386738073a1637251a63187a375a364a3a673a853a1536431)) = box7225_15_gram35_run0 := by decide +kernel

private def box7225_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram35_run0.bind (run row7225Orientation.signs 32 0x864184b0b45064b840b8b8a784a654a6ba86b08664b5a685b865a865b05465a36083a873a673867380738763706376b1b561b194403176214321b480425084a691a6b586b086a96464a354a3a9838073a653b071403165214321217064504250321054a693a6b165a6537251843140316521432121706450))).map Grid.toRows)
private def box7225_15_gram35_run32 : Option (Grid 12) := box7225_15_gram35_run32Rows.map Grid.ofRows
private theorem box7225_15_gram35_run32_eq : (box7225_15_gram35_run0.bind (run row7225Orientation.signs 32 0x864184b0b45064b840b8b8a784a654a6ba86b08664b5a685b865a865b05465a36083a873a673867380738763706376b1b561b194403176214321b480425084a691a6b586b086a96464a354a3a9838073a653b071403165214321217064504250321054a693a6b165a6537251843140316521432121706450)) = box7225_15_gram35_run32 := by decide +kernel

private def box7225_15_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram35_run32.bind (run row7225Orientation.signs 28 0x864184b0b45064b840b8b8a784a654a6ba86b08664b5a685b865a865b05465a36083a873a673867380738763706376b1b561b19440317621))).map Grid.toRows)
private def box7225_15_gram35_run64 : Option (Grid 12) := box7225_15_gram35_run64Rows.map Grid.ofRows
private theorem box7225_15_gram35_run64_eq : (box7225_15_gram35_run32.bind (run row7225Orientation.signs 28 0x864184b0b45064b840b8b8a784a654a6ba86b08664b5a685b865a865b05465a36083a873a673867380738763706376b1b561b19440317621)) = box7225_15_gram35_run64 := by decide +kernel

private theorem box7225_15_gram35_run : box7225_15_gram34_left.bind (run row7225Orientation.signs 92 0x864184b0b45064b840b8b8a784a654a6ba86b08664b5a685b865a865b05465a36083a873a673867380738763706376b1b561b194403176214321b480425084a691a6b586b086a96464a354a3a9838073a653b071403165214321217064504250321054a693a6b165a65372518431403165214321217064504210321054a6b58654868163a65372514251652164802170725096b8b8a784a6718370836083a87386738073a1637251a63187a375a364a3a673a853a1536431) = box7225_15_gram35_run64 :=
  run_from_eq row7225Orientation.signs 32 60 0x864184b0b45064b840b8b8a784a654a6ba86b08664b5a685b865a865b05465a36083a873a673867380738763706376b1b561b194403176214321b480425084a691a6b586b086a96464a354a3a9838073a653b071403165214321217064504250321054a693a6b165a65372518431403165214321217064504210321054a6b58654868163a65372514251652164802170725096b8b8a784a6718370836083a87386738073a1637251a63187a375a364a3a673a853a1536431 box7225_15_gram35_run0_eq (run_from_eq row7225Orientation.signs 32 28 0x864184b0b45064b840b8b8a784a654a6ba86b08664b5a685b865a865b05465a36083a873a673867380738763706376b1b561b194403176214321b480425084a691a6b586b086a96464a354a3a9838073a653b071403165214321217064504250321054a693a6b165a6537251843140316521432121706450 box7225_15_gram35_run32_eq (box7225_15_gram35_run64_eq))

def box7225_15_gram35 : Tree 12 := .close 92 0x864184b0b45064b840b8b8a784a654a6ba86b08664b5a685b865a865b05465a36083a873a673867380738763706376b1b561b194403176214321b480425084a691a6b586b086a96464a354a3a9838073a653b071403165214321217064504250321054a693a6b165a65372518431403165214321217064504210321054a6b58654868163a65372514251652164802170725096b8b8a784a6718370836083a87386738073a1637251a63187a375a364a3a673a853a1536431
private theorem box7225_15_gram35_checked : box7225_15_gram35.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram35_run (by decide +kernel)

private def box7225_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram34_right.bind (run row7225Orientation.signs 4 0x75a3a67364314310))).map Grid.toRows)
private def box7225_15_gram36_run0 : Option (Grid 12) := box7225_15_gram36_run0Rows.map Grid.ofRows
private theorem box7225_15_gram36_run0_eq : (box7225_15_gram34_right.bind (run row7225Orientation.signs 4 0x75a3a67364314310)) = box7225_15_gram36_run0 := by decide +kernel

private theorem box7225_15_gram36_run : box7225_15_gram34_right.bind (run row7225Orientation.signs 4 0x75a3a67364314310) = box7225_15_gram36_run0 :=
  box7225_15_gram36_run0_eq

private def box7225_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram36_run0 0 0 0 5 (117981357362310) false).map Grid.toRows)
private def box7225_15_gram36_left : Option (Grid 12) := box7225_15_gram36_leftRows.map Grid.ofRows
private theorem box7225_15_gram36_left_eq : splitChild? row7225Orientation.signs box7225_15_gram36_run0 0 0 0 5 (117981357362310) false = box7225_15_gram36_left := by decide +kernel

private def box7225_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram36_run0 0 0 0 5 (117981357362310) true).map Grid.toRows)
private def box7225_15_gram36_right : Option (Grid 12) := box7225_15_gram36_rightRows.map Grid.ofRows
private theorem box7225_15_gram36_right_eq : splitChild? row7225Orientation.signs box7225_15_gram36_run0 0 0 0 5 (117981357362310) true = box7225_15_gram36_right := by decide +kernel

private def box7225_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram36_left.bind (run row7225Orientation.signs 3 0x325065205410))).map Grid.toRows)
private def box7225_15_gram37_run0 : Option (Grid 12) := box7225_15_gram37_run0Rows.map Grid.ofRows
private theorem box7225_15_gram37_run0_eq : (box7225_15_gram36_left.bind (run row7225Orientation.signs 3 0x325065205410)) = box7225_15_gram37_run0 := by decide +kernel

private theorem box7225_15_gram37_run : box7225_15_gram36_left.bind (run row7225Orientation.signs 3 0x325065205410) = box7225_15_gram37_run0 :=
  box7225_15_gram37_run0_eq

private def box7225_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram37_run0 0 0 3 5 (-86070898733552) false).map Grid.toRows)
private def box7225_15_gram37_left : Option (Grid 12) := box7225_15_gram37_leftRows.map Grid.ofRows
private theorem box7225_15_gram37_left_eq : splitChild? row7225Orientation.signs box7225_15_gram37_run0 0 0 3 5 (-86070898733552) false = box7225_15_gram37_left := by decide +kernel

private def box7225_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram37_run0 0 0 3 5 (-86070898733552) true).map Grid.toRows)
private def box7225_15_gram37_right : Option (Grid 12) := box7225_15_gram37_rightRows.map Grid.ofRows
private theorem box7225_15_gram37_right_eq : splitChild? row7225Orientation.signs box7225_15_gram37_run0 0 0 3 5 (-86070898733552) true = box7225_15_gram37_right := by decide +kernel

private def box7225_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram37_left.bind (run row7225Orientation.signs 32 0xb16565b4b564b15454a3b45164514351b541b5a764b5b465b16554a3ba71b57164514351b16554a365205410b5a7ba87b58686a375a3a183718351835163a8538753a65364536053))).map Grid.toRows)
private def box7225_15_gram38_run0 : Option (Grid 12) := box7225_15_gram38_run0Rows.map Grid.ofRows
private theorem box7225_15_gram38_run0_eq : (box7225_15_gram37_left.bind (run row7225Orientation.signs 32 0xb16565b4b564b15454a3b45164514351b541b5a764b5b465b16554a3ba71b57164514351b16554a365205410b5a7ba87b58686a375a3a183718351835163a8538753a65364536053)) = box7225_15_gram38_run0 := by decide +kernel

private def box7225_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram38_run0.bind (run row7225Orientation.signs 4 0xb16565b4b564b154))).map Grid.toRows)
private def box7225_15_gram38_run32 : Option (Grid 12) := box7225_15_gram38_run32Rows.map Grid.ofRows
private theorem box7225_15_gram38_run32_eq : (box7225_15_gram38_run0.bind (run row7225Orientation.signs 4 0xb16565b4b564b154)) = box7225_15_gram38_run32 := by decide +kernel

private theorem box7225_15_gram38_run : box7225_15_gram37_left.bind (run row7225Orientation.signs 36 0xb16565b4b564b15454a3b45164514351b541b5a764b5b465b16554a3ba71b57164514351b16554a365205410b5a7ba87b58686a375a3a183718351835163a8538753a65364536053) = box7225_15_gram38_run32 :=
  run_from_eq row7225Orientation.signs 32 4 0xb16565b4b564b15454a3b45164514351b541b5a764b5b465b16554a3ba71b57164514351b16554a365205410b5a7ba87b58686a375a3a183718351835163a8538753a65364536053 box7225_15_gram38_run0_eq (box7225_15_gram38_run32_eq)

def box7225_15_gram38 : Tree 12 := .close 36 0xb16565b4b564b15454a3b45164514351b541b5a764b5b465b16554a3ba71b57164514351b16554a365205410b5a7ba87b58686a375a3a183718351835163a8538753a65364536053
private theorem box7225_15_gram38_checked : box7225_15_gram38.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram38_run (by decide +kernel)

private def box7225_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram37_right.bind (run row7225Orientation.signs 32 0x54b651b621b664b5b265b2848254b154b561b194b571b45091a6b086b165b194b08454a3a6538453a943b571435140316521b870b450213096b893a791a6b0868265b165b194b084a1548453a943b870b45096b893a791a6b086b08454a3a6538453a943b5713261435140316521b8709370b4504250213096b8b086b16590a4b1949184b084a964a954a15454a3a6538453b57132614351425140316521b870b4506450213096b8b086b1949184b08454a38453b57132614351b8702130b086b0844031b870b0848453b071b465b16554a3b571326164514351403154a37183b1536153b06243514051b8a7b18787b6b58686a375a354a35183a063a853a65364538153a053))).map Grid.toRows)
private def box7225_15_gram39_run0 : Option (Grid 12) := box7225_15_gram39_run0Rows.map Grid.ofRows
private theorem box7225_15_gram39_run0_eq : (box7225_15_gram37_right.bind (run row7225Orientation.signs 32 0x54b651b621b664b5b265b2848254b154b561b194b571b45091a6b086b165b194b08454a3a6538453a943b571435140316521b870b450213096b893a791a6b0868265b165b194b084a1548453a943b870b45096b893a791a6b086b08454a3a6538453a943b5713261435140316521b8709370b4504250213096b8b086b16590a4b1949184b084a964a954a15454a3a6538453b57132614351425140316521b870b4506450213096b8b086b1949184b08454a38453b57132614351b8702130b086b0844031b870b0848453b071b465b16554a3b571326164514351403154a37183b1536153b06243514051b8a7b18787b6b58686a375a354a35183a063a853a65364538153a053)) = box7225_15_gram39_run0 := by decide +kernel

private def box7225_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram39_run0.bind (run row7225Orientation.signs 32 0x54b651b621b664b5b265b2848254b154b561b194b571b45091a6b086b165b194b08454a3a6538453a943b571435140316521b870b450213096b893a791a6b0868265b165b194b084a1548453a943b870b45096b893a791a6b086b08454a3a6538453a943b5713261435140316521b8709370b4504250213096b8b086b16590a4b1949184b084a964a954a15454a3a6538453b57132614351425140316521b870b4506450213096b8b086b1949184b08454a38453b57132614351b8702130b086b0844031b870))).map Grid.toRows)
private def box7225_15_gram39_run32 : Option (Grid 12) := box7225_15_gram39_run32Rows.map Grid.ofRows
private theorem box7225_15_gram39_run32_eq : (box7225_15_gram39_run0.bind (run row7225Orientation.signs 32 0x54b651b621b664b5b265b2848254b154b561b194b571b45091a6b086b165b194b08454a3a6538453a943b571435140316521b870b450213096b893a791a6b0868265b165b194b084a1548453a943b870b45096b893a791a6b086b08454a3a6538453a943b5713261435140316521b8709370b4504250213096b8b086b16590a4b1949184b084a964a954a15454a3a6538453b57132614351425140316521b870b4506450213096b8b086b1949184b08454a38453b57132614351b8702130b086b0844031b870)) = box7225_15_gram39_run32 := by decide +kernel

private def box7225_15_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram39_run32.bind (run row7225Orientation.signs 32 0x54b651b621b664b5b265b2848254b154b561b194b571b45091a6b086b165b194b08454a3a6538453a943b571435140316521b870b450213096b893a791a6b0868265b165b194b084a1548453a943b870b45096b893a791a6b086b08454a3a6538453a943b5713261435140316521b8709370b4504250213096b8b086b16590a4b1949184b084))).map Grid.toRows)
private def box7225_15_gram39_run64 : Option (Grid 12) := box7225_15_gram39_run64Rows.map Grid.ofRows
private theorem box7225_15_gram39_run64_eq : (box7225_15_gram39_run32.bind (run row7225Orientation.signs 32 0x54b651b621b664b5b265b2848254b154b561b194b571b45091a6b086b165b194b08454a3a6538453a943b571435140316521b870b450213096b893a791a6b0868265b165b194b084a1548453a943b870b45096b893a791a6b086b08454a3a6538453a943b5713261435140316521b8709370b4504250213096b8b086b16590a4b1949184b084)) = box7225_15_gram39_run64 := by decide +kernel

private def box7225_15_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram39_run64.bind (run row7225Orientation.signs 32 0x54b651b621b664b5b265b2848254b154b561b194b571b45091a6b086b165b194b08454a3a6538453a943b571435140316521b870b450213096b893a791a6b0868265b165b194))).map Grid.toRows)
private def box7225_15_gram39_run96 : Option (Grid 12) := box7225_15_gram39_run96Rows.map Grid.ofRows
private theorem box7225_15_gram39_run96_eq : (box7225_15_gram39_run64.bind (run row7225Orientation.signs 32 0x54b651b621b664b5b265b2848254b154b561b194b571b45091a6b086b165b194b08454a3a6538453a943b571435140316521b870b450213096b893a791a6b0868265b165b194)) = box7225_15_gram39_run96 := by decide +kernel

private def box7225_15_gram39_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram39_run96.bind (run row7225Orientation.signs 3 0x54b651b621b6))).map Grid.toRows)
private def box7225_15_gram39_run128 : Option (Grid 12) := box7225_15_gram39_run128Rows.map Grid.ofRows
private theorem box7225_15_gram39_run128_eq : (box7225_15_gram39_run96.bind (run row7225Orientation.signs 3 0x54b651b621b6)) = box7225_15_gram39_run128 := by decide +kernel

private theorem box7225_15_gram39_run : box7225_15_gram37_right.bind (run row7225Orientation.signs 131 0x54b651b621b664b5b265b2848254b154b561b194b571b45091a6b086b165b194b08454a3a6538453a943b571435140316521b870b450213096b893a791a6b0868265b165b194b084a1548453a943b870b45096b893a791a6b086b08454a3a6538453a943b5713261435140316521b8709370b4504250213096b8b086b16590a4b1949184b084a964a954a15454a3a6538453b57132614351425140316521b870b4506450213096b8b086b1949184b08454a38453b57132614351b8702130b086b0844031b870b0848453b071b465b16554a3b571326164514351403154a37183b1536153b06243514051b8a7b18787b6b58686a375a354a35183a063a853a65364538153a053) = box7225_15_gram39_run128 :=
  run_from_eq row7225Orientation.signs 32 99 0x54b651b621b664b5b265b2848254b154b561b194b571b45091a6b086b165b194b08454a3a6538453a943b571435140316521b870b450213096b893a791a6b0868265b165b194b084a1548453a943b870b45096b893a791a6b086b08454a3a6538453a943b5713261435140316521b8709370b4504250213096b8b086b16590a4b1949184b084a964a954a15454a3a6538453b57132614351425140316521b870b4506450213096b8b086b1949184b08454a38453b57132614351b8702130b086b0844031b870b0848453b071b465b16554a3b571326164514351403154a37183b1536153b06243514051b8a7b18787b6b58686a375a354a35183a063a853a65364538153a053 box7225_15_gram39_run0_eq (run_from_eq row7225Orientation.signs 32 67 0x54b651b621b664b5b265b2848254b154b561b194b571b45091a6b086b165b194b08454a3a6538453a943b571435140316521b870b450213096b893a791a6b0868265b165b194b084a1548453a943b870b45096b893a791a6b086b08454a3a6538453a943b5713261435140316521b8709370b4504250213096b8b086b16590a4b1949184b084a964a954a15454a3a6538453b57132614351425140316521b870b4506450213096b8b086b1949184b08454a38453b57132614351b8702130b086b0844031b870 box7225_15_gram39_run32_eq (run_from_eq row7225Orientation.signs 32 35 0x54b651b621b664b5b265b2848254b154b561b194b571b45091a6b086b165b194b08454a3a6538453a943b571435140316521b870b450213096b893a791a6b0868265b165b194b084a1548453a943b870b45096b893a791a6b086b08454a3a6538453a943b5713261435140316521b8709370b4504250213096b8b086b16590a4b1949184b084 box7225_15_gram39_run64_eq (run_from_eq row7225Orientation.signs 32 3 0x54b651b621b664b5b265b2848254b154b561b194b571b45091a6b086b165b194b08454a3a6538453a943b571435140316521b870b450213096b893a791a6b0868265b165b194 box7225_15_gram39_run96_eq (box7225_15_gram39_run128_eq))))

private def box7225_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram39_run128 0 0 3 10 (-39955350491315) false).map Grid.toRows)
private def box7225_15_gram39_left : Option (Grid 12) := box7225_15_gram39_leftRows.map Grid.ofRows
private theorem box7225_15_gram39_left_eq : splitChild? row7225Orientation.signs box7225_15_gram39_run128 0 0 3 10 (-39955350491315) false = box7225_15_gram39_left := by decide +kernel

private def box7225_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_15_gram39_run128 0 0 3 10 (-39955350491315) true).map Grid.toRows)
private def box7225_15_gram39_right : Option (Grid 12) := box7225_15_gram39_rightRows.map Grid.ofRows
private theorem box7225_15_gram39_right_eq : splitChild? row7225Orientation.signs box7225_15_gram39_run128 0 0 3 10 (-39955350491315) true = box7225_15_gram39_right := by decide +kernel

private def box7225_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram39_left.bind (run row7225Orientation.signs 3 0xb261b251b541))).map Grid.toRows)
private def box7225_15_gram40_run0 : Option (Grid 12) := box7225_15_gram40_run0Rows.map Grid.ofRows
private theorem box7225_15_gram40_run0_eq : (box7225_15_gram39_left.bind (run row7225Orientation.signs 3 0xb261b251b541)) = box7225_15_gram40_run0 := by decide +kernel

private theorem box7225_15_gram40_run : box7225_15_gram39_left.bind (run row7225Orientation.signs 3 0xb261b251b541) = box7225_15_gram40_run0 :=
  box7225_15_gram40_run0_eq

def box7225_15_gram40 : Tree 12 := .close 3 0xb261b251b541
private theorem box7225_15_gram40_checked : box7225_15_gram40.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box7225_15_gram40_run (by decide +kernel)

private def box7225_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram39_right.bind (run row7225Orientation.signs 3 0xb261b251b541))).map Grid.toRows)
private def box7225_15_gram41_run0 : Option (Grid 12) := box7225_15_gram41_run0Rows.map Grid.ofRows
private theorem box7225_15_gram41_run0_eq : (box7225_15_gram39_right.bind (run row7225Orientation.signs 3 0xb261b251b541)) = box7225_15_gram41_run0 := by decide +kernel

private theorem box7225_15_gram41_run : box7225_15_gram39_right.bind (run row7225Orientation.signs 3 0xb261b251b541) = box7225_15_gram41_run0 :=
  box7225_15_gram41_run0_eq

def box7225_15_gram41 : Tree 12 := .close 3 0xb261b251b541
private theorem box7225_15_gram41_checked : box7225_15_gram41.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box7225_15_gram41_run (by decide +kernel)

def box7225_15_gram39 : Tree 12 := .split 131 0x54b651b621b664b5b265b2848254b154b561b194b571b45091a6b086b165b194b08454a3a6538453a943b571435140316521b870b450213096b893a791a6b0868265b165b194b084a1548453a943b870b45096b893a791a6b086b08454a3a6538453a943b5713261435140316521b8709370b4504250213096b8b086b16590a4b1949184b084a964a954a15454a3a6538453b57132614351425140316521b870b4506450213096b8b086b1949184b08454a38453b57132614351b8702130b086b0844031b870b0848453b071b465b16554a3b571326164514351403154a37183b1536153b06243514051b8a7b18787b6b58686a375a354a35183a063a853a65364538153a053 3 10 (-39955350491315) box7225_15_gram40 box7225_15_gram41
private theorem box7225_15_gram39_checked : box7225_15_gram39.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram39_run box7225_15_gram39_left_eq box7225_15_gram39_right_eq box7225_15_gram40_checked box7225_15_gram41_checked

def box7225_15_gram37 : Tree 12 := .split 3 0x325065205410 3 5 (-86070898733552) box7225_15_gram38 box7225_15_gram39
private theorem box7225_15_gram37_checked : box7225_15_gram37.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box7225_15_gram37_run box7225_15_gram37_left_eq box7225_15_gram37_right_eq box7225_15_gram38_checked box7225_15_gram39_checked

private def box7225_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram36_right.bind (run row7225Orientation.signs 27 0x65b454a3b571b45164514351b541b450b165b06554a3b571b0714351753061306520b16554a37063615360536052b571653051205410))).map Grid.toRows)
private def box7225_15_gram42_run0 : Option (Grid 12) := box7225_15_gram42_run0Rows.map Grid.ofRows
private theorem box7225_15_gram42_run0_eq : (box7225_15_gram36_right.bind (run row7225Orientation.signs 27 0x65b454a3b571b45164514351b541b450b165b06554a3b571b0714351753061306520b16554a37063615360536052b571653051205410)) = box7225_15_gram42_run0 := by decide +kernel

private theorem box7225_15_gram42_run : box7225_15_gram36_right.bind (run row7225Orientation.signs 27 0x65b454a3b571b45164514351b541b450b165b06554a3b571b0714351753061306520b16554a37063615360536052b571653051205410) = box7225_15_gram42_run0 :=
  box7225_15_gram42_run0_eq

def box7225_15_gram42 : Tree 12 := .close 27 0x65b454a3b571b45164514351b541b450b165b06554a3b571b0714351753061306520b16554a37063615360536052b571653051205410
private theorem box7225_15_gram42_checked : box7225_15_gram42.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box7225_15_gram42_run (by decide +kernel)

def box7225_15_gram36 : Tree 12 := .split 4 0x75a3a67364314310 0 5 (117981357362310) box7225_15_gram37 box7225_15_gram42
private theorem box7225_15_gram36_checked : box7225_15_gram36.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram36_run box7225_15_gram36_left_eq box7225_15_gram36_right_eq box7225_15_gram37_checked box7225_15_gram42_checked

def box7225_15_gram34 : Tree 12 := .split 12 0x403143104031431040314310403143104051b18781536153 3 10 (-50034329029027) box7225_15_gram35 box7225_15_gram36
private theorem box7225_15_gram34_checked : box7225_15_gram34.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram34_run box7225_15_gram34_left_eq box7225_15_gram34_right_eq box7225_15_gram35_checked box7225_15_gram36_checked

def box7225_15_gram32 : Tree 12 := .split 0 0x0 3 5 (-97309804089542) box7225_15_gram33 box7225_15_gram34
private theorem box7225_15_gram32_checked : box7225_15_gram32.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box7225_15_gram32_run box7225_15_gram32_left_eq box7225_15_gram32_right_eq box7225_15_gram33_checked box7225_15_gram34_checked

private def box7225_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_15_gram31_right.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_15_gram43_run0 : Option (Grid 12) := box7225_15_gram43_run0Rows.map Grid.ofRows
private theorem box7225_15_gram43_run0_eq : (box7225_15_gram31_right.bind (run row7225Orientation.signs 1 0x5130)) = box7225_15_gram43_run0 := by decide +kernel

private theorem box7225_15_gram43_run : box7225_15_gram31_right.bind (run row7225Orientation.signs 1 0x5130) = box7225_15_gram43_run0 :=
  box7225_15_gram43_run0_eq

def box7225_15_gram43 : Tree 12 := .close 1 0x5130
private theorem box7225_15_gram43_checked : box7225_15_gram43.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box7225_15_gram43_run (by decide +kernel)

def box7225_15_gram31 : Tree 12 := .split 0 0x0 0 5 (130545262103215) box7225_15_gram32 box7225_15_gram43
private theorem box7225_15_gram31_checked : box7225_15_gram31.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box7225_15_gram31_run box7225_15_gram31_left_eq box7225_15_gram31_right_eq box7225_15_gram32_checked box7225_15_gram43_checked

def box7225_15_gram29 : Tree 12 := .split 3 0x758351636053 3 10 (-70192286104452) box7225_15_gram30 box7225_15_gram31
theorem box7225_15_gram29_checked : box7225_15_gram29.checkToFrom row7225Orientation.signs (fun _ => false) box7225_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box7225_15_gram29_run box7225_15_gram29_left_eq box7225_15_gram29_right_eq box7225_15_gram30_checked box7225_15_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
