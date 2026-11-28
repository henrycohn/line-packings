module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box10.Bounds

/-! # Gram checks for row 7225 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box7225_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram24_left.bind (run row7225Orientation.signs 2 0x75835163))).map Grid.toRows)
private def box7225_10_gram25_run0 : Option (Grid 12) := box7225_10_gram25_run0Rows.map Grid.ofRows
private theorem box7225_10_gram25_run0_eq : (box7225_10_gram24_left.bind (run row7225Orientation.signs 2 0x75835163)) = box7225_10_gram25_run0 := by decide +kernel

private theorem box7225_10_gram25_run : box7225_10_gram24_left.bind (run row7225Orientation.signs 2 0x75835163) = box7225_10_gram25_run0 :=
  box7225_10_gram25_run0_eq

private def box7225_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram25_run0 0 0 3 10 (-67254754449149) false).map Grid.toRows)
private def box7225_10_gram25_left : Option (Grid 12) := box7225_10_gram25_leftRows.map Grid.ofRows
private theorem box7225_10_gram25_left_eq : splitChild? row7225Orientation.signs box7225_10_gram25_run0 0 0 3 10 (-67254754449149) false = box7225_10_gram25_left := by decide +kernel

private def box7225_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram25_run0 0 0 3 10 (-67254754449149) true).map Grid.toRows)
private def box7225_10_gram25_right : Option (Grid 12) := box7225_10_gram25_rightRows.map Grid.ofRows
private theorem box7225_10_gram25_right_eq : splitChild? row7225Orientation.signs box7225_10_gram25_run0 0 0 3 10 (-67254754449149) true = box7225_10_gram25_right := by decide +kernel

private def box7225_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram25_left.bind (run row7225Orientation.signs 4 0x513053a7a385a873))).map Grid.toRows)
private def box7225_10_gram26_run0 : Option (Grid 12) := box7225_10_gram26_run0Rows.map Grid.ofRows
private theorem box7225_10_gram26_run0_eq : (box7225_10_gram25_left.bind (run row7225Orientation.signs 4 0x513053a7a385a873)) = box7225_10_gram26_run0 := by decide +kernel

private theorem box7225_10_gram26_run : box7225_10_gram25_left.bind (run row7225Orientation.signs 4 0x513053a7a385a873) = box7225_10_gram26_run0 :=
  box7225_10_gram26_run0_eq

def box7225_10_gram26 : Tree 12 := .close 4 0x513053a7a385a873
private theorem box7225_10_gram26_checked : box7225_10_gram26.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box7225_10_gram26_run (by decide +kernel)

private theorem box7225_10_gram27_run : box7225_10_gram25_right.bind (run row7225Orientation.signs 0 0x0) = box7225_10_gram25_right :=
  run_from_zero row7225Orientation.signs 0 box7225_10_gram25_right

private def box7225_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram25_right 0 0 0 5 (139236086464397) false).map Grid.toRows)
private def box7225_10_gram27_left : Option (Grid 12) := box7225_10_gram27_leftRows.map Grid.ofRows
private theorem box7225_10_gram27_left_eq : splitChild? row7225Orientation.signs box7225_10_gram25_right 0 0 0 5 (139236086464397) false = box7225_10_gram27_left := by decide +kernel

private def box7225_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram25_right 0 0 0 5 (139236086464397) true).map Grid.toRows)
private def box7225_10_gram27_right : Option (Grid 12) := box7225_10_gram27_rightRows.map Grid.ofRows
private theorem box7225_10_gram27_right_eq : splitChild? row7225Orientation.signs box7225_10_gram25_right 0 0 0 5 (139236086464397) true = box7225_10_gram27_right := by decide +kernel

private theorem box7225_10_gram28_run : box7225_10_gram27_left.bind (run row7225Orientation.signs 0 0x0) = box7225_10_gram27_left :=
  run_from_zero row7225Orientation.signs 0 box7225_10_gram27_left

private def box7225_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram27_left 0 0 3 5 (-93197953583197) false).map Grid.toRows)
private def box7225_10_gram28_left : Option (Grid 12) := box7225_10_gram28_leftRows.map Grid.ofRows
private theorem box7225_10_gram28_left_eq : splitChild? row7225Orientation.signs box7225_10_gram27_left 0 0 3 5 (-93197953583197) false = box7225_10_gram28_left := by decide +kernel

private def box7225_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram27_left 0 0 3 5 (-93197953583197) true).map Grid.toRows)
private def box7225_10_gram28_right : Option (Grid 12) := box7225_10_gram28_rightRows.map Grid.ofRows
private theorem box7225_10_gram28_right_eq : splitChild? row7225Orientation.signs box7225_10_gram27_left 0 0 3 5 (-93197953583197) true = box7225_10_gram28_right := by decide +kernel

private def box7225_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram28_left.bind (run row7225Orientation.signs 32 0x605265b1b561b541b165b15454a3b571b4514351b541b465b19454a3b45164514351b450b086b165916554a3403165212130431096b895b854a1b571b0713261643180314031b870325021304310b086b165a15481536153b06254a1b5713261405165315031b8a7b187b586b286a1547583a1837183518386735163a853875364538153615360533250))).map Grid.toRows)
private def box7225_10_gram29_run0 : Option (Grid 12) := box7225_10_gram29_run0Rows.map Grid.ofRows
private theorem box7225_10_gram29_run0_eq : (box7225_10_gram28_left.bind (run row7225Orientation.signs 32 0x605265b1b561b541b165b15454a3b571b4514351b541b465b19454a3b45164514351b450b086b165916554a3403165212130431096b895b854a1b571b0713261643180314031b870325021304310b086b165a15481536153b06254a1b5713261405165315031b8a7b187b586b286a1547583a1837183518386735163a853875364538153615360533250)) = box7225_10_gram29_run0 := by decide +kernel

private def box7225_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram29_run0.bind (run row7225Orientation.signs 32 0x605265b1b561b541b165b15454a3b571b4514351b541b465b19454a3b45164514351b450b086b165916554a3403165212130431096b895b854a1b571b0713261643180314031b8703250))).map Grid.toRows)
private def box7225_10_gram29_run32 : Option (Grid 12) := box7225_10_gram29_run32Rows.map Grid.ofRows
private theorem box7225_10_gram29_run32_eq : (box7225_10_gram29_run0.bind (run row7225Orientation.signs 32 0x605265b1b561b541b165b15454a3b571b4514351b541b465b19454a3b45164514351b450b086b165916554a3403165212130431096b895b854a1b571b0713261643180314031b8703250)) = box7225_10_gram29_run32 := by decide +kernel

private def box7225_10_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram29_run32.bind (run row7225Orientation.signs 5 0x605265b1b561b541b165))).map Grid.toRows)
private def box7225_10_gram29_run64 : Option (Grid 12) := box7225_10_gram29_run64Rows.map Grid.ofRows
private theorem box7225_10_gram29_run64_eq : (box7225_10_gram29_run32.bind (run row7225Orientation.signs 5 0x605265b1b561b541b165)) = box7225_10_gram29_run64 := by decide +kernel

private theorem box7225_10_gram29_run : box7225_10_gram28_left.bind (run row7225Orientation.signs 69 0x605265b1b561b541b165b15454a3b571b4514351b541b465b19454a3b45164514351b450b086b165916554a3403165212130431096b895b854a1b571b0713261643180314031b870325021304310b086b165a15481536153b06254a1b5713261405165315031b8a7b187b586b286a1547583a1837183518386735163a853875364538153615360533250) = box7225_10_gram29_run64 :=
  run_from_eq row7225Orientation.signs 32 37 0x605265b1b561b541b165b15454a3b571b4514351b541b465b19454a3b45164514351b450b086b165916554a3403165212130431096b895b854a1b571b0713261643180314031b870325021304310b086b165a15481536153b06254a1b5713261405165315031b8a7b187b586b286a1547583a1837183518386735163a853875364538153615360533250 box7225_10_gram29_run0_eq (run_from_eq row7225Orientation.signs 32 5 0x605265b1b561b541b165b15454a3b571b4514351b541b465b19454a3b45164514351b450b086b165916554a3403165212130431096b895b854a1b571b0713261643180314031b8703250 box7225_10_gram29_run32_eq (box7225_10_gram29_run64_eq))

def box7225_10_gram29 : Tree 12 := .close 69 0x605265b1b561b541b165b15454a3b571b4514351b541b465b19454a3b45164514351b450b086b165916554a3403165212130431096b895b854a1b571b0713261643180314031b870325021304310b086b165a15481536153b06254a1b5713261405165315031b8a7b187b586b286a1547583a1837183518386735163a853875364538153615360533250
private theorem box7225_10_gram29_checked : box7225_10_gram29.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box7225_10_gram29_run (by decide +kernel)

private def box7225_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram28_right.bind (run row7225Orientation.signs 6 0x425161534051a1835183a853))).map Grid.toRows)
private def box7225_10_gram30_run0 : Option (Grid 12) := box7225_10_gram30_run0Rows.map Grid.ofRows
private theorem box7225_10_gram30_run0_eq : (box7225_10_gram28_right.bind (run row7225Orientation.signs 6 0x425161534051a1835183a853)) = box7225_10_gram30_run0 := by decide +kernel

private theorem box7225_10_gram30_run : box7225_10_gram28_right.bind (run row7225Orientation.signs 6 0x425161534051a1835183a853) = box7225_10_gram30_run0 :=
  box7225_10_gram30_run0_eq

private def box7225_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram30_run0 0 0 3 10 (-45830236656700) false).map Grid.toRows)
private def box7225_10_gram30_left : Option (Grid 12) := box7225_10_gram30_leftRows.map Grid.ofRows
private theorem box7225_10_gram30_left_eq : splitChild? row7225Orientation.signs box7225_10_gram30_run0 0 0 3 10 (-45830236656700) false = box7225_10_gram30_left := by decide +kernel

private def box7225_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram30_run0 0 0 3 10 (-45830236656700) true).map Grid.toRows)
private def box7225_10_gram30_right : Option (Grid 12) := box7225_10_gram30_rightRows.map Grid.ofRows
private theorem box7225_10_gram30_right_eq : splitChild? row7225Orientation.signs box7225_10_gram30_run0 0 0 3 10 (-45830236656700) true = box7225_10_gram30_right := by decide +kernel

private def box7225_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram30_left.bind (run row7225Orientation.signs 32 0xb84184b0b8708170b450873084a6b586b086b165b19487a386a354a340a370838073a0637063a6536452605242a1a26140316521432154a042a0b48021703210b5a784a691a651a6ba86a986a186b08642a5a285a86565a364a340a3a063a653b062a261725164314031652143218270517021704210321096b8b8a7b28675837183a08370836083a87386738073a1637261765172514031652121304310321087a375a3a183a673a8533261a63140314310))).map Grid.toRows)
private def box7225_10_gram31_run0 : Option (Grid 12) := box7225_10_gram31_run0Rows.map Grid.ofRows
private theorem box7225_10_gram31_run0_eq : (box7225_10_gram30_left.bind (run row7225Orientation.signs 32 0xb84184b0b8708170b450873084a6b586b086b165b19487a386a354a340a370838073a0637063a6536452605242a1a26140316521432154a042a0b48021703210b5a784a691a651a6ba86a986a186b08642a5a285a86565a364a340a3a063a653b062a261725164314031652143218270517021704210321096b8b8a7b28675837183a08370836083a87386738073a1637261765172514031652121304310321087a375a3a183a673a8533261a63140314310)) = box7225_10_gram31_run0 := by decide +kernel

private def box7225_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram31_run0.bind (run row7225Orientation.signs 32 0xb84184b0b8708170b450873084a6b586b086b165b19487a386a354a340a370838073a0637063a6536452605242a1a26140316521432154a042a0b48021703210b5a784a691a651a6ba86a986a186b08642a5a285a86565a364a340a3a063a653b062a2617251643140316521432182705170))).map Grid.toRows)
private def box7225_10_gram31_run32 : Option (Grid 12) := box7225_10_gram31_run32Rows.map Grid.ofRows
private theorem box7225_10_gram31_run32_eq : (box7225_10_gram31_run0.bind (run row7225Orientation.signs 32 0xb84184b0b8708170b450873084a6b586b086b165b19487a386a354a340a370838073a0637063a6536452605242a1a26140316521432154a042a0b48021703210b5a784a691a651a6ba86a986a186b08642a5a285a86565a364a340a3a063a653b062a2617251643140316521432182705170)) = box7225_10_gram31_run32 := by decide +kernel

private def box7225_10_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram31_run32.bind (run row7225Orientation.signs 25 0xb84184b0b8708170b450873084a6b586b086b165b19487a386a354a340a370838073a0637063a6536452605242a1a2614031))).map Grid.toRows)
private def box7225_10_gram31_run64 : Option (Grid 12) := box7225_10_gram31_run64Rows.map Grid.ofRows
private theorem box7225_10_gram31_run64_eq : (box7225_10_gram31_run32.bind (run row7225Orientation.signs 25 0xb84184b0b8708170b450873084a6b586b086b165b19487a386a354a340a370838073a0637063a6536452605242a1a2614031)) = box7225_10_gram31_run64 := by decide +kernel

private theorem box7225_10_gram31_run : box7225_10_gram30_left.bind (run row7225Orientation.signs 89 0xb84184b0b8708170b450873084a6b586b086b165b19487a386a354a340a370838073a0637063a6536452605242a1a26140316521432154a042a0b48021703210b5a784a691a651a6ba86a986a186b08642a5a285a86565a364a340a3a063a653b062a261725164314031652143218270517021704210321096b8b8a7b28675837183a08370836083a87386738073a1637261765172514031652121304310321087a375a3a183a673a8533261a63140314310) = box7225_10_gram31_run64 :=
  run_from_eq row7225Orientation.signs 32 57 0xb84184b0b8708170b450873084a6b586b086b165b19487a386a354a340a370838073a0637063a6536452605242a1a26140316521432154a042a0b48021703210b5a784a691a651a6ba86a986a186b08642a5a285a86565a364a340a3a063a653b062a261725164314031652143218270517021704210321096b8b8a7b28675837183a08370836083a87386738073a1637261765172514031652121304310321087a375a3a183a673a8533261a63140314310 box7225_10_gram31_run0_eq (run_from_eq row7225Orientation.signs 32 25 0xb84184b0b8708170b450873084a6b586b086b165b19487a386a354a340a370838073a0637063a6536452605242a1a26140316521432154a042a0b48021703210b5a784a691a651a6ba86a986a186b08642a5a285a86565a364a340a3a063a653b062a2617251643140316521432182705170 box7225_10_gram31_run32_eq (box7225_10_gram31_run64_eq))

def box7225_10_gram31 : Tree 12 := .close 89 0xb84184b0b8708170b450873084a6b586b086b165b19487a386a354a340a370838073a0637063a6536452605242a1a26140316521432154a042a0b48021703210b5a784a691a651a6ba86a986a186b08642a5a285a86565a364a340a3a063a653b062a261725164314031652143218270517021704210321096b8b8a7b28675837183a08370836083a87386738073a1637261765172514031652121304310321087a375a3a183a673a8533261a63140314310
private theorem box7225_10_gram31_checked : box7225_10_gram31.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box7225_10_gram31_run (by decide +kernel)

private def box7225_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram30_right.bind (run row7225Orientation.signs 9 0x40314310a63140314310a183a85340314310))).map Grid.toRows)
private def box7225_10_gram32_run0 : Option (Grid 12) := box7225_10_gram32_run0Rows.map Grid.ofRows
private theorem box7225_10_gram32_run0_eq : (box7225_10_gram30_right.bind (run row7225Orientation.signs 9 0x40314310a63140314310a183a85340314310)) = box7225_10_gram32_run0 := by decide +kernel

private theorem box7225_10_gram32_run : box7225_10_gram30_right.bind (run row7225Orientation.signs 9 0x40314310a63140314310a183a85340314310) = box7225_10_gram32_run0 :=
  box7225_10_gram32_run0_eq

private def box7225_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram32_run0 0 0 0 5 (120097691864372) false).map Grid.toRows)
private def box7225_10_gram32_left : Option (Grid 12) := box7225_10_gram32_leftRows.map Grid.ofRows
private theorem box7225_10_gram32_left_eq : splitChild? row7225Orientation.signs box7225_10_gram32_run0 0 0 0 5 (120097691864372) false = box7225_10_gram32_left := by decide +kernel

private def box7225_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram32_run0 0 0 0 5 (120097691864372) true).map Grid.toRows)
private def box7225_10_gram32_right : Option (Grid 12) := box7225_10_gram32_rightRows.map Grid.ofRows
private theorem box7225_10_gram32_right_eq : splitChild? row7225Orientation.signs box7225_10_gram32_run0 0 0 0 5 (120097691864372) true = box7225_10_gram32_right := by decide +kernel

private theorem box7225_10_gram33_run : box7225_10_gram32_left.bind (run row7225Orientation.signs 0 0x0) = box7225_10_gram32_left :=
  run_from_zero row7225Orientation.signs 0 box7225_10_gram32_left

private def box7225_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram32_left 0 0 3 5 (-81732581130039) false).map Grid.toRows)
private def box7225_10_gram33_left : Option (Grid 12) := box7225_10_gram33_leftRows.map Grid.ofRows
private theorem box7225_10_gram33_left_eq : splitChild? row7225Orientation.signs box7225_10_gram32_left 0 0 3 5 (-81732581130039) false = box7225_10_gram33_left := by decide +kernel

private def box7225_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram32_left 0 0 3 5 (-81732581130039) true).map Grid.toRows)
private def box7225_10_gram33_right : Option (Grid 12) := box7225_10_gram33_rightRows.map Grid.ofRows
private theorem box7225_10_gram33_right_eq : splitChild? row7225Orientation.signs box7225_10_gram32_left 0 0 3 5 (-81732581130039) true = box7225_10_gram33_right := by decide +kernel

private def box7225_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram33_left.bind (run row7225Orientation.signs 32 0x65b4b56454a364514351b54165212130b5a7b46554a364514351b45054a3ba71b571b071326143514310b086b165615354a1b5714051643165212150b8a7b187b586a1547583a183518386735163a853875381536153))).map Grid.toRows)
private def box7225_10_gram34_run0 : Option (Grid 12) := box7225_10_gram34_run0Rows.map Grid.ofRows
private theorem box7225_10_gram34_run0_eq : (box7225_10_gram33_left.bind (run row7225Orientation.signs 32 0x65b4b56454a364514351b54165212130b5a7b46554a364514351b45054a3ba71b571b071326143514310b086b165615354a1b5714051643165212150b8a7b187b586a1547583a183518386735163a853875381536153)) = box7225_10_gram34_run0 := by decide +kernel

private def box7225_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram34_run0.bind (run row7225Orientation.signs 11 0x65b4b56454a364514351b54165212130b5a7b46554a3))).map Grid.toRows)
private def box7225_10_gram34_run32 : Option (Grid 12) := box7225_10_gram34_run32Rows.map Grid.ofRows
private theorem box7225_10_gram34_run32_eq : (box7225_10_gram34_run0.bind (run row7225Orientation.signs 11 0x65b4b56454a364514351b54165212130b5a7b46554a3)) = box7225_10_gram34_run32 := by decide +kernel

private theorem box7225_10_gram34_run : box7225_10_gram33_left.bind (run row7225Orientation.signs 43 0x65b4b56454a364514351b54165212130b5a7b46554a364514351b45054a3ba71b571b071326143514310b086b165615354a1b5714051643165212150b8a7b187b586a1547583a183518386735163a853875381536153) = box7225_10_gram34_run32 :=
  run_from_eq row7225Orientation.signs 32 11 0x65b4b56454a364514351b54165212130b5a7b46554a364514351b45054a3ba71b571b071326143514310b086b165615354a1b5714051643165212150b8a7b187b586a1547583a183518386735163a853875381536153 box7225_10_gram34_run0_eq (box7225_10_gram34_run32_eq)

def box7225_10_gram34 : Tree 12 := .close 43 0x65b4b56454a364514351b54165212130b5a7b46554a364514351b45054a3ba71b571b071326143514310b086b165615354a1b5714051643165212150b8a7b187b586a1547583a183518386735163a853875381536153
private theorem box7225_10_gram34_checked : box7225_10_gram34.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box7225_10_gram34_run (by decide +kernel)

private def box7225_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram33_right.bind (run row7225Orientation.signs 6 0x61534051518364538153a053))).map Grid.toRows)
private def box7225_10_gram35_run0 : Option (Grid 12) := box7225_10_gram35_run0Rows.map Grid.ofRows
private theorem box7225_10_gram35_run0_eq : (box7225_10_gram33_right.bind (run row7225Orientation.signs 6 0x61534051518364538153a053)) = box7225_10_gram35_run0 := by decide +kernel

private theorem box7225_10_gram35_run : box7225_10_gram33_right.bind (run row7225Orientation.signs 6 0x61534051518364538153a053) = box7225_10_gram35_run0 :=
  box7225_10_gram35_run0_eq

private def box7225_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram35_run0 0 0 3 10 (-35117977760475) false).map Grid.toRows)
private def box7225_10_gram35_left : Option (Grid 12) := box7225_10_gram35_leftRows.map Grid.ofRows
private theorem box7225_10_gram35_left_eq : splitChild? row7225Orientation.signs box7225_10_gram35_run0 0 0 3 10 (-35117977760475) false = box7225_10_gram35_left := by decide +kernel

private def box7225_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram35_run0 0 0 3 10 (-35117977760475) true).map Grid.toRows)
private def box7225_10_gram35_right : Option (Grid 12) := box7225_10_gram35_rightRows.map Grid.ofRows
private theorem box7225_10_gram35_right_eq : splitChild? row7225Orientation.signs box7225_10_gram35_run0 0 0 3 10 (-35117977760475) true = box7225_10_gram35_right := by decide +kernel

private def box7225_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram35_left.bind (run row7225Orientation.signs 32 0xb165b15454a3b453b17272614351725154a0b570517021706130b5a7ba86b286b086b37676a340a3718370836083867380737563b063a0637063a6537653605240316521432142a0827051702170a2507250b8a7b3a787a375a365a3a673a063a853a653726172516521))).map Grid.toRows)
private def box7225_10_gram36_run0 : Option (Grid 12) := box7225_10_gram36_run0Rows.map Grid.ofRows
private theorem box7225_10_gram36_run0_eq : (box7225_10_gram35_left.bind (run row7225Orientation.signs 32 0xb165b15454a3b453b17272614351725154a0b570517021706130b5a7ba86b286b086b37676a340a3718370836083867380737563b063a0637063a6537653605240316521432142a0827051702170a2507250b8a7b3a787a375a365a3a673a063a853a653726172516521)) = box7225_10_gram36_run0 := by decide +kernel

private def box7225_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram36_run0.bind (run row7225Orientation.signs 21 0xb165b15454a3b453b17272614351725154a0b570517021706130b5a7ba86b286b086b37676a340a37183))).map Grid.toRows)
private def box7225_10_gram36_run32 : Option (Grid 12) := box7225_10_gram36_run32Rows.map Grid.ofRows
private theorem box7225_10_gram36_run32_eq : (box7225_10_gram36_run0.bind (run row7225Orientation.signs 21 0xb165b15454a3b453b17272614351725154a0b570517021706130b5a7ba86b286b086b37676a340a37183)) = box7225_10_gram36_run32 := by decide +kernel

private theorem box7225_10_gram36_run : box7225_10_gram35_left.bind (run row7225Orientation.signs 53 0xb165b15454a3b453b17272614351725154a0b570517021706130b5a7ba86b286b086b37676a340a3718370836083867380737563b063a0637063a6537653605240316521432142a0827051702170a2507250b8a7b3a787a375a365a3a673a063a853a653726172516521) = box7225_10_gram36_run32 :=
  run_from_eq row7225Orientation.signs 32 21 0xb165b15454a3b453b17272614351725154a0b570517021706130b5a7ba86b286b086b37676a340a3718370836083867380737563b063a0637063a6537653605240316521432142a0827051702170a2507250b8a7b3a787a375a365a3a673a063a853a653726172516521 box7225_10_gram36_run0_eq (box7225_10_gram36_run32_eq)

def box7225_10_gram36 : Tree 12 := .close 53 0xb165b15454a3b453b17272614351725154a0b570517021706130b5a7ba86b286b086b37676a340a3718370836083867380737563b063a0637063a6537653605240316521432142a0827051702170a2507250b8a7b3a787a375a365a3a673a063a853a653726172516521
private theorem box7225_10_gram36_checked : box7225_10_gram36.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box7225_10_gram36_run (by decide +kernel)

private def box7225_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram35_right.bind (run row7225Orientation.signs 32 0xb5a7ba7172512170a2858265b165725165212170725142512170b0637251b3a8b5a7b1877183ba63403121304310b8a7b3a7b58687a386a375a3a183a853a6533261403165214310))).map Grid.toRows)
private def box7225_10_gram37_run0 : Option (Grid 12) := box7225_10_gram37_run0Rows.map Grid.ofRows
private theorem box7225_10_gram37_run0_eq : (box7225_10_gram35_right.bind (run row7225Orientation.signs 32 0xb5a7ba7172512170a2858265b165725165212170725142512170b0637251b3a8b5a7b1877183ba63403121304310b8a7b3a7b58687a386a375a3a183a853a6533261403165214310)) = box7225_10_gram37_run0 := by decide +kernel

private def box7225_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram37_run0.bind (run row7225Orientation.signs 4 0xb5a7ba7172512170))).map Grid.toRows)
private def box7225_10_gram37_run32 : Option (Grid 12) := box7225_10_gram37_run32Rows.map Grid.ofRows
private theorem box7225_10_gram37_run32_eq : (box7225_10_gram37_run0.bind (run row7225Orientation.signs 4 0xb5a7ba7172512170)) = box7225_10_gram37_run32 := by decide +kernel

private theorem box7225_10_gram37_run : box7225_10_gram35_right.bind (run row7225Orientation.signs 36 0xb5a7ba7172512170a2858265b165725165212170725142512170b0637251b3a8b5a7b1877183ba63403121304310b8a7b3a7b58687a386a375a3a183a853a6533261403165214310) = box7225_10_gram37_run32 :=
  run_from_eq row7225Orientation.signs 32 4 0xb5a7ba7172512170a2858265b165725165212170725142512170b0637251b3a8b5a7b1877183ba63403121304310b8a7b3a7b58687a386a375a3a183a853a6533261403165214310 box7225_10_gram37_run0_eq (box7225_10_gram37_run32_eq)

private def box7225_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram37_run32 0 0 0 5 (110528494564360) false).map Grid.toRows)
private def box7225_10_gram37_left : Option (Grid 12) := box7225_10_gram37_leftRows.map Grid.ofRows
private theorem box7225_10_gram37_left_eq : splitChild? row7225Orientation.signs box7225_10_gram37_run32 0 0 0 5 (110528494564360) false = box7225_10_gram37_left := by decide +kernel

private def box7225_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_10_gram37_run32 0 0 0 5 (110528494564360) true).map Grid.toRows)
private def box7225_10_gram37_right : Option (Grid 12) := box7225_10_gram37_rightRows.map Grid.ofRows
private theorem box7225_10_gram37_right_eq : splitChild? row7225Orientation.signs box7225_10_gram37_run32 0 0 0 5 (110528494564360) true = box7225_10_gram37_right := by decide +kernel

private def box7225_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram37_left.bind (run row7225Orientation.signs 1 0x3150))).map Grid.toRows)
private def box7225_10_gram38_run0 : Option (Grid 12) := box7225_10_gram38_run0Rows.map Grid.ofRows
private theorem box7225_10_gram38_run0_eq : (box7225_10_gram37_left.bind (run row7225Orientation.signs 1 0x3150)) = box7225_10_gram38_run0 := by decide +kernel

private theorem box7225_10_gram38_run : box7225_10_gram37_left.bind (run row7225Orientation.signs 1 0x3150) = box7225_10_gram38_run0 :=
  box7225_10_gram38_run0_eq

def box7225_10_gram38 : Tree 12 := .close 1 0x3150
private theorem box7225_10_gram38_checked : box7225_10_gram38.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box7225_10_gram38_run (by decide +kernel)

private def box7225_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram37_right.bind (run row7225Orientation.signs 32 0x6052604242616451425165414031513064b5b46551b4b1a454a364514351b450b5a7b086b16554a3ba71643140316521432154a042a02170a25072503210b165a0637063a653605360527261405165212170))).map Grid.toRows)
private def box7225_10_gram39_run0 : Option (Grid 12) := box7225_10_gram39_run0Rows.map Grid.ofRows
private theorem box7225_10_gram39_run0_eq : (box7225_10_gram37_right.bind (run row7225Orientation.signs 32 0x6052604242616451425165414031513064b5b46551b4b1a454a364514351b450b5a7b086b16554a3ba71643140316521432154a042a02170a25072503210b165a0637063a653605360527261405165212170)) = box7225_10_gram39_run0 := by decide +kernel

private def box7225_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram39_run0.bind (run row7225Orientation.signs 9 0x6052604242616451425165414031513064b5))).map Grid.toRows)
private def box7225_10_gram39_run32 : Option (Grid 12) := box7225_10_gram39_run32Rows.map Grid.ofRows
private theorem box7225_10_gram39_run32_eq : (box7225_10_gram39_run0.bind (run row7225Orientation.signs 9 0x6052604242616451425165414031513064b5)) = box7225_10_gram39_run32 := by decide +kernel

private theorem box7225_10_gram39_run : box7225_10_gram37_right.bind (run row7225Orientation.signs 41 0x6052604242616451425165414031513064b5b46551b4b1a454a364514351b450b5a7b086b16554a3ba71643140316521432154a042a02170a25072503210b165a0637063a653605360527261405165212170) = box7225_10_gram39_run32 :=
  run_from_eq row7225Orientation.signs 32 9 0x6052604242616451425165414031513064b5b46551b4b1a454a364514351b450b5a7b086b16554a3ba71643140316521432154a042a02170a25072503210b165a0637063a653605360527261405165212170 box7225_10_gram39_run0_eq (box7225_10_gram39_run32_eq)

def box7225_10_gram39 : Tree 12 := .close 41 0x6052604242616451425165414031513064b5b46551b4b1a454a364514351b450b5a7b086b16554a3ba71643140316521432154a042a02170a25072503210b165a0637063a653605360527261405165212170
private theorem box7225_10_gram39_checked : box7225_10_gram39.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box7225_10_gram39_run (by decide +kernel)

def box7225_10_gram37 : Tree 12 := .split 36 0xb5a7ba7172512170a2858265b165725165212170725142512170b0637251b3a8b5a7b1877183ba63403121304310b8a7b3a7b58687a386a375a3a183a853a6533261403165214310 0 5 (110528494564360) box7225_10_gram38 box7225_10_gram39
private theorem box7225_10_gram37_checked : box7225_10_gram37.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box7225_10_gram37_run box7225_10_gram37_left_eq box7225_10_gram37_right_eq box7225_10_gram38_checked box7225_10_gram39_checked

def box7225_10_gram35 : Tree 12 := .split 6 0x61534051518364538153a053 3 10 (-35117977760475) box7225_10_gram36 box7225_10_gram37
private theorem box7225_10_gram35_checked : box7225_10_gram35.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box7225_10_gram35_run box7225_10_gram35_left_eq box7225_10_gram35_right_eq box7225_10_gram36_checked box7225_10_gram37_checked

def box7225_10_gram33 : Tree 12 := .split 0 0x0 3 5 (-81732581130039) box7225_10_gram34 box7225_10_gram35
private theorem box7225_10_gram33_checked : box7225_10_gram33.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box7225_10_gram33_run box7225_10_gram33_left_eq box7225_10_gram33_right_eq box7225_10_gram34_checked box7225_10_gram35_checked

private def box7225_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram32_right.bind (run row7225Orientation.signs 32 0x65b1b571b561b541654164b5b465b16551b4b19454a3b453b5716451b35143516521917021303210b586b16554a38653b172b5717261326143517251904140316521432197809170425021303210b187b586b28654a38653815354a1326142514051904164314031652142a0978091708260a250213043103210b16590a4a154a9835163a063a6533261403154a09780217087307530613065204310a2859073a0637063a6536153a053605360527251405165215120))).map Grid.toRows)
private def box7225_10_gram40_run0 : Option (Grid 12) := box7225_10_gram40_run0Rows.map Grid.ofRows
private theorem box7225_10_gram40_run0_eq : (box7225_10_gram32_right.bind (run row7225Orientation.signs 32 0x65b1b571b561b541654164b5b465b16551b4b19454a3b453b5716451b35143516521917021303210b586b16554a38653b172b5717261326143517251904140316521432197809170425021303210b187b586b28654a38653815354a1326142514051904164314031652142a0978091708260a250213043103210b16590a4a154a9835163a063a6533261403154a09780217087307530613065204310a2859073a0637063a6536153a053605360527251405165215120)) = box7225_10_gram40_run0 := by decide +kernel

private def box7225_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram40_run0.bind (run row7225Orientation.signs 32 0x65b1b571b561b541654164b5b465b16551b4b19454a3b453b5716451b35143516521917021303210b586b16554a38653b172b5717261326143517251904140316521432197809170425021303210b187b586b28654a38653815354a1326142514051904164314031652142a0978091708260a2502130))).map Grid.toRows)
private def box7225_10_gram40_run32 : Option (Grid 12) := box7225_10_gram40_run32Rows.map Grid.ofRows
private theorem box7225_10_gram40_run32_eq : (box7225_10_gram40_run0.bind (run row7225Orientation.signs 32 0x65b1b571b561b541654164b5b465b16551b4b19454a3b453b5716451b35143516521917021303210b586b16554a38653b172b5717261326143517251904140316521432197809170425021303210b187b586b28654a38653815354a1326142514051904164314031652142a0978091708260a2502130)) = box7225_10_gram40_run32 := by decide +kernel

private def box7225_10_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram40_run32.bind (run row7225Orientation.signs 27 0x65b1b571b561b541654164b5b465b16551b4b19454a3b453b5716451b35143516521917021303210b586b16554a38653b172b5717261))).map Grid.toRows)
private def box7225_10_gram40_run64 : Option (Grid 12) := box7225_10_gram40_run64Rows.map Grid.ofRows
private theorem box7225_10_gram40_run64_eq : (box7225_10_gram40_run32.bind (run row7225Orientation.signs 27 0x65b1b571b561b541654164b5b465b16551b4b19454a3b453b5716451b35143516521917021303210b586b16554a38653b172b5717261)) = box7225_10_gram40_run64 := by decide +kernel

private theorem box7225_10_gram40_run : box7225_10_gram32_right.bind (run row7225Orientation.signs 91 0x65b1b571b561b541654164b5b465b16551b4b19454a3b453b5716451b35143516521917021303210b586b16554a38653b172b5717261326143517251904140316521432197809170425021303210b187b586b28654a38653815354a1326142514051904164314031652142a0978091708260a250213043103210b16590a4a154a9835163a063a6533261403154a09780217087307530613065204310a2859073a0637063a6536153a053605360527251405165215120) = box7225_10_gram40_run64 :=
  run_from_eq row7225Orientation.signs 32 59 0x65b1b571b561b541654164b5b465b16551b4b19454a3b453b5716451b35143516521917021303210b586b16554a38653b172b5717261326143517251904140316521432197809170425021303210b187b586b28654a38653815354a1326142514051904164314031652142a0978091708260a250213043103210b16590a4a154a9835163a063a6533261403154a09780217087307530613065204310a2859073a0637063a6536153a053605360527251405165215120 box7225_10_gram40_run0_eq (run_from_eq row7225Orientation.signs 32 27 0x65b1b571b561b541654164b5b465b16551b4b19454a3b453b5716451b35143516521917021303210b586b16554a38653b172b5717261326143517251904140316521432197809170425021303210b187b586b28654a38653815354a1326142514051904164314031652142a0978091708260a2502130 box7225_10_gram40_run32_eq (box7225_10_gram40_run64_eq))

def box7225_10_gram40 : Tree 12 := .close 91 0x65b1b571b561b541654164b5b465b16551b4b19454a3b453b5716451b35143516521917021303210b586b16554a38653b172b5717261326143517251904140316521432197809170425021303210b187b586b28654a38653815354a1326142514051904164314031652142a0978091708260a250213043103210b16590a4a154a9835163a063a6533261403154a09780217087307530613065204310a2859073a0637063a6536153a053605360527251405165215120
private theorem box7225_10_gram40_checked : box7225_10_gram40.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box7225_10_gram40_run (by decide +kernel)

def box7225_10_gram32 : Tree 12 := .split 9 0x40314310a63140314310a183a85340314310 0 5 (120097691864372) box7225_10_gram33 box7225_10_gram40
private theorem box7225_10_gram32_checked : box7225_10_gram32.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box7225_10_gram32_run box7225_10_gram32_left_eq box7225_10_gram32_right_eq box7225_10_gram33_checked box7225_10_gram40_checked

def box7225_10_gram30 : Tree 12 := .split 6 0x425161534051a1835183a853 3 10 (-45830236656700) box7225_10_gram31 box7225_10_gram32
private theorem box7225_10_gram30_checked : box7225_10_gram30.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box7225_10_gram30_run box7225_10_gram30_left_eq box7225_10_gram30_right_eq box7225_10_gram31_checked box7225_10_gram32_checked

def box7225_10_gram28 : Tree 12 := .split 0 0x0 3 5 (-93197953583197) box7225_10_gram29 box7225_10_gram30
private theorem box7225_10_gram28_checked : box7225_10_gram28.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box7225_10_gram28_run box7225_10_gram28_left_eq box7225_10_gram28_right_eq box7225_10_gram29_checked box7225_10_gram30_checked

private def box7225_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_10_gram27_right.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_10_gram41_run0 : Option (Grid 12) := box7225_10_gram41_run0Rows.map Grid.ofRows
private theorem box7225_10_gram41_run0_eq : (box7225_10_gram27_right.bind (run row7225Orientation.signs 1 0x5130)) = box7225_10_gram41_run0 := by decide +kernel

private theorem box7225_10_gram41_run : box7225_10_gram27_right.bind (run row7225Orientation.signs 1 0x5130) = box7225_10_gram41_run0 :=
  box7225_10_gram41_run0_eq

def box7225_10_gram41 : Tree 12 := .close 1 0x5130
private theorem box7225_10_gram41_checked : box7225_10_gram41.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box7225_10_gram41_run (by decide +kernel)

def box7225_10_gram27 : Tree 12 := .split 0 0x0 0 5 (139236086464397) box7225_10_gram28 box7225_10_gram41
private theorem box7225_10_gram27_checked : box7225_10_gram27.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box7225_10_gram27_run box7225_10_gram27_left_eq box7225_10_gram27_right_eq box7225_10_gram28_checked box7225_10_gram41_checked

def box7225_10_gram25 : Tree 12 := .split 2 0x75835163 3 10 (-67254754449149) box7225_10_gram26 box7225_10_gram27
theorem box7225_10_gram25_checked : box7225_10_gram25.checkToFrom row7225Orientation.signs (fun _ => false) box7225_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box7225_10_gram25_run box7225_10_gram25_left_eq box7225_10_gram25_right_eq box7225_10_gram26_checked box7225_10_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
