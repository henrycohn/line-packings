module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram902_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_16_gram920_run0 : Option (Grid 12) := box27686_16_gram920_run0Rows.map Grid.ofRows
private theorem box27686_16_gram920_run0_eq : (box27686_16_gram902_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_16_gram920_run0 := by decide +kernel

private theorem box27686_16_gram920_run : box27686_16_gram902_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_16_gram920_run0 :=
  box27686_16_gram920_run0_eq

private def box27686_16_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram920_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram920_left : Option (Grid 12) := box27686_16_gram920_leftRows.map Grid.ofRows
private theorem box27686_16_gram920_left_eq : splitChild? row27686Orientation.signs box27686_16_gram920_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram920_left := by decide +kernel

private def box27686_16_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram920_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram920_right : Option (Grid 12) := box27686_16_gram920_rightRows.map Grid.ofRows
private theorem box27686_16_gram920_right_eq : splitChild? row27686Orientation.signs box27686_16_gram920_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram920_right := by decide +kernel

private def box27686_16_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram920_left.bind (run row27686Orientation.signs 6 0x437143a7a273a471a3717031))).map Grid.toRows)
private def box27686_16_gram921_run0 : Option (Grid 12) := box27686_16_gram921_run0Rows.map Grid.ofRows
private theorem box27686_16_gram921_run0_eq : (box27686_16_gram920_left.bind (run row27686Orientation.signs 6 0x437143a7a273a471a3717031)) = box27686_16_gram921_run0 := by decide +kernel

private theorem box27686_16_gram921_run : box27686_16_gram920_left.bind (run row27686Orientation.signs 6 0x437143a7a273a471a3717031) = box27686_16_gram921_run0 :=
  box27686_16_gram921_run0_eq

private def box27686_16_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram921_run0 0 0 1 10 (103035995500932) false).map Grid.toRows)
private def box27686_16_gram921_left : Option (Grid 12) := box27686_16_gram921_leftRows.map Grid.ofRows
private theorem box27686_16_gram921_left_eq : splitChild? row27686Orientation.signs box27686_16_gram921_run0 0 0 1 10 (103035995500932) false = box27686_16_gram921_left := by decide +kernel

private def box27686_16_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram921_run0 0 0 1 10 (103035995500932) true).map Grid.toRows)
private def box27686_16_gram921_right : Option (Grid 12) := box27686_16_gram921_rightRows.map Grid.ofRows
private theorem box27686_16_gram921_right_eq : splitChild? row27686Orientation.signs box27686_16_gram921_run0 0 0 1 10 (103035995500932) true = box27686_16_gram921_right := by decide +kernel

private def box27686_16_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram921_left.bind (run row27686Orientation.signs 32 0x917481939783817387a1917481939783817387a191748193978387a191749783817387a181939174978387a19840817387a184a08490547140318173a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram922_run0 : Option (Grid 12) := box27686_16_gram922_run0Rows.map Grid.ofRows
private theorem box27686_16_gram922_run0_eq : (box27686_16_gram921_left.bind (run row27686Orientation.signs 32 0x917481939783817387a1917481939783817387a191748193978387a191749783817387a181939174978387a19840817387a184a08490547140318173a073807387a175a1a471a371)) = box27686_16_gram922_run0 := by decide +kernel

private def box27686_16_gram922_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram922_run0.bind (run row27686Orientation.signs 4 0x9174819397838173))).map Grid.toRows)
private def box27686_16_gram922_run32 : Option (Grid 12) := box27686_16_gram922_run32Rows.map Grid.ofRows
private theorem box27686_16_gram922_run32_eq : (box27686_16_gram922_run0.bind (run row27686Orientation.signs 4 0x9174819397838173)) = box27686_16_gram922_run32 := by decide +kernel

private theorem box27686_16_gram922_run : box27686_16_gram921_left.bind (run row27686Orientation.signs 36 0x917481939783817387a1917481939783817387a191748193978387a191749783817387a181939174978387a19840817387a184a08490547140318173a073807387a175a1a471a371) = box27686_16_gram922_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x917481939783817387a1917481939783817387a191748193978387a191749783817387a181939174978387a19840817387a184a08490547140318173a073807387a175a1a471a371 box27686_16_gram922_run0_eq (box27686_16_gram922_run32_eq)

private def box27686_16_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram922_run32 0 0 3 7 (105459651558444) false).map Grid.toRows)
private def box27686_16_gram922_left : Option (Grid 12) := box27686_16_gram922_leftRows.map Grid.ofRows
private theorem box27686_16_gram922_left_eq : splitChild? row27686Orientation.signs box27686_16_gram922_run32 0 0 3 7 (105459651558444) false = box27686_16_gram922_left := by decide +kernel

private def box27686_16_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram922_run32 0 0 3 7 (105459651558444) true).map Grid.toRows)
private def box27686_16_gram922_right : Option (Grid 12) := box27686_16_gram922_rightRows.map Grid.ofRows
private theorem box27686_16_gram922_right_eq : splitChild? row27686Orientation.signs box27686_16_gram922_run32 0 0 3 7 (105459651558444) true = box27686_16_gram922_right := by decide +kernel

private def box27686_16_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram922_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b281b597b297b197917481939783918382738173b79287a1b781954197318731b184917481939783b18387a192a082a084909174b79397838173807387a1a271b398819352739173817321733270a94098409174a9839783a073a072a37170318490))).map Grid.toRows)
private def box27686_16_gram923_run0 : Option (Grid 12) := box27686_16_gram923_run0Rows.map Grid.ofRows
private theorem box27686_16_gram923_run0_eq : (box27686_16_gram922_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b281b597b297b197917481939783918382738173b79287a1b781954197318731b184917481939783b18387a192a082a084909174b79397838173807387a1a271b398819352739173817321733270a94098409174a9839783a073a072a37170318490)) = box27686_16_gram923_run0 := by decide +kernel

private def box27686_16_gram923_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram923_run0.bind (run row27686Orientation.signs 20 0x52b6b265b562b281b597b297b197917481939783918382738173b79287a1b781954197318731b184))).map Grid.toRows)
private def box27686_16_gram923_run32 : Option (Grid 12) := box27686_16_gram923_run32Rows.map Grid.ofRows
private theorem box27686_16_gram923_run32_eq : (box27686_16_gram923_run0.bind (run row27686Orientation.signs 20 0x52b6b265b562b281b597b297b197917481939783918382738173b79287a1b781954197318731b184)) = box27686_16_gram923_run32 := by decide +kernel

private theorem box27686_16_gram923_run : box27686_16_gram922_left.bind (run row27686Orientation.signs 52 0x52b6b265b562b281b597b297b197917481939783918382738173b79287a1b781954197318731b184917481939783b18387a192a082a084909174b79397838173807387a1a271b398819352739173817321733270a94098409174a9839783a073a072a37170318490) = box27686_16_gram923_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x52b6b265b562b281b597b297b197917481939783918382738173b79287a1b781954197318731b184917481939783b18387a192a082a084909174b79397838173807387a1a271b398819352739173817321733270a94098409174a9839783a073a072a37170318490 box27686_16_gram923_run0_eq (box27686_16_gram923_run32_eq)

def box27686_16_gram923 : Tree 12 := .close 52 0x52b6b265b562b281b597b297b197917481939783918382738173b79287a1b781954197318731b184917481939783b18387a192a082a084909174b79397838173807387a1a271b398819352739173817321733270a94098409174a9839783a073a072a37170318490
private theorem box27686_16_gram923_checked : box27686_16_gram923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram922_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram923_run (by decide +kernel)

private def box27686_16_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram922_right.bind (run row27686Orientation.signs 32 0x7251752152b6b265b562b28182a021a0b597b297b1979174819397838273917381738073b79287a1b7819571a27195419731873192a021a0a9809840b297b1979174819397839173817380739753b79287a1b781a2719541973184a092a021a08490a980b197b7859174b79381939783b1839173817380739753b79287a18571a2719541854192a021a08490a980a9409840b3989174819397835273817380739753984387a1a2719541403184a08490327043a732a791748193978381732173a0738073a07287a1a3715371873170313270))).map Grid.toRows)
private def box27686_16_gram924_run0 : Option (Grid 12) := box27686_16_gram924_run0Rows.map Grid.ofRows
private theorem box27686_16_gram924_run0_eq : (box27686_16_gram922_right.bind (run row27686Orientation.signs 32 0x7251752152b6b265b562b28182a021a0b597b297b1979174819397838273917381738073b79287a1b7819571a27195419731873192a021a0a9809840b297b1979174819397839173817380739753b79287a1b781a2719541973184a092a021a08490a980b197b7859174b79381939783b1839173817380739753b79287a18571a2719541854192a021a08490a980a9409840b3989174819397835273817380739753984387a1a2719541403184a08490327043a732a791748193978381732173a0738073a07287a1a3715371873170313270)) = box27686_16_gram924_run0 := by decide +kernel

private def box27686_16_gram924_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram924_run0.bind (run row27686Orientation.signs 32 0x7251752152b6b265b562b28182a021a0b597b297b1979174819397838273917381738073b79287a1b7819571a27195419731873192a021a0a9809840b297b1979174819397839173817380739753b79287a1b781a2719541973184a092a021a08490a980b197b7859174b79381939783b1839173817380739753b79287a18571a2719541854192a021a08490a980a9409840))).map Grid.toRows)
private def box27686_16_gram924_run32 : Option (Grid 12) := box27686_16_gram924_run32Rows.map Grid.ofRows
private theorem box27686_16_gram924_run32_eq : (box27686_16_gram924_run0.bind (run row27686Orientation.signs 32 0x7251752152b6b265b562b28182a021a0b597b297b1979174819397838273917381738073b79287a1b7819571a27195419731873192a021a0a9809840b297b1979174819397839173817380739753b79287a1b781a2719541973184a092a021a08490a980b197b7859174b79381939783b1839173817380739753b79287a18571a2719541854192a021a08490a980a9409840)) = box27686_16_gram924_run32 := by decide +kernel

private def box27686_16_gram924_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram924_run32.bind (run row27686Orientation.signs 32 0x7251752152b6b265b562b28182a021a0b597b297b1979174819397838273917381738073b79287a1b7819571a27195419731873192a021a0a9809840b297b1979174819397839173817380739753b79287a1))).map Grid.toRows)
private def box27686_16_gram924_run64 : Option (Grid 12) := box27686_16_gram924_run64Rows.map Grid.ofRows
private theorem box27686_16_gram924_run64_eq : (box27686_16_gram924_run32.bind (run row27686Orientation.signs 32 0x7251752152b6b265b562b28182a021a0b597b297b1979174819397838273917381738073b79287a1b7819571a27195419731873192a021a0a9809840b297b1979174819397839173817380739753b79287a1)) = box27686_16_gram924_run64 := by decide +kernel

private def box27686_16_gram924_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram924_run64.bind (run row27686Orientation.signs 9 0x7251752152b6b265b562b28182a021a0b597))).map Grid.toRows)
private def box27686_16_gram924_run96 : Option (Grid 12) := box27686_16_gram924_run96Rows.map Grid.ofRows
private theorem box27686_16_gram924_run96_eq : (box27686_16_gram924_run64.bind (run row27686Orientation.signs 9 0x7251752152b6b265b562b28182a021a0b597)) = box27686_16_gram924_run96 := by decide +kernel

private theorem box27686_16_gram924_run : box27686_16_gram922_right.bind (run row27686Orientation.signs 105 0x7251752152b6b265b562b28182a021a0b597b297b1979174819397838273917381738073b79287a1b7819571a27195419731873192a021a0a9809840b297b1979174819397839173817380739753b79287a1b781a2719541973184a092a021a08490a980b197b7859174b79381939783b1839173817380739753b79287a18571a2719541854192a021a08490a980a9409840b3989174819397835273817380739753984387a1a2719541403184a08490327043a732a791748193978381732173a0738073a07287a1a3715371873170313270) = box27686_16_gram924_run96 :=
  run_from_eq row27686Orientation.signs 32 73 0x7251752152b6b265b562b28182a021a0b597b297b1979174819397838273917381738073b79287a1b7819571a27195419731873192a021a0a9809840b297b1979174819397839173817380739753b79287a1b781a2719541973184a092a021a08490a980b197b7859174b79381939783b1839173817380739753b79287a18571a2719541854192a021a08490a980a9409840b3989174819397835273817380739753984387a1a2719541403184a08490327043a732a791748193978381732173a0738073a07287a1a3715371873170313270 box27686_16_gram924_run0_eq (run_from_eq row27686Orientation.signs 32 41 0x7251752152b6b265b562b28182a021a0b597b297b1979174819397838273917381738073b79287a1b7819571a27195419731873192a021a0a9809840b297b1979174819397839173817380739753b79287a1b781a2719541973184a092a021a08490a980b197b7859174b79381939783b1839173817380739753b79287a18571a2719541854192a021a08490a980a9409840 box27686_16_gram924_run32_eq (run_from_eq row27686Orientation.signs 32 9 0x7251752152b6b265b562b28182a021a0b597b297b1979174819397838273917381738073b79287a1b7819571a27195419731873192a021a0a9809840b297b1979174819397839173817380739753b79287a1 box27686_16_gram924_run64_eq (box27686_16_gram924_run96_eq)))

def box27686_16_gram924 : Tree 12 := .close 105 0x7251752152b6b265b562b28182a021a0b597b297b1979174819397838273917381738073b79287a1b7819571a27195419731873192a021a0a9809840b297b1979174819397839173817380739753b79287a1b781a2719541973184a092a021a08490a980b197b7859174b79381939783b1839173817380739753b79287a18571a2719541854192a021a08490a980a9409840b3989174819397835273817380739753984387a1a2719541403184a08490327043a732a791748193978381732173a0738073a07287a1a3715371873170313270
private theorem box27686_16_gram924_checked : box27686_16_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram922_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram924_run (by decide +kernel)

def box27686_16_gram922 : Tree 12 := .split 36 0x917481939783817387a1917481939783817387a191748193978387a191749783817387a181939174978387a19840817387a184a08490547140318173a073807387a175a1a471a371 3 7 (105459651558444) box27686_16_gram923 box27686_16_gram924
private theorem box27686_16_gram922_checked : box27686_16_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram921_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram922_run box27686_16_gram922_left_eq box27686_16_gram922_right_eq box27686_16_gram923_checked box27686_16_gram924_checked

private def box27686_16_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram921_right.bind (run row27686Orientation.signs 13 0x984084a0a051503154715371403184908073507387a175a1a471))).map Grid.toRows)
private def box27686_16_gram925_run0 : Option (Grid 12) := box27686_16_gram925_run0Rows.map Grid.ofRows
private theorem box27686_16_gram925_run0_eq : (box27686_16_gram921_right.bind (run row27686Orientation.signs 13 0x984084a0a051503154715371403184908073507387a175a1a471)) = box27686_16_gram925_run0 := by decide +kernel

private theorem box27686_16_gram925_run : box27686_16_gram921_right.bind (run row27686Orientation.signs 13 0x984084a0a051503154715371403184908073507387a175a1a471) = box27686_16_gram925_run0 :=
  box27686_16_gram925_run0_eq

private def box27686_16_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram925_run0 0 0 3 7 (105459651558444) false).map Grid.toRows)
private def box27686_16_gram925_left : Option (Grid 12) := box27686_16_gram925_leftRows.map Grid.ofRows
private theorem box27686_16_gram925_left_eq : splitChild? row27686Orientation.signs box27686_16_gram925_run0 0 0 3 7 (105459651558444) false = box27686_16_gram925_left := by decide +kernel

private def box27686_16_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram925_run0 0 0 3 7 (105459651558444) true).map Grid.toRows)
private def box27686_16_gram925_right : Option (Grid 12) := box27686_16_gram925_rightRows.map Grid.ofRows
private theorem box27686_16_gram925_right_eq : splitChild? row27686Orientation.signs box27686_16_gram925_run0 0 0 3 7 (105459651558444) true = box27686_16_gram925_right := by decide +kernel

private def box27686_16_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram925_left.bind (run row27686Orientation.signs 27 0x63707692637297837692967287a192a0a940213081939783a273527391434031327043a732a787a3a983a073a0726072a37143717031))).map Grid.toRows)
private def box27686_16_gram926_run0 : Option (Grid 12) := box27686_16_gram926_run0Rows.map Grid.ofRows
private theorem box27686_16_gram926_run0_eq : (box27686_16_gram925_left.bind (run row27686Orientation.signs 27 0x63707692637297837692967287a192a0a940213081939783a273527391434031327043a732a787a3a983a073a0726072a37143717031)) = box27686_16_gram926_run0 := by decide +kernel

private theorem box27686_16_gram926_run : box27686_16_gram925_left.bind (run row27686Orientation.signs 27 0x63707692637297837692967287a192a0a940213081939783a273527391434031327043a732a787a3a983a073a0726072a37143717031) = box27686_16_gram926_run0 :=
  box27686_16_gram926_run0_eq

private def box27686_16_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram926_run0 0 0 1 10 (108807778436849) false).map Grid.toRows)
private def box27686_16_gram926_left : Option (Grid 12) := box27686_16_gram926_leftRows.map Grid.ofRows
private theorem box27686_16_gram926_left_eq : splitChild? row27686Orientation.signs box27686_16_gram926_run0 0 0 1 10 (108807778436849) false = box27686_16_gram926_left := by decide +kernel

private def box27686_16_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram926_run0 0 0 1 10 (108807778436849) true).map Grid.toRows)
private def box27686_16_gram926_right : Option (Grid 12) := box27686_16_gram926_rightRows.map Grid.ofRows
private theorem box27686_16_gram926_right_eq : splitChild? row27686Orientation.signs box27686_16_gram926_run0 0 0 1 10 (108807778436849) true = box27686_16_gram926_right := by decide +kernel

private def box27686_16_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram926_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978385739753984395718571537195418621762184a082a021a061a5a0738073a6537653635287a175a154a152a1a471a371))).map Grid.toRows)
private def box27686_16_gram927_run0 : Option (Grid 12) := box27686_16_gram927_run0Rows.map Grid.ofRows
private theorem box27686_16_gram927_run0_eq : (box27686_16_gram926_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978385739753984395718571537195418621762184a082a021a061a5a0738073a6537653635287a175a154a152a1a471a371)) = box27686_16_gram927_run0 := by decide +kernel

private theorem box27686_16_gram927_run : box27686_16_gram926_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978385739753984395718571537195418621762184a082a021a061a5a0738073a6537653635287a175a154a152a1a471a371) = box27686_16_gram927_run0 :=
  box27686_16_gram927_run0_eq

def box27686_16_gram927 : Tree 12 := .close 32 0x63b996b8b39898b6967586756375978385739753984395718571537195418621762184a082a021a061a5a0738073a6537653635287a175a154a152a1a471a371
private theorem box27686_16_gram927_checked : box27686_16_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram926_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram927_run (by decide +kernel)

private def box27686_16_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram926_right.bind (run row27686Orientation.signs 31 0x98b6967586759783857395418621762182a0984021a761a584938073a6539143635252a15371a27184a0213043a732a75273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_16_gram928_run0 : Option (Grid 12) := box27686_16_gram928_run0Rows.map Grid.ofRows
private theorem box27686_16_gram928_run0_eq : (box27686_16_gram926_right.bind (run row27686Orientation.signs 31 0x98b6967586759783857395418621762182a0984021a761a584938073a6539143635252a15371a27184a0213043a732a75273a07387a175a154a1a471a371)) = box27686_16_gram928_run0 := by decide +kernel

private theorem box27686_16_gram928_run : box27686_16_gram926_right.bind (run row27686Orientation.signs 31 0x98b6967586759783857395418621762182a0984021a761a584938073a6539143635252a15371a27184a0213043a732a75273a07387a175a154a1a471a371) = box27686_16_gram928_run0 :=
  box27686_16_gram928_run0_eq

def box27686_16_gram928 : Tree 12 := .close 31 0x98b6967586759783857395418621762182a0984021a761a584938073a6539143635252a15371a27184a0213043a732a75273a07387a175a154a1a471a371
private theorem box27686_16_gram928_checked : box27686_16_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram926_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram928_run (by decide +kernel)

def box27686_16_gram926 : Tree 12 := .split 27 0x63707692637297837692967287a192a0a940213081939783a273527391434031327043a732a787a3a983a073a0726072a37143717031 1 10 (108807778436849) box27686_16_gram927 box27686_16_gram928
private theorem box27686_16_gram926_checked : box27686_16_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram925_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram926_run box27686_16_gram926_left_eq box27686_16_gram926_right_eq box27686_16_gram927_checked box27686_16_gram928_checked

private def box27686_16_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram925_right.bind (run row27686Orientation.signs 32 0x76217680618086b996b8967586756175867360737621984061a5a6537692635252a19571954184a092a0a940213063208493857352739143a271403160213270213043a732a787a3a9839783a0738073a0726072a3716371537170313270))).map Grid.toRows)
private def box27686_16_gram929_run0 : Option (Grid 12) := box27686_16_gram929_run0Rows.map Grid.ofRows
private theorem box27686_16_gram929_run0_eq : (box27686_16_gram925_right.bind (run row27686Orientation.signs 32 0x76217680618086b996b8967586756175867360737621984061a5a6537692635252a19571954184a092a0a940213063208493857352739143a271403160213270213043a732a787a3a9839783a0738073a0726072a3716371537170313270)) = box27686_16_gram929_run0 := by decide +kernel

private def box27686_16_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram929_run0.bind (run row27686Orientation.signs 15 0x76217680618086b996b8967586756175867360737621984061a5a6537692))).map Grid.toRows)
private def box27686_16_gram929_run32 : Option (Grid 12) := box27686_16_gram929_run32Rows.map Grid.ofRows
private theorem box27686_16_gram929_run32_eq : (box27686_16_gram929_run0.bind (run row27686Orientation.signs 15 0x76217680618086b996b8967586756175867360737621984061a5a6537692)) = box27686_16_gram929_run32 := by decide +kernel

private theorem box27686_16_gram929_run : box27686_16_gram925_right.bind (run row27686Orientation.signs 47 0x76217680618086b996b8967586756175867360737621984061a5a6537692635252a19571954184a092a0a940213063208493857352739143a271403160213270213043a732a787a3a9839783a0738073a0726072a3716371537170313270) = box27686_16_gram929_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x76217680618086b996b8967586756175867360737621984061a5a6537692635252a19571954184a092a0a940213063208493857352739143a271403160213270213043a732a787a3a9839783a0738073a0726072a3716371537170313270 box27686_16_gram929_run0_eq (box27686_16_gram929_run32_eq)

def box27686_16_gram929 : Tree 12 := .close 47 0x76217680618086b996b8967586756175867360737621984061a5a6537692635252a19571954184a092a0a940213063208493857352739143a271403160213270213043a732a787a3a9839783a0738073a0726072a3716371537170313270
private theorem box27686_16_gram929_checked : box27686_16_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram925_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram929_run (by decide +kernel)

def box27686_16_gram925 : Tree 12 := .split 13 0x984084a0a051503154715371403184908073507387a175a1a471 3 7 (105459651558444) box27686_16_gram926 box27686_16_gram929
private theorem box27686_16_gram925_checked : box27686_16_gram925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram921_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram925_run box27686_16_gram925_left_eq box27686_16_gram925_right_eq box27686_16_gram926_checked box27686_16_gram929_checked

def box27686_16_gram921 : Tree 12 := .split 6 0x437143a7a273a471a3717031 1 10 (103035995500932) box27686_16_gram922 box27686_16_gram925
private theorem box27686_16_gram921_checked : box27686_16_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram920_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram921_run box27686_16_gram921_left_eq box27686_16_gram921_right_eq box27686_16_gram922_checked box27686_16_gram925_checked

private def box27686_16_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram920_right.bind (run row27686Orientation.signs 7 0xa27321733270a072607276517031))).map Grid.toRows)
private def box27686_16_gram930_run0 : Option (Grid 12) := box27686_16_gram930_run0Rows.map Grid.ofRows
private theorem box27686_16_gram930_run0_eq : (box27686_16_gram920_right.bind (run row27686Orientation.signs 7 0xa27321733270a072607276517031)) = box27686_16_gram930_run0 := by decide +kernel

private theorem box27686_16_gram930_run : box27686_16_gram920_right.bind (run row27686Orientation.signs 7 0xa27321733270a072607276517031) = box27686_16_gram930_run0 :=
  box27686_16_gram930_run0_eq

private def box27686_16_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram930_run0 0 0 1 10 (103035995500932) false).map Grid.toRows)
private def box27686_16_gram930_left : Option (Grid 12) := box27686_16_gram930_leftRows.map Grid.ofRows
private theorem box27686_16_gram930_left_eq : splitChild? row27686Orientation.signs box27686_16_gram930_run0 0 0 1 10 (103035995500932) false = box27686_16_gram930_left := by decide +kernel

private def box27686_16_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram930_run0 0 0 1 10 (103035995500932) true).map Grid.toRows)
private def box27686_16_gram930_right : Option (Grid 12) := box27686_16_gram930_rightRows.map Grid.ofRows
private theorem box27686_16_gram930_right_eq : splitChild? row27686Orientation.signs box27686_16_gram930_run0 0 0 1 10 (103035995500932) true = box27686_16_gram930_right := by decide +kernel

private def box27686_16_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram930_left.bind (run row27686Orientation.signs 4 0x547187a175a154a1))).map Grid.toRows)
private def box27686_16_gram931_run0 : Option (Grid 12) := box27686_16_gram931_run0Rows.map Grid.ofRows
private theorem box27686_16_gram931_run0_eq : (box27686_16_gram930_left.bind (run row27686Orientation.signs 4 0x547187a175a154a1)) = box27686_16_gram931_run0 := by decide +kernel

private theorem box27686_16_gram931_run : box27686_16_gram930_left.bind (run row27686Orientation.signs 4 0x547187a175a154a1) = box27686_16_gram931_run0 :=
  box27686_16_gram931_run0_eq

private def box27686_16_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram931_run0 0 0 3 7 (105459651558444) false).map Grid.toRows)
private def box27686_16_gram931_left : Option (Grid 12) := box27686_16_gram931_leftRows.map Grid.ofRows
private theorem box27686_16_gram931_left_eq : splitChild? row27686Orientation.signs box27686_16_gram931_run0 0 0 3 7 (105459651558444) false = box27686_16_gram931_left := by decide +kernel

private def box27686_16_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram931_run0 0 0 3 7 (105459651558444) true).map Grid.toRows)
private def box27686_16_gram931_right : Option (Grid 12) := box27686_16_gram931_rightRows.map Grid.ofRows
private theorem box27686_16_gram931_right_eq : splitChild? row27686Orientation.signs box27686_16_gram931_run0 0 0 3 7 (105459651558444) true = box27686_16_gram931_right := by decide +kernel

private def box27686_16_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram931_left.bind (run row27686Orientation.signs 8 0x405150a13270983080735073a0727031))).map Grid.toRows)
private def box27686_16_gram932_run0 : Option (Grid 12) := box27686_16_gram932_run0Rows.map Grid.ofRows
private theorem box27686_16_gram932_run0_eq : (box27686_16_gram931_left.bind (run row27686Orientation.signs 8 0x405150a13270983080735073a0727031)) = box27686_16_gram932_run0 := by decide +kernel

private theorem box27686_16_gram932_run : box27686_16_gram931_left.bind (run row27686Orientation.signs 8 0x405150a13270983080735073a0727031) = box27686_16_gram932_run0 :=
  box27686_16_gram932_run0_eq

private def box27686_16_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram932_run0 0 0 1 7 (-28002817334010) false).map Grid.toRows)
private def box27686_16_gram932_left : Option (Grid 12) := box27686_16_gram932_leftRows.map Grid.ofRows
private theorem box27686_16_gram932_left_eq : splitChild? row27686Orientation.signs box27686_16_gram932_run0 0 0 1 7 (-28002817334010) false = box27686_16_gram932_left := by decide +kernel

private def box27686_16_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram932_run0 0 0 1 7 (-28002817334010) true).map Grid.toRows)
private def box27686_16_gram932_right : Option (Grid 12) := box27686_16_gram932_rightRows.map Grid.ofRows
private theorem box27686_16_gram932_right_eq : splitChild? row27686Orientation.signs box27686_16_gram932_run0 0 0 1 7 (-28002817334010) true = box27686_16_gram932_right := by decide +kernel

private def box27686_16_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram932_left.bind (run row27686Orientation.signs 32 0x3265638484536453648285628671647182618621762186b996b842a721a786a561a5849381938573a27382735273427381732173a6539843914396726472635254715371437184a092a082a042a03270a940632043a732a787a3a9839783a2735273a0738073a07287a175a1a471a371637153717031))).map Grid.toRows)
private def box27686_16_gram933_run0 : Option (Grid 12) := box27686_16_gram933_run0Rows.map Grid.ofRows
private theorem box27686_16_gram933_run0_eq : (box27686_16_gram932_left.bind (run row27686Orientation.signs 32 0x3265638484536453648285628671647182618621762186b996b842a721a786a561a5849381938573a27382735273427381732173a6539843914396726472635254715371437184a092a082a042a03270a940632043a732a787a3a9839783a2735273a0738073a07287a175a1a471a371637153717031)) = box27686_16_gram933_run0 := by decide +kernel

private def box27686_16_gram933_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram933_run0.bind (run row27686Orientation.signs 27 0x3265638484536453648285628671647182618621762186b996b842a721a786a561a5849381938573a27382735273427381732173a653))).map Grid.toRows)
private def box27686_16_gram933_run32 : Option (Grid 12) := box27686_16_gram933_run32Rows.map Grid.ofRows
private theorem box27686_16_gram933_run32_eq : (box27686_16_gram933_run0.bind (run row27686Orientation.signs 27 0x3265638484536453648285628671647182618621762186b996b842a721a786a561a5849381938573a27382735273427381732173a653)) = box27686_16_gram933_run32 := by decide +kernel

private theorem box27686_16_gram933_run : box27686_16_gram932_left.bind (run row27686Orientation.signs 59 0x3265638484536453648285628671647182618621762186b996b842a721a786a561a5849381938573a27382735273427381732173a6539843914396726472635254715371437184a092a082a042a03270a940632043a732a787a3a9839783a2735273a0738073a07287a175a1a471a371637153717031) = box27686_16_gram933_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x3265638484536453648285628671647182618621762186b996b842a721a786a561a5849381938573a27382735273427381732173a6539843914396726472635254715371437184a092a082a042a03270a940632043a732a787a3a9839783a2735273a0738073a07287a175a1a471a371637153717031 box27686_16_gram933_run0_eq (box27686_16_gram933_run32_eq)

def box27686_16_gram933 : Tree 12 := .close 59 0x3265638484536453648285628671647182618621762186b996b842a721a786a561a5849381938573a27382735273427381732173a6539843914396726472635254715371437184a092a082a042a03270a940632043a732a787a3a9839783a2735273a0738073a07287a175a1a471a371637153717031
private theorem box27686_16_gram933_checked : box27686_16_gram933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram932_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram933_run (by decide +kernel)

private def box27686_16_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram932_right.bind (run row27686Orientation.signs 32 0x409898b696758675978387a1405195415031762184a0984096b821a786a561a58573a273817321738073a6539143a072635254715371a27198a084a03270a94087a35273a073807375a1a471a3715371437170316320))).map Grid.toRows)
private def box27686_16_gram934_run0 : Option (Grid 12) := box27686_16_gram934_run0Rows.map Grid.ofRows
private theorem box27686_16_gram934_run0_eq : (box27686_16_gram932_right.bind (run row27686Orientation.signs 32 0x409898b696758675978387a1405195415031762184a0984096b821a786a561a58573a273817321738073a6539143a072635254715371a27198a084a03270a94087a35273a073807375a1a471a3715371437170316320)) = box27686_16_gram934_run0 := by decide +kernel

private def box27686_16_gram934_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram934_run0.bind (run row27686Orientation.signs 11 0x409898b696758675978387a1405195415031762184a0))).map Grid.toRows)
private def box27686_16_gram934_run32 : Option (Grid 12) := box27686_16_gram934_run32Rows.map Grid.ofRows
private theorem box27686_16_gram934_run32_eq : (box27686_16_gram934_run0.bind (run row27686Orientation.signs 11 0x409898b696758675978387a1405195415031762184a0)) = box27686_16_gram934_run32 := by decide +kernel

private theorem box27686_16_gram934_run : box27686_16_gram932_right.bind (run row27686Orientation.signs 43 0x409898b696758675978387a1405195415031762184a0984096b821a786a561a58573a273817321738073a6539143a072635254715371a27198a084a03270a94087a35273a073807375a1a471a3715371437170316320) = box27686_16_gram934_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x409898b696758675978387a1405195415031762184a0984096b821a786a561a58573a273817321738073a6539143a072635254715371a27198a084a03270a94087a35273a073807375a1a471a3715371437170316320 box27686_16_gram934_run0_eq (box27686_16_gram934_run32_eq)

def box27686_16_gram934 : Tree 12 := .close 43 0x409898b696758675978387a1405195415031762184a0984096b821a786a561a58573a273817321738073a6539143a072635254715371a27198a084a03270a94087a35273a073807375a1a471a3715371437170316320
private theorem box27686_16_gram934_checked : box27686_16_gram934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram932_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram934_run (by decide +kernel)

def box27686_16_gram932 : Tree 12 := .split 8 0x405150a13270983080735073a0727031 1 7 (-28002817334010) box27686_16_gram933 box27686_16_gram934
private theorem box27686_16_gram932_checked : box27686_16_gram932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram931_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram932_run box27686_16_gram932_left_eq box27686_16_gram932_right_eq box27686_16_gram933_checked box27686_16_gram934_checked

private def box27686_16_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram931_right.bind (run row27686Orientation.signs 23 0x21a784a084904390a271405198302130632021a750a1a2713270213032a78173a07380735073a0726072a3717031))).map Grid.toRows)
private def box27686_16_gram935_run0 : Option (Grid 12) := box27686_16_gram935_run0Rows.map Grid.ofRows
private theorem box27686_16_gram935_run0_eq : (box27686_16_gram931_right.bind (run row27686Orientation.signs 23 0x21a784a084904390a271405198302130632021a750a1a2713270213032a78173a07380735073a0726072a3717031)) = box27686_16_gram935_run0 := by decide +kernel

private theorem box27686_16_gram935_run : box27686_16_gram931_right.bind (run row27686Orientation.signs 23 0x21a784a084904390a271405198302130632021a750a1a2713270213032a78173a07380735073a0726072a3717031) = box27686_16_gram935_run0 :=
  box27686_16_gram935_run0_eq

private def box27686_16_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram935_run0 0 0 1 7 (-28002817334010) false).map Grid.toRows)
private def box27686_16_gram935_left : Option (Grid 12) := box27686_16_gram935_leftRows.map Grid.ofRows
private theorem box27686_16_gram935_left_eq : splitChild? row27686Orientation.signs box27686_16_gram935_run0 0 0 1 7 (-28002817334010) false = box27686_16_gram935_left := by decide +kernel

private def box27686_16_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram935_run0 0 0 1 7 (-28002817334010) true).map Grid.toRows)
private def box27686_16_gram935_right : Option (Grid 12) := box27686_16_gram935_rightRows.map Grid.ofRows
private theorem box27686_16_gram935_right_eq : splitChild? row27686Orientation.signs box27686_16_gram935_run0 0 0 1 7 (-28002817334010) true = box27686_16_gram935_right := by decide +kernel

private def box27686_16_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram935_left.bind (run row27686Orientation.signs 32 0x8642647182618621762184a082a042a06480213086b996b842a721a761a5849381738073a653645398439672635252a153714371a27140519731503184a092a03270a9408640213043a732a721a787a3a98397835273a0738073645391436472a072607287a175a184a142a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_16_gram936_run0 : Option (Grid 12) := box27686_16_gram936_run0Rows.map Grid.ofRows
private theorem box27686_16_gram936_run0_eq : (box27686_16_gram935_left.bind (run row27686Orientation.signs 32 0x8642647182618621762184a082a042a06480213086b996b842a721a761a5849381738073a653645398439672635252a153714371a27140519731503184a092a03270a9408640213043a732a721a787a3a98397835273a0738073645391436472a072607287a175a184a142a1a4715471a371637153714371a2717031)) = box27686_16_gram936_run0 := by decide +kernel

private def box27686_16_gram936_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram936_run0.bind (run row27686Orientation.signs 30 0x8642647182618621762184a082a042a06480213086b996b842a721a761a5849381738073a653645398439672635252a153714371a271405197315031))).map Grid.toRows)
private def box27686_16_gram936_run32 : Option (Grid 12) := box27686_16_gram936_run32Rows.map Grid.ofRows
private theorem box27686_16_gram936_run32_eq : (box27686_16_gram936_run0.bind (run row27686Orientation.signs 30 0x8642647182618621762184a082a042a06480213086b996b842a721a761a5849381738073a653645398439672635252a153714371a271405197315031)) = box27686_16_gram936_run32 := by decide +kernel

private theorem box27686_16_gram936_run : box27686_16_gram935_left.bind (run row27686Orientation.signs 62 0x8642647182618621762184a082a042a06480213086b996b842a721a761a5849381738073a653645398439672635252a153714371a27140519731503184a092a03270a9408640213043a732a721a787a3a98397835273a0738073645391436472a072607287a175a184a142a1a4715471a371637153714371a2717031) = box27686_16_gram936_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x8642647182618621762184a082a042a06480213086b996b842a721a761a5849381738073a653645398439672635252a153714371a27140519731503184a092a03270a9408640213043a732a721a787a3a98397835273a0738073645391436472a072607287a175a184a142a1a4715471a371637153714371a2717031 box27686_16_gram936_run0_eq (box27686_16_gram936_run32_eq)

def box27686_16_gram936 : Tree 12 := .close 62 0x8642647182618621762184a082a042a06480213086b996b842a721a761a5849381738073a653645398439672635252a153714371a27140519731503184a092a03270a9408640213043a732a721a787a3a98397835273a0738073645391436472a072607287a175a184a142a1a4715471a371637153714371a2717031
private theorem box27686_16_gram936_checked : box27686_16_gram936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram935_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram936_run (by decide +kernel)

private def box27686_16_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram935_right.bind (run row27686Orientation.signs 32 0x218686a561758265857387a152a1a67186715271762182a02130321021a761a58073a653a072635252a15371a271527132702130321032a721a7a371a2717031))).map Grid.toRows)
private def box27686_16_gram937_run0 : Option (Grid 12) := box27686_16_gram937_run0Rows.map Grid.ofRows
private theorem box27686_16_gram937_run0_eq : (box27686_16_gram935_right.bind (run row27686Orientation.signs 32 0x218686a561758265857387a152a1a67186715271762182a02130321021a761a58073a653a072635252a15371a271527132702130321032a721a7a371a2717031)) = box27686_16_gram937_run0 := by decide +kernel

private theorem box27686_16_gram937_run : box27686_16_gram935_right.bind (run row27686Orientation.signs 32 0x218686a561758265857387a152a1a67186715271762182a02130321021a761a58073a653a072635252a15371a271527132702130321032a721a7a371a2717031) = box27686_16_gram937_run0 :=
  box27686_16_gram937_run0_eq

def box27686_16_gram937 : Tree 12 := .close 32 0x218686a561758265857387a152a1a67186715271762182a02130321021a761a58073a653a072635252a15371a271527132702130321032a721a7a371a2717031
private theorem box27686_16_gram937_checked : box27686_16_gram937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram935_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram937_run (by decide +kernel)

def box27686_16_gram935 : Tree 12 := .split 23 0x21a784a084904390a271405198302130632021a750a1a2713270213032a78173a07380735073a0726072a3717031 1 7 (-28002817334010) box27686_16_gram936 box27686_16_gram937
private theorem box27686_16_gram935_checked : box27686_16_gram935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram931_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram935_run box27686_16_gram935_left_eq box27686_16_gram935_right_eq box27686_16_gram936_checked box27686_16_gram937_checked

def box27686_16_gram931 : Tree 12 := .split 4 0x547187a175a154a1 3 7 (105459651558444) box27686_16_gram932 box27686_16_gram935
private theorem box27686_16_gram931_checked : box27686_16_gram931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram930_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram931_run box27686_16_gram931_left_eq box27686_16_gram931_right_eq box27686_16_gram932_checked box27686_16_gram935_checked

private def box27686_16_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram930_right.bind (run row27686Orientation.signs 32 0x96b898b696718671762196b886756175862176212130321061a5827376a2a62121a761a5a271a621984021306120321021a7a271854184a084902130321021a79753a27140519541503197402130321021a7914385715371a2719830213043a732a721a7a0738073507387a175a154a150a1a471a371a271))).map Grid.toRows)
private def box27686_16_gram938_run0 : Option (Grid 12) := box27686_16_gram938_run0Rows.map Grid.ofRows
private theorem box27686_16_gram938_run0_eq : (box27686_16_gram930_right.bind (run row27686Orientation.signs 32 0x96b898b696718671762196b886756175862176212130321061a5827376a2a62121a761a5a271a621984021306120321021a7a271854184a084902130321021a79753a27140519541503197402130321021a7914385715371a2719830213043a732a721a7a0738073507387a175a154a150a1a471a371a271)) = box27686_16_gram938_run0 := by decide +kernel

private def box27686_16_gram938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram938_run0.bind (run row27686Orientation.signs 28 0x96b898b696718671762196b886756175862176212130321061a5827376a2a62121a761a5a271a621984021306120321021a7a271854184a0))).map Grid.toRows)
private def box27686_16_gram938_run32 : Option (Grid 12) := box27686_16_gram938_run32Rows.map Grid.ofRows
private theorem box27686_16_gram938_run32_eq : (box27686_16_gram938_run0.bind (run row27686Orientation.signs 28 0x96b898b696718671762196b886756175862176212130321061a5827376a2a62121a761a5a271a621984021306120321021a7a271854184a0)) = box27686_16_gram938_run32 := by decide +kernel

private theorem box27686_16_gram938_run : box27686_16_gram930_right.bind (run row27686Orientation.signs 60 0x96b898b696718671762196b886756175862176212130321061a5827376a2a62121a761a5a271a621984021306120321021a7a271854184a084902130321021a79753a27140519541503197402130321021a7914385715371a2719830213043a732a721a7a0738073507387a175a154a150a1a471a371a271) = box27686_16_gram938_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x96b898b696718671762196b886756175862176212130321061a5827376a2a62121a761a5a271a621984021306120321021a7a271854184a084902130321021a79753a27140519541503197402130321021a7914385715371a2719830213043a732a721a7a0738073507387a175a154a150a1a471a371a271 box27686_16_gram938_run0_eq (box27686_16_gram938_run32_eq)

def box27686_16_gram938 : Tree 12 := .close 60 0x96b898b696718671762196b886756175862176212130321061a5827376a2a62121a761a5a271a621984021306120321021a7a271854184a084902130321021a79753a27140519541503197402130321021a7914385715371a2719830213043a732a721a7a0738073507387a175a154a150a1a471a371a271
private theorem box27686_16_gram938_checked : box27686_16_gram938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram930_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram938_run (by decide +kernel)

def box27686_16_gram930 : Tree 12 := .split 7 0xa27321733270a072607276517031 1 10 (103035995500932) box27686_16_gram931 box27686_16_gram938
private theorem box27686_16_gram930_checked : box27686_16_gram930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram920_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram930_run box27686_16_gram930_left_eq box27686_16_gram930_right_eq box27686_16_gram931_checked box27686_16_gram938_checked

def box27686_16_gram920 : Tree 12 := .split 1 0x9230 1 7 (-33774600269927) box27686_16_gram921 box27686_16_gram930
theorem box27686_16_gram920_checked : box27686_16_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram902_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram920_run box27686_16_gram920_left_eq box27686_16_gram920_right_eq box27686_16_gram921_checked box27686_16_gram930_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
