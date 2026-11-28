module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram916_left.bind (run row27686Orientation.signs 3 0x954154717031))).map Grid.toRows)
private def box27686_7_gram917_run0 : Option (Grid 12) := box27686_7_gram917_run0Rows.map Grid.ofRows
private theorem box27686_7_gram917_run0_eq : (box27686_7_gram916_left.bind (run row27686Orientation.signs 3 0x954154717031)) = box27686_7_gram917_run0 := by decide +kernel

private theorem box27686_7_gram917_run : box27686_7_gram916_left.bind (run row27686Orientation.signs 3 0x954154717031) = box27686_7_gram917_run0 :=
  box27686_7_gram917_run0_eq

private def box27686_7_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram917_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram917_left : Option (Grid 12) := box27686_7_gram917_leftRows.map Grid.ofRows
private theorem box27686_7_gram917_left_eq : splitChild? row27686Orientation.signs box27686_7_gram917_run0 0 0 1 10 (134803401766387) false = box27686_7_gram917_left := by decide +kernel

private def box27686_7_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram917_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram917_right : Option (Grid 12) := box27686_7_gram917_rightRows.map Grid.ofRows
private theorem box27686_7_gram917_right_eq : splitChild? row27686Orientation.signs box27686_7_gram917_run0 0 0 1 10 (134803401766387) true = box27686_7_gram917_right := by decide +kernel

private def box27686_7_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram917_left.bind (run row27686Orientation.signs 6 0xa05143a7507375a1a471a371))).map Grid.toRows)
private def box27686_7_gram918_run0 : Option (Grid 12) := box27686_7_gram918_run0Rows.map Grid.ofRows
private theorem box27686_7_gram918_run0_eq : (box27686_7_gram917_left.bind (run row27686Orientation.signs 6 0xa05143a7507375a1a471a371)) = box27686_7_gram918_run0 := by decide +kernel

private theorem box27686_7_gram918_run : box27686_7_gram917_left.bind (run row27686Orientation.signs 6 0xa05143a7507375a1a471a371) = box27686_7_gram918_run0 :=
  box27686_7_gram918_run0_eq

private def box27686_7_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram918_run0 0 0 3 7 (96699644592924) false).map Grid.toRows)
private def box27686_7_gram918_left : Option (Grid 12) := box27686_7_gram918_leftRows.map Grid.ofRows
private theorem box27686_7_gram918_left_eq : splitChild? row27686Orientation.signs box27686_7_gram918_run0 0 0 3 7 (96699644592924) false = box27686_7_gram918_left := by decide +kernel

private def box27686_7_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram918_run0 0 0 3 7 (96699644592924) true).map Grid.toRows)
private def box27686_7_gram918_right : Option (Grid 12) := box27686_7_gram918_rightRows.map Grid.ofRows
private theorem box27686_7_gram918_right_eq : splitChild? row27686Orientation.signs box27686_7_gram918_run0 0 0 3 7 (96699644592924) true = box27686_7_gram918_right := by decide +kernel

private def box27686_7_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram918_left.bind (run row27686Orientation.signs 5 0x4031923043a7a3714371))).map Grid.toRows)
private def box27686_7_gram919_run0 : Option (Grid 12) := box27686_7_gram919_run0Rows.map Grid.ofRows
private theorem box27686_7_gram919_run0_eq : (box27686_7_gram918_left.bind (run row27686Orientation.signs 5 0x4031923043a7a3714371)) = box27686_7_gram919_run0 := by decide +kernel

private theorem box27686_7_gram919_run : box27686_7_gram918_left.bind (run row27686Orientation.signs 5 0x4031923043a7a3714371) = box27686_7_gram919_run0 :=
  box27686_7_gram919_run0_eq

private def box27686_7_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram919_run0 0 0 1 7 (-52597472599889) false).map Grid.toRows)
private def box27686_7_gram919_left : Option (Grid 12) := box27686_7_gram919_leftRows.map Grid.ofRows
private theorem box27686_7_gram919_left_eq : splitChild? row27686Orientation.signs box27686_7_gram919_run0 0 0 1 7 (-52597472599889) false = box27686_7_gram919_left := by decide +kernel

private def box27686_7_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram919_run0 0 0 1 7 (-52597472599889) true).map Grid.toRows)
private def box27686_7_gram919_right : Option (Grid 12) := box27686_7_gram919_rightRows.map Grid.ofRows
private theorem box27686_7_gram919_right_eq : splitChild? row27686Orientation.signs box27686_7_gram919_run0 0 0 1 7 (-52597472599889) true = box27686_7_gram919_right := by decide +kernel

private def box27686_7_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram919_left.bind (run row27686Orientation.signs 32 0x97b5b795b753b562b781b281957182718741973184902180b19882a7b184917481939783b18382739173807387a18741903184909840b3989174819397839173807387a1903184a09840b7949174819397839173807387a191748193978387a198a084a08493819352738073403198a03270a940983087a380a3a073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_7_gram920_run0 : Option (Grid 12) := box27686_7_gram920_run0Rows.map Grid.ofRows
private theorem box27686_7_gram920_run0_eq : (box27686_7_gram919_left.bind (run row27686Orientation.signs 32 0x97b5b795b753b562b781b281957182718741973184902180b19882a7b184917481939783b18382739173807387a18741903184909840b3989174819397839173807387a1903184a09840b7949174819397839173807387a191748193978387a198a084a08493819352738073403198a03270a940983087a380a3a073914375a1a471a371537143717031)) = box27686_7_gram920_run0 := by decide +kernel

private def box27686_7_gram920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram920_run0.bind (run row27686Orientation.signs 32 0x97b5b795b753b562b781b281957182718741973184902180b19882a7b184917481939783b18382739173807387a18741903184909840b3989174819397839173807387a1903184a09840))).map Grid.toRows)
private def box27686_7_gram920_run32 : Option (Grid 12) := box27686_7_gram920_run32Rows.map Grid.ofRows
private theorem box27686_7_gram920_run32_eq : (box27686_7_gram920_run0.bind (run row27686Orientation.signs 32 0x97b5b795b753b562b781b281957182718741973184902180b19882a7b184917481939783b18382739173807387a18741903184909840b3989174819397839173807387a1903184a09840)) = box27686_7_gram920_run32 := by decide +kernel

private def box27686_7_gram920_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram920_run32.bind (run row27686Orientation.signs 5 0x97b5b795b753b562b781))).map Grid.toRows)
private def box27686_7_gram920_run64 : Option (Grid 12) := box27686_7_gram920_run64Rows.map Grid.ofRows
private theorem box27686_7_gram920_run64_eq : (box27686_7_gram920_run32.bind (run row27686Orientation.signs 5 0x97b5b795b753b562b781)) = box27686_7_gram920_run64 := by decide +kernel

private theorem box27686_7_gram920_run : box27686_7_gram919_left.bind (run row27686Orientation.signs 69 0x97b5b795b753b562b781b281957182718741973184902180b19882a7b184917481939783b18382739173807387a18741903184909840b3989174819397839173807387a1903184a09840b7949174819397839173807387a191748193978387a198a084a08493819352738073403198a03270a940983087a380a3a073914375a1a471a371537143717031) = box27686_7_gram920_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x97b5b795b753b562b781b281957182718741973184902180b19882a7b184917481939783b18382739173807387a18741903184909840b3989174819397839173807387a1903184a09840b7949174819397839173807387a191748193978387a198a084a08493819352738073403198a03270a940983087a380a3a073914375a1a471a371537143717031 box27686_7_gram920_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x97b5b795b753b562b781b281957182718741973184902180b19882a7b184917481939783b18382739173807387a18741903184909840b3989174819397839173807387a1903184a09840 box27686_7_gram920_run32_eq (box27686_7_gram920_run64_eq))

def box27686_7_gram920 : Tree 12 := .close 69 0x97b5b795b753b562b781b281957182718741973184902180b19882a7b184917481939783b18382739173807387a18741903184909840b3989174819397839173807387a1903184a09840b7949174819397839173807387a191748193978387a198a084a08493819352738073403198a03270a940983087a380a3a073914375a1a471a371537143717031
private theorem box27686_7_gram920_checked : box27686_7_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram919_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram920_run (by decide +kernel)

private def box27686_7_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram919_right.bind (run row27686Orientation.signs 20 0x8193b083984084938073914384a03270984084a743a787a380a3a073a0726072a471a37143717031))).map Grid.toRows)
private def box27686_7_gram921_run0 : Option (Grid 12) := box27686_7_gram921_run0Rows.map Grid.ofRows
private theorem box27686_7_gram921_run0_eq : (box27686_7_gram919_right.bind (run row27686Orientation.signs 20 0x8193b083984084938073914384a03270984084a743a787a380a3a073a0726072a471a37143717031)) = box27686_7_gram921_run0 := by decide +kernel

private theorem box27686_7_gram921_run : box27686_7_gram919_right.bind (run row27686Orientation.signs 20 0x8193b083984084938073914384a03270984084a743a787a380a3a073a0726072a471a37143717031) = box27686_7_gram921_run0 :=
  box27686_7_gram921_run0_eq

private def box27686_7_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram921_run0 0 0 1 10 (123059697599744) false).map Grid.toRows)
private def box27686_7_gram921_left : Option (Grid 12) := box27686_7_gram921_leftRows.map Grid.ofRows
private theorem box27686_7_gram921_left_eq : splitChild? row27686Orientation.signs box27686_7_gram921_run0 0 0 1 10 (123059697599744) false = box27686_7_gram921_left := by decide +kernel

private def box27686_7_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram921_run0 0 0 1 10 (123059697599744) true).map Grid.toRows)
private def box27686_7_gram921_right : Option (Grid 12) := box27686_7_gram921_rightRows.map Grid.ofRows
private theorem box27686_7_gram921_right_eq : splitChild? row27686Orientation.signs box27686_7_gram921_run0 0 0 1 10 (123059697599744) true = box27686_7_gram921_right := by decide +kernel

private def box27686_7_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram921_left.bind (run row27686Orientation.signs 32 0xb065b0946084b453649286726472b562b481b28192a042a08490a980218086b9b398b19884a743a782a742a7b597b297b18491749783b183827381738073b7927692967287a1b781a4819571a05187419031503192a08490a980a9409840b184b7938193b183527391735471537197319031403184a08490b39891749783a273a0738073984387a175a184a1a471a371))).map Grid.toRows)
private def box27686_7_gram922_run0 : Option (Grid 12) := box27686_7_gram922_run0Rows.map Grid.ofRows
private theorem box27686_7_gram922_run0_eq : (box27686_7_gram921_left.bind (run row27686Orientation.signs 32 0xb065b0946084b453649286726472b562b481b28192a042a08490a980218086b9b398b19884a743a782a742a7b597b297b18491749783b183827381738073b7927692967287a1b781a4819571a05187419031503192a08490a980a9409840b184b7938193b183527391735471537197319031403184a08490b39891749783a273a0738073984387a175a184a1a471a371)) = box27686_7_gram922_run0 := by decide +kernel

private def box27686_7_gram922_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram922_run0.bind (run row27686Orientation.signs 32 0xb065b0946084b453649286726472b562b481b28192a042a08490a980218086b9b398b19884a743a782a742a7b597b297b18491749783b183827381738073b7927692967287a1b781a4819571a0518741))).map Grid.toRows)
private def box27686_7_gram922_run32 : Option (Grid 12) := box27686_7_gram922_run32Rows.map Grid.ofRows
private theorem box27686_7_gram922_run32_eq : (box27686_7_gram922_run0.bind (run row27686Orientation.signs 32 0xb065b0946084b453649286726472b562b481b28192a042a08490a980218086b9b398b19884a743a782a742a7b597b297b18491749783b183827381738073b7927692967287a1b781a4819571a0518741)) = box27686_7_gram922_run32 := by decide +kernel

private def box27686_7_gram922_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram922_run32.bind (run row27686Orientation.signs 8 0xb065b0946084b453649286726472b562))).map Grid.toRows)
private def box27686_7_gram922_run64 : Option (Grid 12) := box27686_7_gram922_run64Rows.map Grid.ofRows
private theorem box27686_7_gram922_run64_eq : (box27686_7_gram922_run32.bind (run row27686Orientation.signs 8 0xb065b0946084b453649286726472b562)) = box27686_7_gram922_run64 := by decide +kernel

private theorem box27686_7_gram922_run : box27686_7_gram921_left.bind (run row27686Orientation.signs 72 0xb065b0946084b453649286726472b562b481b28192a042a08490a980218086b9b398b19884a743a782a742a7b597b297b18491749783b183827381738073b7927692967287a1b781a4819571a05187419031503192a08490a980a9409840b184b7938193b183527391735471537197319031403184a08490b39891749783a273a0738073984387a175a184a1a471a371) = box27686_7_gram922_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0xb065b0946084b453649286726472b562b481b28192a042a08490a980218086b9b398b19884a743a782a742a7b597b297b18491749783b183827381738073b7927692967287a1b781a4819571a05187419031503192a08490a980a9409840b184b7938193b183527391735471537197319031403184a08490b39891749783a273a0738073984387a175a184a1a471a371 box27686_7_gram922_run0_eq (run_from_eq row27686Orientation.signs 32 8 0xb065b0946084b453649286726472b562b481b28192a042a08490a980218086b9b398b19884a743a782a742a7b597b297b18491749783b183827381738073b7927692967287a1b781a4819571a0518741 box27686_7_gram922_run32_eq (box27686_7_gram922_run64_eq))

def box27686_7_gram922 : Tree 12 := .close 72 0xb065b0946084b453649286726472b562b481b28192a042a08490a980218086b9b398b19884a743a782a742a7b597b297b18491749783b183827381738073b7927692967287a1b781a4819571a05187419031503192a08490a980a9409840b184b7938193b183527391735471537197319031403184a08490b39891749783a273a0738073984387a175a184a1a471a371
private theorem box27686_7_gram922_checked : box27686_7_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram921_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram922_run (by decide +kernel)

private def box27686_7_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram921_right.bind (run row27686Orientation.signs 32 0x826186b996b88675617596718621762161a5a653635276929672637292a0a9809840769284a092a0a980a94097838273807387a18571a0519741503184938193a2735273914353714031213043a732a775a1a471a371))).map Grid.toRows)
private def box27686_7_gram923_run0 : Option (Grid 12) := box27686_7_gram923_run0Rows.map Grid.ofRows
private theorem box27686_7_gram923_run0_eq : (box27686_7_gram921_right.bind (run row27686Orientation.signs 32 0x826186b996b88675617596718621762161a5a653635276929672637292a0a9809840769284a092a0a980a94097838273807387a18571a0519741503184938193a2735273914353714031213043a732a775a1a471a371)) = box27686_7_gram923_run0 := by decide +kernel

private def box27686_7_gram923_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram923_run0.bind (run row27686Orientation.signs 11 0x826186b996b88675617596718621762161a5a6536352))).map Grid.toRows)
private def box27686_7_gram923_run32 : Option (Grid 12) := box27686_7_gram923_run32Rows.map Grid.ofRows
private theorem box27686_7_gram923_run32_eq : (box27686_7_gram923_run0.bind (run row27686Orientation.signs 11 0x826186b996b88675617596718621762161a5a6536352)) = box27686_7_gram923_run32 := by decide +kernel

private theorem box27686_7_gram923_run : box27686_7_gram921_right.bind (run row27686Orientation.signs 43 0x826186b996b88675617596718621762161a5a653635276929672637292a0a9809840769284a092a0a980a94097838273807387a18571a0519741503184938193a2735273914353714031213043a732a775a1a471a371) = box27686_7_gram923_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x826186b996b88675617596718621762161a5a653635276929672637292a0a9809840769284a092a0a980a94097838273807387a18571a0519741503184938193a2735273914353714031213043a732a775a1a471a371 box27686_7_gram923_run0_eq (box27686_7_gram923_run32_eq)

def box27686_7_gram923 : Tree 12 := .close 43 0x826186b996b88675617596718621762161a5a653635276929672637292a0a9809840769284a092a0a980a94097838273807387a18571a0519741503184938193a2735273914353714031213043a732a775a1a471a371
private theorem box27686_7_gram923_checked : box27686_7_gram923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram921_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram923_run (by decide +kernel)

def box27686_7_gram921 : Tree 12 := .split 20 0x8193b083984084938073914384a03270984084a743a787a380a3a073a0726072a471a37143717031 1 10 (123059697599744) box27686_7_gram922 box27686_7_gram923
private theorem box27686_7_gram921_checked : box27686_7_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram919_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram921_run box27686_7_gram921_left_eq box27686_7_gram921_right_eq box27686_7_gram922_checked box27686_7_gram923_checked

def box27686_7_gram919 : Tree 12 := .split 5 0x4031923043a7a3714371 1 7 (-52597472599889) box27686_7_gram920 box27686_7_gram921
private theorem box27686_7_gram919_checked : box27686_7_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram918_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram919_run box27686_7_gram919_left_eq box27686_7_gram919_right_eq box27686_7_gram920_checked box27686_7_gram921_checked

private def box27686_7_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram918_right.bind (run row27686Orientation.signs 3 0x4031923043a7))).map Grid.toRows)
private def box27686_7_gram924_run0 : Option (Grid 12) := box27686_7_gram924_run0Rows.map Grid.ofRows
private theorem box27686_7_gram924_run0_eq : (box27686_7_gram918_right.bind (run row27686Orientation.signs 3 0x4031923043a7)) = box27686_7_gram924_run0 := by decide +kernel

private theorem box27686_7_gram924_run : box27686_7_gram918_right.bind (run row27686Orientation.signs 3 0x4031923043a7) = box27686_7_gram924_run0 :=
  box27686_7_gram924_run0_eq

private def box27686_7_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram924_run0 0 0 1 7 (-52597472599889) false).map Grid.toRows)
private def box27686_7_gram924_left : Option (Grid 12) := box27686_7_gram924_leftRows.map Grid.ofRows
private theorem box27686_7_gram924_left_eq : splitChild? row27686Orientation.signs box27686_7_gram924_run0 0 0 1 7 (-52597472599889) false = box27686_7_gram924_left := by decide +kernel

private def box27686_7_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram924_run0 0 0 1 7 (-52597472599889) true).map Grid.toRows)
private def box27686_7_gram924_right : Option (Grid 12) := box27686_7_gram924_rightRows.map Grid.ofRows
private theorem box27686_7_gram924_right_eq : splitChild? row27686Orientation.signs box27686_7_gram924_run0 0 0 1 7 (-52597472599889) true = box27686_7_gram924_right := by decide +kernel

private def box27686_7_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram924_left.bind (run row27686Orientation.signs 32 0xb094b453b562b0626052b481b281b19752b6b2658193b2739173b753b7814081b57187419731903184a084902180b398b19882a7b1849174b2a397838273807387a1b7818741403184909840b398b19843a7b7938193b1839173403184a08490a4809840b39843a791749783807387a1403184a0a48043a781938490a480984091749783807387a184908193a27184a02130917497835273807387a18193403198a084903270a940983087a3a273a073807350739143607275a1a4715471a371537143713271705175317031))).map Grid.toRows)
private def box27686_7_gram925_run0 : Option (Grid 12) := box27686_7_gram925_run0Rows.map Grid.ofRows
private theorem box27686_7_gram925_run0_eq : (box27686_7_gram924_left.bind (run row27686Orientation.signs 32 0xb094b453b562b0626052b481b281b19752b6b2658193b2739173b753b7814081b57187419731903184a084902180b398b19882a7b1849174b2a397838273807387a1b7818741403184909840b398b19843a7b7938193b1839173403184a08490a4809840b39843a791749783807387a1403184a0a48043a781938490a480984091749783807387a184908193a27184a02130917497835273807387a18193403198a084903270a940983087a3a273a073807350739143607275a1a4715471a371537143713271705175317031)) = box27686_7_gram925_run0 := by decide +kernel

private def box27686_7_gram925_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram925_run0.bind (run row27686Orientation.signs 32 0xb094b453b562b0626052b481b281b19752b6b2658193b2739173b753b7814081b57187419731903184a084902180b398b19882a7b1849174b2a397838273807387a1b7818741403184909840b398b19843a7b7938193b1839173403184a08490a4809840b39843a791749783807387a1403184a0a48043a781938490a480984091749783807387a184908193))).map Grid.toRows)
private def box27686_7_gram925_run32 : Option (Grid 12) := box27686_7_gram925_run32Rows.map Grid.ofRows
private theorem box27686_7_gram925_run32_eq : (box27686_7_gram925_run0.bind (run row27686Orientation.signs 32 0xb094b453b562b0626052b481b281b19752b6b2658193b2739173b753b7814081b57187419731903184a084902180b398b19882a7b1849174b2a397838273807387a1b7818741403184909840b398b19843a7b7938193b1839173403184a08490a4809840b39843a791749783807387a1403184a0a48043a781938490a480984091749783807387a184908193)) = box27686_7_gram925_run32 := by decide +kernel

private def box27686_7_gram925_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram925_run32.bind (run row27686Orientation.signs 32 0xb094b453b562b0626052b481b281b19752b6b2658193b2739173b753b7814081b57187419731903184a084902180b398b19882a7b1849174b2a397838273807387a1b7818741403184909840))).map Grid.toRows)
private def box27686_7_gram925_run64 : Option (Grid 12) := box27686_7_gram925_run64Rows.map Grid.ofRows
private theorem box27686_7_gram925_run64_eq : (box27686_7_gram925_run32.bind (run row27686Orientation.signs 32 0xb094b453b562b0626052b481b281b19752b6b2658193b2739173b753b7814081b57187419731903184a084902180b398b19882a7b1849174b2a397838273807387a1b7818741403184909840)) = box27686_7_gram925_run64 := by decide +kernel

private def box27686_7_gram925_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram925_run64.bind (run row27686Orientation.signs 6 0xb094b453b562b0626052b481))).map Grid.toRows)
private def box27686_7_gram925_run96 : Option (Grid 12) := box27686_7_gram925_run96Rows.map Grid.ofRows
private theorem box27686_7_gram925_run96_eq : (box27686_7_gram925_run64.bind (run row27686Orientation.signs 6 0xb094b453b562b0626052b481)) = box27686_7_gram925_run96 := by decide +kernel

private theorem box27686_7_gram925_run : box27686_7_gram924_left.bind (run row27686Orientation.signs 102 0xb094b453b562b0626052b481b281b19752b6b2658193b2739173b753b7814081b57187419731903184a084902180b398b19882a7b1849174b2a397838273807387a1b7818741403184909840b398b19843a7b7938193b1839173403184a08490a4809840b39843a791749783807387a1403184a0a48043a781938490a480984091749783807387a184908193a27184a02130917497835273807387a18193403198a084903270a940983087a3a273a073807350739143607275a1a4715471a371537143713271705175317031) = box27686_7_gram925_run96 :=
  run_from_eq row27686Orientation.signs 32 70 0xb094b453b562b0626052b481b281b19752b6b2658193b2739173b753b7814081b57187419731903184a084902180b398b19882a7b1849174b2a397838273807387a1b7818741403184909840b398b19843a7b7938193b1839173403184a08490a4809840b39843a791749783807387a1403184a0a48043a781938490a480984091749783807387a184908193a27184a02130917497835273807387a18193403198a084903270a940983087a3a273a073807350739143607275a1a4715471a371537143713271705175317031 box27686_7_gram925_run0_eq (run_from_eq row27686Orientation.signs 32 38 0xb094b453b562b0626052b481b281b19752b6b2658193b2739173b753b7814081b57187419731903184a084902180b398b19882a7b1849174b2a397838273807387a1b7818741403184909840b398b19843a7b7938193b1839173403184a08490a4809840b39843a791749783807387a1403184a0a48043a781938490a480984091749783807387a184908193 box27686_7_gram925_run32_eq (run_from_eq row27686Orientation.signs 32 6 0xb094b453b562b0626052b481b281b19752b6b2658193b2739173b753b7814081b57187419731903184a084902180b398b19882a7b1849174b2a397838273807387a1b7818741403184909840 box27686_7_gram925_run64_eq (box27686_7_gram925_run96_eq)))

def box27686_7_gram925 : Tree 12 := .close 102 0xb094b453b562b0626052b481b281b19752b6b2658193b2739173b753b7814081b57187419731903184a084902180b398b19882a7b1849174b2a397838273807387a1b7818741403184909840b398b19843a7b7938193b1839173403184a08490a4809840b39843a791749783807387a1403184a0a48043a781938490a480984091749783807387a184908193a27184a02130917497835273807387a18193403198a084903270a940983087a3a273a073807350739143607275a1a4715471a371537143713271705175317031
private theorem box27686_7_gram925_checked : box27686_7_gram925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram924_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram925_run (by decide +kernel)

private def box27686_7_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram924_right.bind (run row27686Orientation.signs 23 0x819398402130849391439731403184a03270984084a743a732a787a380a3a273a0739143a072a471a37143717031))).map Grid.toRows)
private def box27686_7_gram926_run0 : Option (Grid 12) := box27686_7_gram926_run0Rows.map Grid.ofRows
private theorem box27686_7_gram926_run0_eq : (box27686_7_gram924_right.bind (run row27686Orientation.signs 23 0x819398402130849391439731403184a03270984084a743a732a787a380a3a273a0739143a072a471a37143717031)) = box27686_7_gram926_run0 := by decide +kernel

private theorem box27686_7_gram926_run : box27686_7_gram924_right.bind (run row27686Orientation.signs 23 0x819398402130849391439731403184a03270984084a743a732a787a380a3a273a0739143a072a471a37143717031) = box27686_7_gram926_run0 :=
  box27686_7_gram926_run0_eq

private def box27686_7_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram926_run0 0 0 1 10 (123059697599744) false).map Grid.toRows)
private def box27686_7_gram926_left : Option (Grid 12) := box27686_7_gram926_leftRows.map Grid.ofRows
private theorem box27686_7_gram926_left_eq : splitChild? row27686Orientation.signs box27686_7_gram926_run0 0 0 1 10 (123059697599744) false = box27686_7_gram926_left := by decide +kernel

private def box27686_7_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram926_run0 0 0 1 10 (123059697599744) true).map Grid.toRows)
private def box27686_7_gram926_right : Option (Grid 12) := box27686_7_gram926_rightRows.map Grid.ofRows
private theorem box27686_7_gram926_right_eq : splitChild? row27686Orientation.signs box27686_7_gram926_run0 0 0 1 10 (123059697599744) true = box27686_7_gram926_right := by decide +kernel

private def box27686_7_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram926_left.bind (run row27686Orientation.signs 32 0x4321324043204210321021b882a742a7b297b197b2658193978382739173b79287a1b7814081b5718471973192a08490a980a480b198b1849174b7939783b18381738073b79287a1a0519031503192a08490a980a9409840b398819352739173984353719731903184a0849091749783a073807387a175a1a471a371a271))).map Grid.toRows)
private def box27686_7_gram927_run0 : Option (Grid 12) := box27686_7_gram927_run0Rows.map Grid.ofRows
private theorem box27686_7_gram927_run0_eq : (box27686_7_gram926_left.bind (run row27686Orientation.signs 32 0x4321324043204210321021b882a742a7b297b197b2658193978382739173b79287a1b7814081b5718471973192a08490a980a480b198b1849174b7939783b18381738073b79287a1a0519031503192a08490a980a9409840b398819352739173984353719731903184a0849091749783a073807387a175a1a471a371a271)) = box27686_7_gram927_run0 := by decide +kernel

private def box27686_7_gram927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram927_run0.bind (run row27686Orientation.signs 31 0x4321324043204210321021b882a742a7b297b197b2658193978382739173b79287a1b7814081b5718471973192a08490a980a480b198b1849174b7939783))).map Grid.toRows)
private def box27686_7_gram927_run32 : Option (Grid 12) := box27686_7_gram927_run32Rows.map Grid.ofRows
private theorem box27686_7_gram927_run32_eq : (box27686_7_gram927_run0.bind (run row27686Orientation.signs 31 0x4321324043204210321021b882a742a7b297b197b2658193978382739173b79287a1b7814081b5718471973192a08490a980a480b198b1849174b7939783)) = box27686_7_gram927_run32 := by decide +kernel

private theorem box27686_7_gram927_run : box27686_7_gram926_left.bind (run row27686Orientation.signs 63 0x4321324043204210321021b882a742a7b297b197b2658193978382739173b79287a1b7814081b5718471973192a08490a980a480b198b1849174b7939783b18381738073b79287a1a0519031503192a08490a980a9409840b398819352739173984353719731903184a0849091749783a073807387a175a1a471a371a271) = box27686_7_gram927_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x4321324043204210321021b882a742a7b297b197b2658193978382739173b79287a1b7814081b5718471973192a08490a980a480b198b1849174b7939783b18381738073b79287a1a0519031503192a08490a980a9409840b398819352739173984353719731903184a0849091749783a073807387a175a1a471a371a271 box27686_7_gram927_run0_eq (box27686_7_gram927_run32_eq)

def box27686_7_gram927 : Tree 12 := .close 63 0x4321324043204210321021b882a742a7b297b197b2658193978382739173b79287a1b7814081b5718471973192a08490a980a480b198b1849174b7939783b18381738073b79287a1a0519031503192a08490a980a9409840b398819352739173984353719731903184a0849091749783a073807387a175a1a471a371a271
private theorem box27686_7_gram927_checked : box27686_7_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram926_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram927_run (by decide +kernel)

private def box27686_7_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram926_right.bind (run row27686Orientation.signs 32 0x98b69675867598a387a3a983978386738573a37295718571a2717621a3216321a940213076206320321021a761a56072a271a6216021213032a721a761a5a07387a175a1a371a271))).map Grid.toRows)
private def box27686_7_gram928_run0 : Option (Grid 12) := box27686_7_gram928_run0Rows.map Grid.ofRows
private theorem box27686_7_gram928_run0_eq : (box27686_7_gram926_right.bind (run row27686Orientation.signs 32 0x98b69675867598a387a3a983978386738573a37295718571a2717621a3216321a940213076206320321021a761a56072a271a6216021213032a721a761a5a07387a175a1a371a271)) = box27686_7_gram928_run0 := by decide +kernel

private def box27686_7_gram928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram928_run0.bind (run row27686Orientation.signs 4 0x98b69675867598a3))).map Grid.toRows)
private def box27686_7_gram928_run32 : Option (Grid 12) := box27686_7_gram928_run32Rows.map Grid.ofRows
private theorem box27686_7_gram928_run32_eq : (box27686_7_gram928_run0.bind (run row27686Orientation.signs 4 0x98b69675867598a3)) = box27686_7_gram928_run32 := by decide +kernel

private theorem box27686_7_gram928_run : box27686_7_gram926_right.bind (run row27686Orientation.signs 36 0x98b69675867598a387a3a983978386738573a37295718571a2717621a3216321a940213076206320321021a761a56072a271a6216021213032a721a761a5a07387a175a1a371a271) = box27686_7_gram928_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b69675867598a387a3a983978386738573a37295718571a2717621a3216321a940213076206320321021a761a56072a271a6216021213032a721a761a5a07387a175a1a371a271 box27686_7_gram928_run0_eq (box27686_7_gram928_run32_eq)

def box27686_7_gram928 : Tree 12 := .close 36 0x98b69675867598a387a3a983978386738573a37295718571a2717621a3216321a940213076206320321021a761a56072a271a6216021213032a721a761a5a07387a175a1a371a271
private theorem box27686_7_gram928_checked : box27686_7_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram926_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram928_run (by decide +kernel)

def box27686_7_gram926 : Tree 12 := .split 23 0x819398402130849391439731403184a03270984084a743a732a787a380a3a273a0739143a072a471a37143717031 1 10 (123059697599744) box27686_7_gram927 box27686_7_gram928
private theorem box27686_7_gram926_checked : box27686_7_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram924_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram926_run box27686_7_gram926_left_eq box27686_7_gram926_right_eq box27686_7_gram927_checked box27686_7_gram928_checked

def box27686_7_gram924 : Tree 12 := .split 3 0x4031923043a7 1 7 (-52597472599889) box27686_7_gram925 box27686_7_gram926
private theorem box27686_7_gram924_checked : box27686_7_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram918_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram924_run box27686_7_gram924_left_eq box27686_7_gram924_right_eq box27686_7_gram925_checked box27686_7_gram926_checked

def box27686_7_gram918 : Tree 12 := .split 6 0xa05143a7507375a1a471a371 3 7 (96699644592924) box27686_7_gram919 box27686_7_gram924
private theorem box27686_7_gram918_checked : box27686_7_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram917_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram918_run box27686_7_gram918_left_eq box27686_7_gram918_right_eq box27686_7_gram919_checked box27686_7_gram924_checked

private def box27686_7_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram917_right.bind (run row27686Orientation.signs 6 0x4351705161a5507375a154a1))).map Grid.toRows)
private def box27686_7_gram929_run0 : Option (Grid 12) := box27686_7_gram929_run0Rows.map Grid.ofRows
private theorem box27686_7_gram929_run0_eq : (box27686_7_gram917_right.bind (run row27686Orientation.signs 6 0x4351705161a5507375a154a1)) = box27686_7_gram929_run0 := by decide +kernel

private theorem box27686_7_gram929_run : box27686_7_gram917_right.bind (run row27686Orientation.signs 6 0x4351705161a5507375a154a1) = box27686_7_gram929_run0 :=
  box27686_7_gram929_run0_eq

private def box27686_7_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram929_run0 0 0 3 7 (96699644592924) false).map Grid.toRows)
private def box27686_7_gram929_left : Option (Grid 12) := box27686_7_gram929_leftRows.map Grid.ofRows
private theorem box27686_7_gram929_left_eq : splitChild? row27686Orientation.signs box27686_7_gram929_run0 0 0 3 7 (96699644592924) false = box27686_7_gram929_left := by decide +kernel

private def box27686_7_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram929_run0 0 0 3 7 (96699644592924) true).map Grid.toRows)
private def box27686_7_gram929_right : Option (Grid 12) := box27686_7_gram929_rightRows.map Grid.ofRows
private theorem box27686_7_gram929_right_eq : splitChild? row27686Orientation.signs box27686_7_gram929_run0 0 0 3 7 (96699644592924) true = box27686_7_gram929_right := by decide +kernel

private def box27686_7_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram929_left.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
private def box27686_7_gram930_run0 : Option (Grid 12) := box27686_7_gram930_run0Rows.map Grid.ofRows
private theorem box27686_7_gram930_run0_eq : (box27686_7_gram929_left.bind (run row27686Orientation.signs 1 0x3270)) = box27686_7_gram930_run0 := by decide +kernel

private theorem box27686_7_gram930_run : box27686_7_gram929_left.bind (run row27686Orientation.signs 1 0x3270) = box27686_7_gram930_run0 :=
  box27686_7_gram930_run0_eq

private def box27686_7_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram930_run0 0 0 1 7 (-52597472599889) false).map Grid.toRows)
private def box27686_7_gram930_left : Option (Grid 12) := box27686_7_gram930_leftRows.map Grid.ofRows
private theorem box27686_7_gram930_left_eq : splitChild? row27686Orientation.signs box27686_7_gram930_run0 0 0 1 7 (-52597472599889) false = box27686_7_gram930_left := by decide +kernel

private def box27686_7_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram930_run0 0 0 1 7 (-52597472599889) true).map Grid.toRows)
private def box27686_7_gram930_right : Option (Grid 12) := box27686_7_gram930_rightRows.map Grid.ofRows
private theorem box27686_7_gram930_right_eq : splitChild? row27686Orientation.signs box27686_7_gram930_run0 0 0 1 7 (-52597472599889) true = box27686_7_gram930_right := by decide +kernel

private def box27686_7_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram930_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718671762186b961a5967581939543a671967195717621984061a5217484939143a62184a098409740632043a761a54271a05150314031a6212130a273a37254715371a271973142313270213084a742a732a787a3a2738073a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_7_gram931_run0 : Option (Grid 12) := box27686_7_gram931_run0Rows.map Grid.ofRows
private theorem box27686_7_gram931_run0_eq : (box27686_7_gram930_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718671762186b961a5967581939543a671967195717621984061a5217484939143a62184a098409740632043a761a54271a05150314031a6212130a273a37254715371a271973142313270213084a742a732a787a3a2738073a07275a1a471a37143717031)) = box27686_7_gram931_run0 := by decide +kernel

private def box27686_7_gram931_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram931_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b6637596718671762186b961a5967581939543a671967195717621984061a5217484939143a62184a0))).map Grid.toRows)
private def box27686_7_gram931_run32 : Option (Grid 12) := box27686_7_gram931_run32Rows.map Grid.ofRows
private theorem box27686_7_gram931_run32_eq : (box27686_7_gram931_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b6637596718671762186b961a5967581939543a671967195717621984061a5217484939143a62184a0)) = box27686_7_gram931_run32 := by decide +kernel

private theorem box27686_7_gram931_run : box27686_7_gram930_left.bind (run row27686Orientation.signs 56 0x63b996b8b39898b6637596718671762186b961a5967581939543a671967195717621984061a5217484939143a62184a098409740632043a761a54271a05150314031a6212130a273a37254715371a271973142313270213084a742a732a787a3a2738073a07275a1a471a37143717031) = box27686_7_gram931_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b6637596718671762186b961a5967581939543a671967195717621984061a5217484939143a62184a098409740632043a761a54271a05150314031a6212130a273a37254715371a271973142313270213084a742a732a787a3a2738073a07275a1a471a37143717031 box27686_7_gram931_run0_eq (box27686_7_gram931_run32_eq)

def box27686_7_gram931 : Tree 12 := .close 56 0x63b996b8b39898b6637596718671762186b961a5967581939543a671967195717621984061a5217484939143a62184a098409740632043a761a54271a05150314031a6212130a273a37254715371a271973142313270213084a742a732a787a3a2738073a07275a1a471a37143717031
private theorem box27686_7_gram931_checked : box27686_7_gram931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram930_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram931_run (by decide +kernel)

private def box27686_7_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram930_right.bind (run row27686Orientation.signs 16 0x321021a7a273a372a3212130321021a7a273a3723270213032a7a273a3717031))).map Grid.toRows)
private def box27686_7_gram932_run0 : Option (Grid 12) := box27686_7_gram932_run0Rows.map Grid.ofRows
private theorem box27686_7_gram932_run0_eq : (box27686_7_gram930_right.bind (run row27686Orientation.signs 16 0x321021a7a273a372a3212130321021a7a273a3723270213032a7a273a3717031)) = box27686_7_gram932_run0 := by decide +kernel

private theorem box27686_7_gram932_run : box27686_7_gram930_right.bind (run row27686Orientation.signs 16 0x321021a7a273a372a3212130321021a7a273a3723270213032a7a273a3717031) = box27686_7_gram932_run0 :=
  box27686_7_gram932_run0_eq

def box27686_7_gram932 : Tree 12 := .close 16 0x321021a7a273a372a3212130321021a7a273a3723270213032a7a273a3717031
private theorem box27686_7_gram932_checked : box27686_7_gram932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram930_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram932_run (by decide +kernel)

def box27686_7_gram930 : Tree 12 := .split 1 0x3270 1 7 (-52597472599889) box27686_7_gram931 box27686_7_gram932
private theorem box27686_7_gram930_checked : box27686_7_gram930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram929_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram930_run box27686_7_gram930_left_eq box27686_7_gram930_right_eq box27686_7_gram931_checked box27686_7_gram932_checked

private def box27686_7_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram929_right.bind (run row27686Orientation.signs 10 0xa05142313270213032a7a273a371437170313270))).map Grid.toRows)
private def box27686_7_gram933_run0 : Option (Grid 12) := box27686_7_gram933_run0Rows.map Grid.ofRows
private theorem box27686_7_gram933_run0_eq : (box27686_7_gram929_right.bind (run row27686Orientation.signs 10 0xa05142313270213032a7a273a371437170313270)) = box27686_7_gram933_run0 := by decide +kernel

private theorem box27686_7_gram933_run : box27686_7_gram929_right.bind (run row27686Orientation.signs 10 0xa05142313270213032a7a273a371437170313270) = box27686_7_gram933_run0 :=
  box27686_7_gram933_run0_eq

private def box27686_7_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram933_run0 0 0 1 7 (-52597472599889) false).map Grid.toRows)
private def box27686_7_gram933_left : Option (Grid 12) := box27686_7_gram933_leftRows.map Grid.ofRows
private theorem box27686_7_gram933_left_eq : splitChild? row27686Orientation.signs box27686_7_gram933_run0 0 0 1 7 (-52597472599889) false = box27686_7_gram933_left := by decide +kernel

private def box27686_7_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram933_run0 0 0 1 7 (-52597472599889) true).map Grid.toRows)
private def box27686_7_gram933_right : Option (Grid 12) := box27686_7_gram933_rightRows.map Grid.ofRows
private theorem box27686_7_gram933_right_eq : splitChild? row27686Orientation.signs box27686_7_gram933_run0 0 0 1 7 (-52597472599889) true = box27686_7_gram933_right := by decide +kernel

private def box27686_7_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram933_left.bind (run row27686Orientation.signs 32 0x816281328271876182612130321086b932a796756175217487a382a381939143a3729571a2714271a351762132709840974095402130321043a742a761a52174849376a2a372957154715371a2714271a4517051543150314031a62198a084a03270a940213084a742a732a787a3a0738073914375a1a471a37153714371a2717051973175317031))).map Grid.toRows)
private def box27686_7_gram934_run0 : Option (Grid 12) := box27686_7_gram934_run0Rows.map Grid.ofRows
private theorem box27686_7_gram934_run0_eq : (box27686_7_gram933_left.bind (run row27686Orientation.signs 32 0x816281328271876182612130321086b932a796756175217487a382a381939143a3729571a2714271a351762132709840974095402130321043a742a761a52174849376a2a372957154715371a2714271a4517051543150314031a62198a084a03270a940213084a742a732a787a3a0738073914375a1a471a37153714371a2717051973175317031)) = box27686_7_gram934_run0 := by decide +kernel

private def box27686_7_gram934_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram934_run0.bind (run row27686Orientation.signs 32 0x816281328271876182612130321086b932a796756175217487a382a381939143a3729571a2714271a351762132709840974095402130321043a742a761a52174849376a2a3729571))).map Grid.toRows)
private def box27686_7_gram934_run32 : Option (Grid 12) := box27686_7_gram934_run32Rows.map Grid.ofRows
private theorem box27686_7_gram934_run32_eq : (box27686_7_gram934_run0.bind (run row27686Orientation.signs 32 0x816281328271876182612130321086b932a796756175217487a382a381939143a3729571a2714271a351762132709840974095402130321043a742a761a52174849376a2a3729571)) = box27686_7_gram934_run32 := by decide +kernel

private def box27686_7_gram934_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram934_run32.bind (run row27686Orientation.signs 4 0x8162813282718761))).map Grid.toRows)
private def box27686_7_gram934_run64 : Option (Grid 12) := box27686_7_gram934_run64Rows.map Grid.ofRows
private theorem box27686_7_gram934_run64_eq : (box27686_7_gram934_run32.bind (run row27686Orientation.signs 4 0x8162813282718761)) = box27686_7_gram934_run64 := by decide +kernel

private theorem box27686_7_gram934_run : box27686_7_gram933_left.bind (run row27686Orientation.signs 68 0x816281328271876182612130321086b932a796756175217487a382a381939143a3729571a2714271a351762132709840974095402130321043a742a761a52174849376a2a372957154715371a2714271a4517051543150314031a62198a084a03270a940213084a742a732a787a3a0738073914375a1a471a37153714371a2717051973175317031) = box27686_7_gram934_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x816281328271876182612130321086b932a796756175217487a382a381939143a3729571a2714271a351762132709840974095402130321043a742a761a52174849376a2a372957154715371a2714271a4517051543150314031a62198a084a03270a940213084a742a732a787a3a0738073914375a1a471a37153714371a2717051973175317031 box27686_7_gram934_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x816281328271876182612130321086b932a796756175217487a382a381939143a3729571a2714271a351762132709840974095402130321043a742a761a52174849376a2a3729571 box27686_7_gram934_run32_eq (box27686_7_gram934_run64_eq))

def box27686_7_gram934 : Tree 12 := .close 68 0x816281328271876182612130321086b932a796756175217487a382a381939143a3729571a2714271a351762132709840974095402130321043a742a761a52174849376a2a372957154715371a2714271a4517051543150314031a62198a084a03270a940213084a742a732a787a3a0738073914375a1a471a37153714371a2717051973175317031
private theorem box27686_7_gram934_checked : box27686_7_gram934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram933_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram934_run (by decide +kernel)

private def box27686_7_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram933_right.bind (run row27686Orientation.signs 10 0x724142312130321042a732a721a7a471a371a271))).map Grid.toRows)
private def box27686_7_gram935_run0 : Option (Grid 12) := box27686_7_gram935_run0Rows.map Grid.ofRows
private theorem box27686_7_gram935_run0_eq : (box27686_7_gram933_right.bind (run row27686Orientation.signs 10 0x724142312130321042a732a721a7a471a371a271)) = box27686_7_gram935_run0 := by decide +kernel

private theorem box27686_7_gram935_run : box27686_7_gram933_right.bind (run row27686Orientation.signs 10 0x724142312130321042a732a721a7a471a371a271) = box27686_7_gram935_run0 :=
  box27686_7_gram935_run0_eq

def box27686_7_gram935 : Tree 12 := .close 10 0x724142312130321042a732a721a7a471a371a271
private theorem box27686_7_gram935_checked : box27686_7_gram935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram933_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram935_run (by decide +kernel)

def box27686_7_gram933 : Tree 12 := .split 10 0xa05142313270213032a7a273a371437170313270 1 7 (-52597472599889) box27686_7_gram934 box27686_7_gram935
private theorem box27686_7_gram933_checked : box27686_7_gram933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram929_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram933_run box27686_7_gram933_left_eq box27686_7_gram933_right_eq box27686_7_gram934_checked box27686_7_gram935_checked

def box27686_7_gram929 : Tree 12 := .split 6 0x4351705161a5507375a154a1 3 7 (96699644592924) box27686_7_gram930 box27686_7_gram933
private theorem box27686_7_gram929_checked : box27686_7_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram917_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram929_run box27686_7_gram929_left_eq box27686_7_gram929_right_eq box27686_7_gram930_checked box27686_7_gram933_checked

def box27686_7_gram917 : Tree 12 := .split 3 0x954154717031 1 10 (134803401766387) box27686_7_gram918 box27686_7_gram929
theorem box27686_7_gram917_checked : box27686_7_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram916_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram917_run box27686_7_gram917_left_eq box27686_7_gram917_right_eq box27686_7_gram918_checked box27686_7_gram929_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
