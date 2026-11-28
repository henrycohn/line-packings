module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram738_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_11_gram739_run0 : Option (Grid 12) := box27686_11_gram739_run0Rows.map Grid.ofRows
private theorem box27686_11_gram739_run0_eq : (box27686_11_gram738_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_11_gram739_run0 := by decide +kernel

private theorem box27686_11_gram739_run : box27686_11_gram738_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_11_gram739_run0 :=
  box27686_11_gram739_run0_eq

private def box27686_11_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram739_run0 0 0 1 7 (-31178645585804) false).map Grid.toRows)
private def box27686_11_gram739_left : Option (Grid 12) := box27686_11_gram739_leftRows.map Grid.ofRows
private theorem box27686_11_gram739_left_eq : splitChild? row27686Orientation.signs box27686_11_gram739_run0 0 0 1 7 (-31178645585804) false = box27686_11_gram739_left := by decide +kernel

private def box27686_11_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram739_run0 0 0 1 7 (-31178645585804) true).map Grid.toRows)
private def box27686_11_gram739_right : Option (Grid 12) := box27686_11_gram739_rightRows.map Grid.ofRows
private theorem box27686_11_gram739_right_eq : splitChild? row27686Orientation.signs box27686_11_gram739_run0 0 0 1 7 (-31178645585804) true = box27686_11_gram739_right := by decide +kernel

private def box27686_11_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram739_left.bind (run row27686Orientation.signs 32 0x81939174978387a181939174978387a181939174978387a181939174978387a1819340319840632021739143437184a084903270983084a743a7a0738073a072607287a1a471a37163717031))).map Grid.toRows)
private def box27686_11_gram740_run0 : Option (Grid 12) := box27686_11_gram740_run0Rows.map Grid.ofRows
private theorem box27686_11_gram740_run0_eq : (box27686_11_gram739_left.bind (run row27686Orientation.signs 32 0x81939174978387a181939174978387a181939174978387a181939174978387a1819340319840632021739143437184a084903270983084a743a7a0738073a072607287a1a471a37163717031)) = box27686_11_gram740_run0 := by decide +kernel

private def box27686_11_gram740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram740_run0.bind (run row27686Orientation.signs 6 0x81939174978387a181939174))).map Grid.toRows)
private def box27686_11_gram740_run32 : Option (Grid 12) := box27686_11_gram740_run32Rows.map Grid.ofRows
private theorem box27686_11_gram740_run32_eq : (box27686_11_gram740_run0.bind (run row27686Orientation.signs 6 0x81939174978387a181939174)) = box27686_11_gram740_run32 := by decide +kernel

private theorem box27686_11_gram740_run : box27686_11_gram739_left.bind (run row27686Orientation.signs 38 0x81939174978387a181939174978387a181939174978387a181939174978387a1819340319840632021739143437184a084903270983084a743a7a0738073a072607287a1a471a37163717031) = box27686_11_gram740_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x81939174978387a181939174978387a181939174978387a181939174978387a1819340319840632021739143437184a084903270983084a743a7a0738073a072607287a1a471a37163717031 box27686_11_gram740_run0_eq (box27686_11_gram740_run32_eq)

private def box27686_11_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram740_run32 0 0 1 10 (101108986783525) false).map Grid.toRows)
private def box27686_11_gram740_left : Option (Grid 12) := box27686_11_gram740_leftRows.map Grid.ofRows
private theorem box27686_11_gram740_left_eq : splitChild? row27686Orientation.signs box27686_11_gram740_run32 0 0 1 10 (101108986783525) false = box27686_11_gram740_left := by decide +kernel

private def box27686_11_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram740_run32 0 0 1 10 (101108986783525) true).map Grid.toRows)
private def box27686_11_gram740_right : Option (Grid 12) := box27686_11_gram740_rightRows.map Grid.ofRows
private theorem box27686_11_gram740_right_eq : splitChild? row27686Orientation.signs box27686_11_gram740_run32 0 0 1 10 (101108986783525) true = box27686_11_gram740_right := by decide +kernel

private def box27686_11_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram740_left.bind (run row27686Orientation.signs 32 0xb065b094b4536072b56254a150a1b481a481b281a08170814081534160a9b398b19843a7b597b297b19752b6a68576858265a974917481939783918382738173807387a1b781a481a081957185718471954185419731873190315031849098408640b198b597b297b184917481939783b18391835273817380736453647287a1b7814081957184719541534197318731903192a042a0b7908490b1809840b398b098b184a974917481939783b083917381738073507387a184715471537184909840b3989174a9839783a2738173a0738073984387a175a184a1a471a37184909840))).map Grid.toRows)
private def box27686_11_gram741_run0 : Option (Grid 12) := box27686_11_gram741_run0Rows.map Grid.ofRows
private theorem box27686_11_gram741_run0_eq : (box27686_11_gram740_left.bind (run row27686Orientation.signs 32 0xb065b094b4536072b56254a150a1b481a481b281a08170814081534160a9b398b19843a7b597b297b19752b6a68576858265a974917481939783918382738173807387a1b781a481a081957185718471954185419731873190315031849098408640b198b597b297b184917481939783b18391835273817380736453647287a1b7814081957184719541534197318731903192a042a0b7908490b1809840b398b098b184a974917481939783b083917381738073507387a184715471537184909840b3989174a9839783a2738173a0738073984387a175a184a1a471a37184909840)) = box27686_11_gram741_run0 := by decide +kernel

private def box27686_11_gram741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram741_run0.bind (run row27686Orientation.signs 32 0xb065b094b4536072b56254a150a1b481a481b281a08170814081534160a9b398b19843a7b597b297b19752b6a68576858265a974917481939783918382738173807387a1b781a481a081957185718471954185419731873190315031849098408640b198b597b297b184917481939783b18391835273817380736453647287a1b7814081957184719541534197318731903192a042a0b7908490b1809840b398b098))).map Grid.toRows)
private def box27686_11_gram741_run32 : Option (Grid 12) := box27686_11_gram741_run32Rows.map Grid.ofRows
private theorem box27686_11_gram741_run32_eq : (box27686_11_gram741_run0.bind (run row27686Orientation.signs 32 0xb065b094b4536072b56254a150a1b481a481b281a08170814081534160a9b398b19843a7b597b297b19752b6a68576858265a974917481939783918382738173807387a1b781a481a081957185718471954185419731873190315031849098408640b198b597b297b184917481939783b18391835273817380736453647287a1b7814081957184719541534197318731903192a042a0b7908490b1809840b398b098)) = box27686_11_gram741_run32 := by decide +kernel

private def box27686_11_gram741_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram741_run32.bind (run row27686Orientation.signs 32 0xb065b094b4536072b56254a150a1b481a481b281a08170814081534160a9b398b19843a7b597b297b19752b6a68576858265a974917481939783918382738173807387a1b781a481a081957185718471954185419731873190315031849098408640))).map Grid.toRows)
private def box27686_11_gram741_run64 : Option (Grid 12) := box27686_11_gram741_run64Rows.map Grid.ofRows
private theorem box27686_11_gram741_run64_eq : (box27686_11_gram741_run32.bind (run row27686Orientation.signs 32 0xb065b094b4536072b56254a150a1b481a481b281a08170814081534160a9b398b19843a7b597b297b19752b6a68576858265a974917481939783918382738173807387a1b781a481a081957185718471954185419731873190315031849098408640)) = box27686_11_gram741_run64 := by decide +kernel

private def box27686_11_gram741_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram741_run64.bind (run row27686Orientation.signs 17 0xb065b094b4536072b56254a150a1b481a481b281a08170814081534160a9b398b198))).map Grid.toRows)
private def box27686_11_gram741_run96 : Option (Grid 12) := box27686_11_gram741_run96Rows.map Grid.ofRows
private theorem box27686_11_gram741_run96_eq : (box27686_11_gram741_run64.bind (run row27686Orientation.signs 17 0xb065b094b4536072b56254a150a1b481a481b281a08170814081534160a9b398b198)) = box27686_11_gram741_run96 := by decide +kernel

private theorem box27686_11_gram741_run : box27686_11_gram740_left.bind (run row27686Orientation.signs 113 0xb065b094b4536072b56254a150a1b481a481b281a08170814081534160a9b398b19843a7b597b297b19752b6a68576858265a974917481939783918382738173807387a1b781a481a081957185718471954185419731873190315031849098408640b198b597b297b184917481939783b18391835273817380736453647287a1b7814081957184719541534197318731903192a042a0b7908490b1809840b398b098b184a974917481939783b083917381738073507387a184715471537184909840b3989174a9839783a2738173a0738073984387a175a184a1a471a37184909840) = box27686_11_gram741_run96 :=
  run_from_eq row27686Orientation.signs 32 81 0xb065b094b4536072b56254a150a1b481a481b281a08170814081534160a9b398b19843a7b597b297b19752b6a68576858265a974917481939783918382738173807387a1b781a481a081957185718471954185419731873190315031849098408640b198b597b297b184917481939783b18391835273817380736453647287a1b7814081957184719541534197318731903192a042a0b7908490b1809840b398b098b184a974917481939783b083917381738073507387a184715471537184909840b3989174a9839783a2738173a0738073984387a175a184a1a471a37184909840 box27686_11_gram741_run0_eq (run_from_eq row27686Orientation.signs 32 49 0xb065b094b4536072b56254a150a1b481a481b281a08170814081534160a9b398b19843a7b597b297b19752b6a68576858265a974917481939783918382738173807387a1b781a481a081957185718471954185419731873190315031849098408640b198b597b297b184917481939783b18391835273817380736453647287a1b7814081957184719541534197318731903192a042a0b7908490b1809840b398b098 box27686_11_gram741_run32_eq (run_from_eq row27686Orientation.signs 32 17 0xb065b094b4536072b56254a150a1b481a481b281a08170814081534160a9b398b19843a7b597b297b19752b6a68576858265a974917481939783918382738173807387a1b781a481a081957185718471954185419731873190315031849098408640 box27686_11_gram741_run64_eq (box27686_11_gram741_run96_eq)))

def box27686_11_gram741 : Tree 12 := .close 113 0xb065b094b4536072b56254a150a1b481a481b281a08170814081534160a9b398b19843a7b597b297b19752b6a68576858265a974917481939783918382738173807387a1b781a481a081957185718471954185419731873190315031849098408640b198b597b297b184917481939783b18391835273817380736453647287a1b7814081957184719541534197318731903192a042a0b7908490b1809840b398b098b184a974917481939783b083917381738073507387a184715471537184909840b3989174a9839783a2738173a0738073984387a175a184a1a471a37184909840
private theorem box27686_11_gram741_checked : box27686_11_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram740_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram741_run (by decide +kernel)

private def box27686_11_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram740_right.bind (run row27686Orientation.signs 32 0x819391749783807387a181939174978387a181939174978387a181939174978387a181939174978387a1705150318193914350435471537143a79174978387a175a184a1a471))).map Grid.toRows)
private def box27686_11_gram742_run0 : Option (Grid 12) := box27686_11_gram742_run0Rows.map Grid.ofRows
private theorem box27686_11_gram742_run0_eq : (box27686_11_gram740_right.bind (run row27686Orientation.signs 32 0x819391749783807387a181939174978387a181939174978387a181939174978387a181939174978387a1705150318193914350435471537143a79174978387a175a184a1a471)) = box27686_11_gram742_run0 := by decide +kernel

private def box27686_11_gram742_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram742_run0.bind (run row27686Orientation.signs 3 0x819391749783))).map Grid.toRows)
private def box27686_11_gram742_run32 : Option (Grid 12) := box27686_11_gram742_run32Rows.map Grid.ofRows
private theorem box27686_11_gram742_run32_eq : (box27686_11_gram742_run0.bind (run row27686Orientation.signs 3 0x819391749783)) = box27686_11_gram742_run32 := by decide +kernel

private theorem box27686_11_gram742_run : box27686_11_gram740_right.bind (run row27686Orientation.signs 35 0x819391749783807387a181939174978387a181939174978387a181939174978387a181939174978387a1705150318193914350435471537143a79174978387a175a184a1a471) = box27686_11_gram742_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x819391749783807387a181939174978387a181939174978387a181939174978387a181939174978387a1705150318193914350435471537143a79174978387a175a184a1a471 box27686_11_gram742_run0_eq (box27686_11_gram742_run32_eq)

private def box27686_11_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram742_run32 0 0 3 7 (91930326432614) false).map Grid.toRows)
private def box27686_11_gram742_left : Option (Grid 12) := box27686_11_gram742_leftRows.map Grid.ofRows
private theorem box27686_11_gram742_left_eq : splitChild? row27686Orientation.signs box27686_11_gram742_run32 0 0 3 7 (91930326432614) false = box27686_11_gram742_left := by decide +kernel

private def box27686_11_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram742_run32 0 0 3 7 (91930326432614) true).map Grid.toRows)
private def box27686_11_gram742_right : Option (Grid 12) := box27686_11_gram742_rightRows.map Grid.ofRows
private theorem box27686_11_gram742_right_eq : splitChild? row27686Orientation.signs box27686_11_gram742_run32 0 0 3 7 (91930326432614) true = box27686_11_gram742_right := by decide +kernel

private def box27686_11_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram742_left.bind (run row27686Orientation.signs 32 0x218661a5a6858675617582658573827387a18571762186b996b886a561a58193527391732173a6537692967263528571973192a03270a940984091748493a98397838573a2735273a07380738471a371537143717031))).map Grid.toRows)
private def box27686_11_gram743_run0 : Option (Grid 12) := box27686_11_gram743_run0Rows.map Grid.ofRows
private theorem box27686_11_gram743_run0_eq : (box27686_11_gram742_left.bind (run row27686Orientation.signs 32 0x218661a5a6858675617582658573827387a18571762186b996b886a561a58193527391732173a6537692967263528571973192a03270a940984091748493a98397838573a2735273a07380738471a371537143717031)) = box27686_11_gram743_run0 := by decide +kernel

private def box27686_11_gram743_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram743_run0.bind (run row27686Orientation.signs 11 0x218661a5a6858675617582658573827387a185717621))).map Grid.toRows)
private def box27686_11_gram743_run32 : Option (Grid 12) := box27686_11_gram743_run32Rows.map Grid.ofRows
private theorem box27686_11_gram743_run32_eq : (box27686_11_gram743_run0.bind (run row27686Orientation.signs 11 0x218661a5a6858675617582658573827387a185717621)) = box27686_11_gram743_run32 := by decide +kernel

private theorem box27686_11_gram743_run : box27686_11_gram742_left.bind (run row27686Orientation.signs 43 0x218661a5a6858675617582658573827387a18571762186b996b886a561a58193527391732173a6537692967263528571973192a03270a940984091748493a98397838573a2735273a07380738471a371537143717031) = box27686_11_gram743_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x218661a5a6858675617582658573827387a18571762186b996b886a561a58193527391732173a6537692967263528571973192a03270a940984091748493a98397838573a2735273a07380738471a371537143717031 box27686_11_gram743_run0_eq (box27686_11_gram743_run32_eq)

def box27686_11_gram743 : Tree 12 := .close 43 0x218661a5a6858675617582658573827387a18571762186b996b886a561a58193527391732173a6537692967263528571973192a03270a940984091748493a98397838573a2735273a07380738471a371537143717031
private theorem box27686_11_gram743_checked : box27686_11_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram742_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram743_run (by decide +kernel)

private def box27686_11_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram742_right.bind (run row27686Orientation.signs 32 0x64a06490a68096806480a620861086b960a996b861a5a685867385738073a653769296726472635287a185719731903192a0a9806370a940984086b9917481939783a273527391737692967287a1847197319031403192a042a08490a9803270a940984043a791749783a27391738173a0738073a072607287a18471a371637153717031849032709840))).map Grid.toRows)
private def box27686_11_gram744_run0 : Option (Grid 12) := box27686_11_gram744_run0Rows.map Grid.ofRows
private theorem box27686_11_gram744_run0_eq : (box27686_11_gram742_right.bind (run row27686Orientation.signs 32 0x64a06490a68096806480a620861086b960a996b861a5a685867385738073a653769296726472635287a185719731903192a0a9806370a940984086b9917481939783a273527391737692967287a1847197319031403192a042a08490a9803270a940984043a791749783a27391738173a0738073a072607287a18471a371637153717031849032709840)) = box27686_11_gram744_run0 := by decide +kernel

private def box27686_11_gram744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram744_run0.bind (run row27686Orientation.signs 32 0x64a06490a68096806480a620861086b960a996b861a5a685867385738073a653769296726472635287a185719731903192a0a9806370a940984086b9917481939783a273527391737692))).map Grid.toRows)
private def box27686_11_gram744_run32 : Option (Grid 12) := box27686_11_gram744_run32Rows.map Grid.ofRows
private theorem box27686_11_gram744_run32_eq : (box27686_11_gram744_run0.bind (run row27686Orientation.signs 32 0x64a06490a68096806480a620861086b960a996b861a5a685867385738073a653769296726472635287a185719731903192a0a9806370a940984086b9917481939783a273527391737692)) = box27686_11_gram744_run32 := by decide +kernel

private def box27686_11_gram744_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram744_run32.bind (run row27686Orientation.signs 5 0x64a06490a68096806480))).map Grid.toRows)
private def box27686_11_gram744_run64 : Option (Grid 12) := box27686_11_gram744_run64Rows.map Grid.ofRows
private theorem box27686_11_gram744_run64_eq : (box27686_11_gram744_run32.bind (run row27686Orientation.signs 5 0x64a06490a68096806480)) = box27686_11_gram744_run64 := by decide +kernel

private theorem box27686_11_gram744_run : box27686_11_gram742_right.bind (run row27686Orientation.signs 69 0x64a06490a68096806480a620861086b960a996b861a5a685867385738073a653769296726472635287a185719731903192a0a9806370a940984086b9917481939783a273527391737692967287a1847197319031403192a042a08490a9803270a940984043a791749783a27391738173a0738073a072607287a18471a371637153717031849032709840) = box27686_11_gram744_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x64a06490a68096806480a620861086b960a996b861a5a685867385738073a653769296726472635287a185719731903192a0a9806370a940984086b9917481939783a273527391737692967287a1847197319031403192a042a08490a9803270a940984043a791749783a27391738173a0738073a072607287a18471a371637153717031849032709840 box27686_11_gram744_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x64a06490a68096806480a620861086b960a996b861a5a685867385738073a653769296726472635287a185719731903192a0a9806370a940984086b9917481939783a273527391737692 box27686_11_gram744_run32_eq (box27686_11_gram744_run64_eq))

def box27686_11_gram744 : Tree 12 := .close 69 0x64a06490a68096806480a620861086b960a996b861a5a685867385738073a653769296726472635287a185719731903192a0a9806370a940984086b9917481939783a273527391737692967287a1847197319031403192a042a08490a9803270a940984043a791749783a27391738173a0738073a072607287a18471a371637153717031849032709840
private theorem box27686_11_gram744_checked : box27686_11_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram742_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram744_run (by decide +kernel)

def box27686_11_gram742 : Tree 12 := .split 35 0x819391749783807387a181939174978387a181939174978387a181939174978387a181939174978387a1705150318193914350435471537143a79174978387a175a184a1a471 3 7 (91930326432614) box27686_11_gram743 box27686_11_gram744
private theorem box27686_11_gram742_checked : box27686_11_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram740_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram742_run box27686_11_gram742_left_eq box27686_11_gram742_right_eq box27686_11_gram743_checked box27686_11_gram744_checked

def box27686_11_gram740 : Tree 12 := .split 38 0x81939174978387a181939174978387a181939174978387a181939174978387a1819340319840632021739143437184a084903270983084a743a7a0738073a072607287a1a471a37163717031 1 10 (101108986783525) box27686_11_gram741 box27686_11_gram742
private theorem box27686_11_gram740_checked : box27686_11_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram739_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram740_run box27686_11_gram740_left_eq box27686_11_gram740_right_eq box27686_11_gram741_checked box27686_11_gram742_checked

private def box27686_11_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram739_right.bind (run row27686Orientation.signs 2 0x76517031))).map Grid.toRows)
private def box27686_11_gram745_run0 : Option (Grid 12) := box27686_11_gram745_run0Rows.map Grid.ofRows
private theorem box27686_11_gram745_run0_eq : (box27686_11_gram739_right.bind (run row27686Orientation.signs 2 0x76517031)) = box27686_11_gram745_run0 := by decide +kernel

private theorem box27686_11_gram745_run : box27686_11_gram739_right.bind (run row27686Orientation.signs 2 0x76517031) = box27686_11_gram745_run0 :=
  box27686_11_gram745_run0_eq

private def box27686_11_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram745_run0 0 0 1 10 (101108986783525) false).map Grid.toRows)
private def box27686_11_gram745_left : Option (Grid 12) := box27686_11_gram745_leftRows.map Grid.ofRows
private theorem box27686_11_gram745_left_eq : splitChild? row27686Orientation.signs box27686_11_gram745_run0 0 0 1 10 (101108986783525) false = box27686_11_gram745_left := by decide +kernel

private def box27686_11_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram745_run0 0 0 1 10 (101108986783525) true).map Grid.toRows)
private def box27686_11_gram745_right : Option (Grid 12) := box27686_11_gram745_rightRows.map Grid.ofRows
private theorem box27686_11_gram745_right_eq : splitChild? row27686Orientation.signs box27686_11_gram745_run0 0 0 1 10 (101108986783525) true = box27686_11_gram745_right := by decide +kernel

private def box27686_11_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram745_left.bind (run row27686Orientation.signs 22 0xa97487a197838173807387a1983081738073a07287a154714051a2738173a073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_11_gram746_run0 : Option (Grid 12) := box27686_11_gram746_run0Rows.map Grid.ofRows
private theorem box27686_11_gram746_run0_eq : (box27686_11_gram745_left.bind (run row27686Orientation.signs 22 0xa97487a197838173807387a1983081738073a07287a154714051a2738173a073507387a175a154a1a471a371)) = box27686_11_gram746_run0 := by decide +kernel

private theorem box27686_11_gram746_run : box27686_11_gram745_left.bind (run row27686Orientation.signs 22 0xa97487a197838173807387a1983081738073a07287a154714051a2738173a073507387a175a154a1a471a371) = box27686_11_gram746_run0 :=
  box27686_11_gram746_run0_eq

private def box27686_11_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram746_run0 0 0 3 7 (91930326432614) false).map Grid.toRows)
private def box27686_11_gram746_left : Option (Grid 12) := box27686_11_gram746_leftRows.map Grid.ofRows
private theorem box27686_11_gram746_left_eq : splitChild? row27686Orientation.signs box27686_11_gram746_run0 0 0 3 7 (91930326432614) false = box27686_11_gram746_left := by decide +kernel

private def box27686_11_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram746_run0 0 0 3 7 (91930326432614) true).map Grid.toRows)
private def box27686_11_gram746_right : Option (Grid 12) := box27686_11_gram746_rightRows.map Grid.ofRows
private theorem box27686_11_gram746_right_eq : splitChild? row27686Orientation.signs box27686_11_gram746_run0 0 0 3 7 (91930326432614) true = box27686_11_gram746_right := by decide +kernel

private def box27686_11_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram746_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857387a19671867195417621984061a5978381732173a65376539143635287a184a198a084a084903270632043a7a974978352738173a0738073a0726072a3715371703198a03270))).map Grid.toRows)
private def box27686_11_gram747_run0 : Option (Grid 12) := box27686_11_gram747_run0Rows.map Grid.ofRows
private theorem box27686_11_gram747_run0_eq : (box27686_11_gram746_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857387a19671867195417621984061a5978381732173a65376539143635287a184a198a084a084903270632043a7a974978352738173a0738073a0726072a3715371703198a03270)) = box27686_11_gram747_run0 := by decide +kernel

private def box27686_11_gram747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram747_run0.bind (run row27686Orientation.signs 10 0x86b996b898b6967586759783857387a196718671))).map Grid.toRows)
private def box27686_11_gram747_run32 : Option (Grid 12) := box27686_11_gram747_run32Rows.map Grid.ofRows
private theorem box27686_11_gram747_run32_eq : (box27686_11_gram747_run0.bind (run row27686Orientation.signs 10 0x86b996b898b6967586759783857387a196718671)) = box27686_11_gram747_run32 := by decide +kernel

private theorem box27686_11_gram747_run : box27686_11_gram746_left.bind (run row27686Orientation.signs 42 0x86b996b898b6967586759783857387a19671867195417621984061a5978381732173a65376539143635287a184a198a084a084903270632043a7a974978352738173a0738073a0726072a3715371703198a03270) = box27686_11_gram747_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b6967586759783857387a19671867195417621984061a5978381732173a65376539143635287a184a198a084a084903270632043a7a974978352738173a0738073a0726072a3715371703198a03270 box27686_11_gram747_run0_eq (box27686_11_gram747_run32_eq)

def box27686_11_gram747 : Tree 12 := .close 42 0x86b996b898b6967586759783857387a19671867195417621984061a5978381732173a65376539143635287a184a198a084a084903270632043a7a974978352738173a0738073a0726072a3715371703198a03270
private theorem box27686_11_gram747_checked : box27686_11_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram746_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram747_run (by decide +kernel)

private def box27686_11_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram746_right.bind (run row27686Orientation.signs 32 0x64909680648086b996b898b664a5a6859675867597838573a67186716471954176218490984061a521738073a65376539143635287a184a14051503184a084903270632043a752738173a07350736072a371537170313270))).map Grid.toRows)
private def box27686_11_gram748_run0 : Option (Grid 12) := box27686_11_gram748_run0Rows.map Grid.ofRows
private theorem box27686_11_gram748_run0_eq : (box27686_11_gram746_right.bind (run row27686Orientation.signs 32 0x64909680648086b996b898b664a5a6859675867597838573a67186716471954176218490984061a521738073a65376539143635287a184a14051503184a084903270632043a752738173a07350736072a371537170313270)) = box27686_11_gram748_run0 := by decide +kernel

private def box27686_11_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram748_run0.bind (run row27686Orientation.signs 12 0x64909680648086b996b898b664a5a6859675867597838573))).map Grid.toRows)
private def box27686_11_gram748_run32 : Option (Grid 12) := box27686_11_gram748_run32Rows.map Grid.ofRows
private theorem box27686_11_gram748_run32_eq : (box27686_11_gram748_run0.bind (run row27686Orientation.signs 12 0x64909680648086b996b898b664a5a6859675867597838573)) = box27686_11_gram748_run32 := by decide +kernel

private theorem box27686_11_gram748_run : box27686_11_gram746_right.bind (run row27686Orientation.signs 44 0x64909680648086b996b898b664a5a6859675867597838573a67186716471954176218490984061a521738073a65376539143635287a184a14051503184a084903270632043a752738173a07350736072a371537170313270) = box27686_11_gram748_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x64909680648086b996b898b664a5a6859675867597838573a67186716471954176218490984061a521738073a65376539143635287a184a14051503184a084903270632043a752738173a07350736072a371537170313270 box27686_11_gram748_run0_eq (box27686_11_gram748_run32_eq)

def box27686_11_gram748 : Tree 12 := .close 44 0x64909680648086b996b898b664a5a6859675867597838573a67186716471954176218490984061a521738073a65376539143635287a184a14051503184a084903270632043a752738173a07350736072a371537170313270
private theorem box27686_11_gram748_checked : box27686_11_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram746_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram748_run (by decide +kernel)

def box27686_11_gram746 : Tree 12 := .split 22 0xa97487a197838173807387a1983081738073a07287a154714051a2738173a073507387a175a154a1a471a371 3 7 (91930326432614) box27686_11_gram747 box27686_11_gram748
private theorem box27686_11_gram746_checked : box27686_11_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram745_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram746_run box27686_11_gram746_left_eq box27686_11_gram746_right_eq box27686_11_gram747_checked box27686_11_gram748_checked

private def box27686_11_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram745_right.bind (run row27686Orientation.signs 14 0x84a78173807387a140519541a2738173507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_11_gram749_run0 : Option (Grid 12) := box27686_11_gram749_run0Rows.map Grid.ofRows
private theorem box27686_11_gram749_run0_eq : (box27686_11_gram745_right.bind (run row27686Orientation.signs 14 0x84a78173807387a140519541a2738173507387a175a154a1a471a371)) = box27686_11_gram749_run0 := by decide +kernel

private theorem box27686_11_gram749_run : box27686_11_gram745_right.bind (run row27686Orientation.signs 14 0x84a78173807387a140519541a2738173507387a175a154a1a471a371) = box27686_11_gram749_run0 :=
  box27686_11_gram749_run0_eq

private def box27686_11_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram749_run0 0 0 3 7 (91930326432614) false).map Grid.toRows)
private def box27686_11_gram749_left : Option (Grid 12) := box27686_11_gram749_leftRows.map Grid.ofRows
private theorem box27686_11_gram749_left_eq : splitChild? row27686Orientation.signs box27686_11_gram749_run0 0 0 3 7 (91930326432614) false = box27686_11_gram749_left := by decide +kernel

private def box27686_11_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram749_run0 0 0 3 7 (91930326432614) true).map Grid.toRows)
private def box27686_11_gram749_right : Option (Grid 12) := box27686_11_gram749_rightRows.map Grid.ofRows
private theorem box27686_11_gram749_right_eq : splitChild? row27686Orientation.signs box27686_11_gram749_run0 0 0 3 7 (91930326432614) true = box27686_11_gram749_right := by decide +kernel

private def box27686_11_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram749_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967597539671867195417621984061a597832173a65376539143635287a184a198a084a032a0632043a7a9749783a27352738173a07380739753a072607287a1a3715371703132709840))).map Grid.toRows)
private def box27686_11_gram750_run0 : Option (Grid 12) := box27686_11_gram750_run0Rows.map Grid.ofRows
private theorem box27686_11_gram750_run0_eq : (box27686_11_gram749_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967597539671867195417621984061a597832173a65376539143635287a184a198a084a032a0632043a7a9749783a27352738173a07380739753a072607287a1a3715371703132709840)) = box27686_11_gram750_run0 := by decide +kernel

private def box27686_11_gram750_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram750_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696759753967186719541))).map Grid.toRows)
private def box27686_11_gram750_run32 : Option (Grid 12) := box27686_11_gram750_run32Rows.map Grid.ofRows
private theorem box27686_11_gram750_run32_eq : (box27686_11_gram750_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696759753967186719541)) = box27686_11_gram750_run32 := by decide +kernel

private theorem box27686_11_gram750_run : box27686_11_gram749_left.bind (run row27686Orientation.signs 40 0x86b996b898b6967597539671867195417621984061a597832173a65376539143635287a184a198a084a032a0632043a7a9749783a27352738173a07380739753a072607287a1a3715371703132709840) = box27686_11_gram750_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b6967597539671867195417621984061a597832173a65376539143635287a184a198a084a032a0632043a7a9749783a27352738173a07380739753a072607287a1a3715371703132709840 box27686_11_gram750_run0_eq (box27686_11_gram750_run32_eq)

def box27686_11_gram750 : Tree 12 := .close 40 0x86b996b898b6967597539671867195417621984061a597832173a65376539143635287a184a198a084a032a0632043a7a9749783a27352738173a07380739753a072607287a1a3715371703132709840
private theorem box27686_11_gram750_checked : box27686_11_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram749_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram750_run (by decide +kernel)

private def box27686_11_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram749_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838573762198402130861021a761a5a273a6537653635287a184a140519541503184a03270632032a752738173a073807391436072a3715371437170313270))).map Grid.toRows)
private def box27686_11_gram751_run0 : Option (Grid 12) := box27686_11_gram751_run0Rows.map Grid.ofRows
private theorem box27686_11_gram751_run0_eq : (box27686_11_gram749_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838573762198402130861021a761a5a273a6537653635287a184a140519541503184a03270632032a752738173a073807391436072a3715371437170313270)) = box27686_11_gram751_run0 := by decide +kernel

private def box27686_11_gram751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram751_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696758675))).map Grid.toRows)
private def box27686_11_gram751_run32 : Option (Grid 12) := box27686_11_gram751_run32Rows.map Grid.ofRows
private theorem box27686_11_gram751_run32_eq : (box27686_11_gram751_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696758675)) = box27686_11_gram751_run32 := by decide +kernel

private theorem box27686_11_gram751_run : box27686_11_gram749_right.bind (run row27686Orientation.signs 37 0x86b996b898b69675867597838573762198402130861021a761a5a273a6537653635287a184a140519541503184a03270632032a752738173a073807391436072a3715371437170313270) = box27686_11_gram751_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b69675867597838573762198402130861021a761a5a273a6537653635287a184a140519541503184a03270632032a752738173a073807391436072a3715371437170313270 box27686_11_gram751_run0_eq (box27686_11_gram751_run32_eq)

def box27686_11_gram751 : Tree 12 := .close 37 0x86b996b898b69675867597838573762198402130861021a761a5a273a6537653635287a184a140519541503184a03270632032a752738173a073807391436072a3715371437170313270
private theorem box27686_11_gram751_checked : box27686_11_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram749_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram751_run (by decide +kernel)

def box27686_11_gram749 : Tree 12 := .split 14 0x84a78173807387a140519541a2738173507387a175a154a1a471a371 3 7 (91930326432614) box27686_11_gram750 box27686_11_gram751
private theorem box27686_11_gram749_checked : box27686_11_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram745_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram749_run box27686_11_gram749_left_eq box27686_11_gram749_right_eq box27686_11_gram750_checked box27686_11_gram751_checked

def box27686_11_gram745 : Tree 12 := .split 2 0x76517031 1 10 (101108986783525) box27686_11_gram746 box27686_11_gram749
private theorem box27686_11_gram745_checked : box27686_11_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram739_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram745_run box27686_11_gram745_left_eq box27686_11_gram745_right_eq box27686_11_gram746_checked box27686_11_gram749_checked

def box27686_11_gram739 : Tree 12 := .split 1 0x9230 1 7 (-31178645585804) box27686_11_gram740 box27686_11_gram745
theorem box27686_11_gram739_checked : box27686_11_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram738_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram739_run box27686_11_gram739_left_eq box27686_11_gram739_right_eq box27686_11_gram740_checked box27686_11_gram745_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
