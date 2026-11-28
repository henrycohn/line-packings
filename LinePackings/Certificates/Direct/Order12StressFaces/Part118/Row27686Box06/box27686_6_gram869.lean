module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram868_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_6_gram869_run0 : Option (Grid 12) := box27686_6_gram869_run0Rows.map Grid.ofRows
private theorem box27686_6_gram869_run0_eq : (box27686_6_gram868_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_6_gram869_run0 := by decide +kernel

private theorem box27686_6_gram869_run : box27686_6_gram868_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_6_gram869_run0 :=
  box27686_6_gram869_run0_eq

private def box27686_6_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram869_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram869_left : Option (Grid 12) := box27686_6_gram869_leftRows.map Grid.ofRows
private theorem box27686_6_gram869_left_eq : splitChild? row27686Orientation.signs box27686_6_gram869_run0 0 0 1 10 (134486167441727) false = box27686_6_gram869_left := by decide +kernel

private def box27686_6_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram869_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram869_right : Option (Grid 12) := box27686_6_gram869_rightRows.map Grid.ofRows
private theorem box27686_6_gram869_right_eq : splitChild? row27686Orientation.signs box27686_6_gram869_run0 0 0 1 10 (134486167441727) true = box27686_6_gram869_right := by decide +kernel

private def box27686_6_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram869_left.bind (run row27686Orientation.signs 6 0xa05143a7507375a1a471a371))).map Grid.toRows)
private def box27686_6_gram870_run0 : Option (Grid 12) := box27686_6_gram870_run0Rows.map Grid.ofRows
private theorem box27686_6_gram870_run0_eq : (box27686_6_gram869_left.bind (run row27686Orientation.signs 6 0xa05143a7507375a1a471a371)) = box27686_6_gram870_run0 := by decide +kernel

private theorem box27686_6_gram870_run : box27686_6_gram869_left.bind (run row27686Orientation.signs 6 0xa05143a7507375a1a471a371) = box27686_6_gram870_run0 :=
  box27686_6_gram870_run0_eq

private def box27686_6_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram870_run0 0 0 3 7 (96392489010586) false).map Grid.toRows)
private def box27686_6_gram870_left : Option (Grid 12) := box27686_6_gram870_leftRows.map Grid.ofRows
private theorem box27686_6_gram870_left_eq : splitChild? row27686Orientation.signs box27686_6_gram870_run0 0 0 3 7 (96392489010586) false = box27686_6_gram870_left := by decide +kernel

private def box27686_6_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram870_run0 0 0 3 7 (96392489010586) true).map Grid.toRows)
private def box27686_6_gram870_right : Option (Grid 12) := box27686_6_gram870_rightRows.map Grid.ofRows
private theorem box27686_6_gram870_right_eq : splitChild? row27686Orientation.signs box27686_6_gram870_run0 0 0 3 7 (96392489010586) true = box27686_6_gram870_right := by decide +kernel

private def box27686_6_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram870_left.bind (run row27686Orientation.signs 3 0x403192304371))).map Grid.toRows)
private def box27686_6_gram871_run0 : Option (Grid 12) := box27686_6_gram871_run0Rows.map Grid.ofRows
private theorem box27686_6_gram871_run0_eq : (box27686_6_gram870_left.bind (run row27686Orientation.signs 3 0x403192304371)) = box27686_6_gram871_run0 := by decide +kernel

private theorem box27686_6_gram871_run : box27686_6_gram870_left.bind (run row27686Orientation.signs 3 0x403192304371) = box27686_6_gram871_run0 :=
  box27686_6_gram871_run0_eq

private def box27686_6_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram871_run0 0 0 1 7 (-52125635842168) false).map Grid.toRows)
private def box27686_6_gram871_left : Option (Grid 12) := box27686_6_gram871_leftRows.map Grid.ofRows
private theorem box27686_6_gram871_left_eq : splitChild? row27686Orientation.signs box27686_6_gram871_run0 0 0 1 7 (-52125635842168) false = box27686_6_gram871_left := by decide +kernel

private def box27686_6_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram871_run0 0 0 1 7 (-52125635842168) true).map Grid.toRows)
private def box27686_6_gram871_right : Option (Grid 12) := box27686_6_gram871_rightRows.map Grid.ofRows
private theorem box27686_6_gram871_right_eq : splitChild? row27686Orientation.signs box27686_6_gram871_run0 0 0 1 7 (-52125635842168) true = box27686_6_gram871_right := by decide +kernel

private def box27686_6_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram871_left.bind (run row27686Orientation.signs 32 0xb1626152b28182712180b19882a752b6b265b184917481939783b573b27382739173807387a1b781874184909840b398b19884a7b1849174b79381939783b1839173807387a190318490a4809840b3989174819397839173807387a1874184a098409174819397838073984387a184a08493819352738073403198a03270a940983087a380a3a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_6_gram872_run0 : Option (Grid 12) := box27686_6_gram872_run0Rows.map Grid.ofRows
private theorem box27686_6_gram872_run0_eq : (box27686_6_gram871_left.bind (run row27686Orientation.signs 32 0xb1626152b28182712180b19882a752b6b265b184917481939783b573b27382739173807387a1b781874184909840b398b19884a7b1849174b79381939783b1839173807387a190318490a4809840b3989174819397839173807387a1874184a098409174819397838073984387a184a08493819352738073403198a03270a940983087a380a3a073914375a1a471a37143717031)) = box27686_6_gram872_run0 := by decide +kernel

private def box27686_6_gram872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram872_run0.bind (run row27686Orientation.signs 32 0xb1626152b28182712180b19882a752b6b265b184917481939783b573b27382739173807387a1b781874184909840b398b19884a7b1849174b79381939783b1839173807387a190318490a4809840b39891748193))).map Grid.toRows)
private def box27686_6_gram872_run32 : Option (Grid 12) := box27686_6_gram872_run32Rows.map Grid.ofRows
private theorem box27686_6_gram872_run32_eq : (box27686_6_gram872_run0.bind (run row27686Orientation.signs 32 0xb1626152b28182712180b19882a752b6b265b184917481939783b573b27382739173807387a1b781874184909840b398b19884a7b1849174b79381939783b1839173807387a190318490a4809840b39891748193)) = box27686_6_gram872_run32 := by decide +kernel

private def box27686_6_gram872_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram872_run32.bind (run row27686Orientation.signs 10 0xb1626152b28182712180b19882a752b6b265b184))).map Grid.toRows)
private def box27686_6_gram872_run64 : Option (Grid 12) := box27686_6_gram872_run64Rows.map Grid.ofRows
private theorem box27686_6_gram872_run64_eq : (box27686_6_gram872_run32.bind (run row27686Orientation.signs 10 0xb1626152b28182712180b19882a752b6b265b184)) = box27686_6_gram872_run64 := by decide +kernel

private theorem box27686_6_gram872_run : box27686_6_gram871_left.bind (run row27686Orientation.signs 74 0xb1626152b28182712180b19882a752b6b265b184917481939783b573b27382739173807387a1b781874184909840b398b19884a7b1849174b79381939783b1839173807387a190318490a4809840b3989174819397839173807387a1874184a098409174819397838073984387a184a08493819352738073403198a03270a940983087a380a3a073914375a1a471a37143717031) = box27686_6_gram872_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0xb1626152b28182712180b19882a752b6b265b184917481939783b573b27382739173807387a1b781874184909840b398b19884a7b1849174b79381939783b1839173807387a190318490a4809840b3989174819397839173807387a1874184a098409174819397838073984387a184a08493819352738073403198a03270a940983087a380a3a073914375a1a471a37143717031 box27686_6_gram872_run0_eq (run_from_eq row27686Orientation.signs 32 10 0xb1626152b28182712180b19882a752b6b265b184917481939783b573b27382739173807387a1b781874184909840b398b19884a7b1849174b79381939783b1839173807387a190318490a4809840b39891748193 box27686_6_gram872_run32_eq (box27686_6_gram872_run64_eq))

def box27686_6_gram872 : Tree 12 := .close 74 0xb1626152b28182712180b19882a752b6b265b184917481939783b573b27382739173807387a1b781874184909840b398b19884a7b1849174b79381939783b1839173807387a190318490a4809840b3989174819397839173807387a1874184a098409174819397838073984387a184a08493819352738073403198a03270a940983087a380a3a073914375a1a471a37143717031
private theorem box27686_6_gram872_checked : box27686_6_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram871_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram872_run (by decide +kernel)

private def box27686_6_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram871_right.bind (run row27686Orientation.signs 25 0xb183b39898408471807387a184a08493819398a0a94021738073914395414031327043a787a3a073a072a471a37143717031))).map Grid.toRows)
private def box27686_6_gram873_run0 : Option (Grid 12) := box27686_6_gram873_run0Rows.map Grid.ofRows
private theorem box27686_6_gram873_run0_eq : (box27686_6_gram871_right.bind (run row27686Orientation.signs 25 0xb183b39898408471807387a184a08493819398a0a94021738073914395414031327043a787a3a073a072a471a37143717031)) = box27686_6_gram873_run0 := by decide +kernel

private theorem box27686_6_gram873_run : box27686_6_gram871_right.bind (run row27686Orientation.signs 25 0xb183b39898408471807387a184a08493819398a0a94021738073914395414031327043a787a3a073a072a471a37143717031) = box27686_6_gram873_run0 :=
  box27686_6_gram873_run0_eq

private def box27686_6_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram873_run0 0 0 1 10 (122720377213218) false).map Grid.toRows)
private def box27686_6_gram873_left : Option (Grid 12) := box27686_6_gram873_leftRows.map Grid.ofRows
private theorem box27686_6_gram873_left_eq : splitChild? row27686Orientation.signs box27686_6_gram873_run0 0 0 1 10 (122720377213218) false = box27686_6_gram873_left := by decide +kernel

private def box27686_6_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram873_run0 0 0 1 10 (122720377213218) true).map Grid.toRows)
private def box27686_6_gram873_right : Option (Grid 12) := box27686_6_gram873_rightRows.map Grid.ofRows
private theorem box27686_6_gram873_right_eq : splitChild? row27686Orientation.signs box27686_6_gram873_run0 0 0 1 10 (122720377213218) true = box27686_6_gram873_right := by decide +kernel

private def box27686_6_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram873_left.bind (run row27686Orientation.signs 32 0x43214280321082b992b821b884a782a742a7b297b197b785b26597838573827381738073b79287a185a1a48185718471874192a08490b597b2978193957352739173b792b78195715371874197319031403192a08490a980984043a7b1849174b7939783a273a073807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_6_gram874_run0 : Option (Grid 12) := box27686_6_gram874_run0Rows.map Grid.ofRows
private theorem box27686_6_gram874_run0_eq : (box27686_6_gram873_left.bind (run row27686Orientation.signs 32 0x43214280321082b992b821b884a782a742a7b297b197b785b26597838573827381738073b79287a185a1a48185718471874192a08490b597b2978193957352739173b792b78195715371874197319031403192a08490a980984043a7b1849174b7939783a273a073807387a175a184a1a471a371)) = box27686_6_gram874_run0 := by decide +kernel

private def box27686_6_gram874_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram874_run0.bind (run row27686Orientation.signs 26 0x43214280321082b992b821b884a782a742a7b297b197b785b26597838573827381738073b79287a185a1a48185718471874192a0))).map Grid.toRows)
private def box27686_6_gram874_run32 : Option (Grid 12) := box27686_6_gram874_run32Rows.map Grid.ofRows
private theorem box27686_6_gram874_run32_eq : (box27686_6_gram874_run0.bind (run row27686Orientation.signs 26 0x43214280321082b992b821b884a782a742a7b297b197b785b26597838573827381738073b79287a185a1a48185718471874192a0)) = box27686_6_gram874_run32 := by decide +kernel

private theorem box27686_6_gram874_run : box27686_6_gram873_left.bind (run row27686Orientation.signs 58 0x43214280321082b992b821b884a782a742a7b297b197b785b26597838573827381738073b79287a185a1a48185718471874192a08490b597b2978193957352739173b792b78195715371874197319031403192a08490a980984043a7b1849174b7939783a273a073807387a175a184a1a471a371) = box27686_6_gram874_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x43214280321082b992b821b884a782a742a7b297b197b785b26597838573827381738073b79287a185a1a48185718471874192a08490b597b2978193957352739173b792b78195715371874197319031403192a08490a980984043a7b1849174b7939783a273a073807387a175a184a1a471a371 box27686_6_gram874_run0_eq (box27686_6_gram874_run32_eq)

def box27686_6_gram874 : Tree 12 := .close 58 0x43214280321082b992b821b884a782a742a7b297b197b785b26597838573827381738073b79287a185a1a48185718471874192a08490b597b2978193957352739173b792b78195715371874197319031403192a08490a980984043a7b1849174b7939783a273a073807387a175a184a1a471a371
private theorem box27686_6_gram874_checked : box27686_6_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram873_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram874_run (by decide +kernel)

private def box27686_6_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram873_right.bind (run row27686Orientation.signs 32 0x409898b696758675967185718621762161a5a653769263529571917497838273637287a1819376929672973184a092a0a9809783a0515031a273527391435371213043a732a775a1a471a371))).map Grid.toRows)
private def box27686_6_gram875_run0 : Option (Grid 12) := box27686_6_gram875_run0Rows.map Grid.ofRows
private theorem box27686_6_gram875_run0_eq : (box27686_6_gram873_right.bind (run row27686Orientation.signs 32 0x409898b696758675967185718621762161a5a653769263529571917497838273637287a1819376929672973184a092a0a9809783a0515031a273527391435371213043a732a775a1a471a371)) = box27686_6_gram875_run0 := by decide +kernel

private def box27686_6_gram875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram875_run0.bind (run row27686Orientation.signs 6 0x409898b69675867596718571))).map Grid.toRows)
private def box27686_6_gram875_run32 : Option (Grid 12) := box27686_6_gram875_run32Rows.map Grid.ofRows
private theorem box27686_6_gram875_run32_eq : (box27686_6_gram875_run0.bind (run row27686Orientation.signs 6 0x409898b69675867596718571)) = box27686_6_gram875_run32 := by decide +kernel

private theorem box27686_6_gram875_run : box27686_6_gram873_right.bind (run row27686Orientation.signs 38 0x409898b696758675967185718621762161a5a653769263529571917497838273637287a1819376929672973184a092a0a9809783a0515031a273527391435371213043a732a775a1a471a371) = box27686_6_gram875_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x409898b696758675967185718621762161a5a653769263529571917497838273637287a1819376929672973184a092a0a9809783a0515031a273527391435371213043a732a775a1a471a371 box27686_6_gram875_run0_eq (box27686_6_gram875_run32_eq)

def box27686_6_gram875 : Tree 12 := .close 38 0x409898b696758675967185718621762161a5a653769263529571917497838273637287a1819376929672973184a092a0a9809783a0515031a273527391435371213043a732a775a1a471a371
private theorem box27686_6_gram875_checked : box27686_6_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram873_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram875_run (by decide +kernel)

def box27686_6_gram873 : Tree 12 := .split 25 0xb183b39898408471807387a184a08493819398a0a94021738073914395414031327043a787a3a073a072a471a37143717031 1 10 (122720377213218) box27686_6_gram874 box27686_6_gram875
private theorem box27686_6_gram873_checked : box27686_6_gram873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram871_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram873_run box27686_6_gram873_left_eq box27686_6_gram873_right_eq box27686_6_gram874_checked box27686_6_gram875_checked

def box27686_6_gram871 : Tree 12 := .split 3 0x403192304371 1 7 (-52125635842168) box27686_6_gram872 box27686_6_gram873
private theorem box27686_6_gram871_checked : box27686_6_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram870_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram871_run box27686_6_gram871_left_eq box27686_6_gram871_right_eq box27686_6_gram872_checked box27686_6_gram873_checked

private def box27686_6_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram870_right.bind (run row27686Orientation.signs 3 0x4031923043a7))).map Grid.toRows)
private def box27686_6_gram876_run0 : Option (Grid 12) := box27686_6_gram876_run0Rows.map Grid.ofRows
private theorem box27686_6_gram876_run0_eq : (box27686_6_gram870_right.bind (run row27686Orientation.signs 3 0x4031923043a7)) = box27686_6_gram876_run0 := by decide +kernel

private theorem box27686_6_gram876_run : box27686_6_gram870_right.bind (run row27686Orientation.signs 3 0x4031923043a7) = box27686_6_gram876_run0 :=
  box27686_6_gram876_run0_eq

private def box27686_6_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram876_run0 0 0 1 7 (-52125635842168) false).map Grid.toRows)
private def box27686_6_gram876_left : Option (Grid 12) := box27686_6_gram876_leftRows.map Grid.ofRows
private theorem box27686_6_gram876_left_eq : splitChild? row27686Orientation.signs box27686_6_gram876_run0 0 0 1 7 (-52125635842168) false = box27686_6_gram876_left := by decide +kernel

private def box27686_6_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram876_run0 0 0 1 7 (-52125635842168) true).map Grid.toRows)
private def box27686_6_gram876_right : Option (Grid 12) := box27686_6_gram876_rightRows.map Grid.ofRows
private theorem box27686_6_gram876_right_eq : splitChild? row27686Orientation.signs box27686_6_gram876_run0 0 0 1 7 (-52125635842168) true = box27686_6_gram876_right := by decide +kernel

private def box27686_6_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram876_left.bind (run row27686Orientation.signs 32 0xb265b273b753b562b781b281827187312180b398b19882a7b597b19752b6b2a38193b5739173b753ba81b7819571a2718741973184a0849021809840b398b19882a7b1849174b7939783b1838273807387a187419840b3988193917384a08490984091749783807387a184a0327084938193a2735273807353717051403198a03270a94087a3a0738073914375a1a471a3714371327175317031))).map Grid.toRows)
private def box27686_6_gram877_run0 : Option (Grid 12) := box27686_6_gram877_run0Rows.map Grid.ofRows
private theorem box27686_6_gram877_run0_eq : (box27686_6_gram876_left.bind (run row27686Orientation.signs 32 0xb265b273b753b562b781b281827187312180b398b19882a7b597b19752b6b2a38193b5739173b753ba81b7819571a2718741973184a0849021809840b398b19882a7b1849174b7939783b1838273807387a187419840b3988193917384a08490984091749783807387a184a0327084938193a2735273807353717051403198a03270a94087a3a0738073914375a1a471a3714371327175317031)) = box27686_6_gram877_run0 := by decide +kernel

private def box27686_6_gram877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram877_run0.bind (run row27686Orientation.signs 32 0xb265b273b753b562b781b281827187312180b398b19882a7b597b19752b6b2a38193b5739173b753ba81b7819571a2718741973184a0849021809840b398b19882a7b1849174b7939783b1838273807387a187419840b3988193))).map Grid.toRows)
private def box27686_6_gram877_run32 : Option (Grid 12) := box27686_6_gram877_run32Rows.map Grid.ofRows
private theorem box27686_6_gram877_run32_eq : (box27686_6_gram877_run0.bind (run row27686Orientation.signs 32 0xb265b273b753b562b781b281827187312180b398b19882a7b597b19752b6b2a38193b5739173b753ba81b7819571a2718741973184a0849021809840b398b19882a7b1849174b7939783b1838273807387a187419840b3988193)) = box27686_6_gram877_run32 := by decide +kernel

private def box27686_6_gram877_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram877_run32.bind (run row27686Orientation.signs 13 0xb265b273b753b562b781b281827187312180b398b19882a7b597))).map Grid.toRows)
private def box27686_6_gram877_run64 : Option (Grid 12) := box27686_6_gram877_run64Rows.map Grid.ofRows
private theorem box27686_6_gram877_run64_eq : (box27686_6_gram877_run32.bind (run row27686Orientation.signs 13 0xb265b273b753b562b781b281827187312180b398b19882a7b597)) = box27686_6_gram877_run64 := by decide +kernel

private theorem box27686_6_gram877_run : box27686_6_gram876_left.bind (run row27686Orientation.signs 77 0xb265b273b753b562b781b281827187312180b398b19882a7b597b19752b6b2a38193b5739173b753ba81b7819571a2718741973184a0849021809840b398b19882a7b1849174b7939783b1838273807387a187419840b3988193917384a08490984091749783807387a184a0327084938193a2735273807353717051403198a03270a94087a3a0738073914375a1a471a3714371327175317031) = box27686_6_gram877_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0xb265b273b753b562b781b281827187312180b398b19882a7b597b19752b6b2a38193b5739173b753ba81b7819571a2718741973184a0849021809840b398b19882a7b1849174b7939783b1838273807387a187419840b3988193917384a08490984091749783807387a184a0327084938193a2735273807353717051403198a03270a94087a3a0738073914375a1a471a3714371327175317031 box27686_6_gram877_run0_eq (run_from_eq row27686Orientation.signs 32 13 0xb265b273b753b562b781b281827187312180b398b19882a7b597b19752b6b2a38193b5739173b753ba81b7819571a2718741973184a0849021809840b398b19882a7b1849174b7939783b1838273807387a187419840b3988193 box27686_6_gram877_run32_eq (box27686_6_gram877_run64_eq))

def box27686_6_gram877 : Tree 12 := .close 77 0xb265b273b753b562b781b281827187312180b398b19882a7b597b19752b6b2a38193b5739173b753ba81b7819571a2718741973184a0849021809840b398b19882a7b1849174b7939783b1838273807387a187419840b3988193917384a08490984091749783807387a184a0327084938193a2735273807353717051403198a03270a94087a3a0738073914375a1a471a3714371327175317031
private theorem box27686_6_gram877_checked : box27686_6_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram876_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram877_run (by decide +kernel)

private def box27686_6_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram876_right.bind (run row27686Orientation.signs 19 0x8193974198a0a9402130807391434031327043a732a787a3a273a0736072a471a37143717031))).map Grid.toRows)
private def box27686_6_gram878_run0 : Option (Grid 12) := box27686_6_gram878_run0Rows.map Grid.ofRows
private theorem box27686_6_gram878_run0_eq : (box27686_6_gram876_right.bind (run row27686Orientation.signs 19 0x8193974198a0a9402130807391434031327043a732a787a3a273a0736072a471a37143717031)) = box27686_6_gram878_run0 := by decide +kernel

private theorem box27686_6_gram878_run : box27686_6_gram876_right.bind (run row27686Orientation.signs 19 0x8193974198a0a9402130807391434031327043a732a787a3a273a0736072a471a37143717031) = box27686_6_gram878_run0 :=
  box27686_6_gram878_run0_eq

private def box27686_6_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram878_run0 0 0 1 10 (122720377213218) false).map Grid.toRows)
private def box27686_6_gram878_left : Option (Grid 12) := box27686_6_gram878_leftRows.map Grid.ofRows
private theorem box27686_6_gram878_left_eq : splitChild? row27686Orientation.signs box27686_6_gram878_run0 0 0 1 10 (122720377213218) false = box27686_6_gram878_left := by decide +kernel

private def box27686_6_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram878_run0 0 0 1 10 (122720377213218) true).map Grid.toRows)
private def box27686_6_gram878_right : Option (Grid 12) := box27686_6_gram878_rightRows.map Grid.ofRows
private theorem box27686_6_gram878_right_eq : splitChild? row27686Orientation.signs box27686_6_gram878_run0 0 0 1 10 (122720377213218) true = box27686_6_gram878_right := by decide +kernel

private def box27686_6_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram878_left.bind (run row27686Orientation.signs 32 0x60546482648086b984a782a742a782738073967287a154a1a481873192a08490a980984081937692647242719731903184a092a042a08490a98091749783a073807387a184a1a471a371a271a051))).map Grid.toRows)
private def box27686_6_gram879_run0 : Option (Grid 12) := box27686_6_gram879_run0Rows.map Grid.ofRows
private theorem box27686_6_gram879_run0_eq : (box27686_6_gram878_left.bind (run row27686Orientation.signs 32 0x60546482648086b984a782a742a782738073967287a154a1a481873192a08490a980984081937692647242719731903184a092a042a08490a98091749783a073807387a184a1a471a371a271a051)) = box27686_6_gram879_run0 := by decide +kernel

private def box27686_6_gram879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram879_run0.bind (run row27686Orientation.signs 7 0x60546482648086b984a782a742a7))).map Grid.toRows)
private def box27686_6_gram879_run32 : Option (Grid 12) := box27686_6_gram879_run32Rows.map Grid.ofRows
private theorem box27686_6_gram879_run32_eq : (box27686_6_gram879_run0.bind (run row27686Orientation.signs 7 0x60546482648086b984a782a742a7)) = box27686_6_gram879_run32 := by decide +kernel

private theorem box27686_6_gram879_run : box27686_6_gram878_left.bind (run row27686Orientation.signs 39 0x60546482648086b984a782a742a782738073967287a154a1a481873192a08490a980984081937692647242719731903184a092a042a08490a98091749783a073807387a184a1a471a371a271a051) = box27686_6_gram879_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x60546482648086b984a782a742a782738073967287a154a1a481873192a08490a980984081937692647242719731903184a092a042a08490a98091749783a073807387a184a1a471a371a271a051 box27686_6_gram879_run0_eq (box27686_6_gram879_run32_eq)

def box27686_6_gram879 : Tree 12 := .close 39 0x60546482648086b984a782a742a782738073967287a154a1a481873192a08490a980984081937692647242719731903184a092a042a08490a98091749783a073807387a184a1a471a371a271a051
private theorem box27686_6_gram879_checked : box27686_6_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram878_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram879_run (by decide +kernel)

private def box27686_6_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram878_right.bind (run row27686Orientation.signs 32 0x98b6967586759571857176219840213076208610321021a761a584939143a271a621602184a0213043a732a721a761a59783a073807387a175a1a471a371a271a051))).map Grid.toRows)
private def box27686_6_gram880_run0 : Option (Grid 12) := box27686_6_gram880_run0Rows.map Grid.ofRows
private theorem box27686_6_gram880_run0_eq : (box27686_6_gram878_right.bind (run row27686Orientation.signs 32 0x98b6967586759571857176219840213076208610321021a761a584939143a271a621602184a0213043a732a721a761a59783a073807387a175a1a471a371a271a051)) = box27686_6_gram880_run0 := by decide +kernel

private def box27686_6_gram880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram880_run0.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_6_gram880_run32 : Option (Grid 12) := box27686_6_gram880_run32Rows.map Grid.ofRows
private theorem box27686_6_gram880_run32_eq : (box27686_6_gram880_run0.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_6_gram880_run32 := by decide +kernel

private theorem box27686_6_gram880_run : box27686_6_gram878_right.bind (run row27686Orientation.signs 33 0x98b6967586759571857176219840213076208610321021a761a584939143a271a621602184a0213043a732a721a761a59783a073807387a175a1a471a371a271a051) = box27686_6_gram880_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98b6967586759571857176219840213076208610321021a761a584939143a271a621602184a0213043a732a721a761a59783a073807387a175a1a471a371a271a051 box27686_6_gram880_run0_eq (box27686_6_gram880_run32_eq)

def box27686_6_gram880 : Tree 12 := .close 33 0x98b6967586759571857176219840213076208610321021a761a584939143a271a621602184a0213043a732a721a761a59783a073807387a175a1a471a371a271a051
private theorem box27686_6_gram880_checked : box27686_6_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram878_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram880_run (by decide +kernel)

def box27686_6_gram878 : Tree 12 := .split 19 0x8193974198a0a9402130807391434031327043a732a787a3a273a0736072a471a37143717031 1 10 (122720377213218) box27686_6_gram879 box27686_6_gram880
private theorem box27686_6_gram878_checked : box27686_6_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram876_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram878_run box27686_6_gram878_left_eq box27686_6_gram878_right_eq box27686_6_gram879_checked box27686_6_gram880_checked

def box27686_6_gram876 : Tree 12 := .split 3 0x4031923043a7 1 7 (-52125635842168) box27686_6_gram877 box27686_6_gram878
private theorem box27686_6_gram876_checked : box27686_6_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram870_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram876_run box27686_6_gram876_left_eq box27686_6_gram876_right_eq box27686_6_gram877_checked box27686_6_gram878_checked

def box27686_6_gram870 : Tree 12 := .split 6 0xa05143a7507375a1a471a371 3 7 (96392489010586) box27686_6_gram871 box27686_6_gram876
private theorem box27686_6_gram870_checked : box27686_6_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram869_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram870_run box27686_6_gram870_left_eq box27686_6_gram870_right_eq box27686_6_gram871_checked box27686_6_gram876_checked

private def box27686_6_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram869_right.bind (run row27686Orientation.signs 7 0x705143a761a5507375a1a471a371))).map Grid.toRows)
private def box27686_6_gram881_run0 : Option (Grid 12) := box27686_6_gram881_run0Rows.map Grid.ofRows
private theorem box27686_6_gram881_run0_eq : (box27686_6_gram869_right.bind (run row27686Orientation.signs 7 0x705143a761a5507375a1a471a371)) = box27686_6_gram881_run0 := by decide +kernel

private theorem box27686_6_gram881_run : box27686_6_gram869_right.bind (run row27686Orientation.signs 7 0x705143a761a5507375a1a471a371) = box27686_6_gram881_run0 :=
  box27686_6_gram881_run0_eq

private def box27686_6_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram881_run0 0 0 3 7 (96392489010586) false).map Grid.toRows)
private def box27686_6_gram881_left : Option (Grid 12) := box27686_6_gram881_leftRows.map Grid.ofRows
private theorem box27686_6_gram881_left_eq : splitChild? row27686Orientation.signs box27686_6_gram881_run0 0 0 3 7 (96392489010586) false = box27686_6_gram881_left := by decide +kernel

private def box27686_6_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram881_run0 0 0 3 7 (96392489010586) true).map Grid.toRows)
private def box27686_6_gram881_right : Option (Grid 12) := box27686_6_gram881_rightRows.map Grid.ofRows
private theorem box27686_6_gram881_right_eq : splitChild? row27686Orientation.signs box27686_6_gram881_run0 0 0 3 7 (96392489010586) true = box27686_6_gram881_right := by decide +kernel

private def box27686_6_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram881_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031))).map Grid.toRows)
private def box27686_6_gram882_run0 : Option (Grid 12) := box27686_6_gram882_run0Rows.map Grid.ofRows
private theorem box27686_6_gram882_run0_eq : (box27686_6_gram881_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031)) = box27686_6_gram882_run0 := by decide +kernel

private theorem box27686_6_gram882_run : box27686_6_gram881_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031) = box27686_6_gram882_run0 :=
  box27686_6_gram882_run0_eq

private def box27686_6_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram882_run0 0 0 1 7 (-52125635842168) false).map Grid.toRows)
private def box27686_6_gram882_left : Option (Grid 12) := box27686_6_gram882_leftRows.map Grid.ofRows
private theorem box27686_6_gram882_left_eq : splitChild? row27686Orientation.signs box27686_6_gram882_run0 0 0 1 7 (-52125635842168) false = box27686_6_gram882_left := by decide +kernel

private def box27686_6_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram882_run0 0 0 1 7 (-52125635842168) true).map Grid.toRows)
private def box27686_6_gram882_right : Option (Grid 12) := box27686_6_gram882_rightRows.map Grid.ofRows
private theorem box27686_6_gram882_right_eq : splitChild? row27686Orientation.signs box27686_6_gram882_run0 0 0 1 7 (-52125635842168) true = box27686_6_gram882_right := by decide +kernel

private def box27686_6_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram882_left.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a07380a2a38296718671876182617621974086b961a58193a2739143a372a6719671403176219840974043a761a5a62184a061a5a2739143a3724031a621213043a78493a2738273a073a372a271973132709840213084a732a787a3a2738073a072a471a37143717031))).map Grid.toRows)
private def box27686_6_gram883_run0 : Option (Grid 12) := box27686_6_gram883_run0Rows.map Grid.ofRows
private theorem box27686_6_gram883_run0_eq : (box27686_6_gram882_left.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a07380a2a38296718671876182617621974086b961a58193a2739143a372a6719671403176219840974043a761a5a62184a061a5a2739143a3724031a621213043a78493a2738273a073a372a271973132709840213084a732a787a3a2738073a072a471a37143717031)) = box27686_6_gram883_run0 := by decide +kernel

private def box27686_6_gram883_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram883_run0.bind (run row27686Orientation.signs 26 0x409884a798b687a380a3a07380a2a38296718671876182617621974086b961a58193a2739143a372a67196714031762198409740))).map Grid.toRows)
private def box27686_6_gram883_run32 : Option (Grid 12) := box27686_6_gram883_run32Rows.map Grid.ofRows
private theorem box27686_6_gram883_run32_eq : (box27686_6_gram883_run0.bind (run row27686Orientation.signs 26 0x409884a798b687a380a3a07380a2a38296718671876182617621974086b961a58193a2739143a372a67196714031762198409740)) = box27686_6_gram883_run32 := by decide +kernel

private theorem box27686_6_gram883_run : box27686_6_gram882_left.bind (run row27686Orientation.signs 58 0x409884a798b687a380a3a07380a2a38296718671876182617621974086b961a58193a2739143a372a6719671403176219840974043a761a5a62184a061a5a2739143a3724031a621213043a78493a2738273a073a372a271973132709840213084a732a787a3a2738073a072a471a37143717031) = box27686_6_gram883_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x409884a798b687a380a3a07380a2a38296718671876182617621974086b961a58193a2739143a372a6719671403176219840974043a761a5a62184a061a5a2739143a3724031a621213043a78493a2738273a073a372a271973132709840213084a732a787a3a2738073a072a471a37143717031 box27686_6_gram883_run0_eq (box27686_6_gram883_run32_eq)

def box27686_6_gram883 : Tree 12 := .close 58 0x409884a798b687a380a3a07380a2a38296718671876182617621974086b961a58193a2739143a372a6719671403176219840974043a761a5a62184a061a5a2739143a3724031a621213043a78493a2738273a073a372a271973132709840213084a732a787a3a2738073a072a471a37143717031
private theorem box27686_6_gram883_checked : box27686_6_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram882_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram883_run (by decide +kernel)

private def box27686_6_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram882_right.bind (run row27686Orientation.signs 32 0x21868675617587a385a382a386738573a2738273a372635252317621a3216321213076206320321021a761a587a3a273a3727032a621602132a02130321032a721a7a2735273a073a072607275a1a3717031))).map Grid.toRows)
private def box27686_6_gram884_run0 : Option (Grid 12) := box27686_6_gram884_run0Rows.map Grid.ofRows
private theorem box27686_6_gram884_run0_eq : (box27686_6_gram882_right.bind (run row27686Orientation.signs 32 0x21868675617587a385a382a386738573a2738273a372635252317621a3216321213076206320321021a761a587a3a273a3727032a621602132a02130321032a721a7a2735273a073a072607275a1a3717031)) = box27686_6_gram884_run0 := by decide +kernel

private def box27686_6_gram884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram884_run0.bind (run row27686Orientation.signs 9 0x21868675617587a385a382a386738573a273))).map Grid.toRows)
private def box27686_6_gram884_run32 : Option (Grid 12) := box27686_6_gram884_run32Rows.map Grid.ofRows
private theorem box27686_6_gram884_run32_eq : (box27686_6_gram884_run0.bind (run row27686Orientation.signs 9 0x21868675617587a385a382a386738573a273)) = box27686_6_gram884_run32 := by decide +kernel

private theorem box27686_6_gram884_run : box27686_6_gram882_right.bind (run row27686Orientation.signs 41 0x21868675617587a385a382a386738573a2738273a372635252317621a3216321213076206320321021a761a587a3a273a3727032a621602132a02130321032a721a7a2735273a073a072607275a1a3717031) = box27686_6_gram884_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x21868675617587a385a382a386738573a2738273a372635252317621a3216321213076206320321021a761a587a3a273a3727032a621602132a02130321032a721a7a2735273a073a072607275a1a3717031 box27686_6_gram884_run0_eq (box27686_6_gram884_run32_eq)

def box27686_6_gram884 : Tree 12 := .close 41 0x21868675617587a385a382a386738573a2738273a372635252317621a3216321213076206320321021a761a587a3a273a3727032a621602132a02130321032a721a7a2735273a073a072607275a1a3717031
private theorem box27686_6_gram884_checked : box27686_6_gram884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram882_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram884_run (by decide +kernel)

def box27686_6_gram882 : Tree 12 := .split 5 0x2130327032a7a3717031 1 7 (-52125635842168) box27686_6_gram883 box27686_6_gram884
private theorem box27686_6_gram882_checked : box27686_6_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram881_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram882_run box27686_6_gram882_left_eq box27686_6_gram882_right_eq box27686_6_gram883_checked box27686_6_gram884_checked

private def box27686_6_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram881_right.bind (run row27686Orientation.signs 11 0x2130a05142313270213032a7a273a371437170313270))).map Grid.toRows)
private def box27686_6_gram885_run0 : Option (Grid 12) := box27686_6_gram885_run0Rows.map Grid.ofRows
private theorem box27686_6_gram885_run0_eq : (box27686_6_gram881_right.bind (run row27686Orientation.signs 11 0x2130a05142313270213032a7a273a371437170313270)) = box27686_6_gram885_run0 := by decide +kernel

private theorem box27686_6_gram885_run : box27686_6_gram881_right.bind (run row27686Orientation.signs 11 0x2130a05142313270213032a7a273a371437170313270) = box27686_6_gram885_run0 :=
  box27686_6_gram885_run0_eq

private def box27686_6_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram885_run0 0 0 1 7 (-52125635842168) false).map Grid.toRows)
private def box27686_6_gram885_left : Option (Grid 12) := box27686_6_gram885_leftRows.map Grid.ofRows
private theorem box27686_6_gram885_left_eq : splitChild? row27686Orientation.signs box27686_6_gram885_run0 0 0 1 7 (-52125635842168) false = box27686_6_gram885_left := by decide +kernel

private def box27686_6_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram885_run0 0 0 1 7 (-52125635842168) true).map Grid.toRows)
private def box27686_6_gram885_right : Option (Grid 12) := box27686_6_gram885_rightRows.map Grid.ofRows
private theorem box27686_6_gram885_right_eq : splitChild? row27686Orientation.signs box27686_6_gram885_run0 0 0 1 7 (-52125635842168) true = box27686_6_gram885_right := by decide +kernel

private def box27686_6_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram885_left.bind (run row27686Orientation.signs 32 0x8621823086b996b898b686a59675617582a3819385739143a672a372a27182717621984097402130321061a5217487a39753954376a2a3724271954154314031a62184a082a0849032709840213084a742a732a787a3a073807375a1a4715471a37153714371a271705175317031))).map Grid.toRows)
private def box27686_6_gram886_run0 : Option (Grid 12) := box27686_6_gram886_run0Rows.map Grid.ofRows
private theorem box27686_6_gram886_run0_eq : (box27686_6_gram885_left.bind (run row27686Orientation.signs 32 0x8621823086b996b898b686a59675617582a3819385739143a672a372a27182717621984097402130321061a5217487a39753954376a2a3724271954154314031a62184a082a0849032709840213084a742a732a787a3a073807375a1a4715471a37153714371a271705175317031)) = box27686_6_gram886_run0 := by decide +kernel

private def box27686_6_gram886_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram886_run0.bind (run row27686Orientation.signs 23 0x8621823086b996b898b686a59675617582a3819385739143a672a372a27182717621984097402130321061a52174))).map Grid.toRows)
private def box27686_6_gram886_run32 : Option (Grid 12) := box27686_6_gram886_run32Rows.map Grid.ofRows
private theorem box27686_6_gram886_run32_eq : (box27686_6_gram886_run0.bind (run row27686Orientation.signs 23 0x8621823086b996b898b686a59675617582a3819385739143a672a372a27182717621984097402130321061a52174)) = box27686_6_gram886_run32 := by decide +kernel

private theorem box27686_6_gram886_run : box27686_6_gram885_left.bind (run row27686Orientation.signs 55 0x8621823086b996b898b686a59675617582a3819385739143a672a372a27182717621984097402130321061a5217487a39753954376a2a3724271954154314031a62184a082a0849032709840213084a742a732a787a3a073807375a1a4715471a37153714371a271705175317031) = box27686_6_gram886_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x8621823086b996b898b686a59675617582a3819385739143a672a372a27182717621984097402130321061a5217487a39753954376a2a3724271954154314031a62184a082a0849032709840213084a742a732a787a3a073807375a1a4715471a37153714371a271705175317031 box27686_6_gram886_run0_eq (box27686_6_gram886_run32_eq)

def box27686_6_gram886 : Tree 12 := .close 55 0x8621823086b996b898b686a59675617582a3819385739143a672a372a27182717621984097402130321061a5217487a39753954376a2a3724271954154314031a62184a082a0849032709840213084a742a732a787a3a073807375a1a4715471a37153714371a271705175317031
private theorem box27686_6_gram886_checked : box27686_6_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram885_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram886_run (by decide +kernel)

private def box27686_6_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram885_right.bind (run row27686Orientation.signs 10 0x32412130321042a732a721a7a471a3714371a271))).map Grid.toRows)
private def box27686_6_gram887_run0 : Option (Grid 12) := box27686_6_gram887_run0Rows.map Grid.ofRows
private theorem box27686_6_gram887_run0_eq : (box27686_6_gram885_right.bind (run row27686Orientation.signs 10 0x32412130321042a732a721a7a471a3714371a271)) = box27686_6_gram887_run0 := by decide +kernel

private theorem box27686_6_gram887_run : box27686_6_gram885_right.bind (run row27686Orientation.signs 10 0x32412130321042a732a721a7a471a3714371a271) = box27686_6_gram887_run0 :=
  box27686_6_gram887_run0_eq

def box27686_6_gram887 : Tree 12 := .close 10 0x32412130321042a732a721a7a471a3714371a271
private theorem box27686_6_gram887_checked : box27686_6_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram885_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram887_run (by decide +kernel)

def box27686_6_gram885 : Tree 12 := .split 11 0x2130a05142313270213032a7a273a371437170313270 1 7 (-52125635842168) box27686_6_gram886 box27686_6_gram887
private theorem box27686_6_gram885_checked : box27686_6_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram881_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram885_run box27686_6_gram885_left_eq box27686_6_gram885_right_eq box27686_6_gram886_checked box27686_6_gram887_checked

def box27686_6_gram881 : Tree 12 := .split 7 0x705143a761a5507375a1a471a371 3 7 (96392489010586) box27686_6_gram882 box27686_6_gram885
private theorem box27686_6_gram881_checked : box27686_6_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram869_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram881_run box27686_6_gram881_left_eq box27686_6_gram881_right_eq box27686_6_gram882_checked box27686_6_gram885_checked

def box27686_6_gram869 : Tree 12 := .split 1 0x7031 1 10 (134486167441727) box27686_6_gram870 box27686_6_gram881
theorem box27686_6_gram869_checked : box27686_6_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram868_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram869_run box27686_6_gram869_left_eq box27686_6_gram869_right_eq box27686_6_gram870_checked box27686_6_gram881_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
