module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram730_left.bind (run row27686Orientation.signs 2 0x95417031))).map Grid.toRows)
private def box27686_2_gram731_run0 : Option (Grid 12) := box27686_2_gram731_run0Rows.map Grid.ofRows
private theorem box27686_2_gram731_run0_eq : (box27686_2_gram730_left.bind (run row27686Orientation.signs 2 0x95417031)) = box27686_2_gram731_run0 := by decide +kernel

private theorem box27686_2_gram731_run : box27686_2_gram730_left.bind (run row27686Orientation.signs 2 0x95417031) = box27686_2_gram731_run0 :=
  box27686_2_gram731_run0_eq

private def box27686_2_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram731_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram731_left : Option (Grid 12) := box27686_2_gram731_leftRows.map Grid.ofRows
private theorem box27686_2_gram731_left_eq : splitChild? row27686Orientation.signs box27686_2_gram731_run0 0 0 1 10 (133219048460435) false = box27686_2_gram731_left := by decide +kernel

private def box27686_2_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram731_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram731_right : Option (Grid 12) := box27686_2_gram731_rightRows.map Grid.ofRows
private theorem box27686_2_gram731_right_eq : splitChild? row27686Orientation.signs box27686_2_gram731_run0 0 0 1 10 (133219048460435) true = box27686_2_gram731_right := by decide +kernel

private def box27686_2_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram731_left.bind (run row27686Orientation.signs 7 0xa05143a7507375a1a471a371a941))).map Grid.toRows)
private def box27686_2_gram732_run0 : Option (Grid 12) := box27686_2_gram732_run0Rows.map Grid.ofRows
private theorem box27686_2_gram732_run0_eq : (box27686_2_gram731_left.bind (run row27686Orientation.signs 7 0xa05143a7507375a1a471a371a941)) = box27686_2_gram732_run0 := by decide +kernel

private theorem box27686_2_gram732_run : box27686_2_gram731_left.bind (run row27686Orientation.signs 7 0xa05143a7507375a1a471a371a941) = box27686_2_gram732_run0 :=
  box27686_2_gram732_run0_eq

private def box27686_2_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram732_run0 0 0 3 7 (95169813882844) false).map Grid.toRows)
private def box27686_2_gram732_left : Option (Grid 12) := box27686_2_gram732_leftRows.map Grid.ofRows
private theorem box27686_2_gram732_left_eq : splitChild? row27686Orientation.signs box27686_2_gram732_run0 0 0 3 7 (95169813882844) false = box27686_2_gram732_left := by decide +kernel

private def box27686_2_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram732_run0 0 0 3 7 (95169813882844) true).map Grid.toRows)
private def box27686_2_gram732_right : Option (Grid 12) := box27686_2_gram732_rightRows.map Grid.ofRows
private theorem box27686_2_gram732_right_eq : splitChild? row27686Orientation.signs box27686_2_gram732_run0 0 0 3 7 (95169813882844) true = box27686_2_gram732_right := by decide +kernel

private def box27686_2_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram732_left.bind (run row27686Orientation.signs 3 0x403192304371))).map Grid.toRows)
private def box27686_2_gram733_run0 : Option (Grid 12) := box27686_2_gram733_run0Rows.map Grid.ofRows
private theorem box27686_2_gram733_run0_eq : (box27686_2_gram732_left.bind (run row27686Orientation.signs 3 0x403192304371)) = box27686_2_gram733_run0 := by decide +kernel

private theorem box27686_2_gram733_run : box27686_2_gram732_left.bind (run row27686Orientation.signs 3 0x403192304371) = box27686_2_gram733_run0 :=
  box27686_2_gram733_run0_eq

private def box27686_2_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram733_run0 0 0 1 7 (-50242228498879) false).map Grid.toRows)
private def box27686_2_gram733_left : Option (Grid 12) := box27686_2_gram733_leftRows.map Grid.ofRows
private theorem box27686_2_gram733_left_eq : splitChild? row27686Orientation.signs box27686_2_gram733_run0 0 0 1 7 (-50242228498879) false = box27686_2_gram733_left := by decide +kernel

private def box27686_2_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram733_run0 0 0 1 7 (-50242228498879) true).map Grid.toRows)
private def box27686_2_gram733_right : Option (Grid 12) := box27686_2_gram733_rightRows.map Grid.ofRows
private theorem box27686_2_gram733_right_eq : splitChild? row27686Orientation.signs box27686_2_gram733_run0 0 0 1 7 (-50242228498879) true = box27686_2_gram733_right := by decide +kernel

private def box27686_2_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram733_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b78187418490b398b1989174b793b193819397839173807387a19840b39884a7b1849174819397838073984387a1874184a0849381935273807387a1403198a03270a940983087a380a3a0739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram734_run0 : Option (Grid 12) := box27686_2_gram734_run0Rows.map Grid.ofRows
private theorem box27686_2_gram734_run0_eq : (box27686_2_gram733_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b78187418490b398b1989174b793b193819397839173807387a19840b39884a7b1849174819397838073984387a1874184a0849381935273807387a1403198a03270a940983087a380a3a0739143a07275a1a471a37143717031)) = box27686_2_gram734_run0 := by decide +kernel

private def box27686_2_gram734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram734_run0.bind (run row27686Orientation.signs 17 0x52b6b573b273b753b78187418490b398b1989174b793b193819397839173807387a1))).map Grid.toRows)
private def box27686_2_gram734_run32 : Option (Grid 12) := box27686_2_gram734_run32Rows.map Grid.ofRows
private theorem box27686_2_gram734_run32_eq : (box27686_2_gram734_run0.bind (run row27686Orientation.signs 17 0x52b6b573b273b753b78187418490b398b1989174b793b193819397839173807387a1)) = box27686_2_gram734_run32 := by decide +kernel

private theorem box27686_2_gram734_run : box27686_2_gram733_left.bind (run row27686Orientation.signs 49 0x52b6b573b273b753b78187418490b398b1989174b793b193819397839173807387a19840b39884a7b1849174819397838073984387a1874184a0849381935273807387a1403198a03270a940983087a380a3a0739143a07275a1a471a37143717031) = box27686_2_gram734_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x52b6b573b273b753b78187418490b398b1989174b793b193819397839173807387a19840b39884a7b1849174819397838073984387a1874184a0849381935273807387a1403198a03270a940983087a380a3a0739143a07275a1a471a37143717031 box27686_2_gram734_run0_eq (box27686_2_gram734_run32_eq)

def box27686_2_gram734 : Tree 12 := .close 49 0x52b6b573b273b753b78187418490b398b1989174b793b193819397839173807387a19840b39884a7b1849174819397838073984387a1874184a0849381935273807387a1403198a03270a940983087a380a3a0739143a07275a1a471a37143717031
private theorem box27686_2_gram734_checked : box27686_2_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram733_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram734_run (by decide +kernel)

private def box27686_2_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram733_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b886a561a581939173a653967263528571973192a0984052b69174b2a397838073769287a1ba81b57186b9b398b198b184819391739672b781847187419731903192a08490a9809840b19891749783b183807387a190319840b398b793819391738471984091749783807387a18471819391739174978387a18193984063208493a2735273807391435371403198a084a03270a94084a743a787a380a3a073a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram735_run0 : Option (Grid 12) := box27686_2_gram735_run0Rows.map Grid.ofRows
private theorem box27686_2_gram735_run0_eq : (box27686_2_gram733_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b886a561a581939173a653967263528571973192a0984052b69174b2a397838073769287a1ba81b57186b9b398b198b184819391739672b781847187419731903192a08490a9809840b19891749783b183807387a190319840b398b793819391738471984091749783807387a18471819391739174978387a18193984063208493a2735273807391435371403198a084a03270a94084a743a787a380a3a073a072607275a1a471a37143717031)) = box27686_2_gram735_run0 := by decide +kernel

private def box27686_2_gram735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram735_run0.bind (run row27686Orientation.signs 32 0x70627681608186b996b886a561a581939173a653967263528571973192a0984052b69174b2a397838073769287a1ba81b57186b9b398b198b184819391739672b781847187419731903192a08490a9809840b19891749783b183807387a190319840b398b793819391738471984091749783807387a1))).map Grid.toRows)
private def box27686_2_gram735_run32 : Option (Grid 12) := box27686_2_gram735_run32Rows.map Grid.ofRows
private theorem box27686_2_gram735_run32_eq : (box27686_2_gram735_run0.bind (run row27686Orientation.signs 32 0x70627681608186b996b886a561a581939173a653967263528571973192a0984052b69174b2a397838073769287a1ba81b57186b9b398b198b184819391739672b781847187419731903192a08490a9809840b19891749783b183807387a190319840b398b793819391738471984091749783807387a1)) = box27686_2_gram735_run32 := by decide +kernel

private def box27686_2_gram735_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram735_run32.bind (run row27686Orientation.signs 27 0x70627681608186b996b886a561a581939173a653967263528571973192a0984052b69174b2a397838073769287a1ba81b57186b9b398))).map Grid.toRows)
private def box27686_2_gram735_run64 : Option (Grid 12) := box27686_2_gram735_run64Rows.map Grid.ofRows
private theorem box27686_2_gram735_run64_eq : (box27686_2_gram735_run32.bind (run row27686Orientation.signs 27 0x70627681608186b996b886a561a581939173a653967263528571973192a0984052b69174b2a397838073769287a1ba81b57186b9b398)) = box27686_2_gram735_run64 := by decide +kernel

private theorem box27686_2_gram735_run : box27686_2_gram733_right.bind (run row27686Orientation.signs 91 0x70627681608186b996b886a561a581939173a653967263528571973192a0984052b69174b2a397838073769287a1ba81b57186b9b398b198b184819391739672b781847187419731903192a08490a9809840b19891749783b183807387a190319840b398b793819391738471984091749783807387a18471819391739174978387a18193984063208493a2735273807391435371403198a084a03270a94084a743a787a380a3a073a072607275a1a471a37143717031) = box27686_2_gram735_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x70627681608186b996b886a561a581939173a653967263528571973192a0984052b69174b2a397838073769287a1ba81b57186b9b398b198b184819391739672b781847187419731903192a08490a9809840b19891749783b183807387a190319840b398b793819391738471984091749783807387a18471819391739174978387a18193984063208493a2735273807391435371403198a084a03270a94084a743a787a380a3a073a072607275a1a471a37143717031 box27686_2_gram735_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x70627681608186b996b886a561a581939173a653967263528571973192a0984052b69174b2a397838073769287a1ba81b57186b9b398b198b184819391739672b781847187419731903192a08490a9809840b19891749783b183807387a190319840b398b793819391738471984091749783807387a1 box27686_2_gram735_run32_eq (box27686_2_gram735_run64_eq))

def box27686_2_gram735 : Tree 12 := .close 91 0x70627681608186b996b886a561a581939173a653967263528571973192a0984052b69174b2a397838073769287a1ba81b57186b9b398b198b184819391739672b781847187419731903192a08490a9809840b19891749783b183807387a190319840b398b793819391738471984091749783807387a18471819391739174978387a18193984063208493a2735273807391435371403198a084a03270a94084a743a787a380a3a073a072607275a1a471a37143717031
private theorem box27686_2_gram735_checked : box27686_2_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram733_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram735_run (by decide +kernel)

def box27686_2_gram733 : Tree 12 := .split 3 0x403192304371 1 7 (-50242228498879) box27686_2_gram734 box27686_2_gram735
private theorem box27686_2_gram733_checked : box27686_2_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram732_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram733_run box27686_2_gram733_left_eq box27686_2_gram733_right_eq box27686_2_gram734_checked box27686_2_gram735_checked

private def box27686_2_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram732_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_2_gram736_run0 : Option (Grid 12) := box27686_2_gram736_run0Rows.map Grid.ofRows
private theorem box27686_2_gram736_run0_eq : (box27686_2_gram732_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_2_gram736_run0 := by decide +kernel

private theorem box27686_2_gram736_run : box27686_2_gram732_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_2_gram736_run0 :=
  box27686_2_gram736_run0_eq

private def box27686_2_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram736_run0 0 0 1 7 (-50242228498879) false).map Grid.toRows)
private def box27686_2_gram736_left : Option (Grid 12) := box27686_2_gram736_leftRows.map Grid.ofRows
private theorem box27686_2_gram736_left_eq : splitChild? row27686Orientation.signs box27686_2_gram736_run0 0 0 1 7 (-50242228498879) false = box27686_2_gram736_left := by decide +kernel

private def box27686_2_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram736_run0 0 0 1 7 (-50242228498879) true).map Grid.toRows)
private def box27686_2_gram736_right : Option (Grid 12) := box27686_2_gram736_rightRows.map Grid.ofRows
private theorem box27686_2_gram736_right_eq : splitChild? row27686Orientation.signs box27686_2_gram736_run0 0 0 1 7 (-50242228498879) true = box27686_2_gram736_right := by decide +kernel

private def box27686_2_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram736_left.bind (run row27686Orientation.signs 32 0x807470a287a14081a27121a0849080a4a08481939173807387a14081903184a08490a48098409174819397832173807387a184a09174849381939783a273807387a1403198a0a940983087a3a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_2_gram737_run0 : Option (Grid 12) := box27686_2_gram737_run0Rows.map Grid.ofRows
private theorem box27686_2_gram737_run0_eq : (box27686_2_gram736_left.bind (run row27686Orientation.signs 32 0x807470a287a14081a27121a0849080a4a08481939173807387a14081903184a08490a48098409174819397832173807387a184a09174849381939783a273807387a1403198a0a940983087a3a07380739143a471a37143717031)) = box27686_2_gram737_run0 := by decide +kernel

private def box27686_2_gram737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram737_run0.bind (run row27686Orientation.signs 13 0x807470a287a14081a27121a0849080a4a08481939173807387a1))).map Grid.toRows)
private def box27686_2_gram737_run32 : Option (Grid 12) := box27686_2_gram737_run32Rows.map Grid.ofRows
private theorem box27686_2_gram737_run32_eq : (box27686_2_gram737_run0.bind (run row27686Orientation.signs 13 0x807470a287a14081a27121a0849080a4a08481939173807387a1)) = box27686_2_gram737_run32 := by decide +kernel

private theorem box27686_2_gram737_run : box27686_2_gram736_left.bind (run row27686Orientation.signs 45 0x807470a287a14081a27121a0849080a4a08481939173807387a14081903184a08490a48098409174819397832173807387a184a09174849381939783a273807387a1403198a0a940983087a3a07380739143a471a37143717031) = box27686_2_gram737_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x807470a287a14081a27121a0849080a4a08481939173807387a14081903184a08490a48098409174819397832173807387a184a09174849381939783a273807387a1403198a0a940983087a3a07380739143a471a37143717031 box27686_2_gram737_run0_eq (box27686_2_gram737_run32_eq)

def box27686_2_gram737 : Tree 12 := .close 45 0x807470a287a14081a27121a0849080a4a08481939173807387a14081903184a08490a48098409174819397832173807387a184a09174849381939783a273807387a1403198a0a940983087a3a07380739143a471a37143717031
private theorem box27686_2_gram737_checked : box27686_2_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram736_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram737_run (by decide +kernel)

private def box27686_2_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram736_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b792b781973192a0a980b398b297b26591749783807387a1b7819840b59752b6b184b2a381939143b792ba81b781b481957197319031403184a092a08490a980b398b19843a7b597b197b1849174b2a3978380739143b79287a1b781957187419031403192a08490a980a480a9409840b39843a7b184b7938193b183914397319031403184a08490a4809840b39843a7917497838073914387a14031a48043a7819384a08490a480984091749783807387a1a27184a0213084938193a27352738073914387a15371403198a03270a94043a732a787a380a3a073a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram738_run0 : Option (Grid 12) := box27686_2_gram738_run0Rows.map Grid.ofRows
private theorem box27686_2_gram738_run0_eq : (box27686_2_gram736_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b792b781973192a0a980b398b297b26591749783807387a1b7819840b59752b6b184b2a381939143b792ba81b781b481957197319031403184a092a08490a980b398b19843a7b597b197b1849174b2a3978380739143b79287a1b781957187419031403192a08490a980a480a9409840b39843a7b184b7938193b183914397319031403184a08490a4809840b39843a7917497838073914387a14031a48043a7819384a08490a480984091749783807387a1a27184a0213084938193a27352738073914387a15371403198a03270a94043a732a787a380a3a073a07275a1a471a37143717031)) = box27686_2_gram738_run0 := by decide +kernel

private def box27686_2_gram738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram738_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b792b781973192a0a980b398b297b26591749783807387a1b7819840b59752b6b184b2a381939143b792ba81b781b481957197319031403184a092a08490a980b398b19843a7b597b197b1849174b2a3978380739143b79287a1b781957187419031403192a08490a980a480a9409840b39843a7b184b7938193b183914397319031403184a08490a4809840b39843a7917497838073914387a14031a48043a7819384a08490))).map Grid.toRows)
private def box27686_2_gram738_run32 : Option (Grid 12) := box27686_2_gram738_run32Rows.map Grid.ofRows
private theorem box27686_2_gram738_run32_eq : (box27686_2_gram738_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b792b781973192a0a980b398b297b26591749783807387a1b7819840b59752b6b184b2a381939143b792ba81b781b481957197319031403184a092a08490a980b398b19843a7b597b197b1849174b2a3978380739143b79287a1b781957187419031403192a08490a980a480a9409840b39843a7b184b7938193b183914397319031403184a08490a4809840b39843a7917497838073914387a14031a48043a7819384a08490)) = box27686_2_gram738_run32 := by decide +kernel

private def box27686_2_gram738_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram738_run32.bind (run row27686Orientation.signs 32 0x52b6b573b273b792b781973192a0a980b398b297b26591749783807387a1b7819840b59752b6b184b2a381939143b792ba81b781b481957197319031403184a092a08490a980b398b19843a7b597b197b1849174b2a3978380739143b79287a1b781957187419031403192a0))).map Grid.toRows)
private def box27686_2_gram738_run64 : Option (Grid 12) := box27686_2_gram738_run64Rows.map Grid.ofRows
private theorem box27686_2_gram738_run64_eq : (box27686_2_gram738_run32.bind (run row27686Orientation.signs 32 0x52b6b573b273b792b781973192a0a980b398b297b26591749783807387a1b7819840b59752b6b184b2a381939143b792ba81b781b481957197319031403184a092a08490a980b398b19843a7b597b197b1849174b2a3978380739143b79287a1b781957187419031403192a0)) = box27686_2_gram738_run64 := by decide +kernel

private def box27686_2_gram738_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram738_run64.bind (run row27686Orientation.signs 22 0x52b6b573b273b792b781973192a0a980b398b297b26591749783807387a1b7819840b59752b6b184b2a38193))).map Grid.toRows)
private def box27686_2_gram738_run96 : Option (Grid 12) := box27686_2_gram738_run96Rows.map Grid.ofRows
private theorem box27686_2_gram738_run96_eq : (box27686_2_gram738_run64.bind (run row27686Orientation.signs 22 0x52b6b573b273b792b781973192a0a980b398b297b26591749783807387a1b7819840b59752b6b184b2a38193)) = box27686_2_gram738_run96 := by decide +kernel

private theorem box27686_2_gram738_run : box27686_2_gram736_right.bind (run row27686Orientation.signs 118 0x52b6b573b273b792b781973192a0a980b398b297b26591749783807387a1b7819840b59752b6b184b2a381939143b792ba81b781b481957197319031403184a092a08490a980b398b19843a7b597b197b1849174b2a3978380739143b79287a1b781957187419031403192a08490a980a480a9409840b39843a7b184b7938193b183914397319031403184a08490a4809840b39843a7917497838073914387a14031a48043a7819384a08490a480984091749783807387a1a27184a0213084938193a27352738073914387a15371403198a03270a94043a732a787a380a3a073a07275a1a471a37143717031) = box27686_2_gram738_run96 :=
  run_from_eq row27686Orientation.signs 32 86 0x52b6b573b273b792b781973192a0a980b398b297b26591749783807387a1b7819840b59752b6b184b2a381939143b792ba81b781b481957197319031403184a092a08490a980b398b19843a7b597b197b1849174b2a3978380739143b79287a1b781957187419031403192a08490a980a480a9409840b39843a7b184b7938193b183914397319031403184a08490a4809840b39843a7917497838073914387a14031a48043a7819384a08490a480984091749783807387a1a27184a0213084938193a27352738073914387a15371403198a03270a94043a732a787a380a3a073a07275a1a471a37143717031 box27686_2_gram738_run0_eq (run_from_eq row27686Orientation.signs 32 54 0x52b6b573b273b792b781973192a0a980b398b297b26591749783807387a1b7819840b59752b6b184b2a381939143b792ba81b781b481957197319031403184a092a08490a980b398b19843a7b597b197b1849174b2a3978380739143b79287a1b781957187419031403192a08490a980a480a9409840b39843a7b184b7938193b183914397319031403184a08490a4809840b39843a7917497838073914387a14031a48043a7819384a08490 box27686_2_gram738_run32_eq (run_from_eq row27686Orientation.signs 32 22 0x52b6b573b273b792b781973192a0a980b398b297b26591749783807387a1b7819840b59752b6b184b2a381939143b792ba81b781b481957197319031403184a092a08490a980b398b19843a7b597b197b1849174b2a3978380739143b79287a1b781957187419031403192a0 box27686_2_gram738_run64_eq (box27686_2_gram738_run96_eq)))

def box27686_2_gram738 : Tree 12 := .close 118 0x52b6b573b273b792b781973192a0a980b398b297b26591749783807387a1b7819840b59752b6b184b2a381939143b792ba81b781b481957197319031403184a092a08490a980b398b19843a7b597b197b1849174b2a3978380739143b79287a1b781957187419031403192a08490a980a480a9409840b39843a7b184b7938193b183914397319031403184a08490a4809840b39843a7917497838073914387a14031a48043a7819384a08490a480984091749783807387a1a27184a0213084938193a27352738073914387a15371403198a03270a94043a732a787a380a3a073a07275a1a471a37143717031
private theorem box27686_2_gram738_checked : box27686_2_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram736_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram738_run (by decide +kernel)

def box27686_2_gram736 : Tree 12 := .split 1 0x9230 1 7 (-50242228498879) box27686_2_gram737 box27686_2_gram738
private theorem box27686_2_gram736_checked : box27686_2_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram732_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram736_run box27686_2_gram736_left_eq box27686_2_gram736_right_eq box27686_2_gram737_checked box27686_2_gram738_checked

def box27686_2_gram732 : Tree 12 := .split 7 0xa05143a7507375a1a471a371a941 3 7 (95169813882844) box27686_2_gram733 box27686_2_gram736
private theorem box27686_2_gram732_checked : box27686_2_gram732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram731_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram732_run box27686_2_gram732_left_eq box27686_2_gram732_right_eq box27686_2_gram733_checked box27686_2_gram736_checked

private def box27686_2_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram731_right.bind (run row27686Orientation.signs 4 0x435161a554a1a471))).map Grid.toRows)
private def box27686_2_gram739_run0 : Option (Grid 12) := box27686_2_gram739_run0Rows.map Grid.ofRows
private theorem box27686_2_gram739_run0_eq : (box27686_2_gram731_right.bind (run row27686Orientation.signs 4 0x435161a554a1a471)) = box27686_2_gram739_run0 := by decide +kernel

private theorem box27686_2_gram739_run : box27686_2_gram731_right.bind (run row27686Orientation.signs 4 0x435161a554a1a471) = box27686_2_gram739_run0 :=
  box27686_2_gram739_run0_eq

private def box27686_2_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram739_run0 0 0 3 7 (95169813882844) false).map Grid.toRows)
private def box27686_2_gram739_left : Option (Grid 12) := box27686_2_gram739_leftRows.map Grid.ofRows
private theorem box27686_2_gram739_left_eq : splitChild? row27686Orientation.signs box27686_2_gram739_run0 0 0 3 7 (95169813882844) false = box27686_2_gram739_left := by decide +kernel

private def box27686_2_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram739_run0 0 0 3 7 (95169813882844) true).map Grid.toRows)
private def box27686_2_gram739_right : Option (Grid 12) := box27686_2_gram739_rightRows.map Grid.ofRows
private theorem box27686_2_gram739_right_eq : splitChild? row27686Orientation.signs box27686_2_gram739_run0 0 0 3 7 (95169813882844) true = box27686_2_gram739_right := by decide +kernel

private def box27686_2_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram739_left.bind (run row27686Orientation.signs 7 0x21304031327032a7a37143717031))).map Grid.toRows)
private def box27686_2_gram740_run0 : Option (Grid 12) := box27686_2_gram740_run0Rows.map Grid.ofRows
private theorem box27686_2_gram740_run0_eq : (box27686_2_gram739_left.bind (run row27686Orientation.signs 7 0x21304031327032a7a37143717031)) = box27686_2_gram740_run0 := by decide +kernel

private theorem box27686_2_gram740_run : box27686_2_gram739_left.bind (run row27686Orientation.signs 7 0x21304031327032a7a37143717031) = box27686_2_gram740_run0 :=
  box27686_2_gram740_run0_eq

private def box27686_2_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram740_run0 0 0 1 7 (-50242228498879) false).map Grid.toRows)
private def box27686_2_gram740_left : Option (Grid 12) := box27686_2_gram740_leftRows.map Grid.ofRows
private theorem box27686_2_gram740_left_eq : splitChild? row27686Orientation.signs box27686_2_gram740_run0 0 0 1 7 (-50242228498879) false = box27686_2_gram740_left := by decide +kernel

private def box27686_2_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram740_run0 0 0 1 7 (-50242228498879) true).map Grid.toRows)
private def box27686_2_gram740_right : Option (Grid 12) := box27686_2_gram740_rightRows.map Grid.ofRows
private theorem box27686_2_gram740_right_eq : splitChild? row27686Orientation.signs box27686_2_gram740_run0 0 0 1 7 (-50242228498879) true = box27686_2_gram740_right := by decide +kernel

private def box27686_2_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram740_left.bind (run row27686Orientation.signs 32 0x862182a086b996b882a798b69675617521748193a27380739543914396718671957142718741762198a084a043a761a587a384938193a9838073914376a2a372a621a94098409740213043a7217487a38493a273a073a37254715371a271427197314231403198a084a03270a940213084a743a742a732a787a3a273a0738073a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram741_run0 : Option (Grid 12) := box27686_2_gram741_run0Rows.map Grid.ofRows
private theorem box27686_2_gram741_run0_eq : (box27686_2_gram740_left.bind (run row27686Orientation.signs 32 0x862182a086b996b882a798b69675617521748193a27380739543914396718671957142718741762198a084a043a761a587a384938193a9838073914376a2a372a621a94098409740213043a7217487a38493a273a073a37254715371a271427197314231403198a084a03270a940213084a743a742a732a787a3a273a0738073a07275a1a471a37143717031)) = box27686_2_gram741_run0 := by decide +kernel

private def box27686_2_gram741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram741_run0.bind (run row27686Orientation.signs 32 0x862182a086b996b882a798b69675617521748193a27380739543914396718671957142718741762198a084a043a761a587a384938193a9838073914376a2a372a621a94098409740213043a7))).map Grid.toRows)
private def box27686_2_gram741_run32 : Option (Grid 12) := box27686_2_gram741_run32Rows.map Grid.ofRows
private theorem box27686_2_gram741_run32_eq : (box27686_2_gram741_run0.bind (run row27686Orientation.signs 32 0x862182a086b996b882a798b69675617521748193a27380739543914396718671957142718741762198a084a043a761a587a384938193a9838073914376a2a372a621a94098409740213043a7)) = box27686_2_gram741_run32 := by decide +kernel

private def box27686_2_gram741_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram741_run32.bind (run row27686Orientation.signs 6 0x862182a086b996b882a798b6))).map Grid.toRows)
private def box27686_2_gram741_run64 : Option (Grid 12) := box27686_2_gram741_run64Rows.map Grid.ofRows
private theorem box27686_2_gram741_run64_eq : (box27686_2_gram741_run32.bind (run row27686Orientation.signs 6 0x862182a086b996b882a798b6)) = box27686_2_gram741_run64 := by decide +kernel

private theorem box27686_2_gram741_run : box27686_2_gram740_left.bind (run row27686Orientation.signs 70 0x862182a086b996b882a798b69675617521748193a27380739543914396718671957142718741762198a084a043a761a587a384938193a9838073914376a2a372a621a94098409740213043a7217487a38493a273a073a37254715371a271427197314231403198a084a03270a940213084a743a742a732a787a3a273a0738073a07275a1a471a37143717031) = box27686_2_gram741_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x862182a086b996b882a798b69675617521748193a27380739543914396718671957142718741762198a084a043a761a587a384938193a9838073914376a2a372a621a94098409740213043a7217487a38493a273a073a37254715371a271427197314231403198a084a03270a940213084a743a742a732a787a3a273a0738073a07275a1a471a37143717031 box27686_2_gram741_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x862182a086b996b882a798b69675617521748193a27380739543914396718671957142718741762198a084a043a761a587a384938193a9838073914376a2a372a621a94098409740213043a7 box27686_2_gram741_run32_eq (box27686_2_gram741_run64_eq))

def box27686_2_gram741 : Tree 12 := .close 70 0x862182a086b996b882a798b69675617521748193a27380739543914396718671957142718741762198a084a043a761a587a384938193a9838073914376a2a372a621a94098409740213043a7217487a38493a273a073a37254715371a271427197314231403198a084a03270a940213084a743a742a732a787a3a273a0738073a07275a1a471a37143717031
private theorem box27686_2_gram741_checked : box27686_2_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram740_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram741_run (by decide +kernel)

private def box27686_2_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram740_right.bind (run row27686Orientation.signs 17 0x724142312130321021a7a273a372a27132712130321042a732a721a7a273a471a371))).map Grid.toRows)
private def box27686_2_gram742_run0 : Option (Grid 12) := box27686_2_gram742_run0Rows.map Grid.ofRows
private theorem box27686_2_gram742_run0_eq : (box27686_2_gram740_right.bind (run row27686Orientation.signs 17 0x724142312130321021a7a273a372a27132712130321042a732a721a7a273a471a371)) = box27686_2_gram742_run0 := by decide +kernel

private theorem box27686_2_gram742_run : box27686_2_gram740_right.bind (run row27686Orientation.signs 17 0x724142312130321021a7a273a372a27132712130321042a732a721a7a273a471a371) = box27686_2_gram742_run0 :=
  box27686_2_gram742_run0_eq

def box27686_2_gram742 : Tree 12 := .close 17 0x724142312130321021a7a273a372a27132712130321042a732a721a7a273a471a371
private theorem box27686_2_gram742_checked : box27686_2_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram740_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram742_run (by decide +kernel)

def box27686_2_gram740 : Tree 12 := .split 7 0x21304031327032a7a37143717031 1 7 (-50242228498879) box27686_2_gram741 box27686_2_gram742
private theorem box27686_2_gram740_checked : box27686_2_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram739_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram740_run box27686_2_gram740_left_eq box27686_2_gram740_right_eq box27686_2_gram741_checked box27686_2_gram742_checked

private def box27686_2_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram739_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031))).map Grid.toRows)
private def box27686_2_gram743_run0 : Option (Grid 12) := box27686_2_gram743_run0Rows.map Grid.ofRows
private theorem box27686_2_gram743_run0_eq : (box27686_2_gram739_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031)) = box27686_2_gram743_run0 := by decide +kernel

private theorem box27686_2_gram743_run : box27686_2_gram739_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031) = box27686_2_gram743_run0 :=
  box27686_2_gram743_run0_eq

private def box27686_2_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram743_run0 0 0 1 7 (-50242228498879) false).map Grid.toRows)
private def box27686_2_gram743_left : Option (Grid 12) := box27686_2_gram743_leftRows.map Grid.ofRows
private theorem box27686_2_gram743_left_eq : splitChild? row27686Orientation.signs box27686_2_gram743_run0 0 0 1 7 (-50242228498879) false = box27686_2_gram743_left := by decide +kernel

private def box27686_2_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram743_run0 0 0 1 7 (-50242228498879) true).map Grid.toRows)
private def box27686_2_gram743_right : Option (Grid 12) := box27686_2_gram743_rightRows.map Grid.ofRows
private theorem box27686_2_gram743_right_eq : splitChild? row27686Orientation.signs box27686_2_gram743_run0 0 0 1 7 (-50242228498879) true = box27686_2_gram743_right := by decide +kernel

private def box27686_2_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram743_left.bind (run row27686Orientation.signs 32 0x98b69675867598a387a395a3a9838573a3728571a27186217621a32198a082a0a940974095402130321061a5217487a354715371a2714271a0519541973142314031a621213042a732a7a0738073507375a1a471a3714371a2717031))).map Grid.toRows)
private def box27686_2_gram744_run0 : Option (Grid 12) := box27686_2_gram744_run0Rows.map Grid.ofRows
private theorem box27686_2_gram744_run0_eq : (box27686_2_gram743_left.bind (run row27686Orientation.signs 32 0x98b69675867598a387a395a3a9838573a3728571a27186217621a32198a082a0a940974095402130321061a5217487a354715371a2714271a0519541973142314031a621213042a732a7a0738073507375a1a471a3714371a2717031)) = box27686_2_gram744_run0 := by decide +kernel

private def box27686_2_gram744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram744_run0.bind (run row27686Orientation.signs 14 0x98b69675867598a387a395a3a9838573a3728571a27186217621a321))).map Grid.toRows)
private def box27686_2_gram744_run32 : Option (Grid 12) := box27686_2_gram744_run32Rows.map Grid.ofRows
private theorem box27686_2_gram744_run32_eq : (box27686_2_gram744_run0.bind (run row27686Orientation.signs 14 0x98b69675867598a387a395a3a9838573a3728571a27186217621a321)) = box27686_2_gram744_run32 := by decide +kernel

private theorem box27686_2_gram744_run : box27686_2_gram743_left.bind (run row27686Orientation.signs 46 0x98b69675867598a387a395a3a9838573a3728571a27186217621a32198a082a0a940974095402130321061a5217487a354715371a2714271a0519541973142314031a621213042a732a7a0738073507375a1a471a3714371a2717031) = box27686_2_gram744_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b69675867598a387a395a3a9838573a3728571a27186217621a32198a082a0a940974095402130321061a5217487a354715371a2714271a0519541973142314031a621213042a732a7a0738073507375a1a471a3714371a2717031 box27686_2_gram744_run0_eq (box27686_2_gram744_run32_eq)

def box27686_2_gram744 : Tree 12 := .close 46 0x98b69675867598a387a395a3a9838573a3728571a27186217621a32198a082a0a940974095402130321061a5217487a354715371a2714271a0519541973142314031a621213042a732a7a0738073507375a1a471a3714371a2717031
private theorem box27686_2_gram744_checked : box27686_2_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram743_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram744_run (by decide +kernel)

private def box27686_2_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram743_right.bind (run row27686Orientation.signs 8 0x312032a721a7a273a372a371a2713271))).map Grid.toRows)
private def box27686_2_gram745_run0 : Option (Grid 12) := box27686_2_gram745_run0Rows.map Grid.ofRows
private theorem box27686_2_gram745_run0_eq : (box27686_2_gram743_right.bind (run row27686Orientation.signs 8 0x312032a721a7a273a372a371a2713271)) = box27686_2_gram745_run0 := by decide +kernel

private theorem box27686_2_gram745_run : box27686_2_gram743_right.bind (run row27686Orientation.signs 8 0x312032a721a7a273a372a371a2713271) = box27686_2_gram745_run0 :=
  box27686_2_gram745_run0_eq

def box27686_2_gram745 : Tree 12 := .close 8 0x312032a721a7a273a372a371a2713271
private theorem box27686_2_gram745_checked : box27686_2_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram743_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram745_run (by decide +kernel)

def box27686_2_gram743 : Tree 12 := .split 6 0x2130327032a7a273a3717031 1 7 (-50242228498879) box27686_2_gram744 box27686_2_gram745
private theorem box27686_2_gram743_checked : box27686_2_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram739_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram743_run box27686_2_gram743_left_eq box27686_2_gram743_right_eq box27686_2_gram744_checked box27686_2_gram745_checked

def box27686_2_gram739 : Tree 12 := .split 4 0x435161a554a1a471 3 7 (95169813882844) box27686_2_gram740 box27686_2_gram743
private theorem box27686_2_gram739_checked : box27686_2_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram731_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram739_run box27686_2_gram739_left_eq box27686_2_gram739_right_eq box27686_2_gram740_checked box27686_2_gram743_checked

def box27686_2_gram731 : Tree 12 := .split 2 0x95417031 1 10 (133219048460435) box27686_2_gram732 box27686_2_gram739
theorem box27686_2_gram731_checked : box27686_2_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram730_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram731_run box27686_2_gram731_left_eq box27686_2_gram731_right_eq box27686_2_gram732_checked box27686_2_gram739_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
