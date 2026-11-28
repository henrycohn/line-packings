module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram706_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_10_gram718_run0 : Option (Grid 12) := box27686_10_gram718_run0Rows.map Grid.ofRows
private theorem box27686_10_gram718_run0_eq : (box27686_10_gram706_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_10_gram718_run0 := by decide +kernel

private theorem box27686_10_gram718_run : box27686_10_gram706_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_10_gram718_run0 :=
  box27686_10_gram718_run0_eq

private def box27686_10_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram718_run0 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram718_left : Option (Grid 12) := box27686_10_gram718_leftRows.map Grid.ofRows
private theorem box27686_10_gram718_left_eq : splitChild? row27686Orientation.signs box27686_10_gram718_run0 0 0 1 7 (-30660818386996) false = box27686_10_gram718_left := by decide +kernel

private def box27686_10_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram718_run0 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram718_right : Option (Grid 12) := box27686_10_gram718_rightRows.map Grid.ofRows
private theorem box27686_10_gram718_right_eq : splitChild? row27686Orientation.signs box27686_10_gram718_run0 0 0 1 7 (-30660818386996) true = box27686_10_gram718_right := by decide +kernel

private def box27686_10_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram718_left.bind (run row27686Orientation.signs 21 0x2173403198a084a08490a9803270a940983084a743a7a974a273a0738073a07287a1a471a37163717031))).map Grid.toRows)
private def box27686_10_gram719_run0 : Option (Grid 12) := box27686_10_gram719_run0Rows.map Grid.ofRows
private theorem box27686_10_gram719_run0_eq : (box27686_10_gram718_left.bind (run row27686Orientation.signs 21 0x2173403198a084a08490a9803270a940983084a743a7a974a273a0738073a07287a1a471a37163717031)) = box27686_10_gram719_run0 := by decide +kernel

private theorem box27686_10_gram719_run : box27686_10_gram718_left.bind (run row27686Orientation.signs 21 0x2173403198a084a08490a9803270a940983084a743a7a974a273a0738073a07287a1a471a37163717031) = box27686_10_gram719_run0 :=
  box27686_10_gram719_run0_eq

private def box27686_10_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram719_run0 0 0 1 10 (100724403282854) false).map Grid.toRows)
private def box27686_10_gram719_left : Option (Grid 12) := box27686_10_gram719_leftRows.map Grid.ofRows
private theorem box27686_10_gram719_left_eq : splitChild? row27686Orientation.signs box27686_10_gram719_run0 0 0 1 10 (100724403282854) false = box27686_10_gram719_left := by decide +kernel

private def box27686_10_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram719_run0 0 0 1 10 (100724403282854) true).map Grid.toRows)
private def box27686_10_gram719_right : Option (Grid 12) := box27686_10_gram719_rightRows.map Grid.ofRows
private theorem box27686_10_gram719_right_eq : splitChild? row27686Orientation.signs box27686_10_gram719_run0 0 0 1 10 (100724403282854) true = box27686_10_gram719_right := by decide +kernel

private def box27686_10_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram719_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b28182a7b597b297b1978193978391838273817387a1b7819731873192a0a980a9409840b198b19791748193978391838173807387a1b781a081847195419731873190319840917481939783b18391838173807387a14081b398b1849174b793819397838173807387a184909840b3989174819397835273917384a084909840917497838173a073807387a175a184a154a1a471a371a271))).map Grid.toRows)
private def box27686_10_gram720_run0 : Option (Grid 12) := box27686_10_gram720_run0Rows.map Grid.ofRows
private theorem box27686_10_gram720_run0_eq : (box27686_10_gram719_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b28182a7b597b297b1978193978391838273817387a1b7819731873192a0a980a9409840b198b19791748193978391838173807387a1b781a081847195419731873190319840917481939783b18391838173807387a14081b398b1849174b793819397838173807387a184909840b3989174819397835273917384a084909840917497838173a073807387a175a184a154a1a471a371a271)) = box27686_10_gram720_run0 := by decide +kernel

private def box27686_10_gram720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram720_run0.bind (run row27686Orientation.signs 32 0x52b6b265b562b28182a7b597b297b1978193978391838273817387a1b7819731873192a0a980a9409840b198b19791748193978391838173807387a1b781a081847195419731873190319840917481939783b18391838173807387a14081))).map Grid.toRows)
private def box27686_10_gram720_run32 : Option (Grid 12) := box27686_10_gram720_run32Rows.map Grid.ofRows
private theorem box27686_10_gram720_run32_eq : (box27686_10_gram720_run0.bind (run row27686Orientation.signs 32 0x52b6b265b562b28182a7b597b297b1978193978391838273817387a1b7819731873192a0a980a9409840b198b19791748193978391838173807387a1b781a081847195419731873190319840917481939783b18391838173807387a14081)) = box27686_10_gram720_run32 := by decide +kernel

private def box27686_10_gram720_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram720_run32.bind (run row27686Orientation.signs 15 0x52b6b265b562b28182a7b597b297b1978193978391838273817387a1b781))).map Grid.toRows)
private def box27686_10_gram720_run64 : Option (Grid 12) := box27686_10_gram720_run64Rows.map Grid.ofRows
private theorem box27686_10_gram720_run64_eq : (box27686_10_gram720_run32.bind (run row27686Orientation.signs 15 0x52b6b265b562b28182a7b597b297b1978193978391838273817387a1b781)) = box27686_10_gram720_run64 := by decide +kernel

private theorem box27686_10_gram720_run : box27686_10_gram719_left.bind (run row27686Orientation.signs 79 0x52b6b265b562b28182a7b597b297b1978193978391838273817387a1b7819731873192a0a980a9409840b198b19791748193978391838173807387a1b781a081847195419731873190319840917481939783b18391838173807387a14081b398b1849174b793819397838173807387a184909840b3989174819397835273917384a084909840917497838173a073807387a175a184a154a1a471a371a271) = box27686_10_gram720_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x52b6b265b562b28182a7b597b297b1978193978391838273817387a1b7819731873192a0a980a9409840b198b19791748193978391838173807387a1b781a081847195419731873190319840917481939783b18391838173807387a14081b398b1849174b793819397838173807387a184909840b3989174819397835273917384a084909840917497838173a073807387a175a184a154a1a471a371a271 box27686_10_gram720_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x52b6b265b562b28182a7b597b297b1978193978391838273817387a1b7819731873192a0a980a9409840b198b19791748193978391838173807387a1b781a081847195419731873190319840917481939783b18391838173807387a14081 box27686_10_gram720_run32_eq (box27686_10_gram720_run64_eq))

def box27686_10_gram720 : Tree 12 := .close 79 0x52b6b265b562b28182a7b597b297b1978193978391838273817387a1b7819731873192a0a980a9409840b198b19791748193978391838173807387a1b781a081847195419731873190319840917481939783b18391838173807387a14081b398b1849174b793819397838173807387a184909840b3989174819397835273917384a084909840917497838173a073807387a175a184a154a1a471a371a271
private theorem box27686_10_gram720_checked : box27686_10_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram719_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram720_run (by decide +kernel)

private def box27686_10_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram719_right.bind (run row27686Orientation.signs 9 0x954191435471403143a732a775a1a471a371))).map Grid.toRows)
private def box27686_10_gram721_run0 : Option (Grid 12) := box27686_10_gram721_run0Rows.map Grid.ofRows
private theorem box27686_10_gram721_run0_eq : (box27686_10_gram719_right.bind (run row27686Orientation.signs 9 0x954191435471403143a732a775a1a471a371)) = box27686_10_gram721_run0 := by decide +kernel

private theorem box27686_10_gram721_run : box27686_10_gram719_right.bind (run row27686Orientation.signs 9 0x954191435471403143a732a775a1a471a371) = box27686_10_gram721_run0 :=
  box27686_10_gram721_run0_eq

private def box27686_10_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram721_run0 0 0 3 7 (103635526716087) false).map Grid.toRows)
private def box27686_10_gram721_left : Option (Grid 12) := box27686_10_gram721_leftRows.map Grid.ofRows
private theorem box27686_10_gram721_left_eq : splitChild? row27686Orientation.signs box27686_10_gram721_run0 0 0 3 7 (103635526716087) false = box27686_10_gram721_left := by decide +kernel

private def box27686_10_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram721_run0 0 0 3 7 (103635526716087) true).map Grid.toRows)
private def box27686_10_gram721_right : Option (Grid 12) := box27686_10_gram721_rightRows.map Grid.ofRows
private theorem box27686_10_gram721_right_eq : splitChild? row27686Orientation.signs box27686_10_gram721_run0 0 0 3 7 (103635526716087) true = box27686_10_gram721_right := by decide +kernel

private def box27686_10_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram721_left.bind (run row27686Orientation.signs 32 0x218686756175826587a186718571762186b996b861a581938673a65376929672635292a0a980a940984086402130632021a79174849397838573a27382735273807397536453647287a19541403184a042a0327032a78193a07380739143a0726072a371537143717031))).map Grid.toRows)
private def box27686_10_gram722_run0 : Option (Grid 12) := box27686_10_gram722_run0Rows.map Grid.ofRows
private theorem box27686_10_gram722_run0_eq : (box27686_10_gram721_left.bind (run row27686Orientation.signs 32 0x218686756175826587a186718571762186b996b861a581938673a65376929672635292a0a980a940984086402130632021a79174849397838573a27382735273807397536453647287a19541403184a042a0327032a78193a07380739143a0726072a371537143717031)) = box27686_10_gram722_run0 := by decide +kernel

private def box27686_10_gram722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram722_run0.bind (run row27686Orientation.signs 21 0x218686756175826587a186718571762186b996b861a581938673a65376929672635292a0a980a9409840))).map Grid.toRows)
private def box27686_10_gram722_run32 : Option (Grid 12) := box27686_10_gram722_run32Rows.map Grid.ofRows
private theorem box27686_10_gram722_run32_eq : (box27686_10_gram722_run0.bind (run row27686Orientation.signs 21 0x218686756175826587a186718571762186b996b861a581938673a65376929672635292a0a980a9409840)) = box27686_10_gram722_run32 := by decide +kernel

private theorem box27686_10_gram722_run : box27686_10_gram721_left.bind (run row27686Orientation.signs 53 0x218686756175826587a186718571762186b996b861a581938673a65376929672635292a0a980a940984086402130632021a79174849397838573a27382735273807397536453647287a19541403184a042a0327032a78193a07380739143a0726072a371537143717031) = box27686_10_gram722_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x218686756175826587a186718571762186b996b861a581938673a65376929672635292a0a980a940984086402130632021a79174849397838573a27382735273807397536453647287a19541403184a042a0327032a78193a07380739143a0726072a371537143717031 box27686_10_gram722_run0_eq (box27686_10_gram722_run32_eq)

def box27686_10_gram722 : Tree 12 := .close 53 0x218686756175826587a186718571762186b996b861a581938673a65376929672635292a0a980a940984086402130632021a79174849397838573a27382735273807397536453647287a19541403184a042a0327032a78193a07380739143a0726072a371537143717031
private theorem box27686_10_gram722_checked : box27686_10_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram721_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram722_run (by decide +kernel)

private def box27686_10_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram721_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759783867385739753635287a152a19571857195417621984021306320612021a781935273807391437692967287a1a271403184a092a08490a9803270a9409840213043a732a781939783a273a073807397539143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_10_gram723_run0 : Option (Grid 12) := box27686_10_gram723_run0Rows.map Grid.ofRows
private theorem box27686_10_gram723_run0_eq : (box27686_10_gram721_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759783867385739753635287a152a19571857195417621984021306320612021a781935273807391437692967287a1a271403184a092a08490a9803270a9409840213043a732a781939783a273a073807397539143a0726072a3715371437170313270)) = box27686_10_gram723_run0 := by decide +kernel

private def box27686_10_gram723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram723_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b69675867563759783867385739753635287a152a19571857195417621984021306320612021a78193))).map Grid.toRows)
private def box27686_10_gram723_run32 : Option (Grid 12) := box27686_10_gram723_run32Rows.map Grid.ofRows
private theorem box27686_10_gram723_run32_eq : (box27686_10_gram723_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b69675867563759783867385739753635287a152a19571857195417621984021306320612021a78193)) = box27686_10_gram723_run32 := by decide +kernel

private theorem box27686_10_gram723_run : box27686_10_gram721_right.bind (run row27686Orientation.signs 56 0x63b996b8b39898b69675867563759783867385739753635287a152a19571857195417621984021306320612021a781935273807391437692967287a1a271403184a092a08490a9803270a9409840213043a732a781939783a273a073807397539143a0726072a3715371437170313270) = box27686_10_gram723_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b69675867563759783867385739753635287a152a19571857195417621984021306320612021a781935273807391437692967287a1a271403184a092a08490a9803270a9409840213043a732a781939783a273a073807397539143a0726072a3715371437170313270 box27686_10_gram723_run0_eq (box27686_10_gram723_run32_eq)

def box27686_10_gram723 : Tree 12 := .close 56 0x63b996b8b39898b69675867563759783867385739753635287a152a19571857195417621984021306320612021a781935273807391437692967287a1a271403184a092a08490a9803270a9409840213043a732a781939783a273a073807397539143a0726072a3715371437170313270
private theorem box27686_10_gram723_checked : box27686_10_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram721_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram723_run (by decide +kernel)

def box27686_10_gram721 : Tree 12 := .split 9 0x954191435471403143a732a775a1a471a371 3 7 (103635526716087) box27686_10_gram722 box27686_10_gram723
private theorem box27686_10_gram721_checked : box27686_10_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram719_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram721_run box27686_10_gram721_left_eq box27686_10_gram721_right_eq box27686_10_gram722_checked box27686_10_gram723_checked

def box27686_10_gram719 : Tree 12 := .split 21 0x2173403198a084a08490a9803270a940983084a743a7a974a273a0738073a07287a1a471a37163717031 1 10 (100724403282854) box27686_10_gram720 box27686_10_gram721
private theorem box27686_10_gram719_checked : box27686_10_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram718_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram719_run box27686_10_gram719_left_eq box27686_10_gram719_right_eq box27686_10_gram720_checked box27686_10_gram721_checked

private def box27686_10_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram718_right.bind (run row27686Orientation.signs 5 0xa9743270a07297317031))).map Grid.toRows)
private def box27686_10_gram724_run0 : Option (Grid 12) := box27686_10_gram724_run0Rows.map Grid.ofRows
private theorem box27686_10_gram724_run0_eq : (box27686_10_gram718_right.bind (run row27686Orientation.signs 5 0xa9743270a07297317031)) = box27686_10_gram724_run0 := by decide +kernel

private theorem box27686_10_gram724_run : box27686_10_gram718_right.bind (run row27686Orientation.signs 5 0xa9743270a07297317031) = box27686_10_gram724_run0 :=
  box27686_10_gram724_run0_eq

private def box27686_10_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram724_run0 0 0 1 10 (100724403282854) false).map Grid.toRows)
private def box27686_10_gram724_left : Option (Grid 12) := box27686_10_gram724_leftRows.map Grid.ofRows
private theorem box27686_10_gram724_left_eq : splitChild? row27686Orientation.signs box27686_10_gram724_run0 0 0 1 10 (100724403282854) false = box27686_10_gram724_left := by decide +kernel

private def box27686_10_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram724_run0 0 0 1 10 (100724403282854) true).map Grid.toRows)
private def box27686_10_gram724_right : Option (Grid 12) := box27686_10_gram724_rightRows.map Grid.ofRows
private theorem box27686_10_gram724_right_eq : splitChild? row27686Orientation.signs box27686_10_gram724_run0 0 0 1 10 (100724403282854) true = box27686_10_gram724_right := by decide +kernel

private def box27686_10_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram724_left.bind (run row27686Orientation.signs 4 0x765175a154a1a471))).map Grid.toRows)
private def box27686_10_gram725_run0 : Option (Grid 12) := box27686_10_gram725_run0Rows.map Grid.ofRows
private theorem box27686_10_gram725_run0_eq : (box27686_10_gram724_left.bind (run row27686Orientation.signs 4 0x765175a154a1a471)) = box27686_10_gram725_run0 := by decide +kernel

private theorem box27686_10_gram725_run : box27686_10_gram724_left.bind (run row27686Orientation.signs 4 0x765175a154a1a471) = box27686_10_gram725_run0 :=
  box27686_10_gram725_run0_eq

private def box27686_10_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram725_run0 0 0 3 7 (103635526716087) false).map Grid.toRows)
private def box27686_10_gram725_left : Option (Grid 12) := box27686_10_gram725_leftRows.map Grid.ofRows
private theorem box27686_10_gram725_left_eq : splitChild? row27686Orientation.signs box27686_10_gram725_run0 0 0 3 7 (103635526716087) false = box27686_10_gram725_left := by decide +kernel

private def box27686_10_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram725_run0 0 0 3 7 (103635526716087) true).map Grid.toRows)
private def box27686_10_gram725_right : Option (Grid 12) := box27686_10_gram725_rightRows.map Grid.ofRows
private theorem box27686_10_gram725_right_eq : splitChild? row27686Orientation.signs box27686_10_gram725_run0 0 0 3 7 (103635526716087) true = box27686_10_gram725_right := by decide +kernel

private def box27686_10_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram725_left.bind (run row27686Orientation.signs 32 0x6490648086b996b898b664a5a6859675867597838573607287a1a6718671647176218490984061a581738073a6537653635287a1954184a08490632021a7a27352738173217380739143a072607287a140515031327043a7a0735073a37153717031))).map Grid.toRows)
private def box27686_10_gram726_run0 : Option (Grid 12) := box27686_10_gram726_run0Rows.map Grid.ofRows
private theorem box27686_10_gram726_run0_eq : (box27686_10_gram725_left.bind (run row27686Orientation.signs 32 0x6490648086b996b898b664a5a6859675867597838573607287a1a6718671647176218490984061a581738073a6537653635287a1954184a08490632021a7a27352738173217380739143a072607287a140515031327043a7a0735073a37153717031)) = box27686_10_gram726_run0 := by decide +kernel

private def box27686_10_gram726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram726_run0.bind (run row27686Orientation.signs 17 0x6490648086b996b898b664a5a6859675867597838573607287a1a671867164717621))).map Grid.toRows)
private def box27686_10_gram726_run32 : Option (Grid 12) := box27686_10_gram726_run32Rows.map Grid.ofRows
private theorem box27686_10_gram726_run32_eq : (box27686_10_gram726_run0.bind (run row27686Orientation.signs 17 0x6490648086b996b898b664a5a6859675867597838573607287a1a671867164717621)) = box27686_10_gram726_run32 := by decide +kernel

private theorem box27686_10_gram726_run : box27686_10_gram725_left.bind (run row27686Orientation.signs 49 0x6490648086b996b898b664a5a6859675867597838573607287a1a6718671647176218490984061a581738073a6537653635287a1954184a08490632021a7a27352738173217380739143a072607287a140515031327043a7a0735073a37153717031) = box27686_10_gram726_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x6490648086b996b898b664a5a6859675867597838573607287a1a6718671647176218490984061a581738073a6537653635287a1954184a08490632021a7a27352738173217380739143a072607287a140515031327043a7a0735073a37153717031 box27686_10_gram726_run0_eq (box27686_10_gram726_run32_eq)

def box27686_10_gram726 : Tree 12 := .close 49 0x6490648086b996b898b664a5a6859675867597838573607287a1a6718671647176218490984061a581738073a6537653635287a1954184a08490632021a7a27352738173217380739143a072607287a140515031327043a7a0735073a37153717031
private theorem box27686_10_gram726_checked : box27686_10_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram725_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram726_run (by decide +kernel)

private def box27686_10_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram725_right.bind (run row27686Orientation.signs 32 0x861086b996b898b69675867561759783857380736072862176219840864021a761a5a6537653635287a1a27184a08490632021a7a0726072a271405195412130827352738173807376536453914387a150a13270632043a732a7a0735073a0726072a3716371537170313270))).map Grid.toRows)
private def box27686_10_gram727_run0 : Option (Grid 12) := box27686_10_gram727_run0Rows.map Grid.ofRows
private theorem box27686_10_gram727_run0_eq : (box27686_10_gram725_right.bind (run row27686Orientation.signs 32 0x861086b996b898b69675867561759783857380736072862176219840864021a761a5a6537653635287a1a27184a08490632021a7a0726072a271405195412130827352738173807376536453914387a150a13270632043a732a7a0735073a0726072a3716371537170313270)) = box27686_10_gram727_run0 := by decide +kernel

private def box27686_10_gram727_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram727_run0.bind (run row27686Orientation.signs 22 0x861086b996b898b69675867561759783857380736072862176219840864021a761a5a6537653635287a1a271))).map Grid.toRows)
private def box27686_10_gram727_run32 : Option (Grid 12) := box27686_10_gram727_run32Rows.map Grid.ofRows
private theorem box27686_10_gram727_run32_eq : (box27686_10_gram727_run0.bind (run row27686Orientation.signs 22 0x861086b996b898b69675867561759783857380736072862176219840864021a761a5a6537653635287a1a271)) = box27686_10_gram727_run32 := by decide +kernel

private theorem box27686_10_gram727_run : box27686_10_gram725_right.bind (run row27686Orientation.signs 54 0x861086b996b898b69675867561759783857380736072862176219840864021a761a5a6537653635287a1a27184a08490632021a7a0726072a271405195412130827352738173807376536453914387a150a13270632043a732a7a0735073a0726072a3716371537170313270) = box27686_10_gram727_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x861086b996b898b69675867561759783857380736072862176219840864021a761a5a6537653635287a1a27184a08490632021a7a0726072a271405195412130827352738173807376536453914387a150a13270632043a732a7a0735073a0726072a3716371537170313270 box27686_10_gram727_run0_eq (box27686_10_gram727_run32_eq)

def box27686_10_gram727 : Tree 12 := .close 54 0x861086b996b898b69675867561759783857380736072862176219840864021a761a5a6537653635287a1a27184a08490632021a7a0726072a271405195412130827352738173807376536453914387a150a13270632043a732a7a0735073a0726072a3716371537170313270
private theorem box27686_10_gram727_checked : box27686_10_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram725_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram727_run (by decide +kernel)

def box27686_10_gram725 : Tree 12 := .split 4 0x765175a154a1a471 3 7 (103635526716087) box27686_10_gram726 box27686_10_gram727
private theorem box27686_10_gram725_checked : box27686_10_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram724_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram725_run box27686_10_gram725_left_eq box27686_10_gram725_right_eq box27686_10_gram726_checked box27686_10_gram727_checked

private def box27686_10_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram724_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762161a5a62121a761a5a271a621984021306320321021a7615252a1a27184a084902130321021a7a2714051954150312130321021a797835273507391435371a27198a0a940213043a732a721a7a273a073807387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_10_gram728_run0 : Option (Grid 12) := box27686_10_gram728_run0Rows.map Grid.ofRows
private theorem box27686_10_gram728_run0_eq : (box27686_10_gram724_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762161a5a62121a761a5a271a621984021306320321021a7615252a1a27184a084902130321021a7a2714051954150312130321021a797835273507391435371a27198a0a940213043a732a721a7a273a073807387a175a154a150a1a471a371)) = box27686_10_gram728_run0 := by decide +kernel

private def box27686_10_gram728_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram728_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b6967563758671762161a5a62121a761a5a271a621984021306320321021a7615252a1a27184a0))).map Grid.toRows)
private def box27686_10_gram728_run32 : Option (Grid 12) := box27686_10_gram728_run32Rows.map Grid.ofRows
private theorem box27686_10_gram728_run32_eq : (box27686_10_gram728_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b6967563758671762161a5a62121a761a5a271a621984021306320321021a7615252a1a27184a0)) = box27686_10_gram728_run32 := by decide +kernel

private theorem box27686_10_gram728_run : box27686_10_gram724_right.bind (run row27686Orientation.signs 55 0x63b996b8b39898b6967563758671762161a5a62121a761a5a271a621984021306320321021a7615252a1a27184a084902130321021a7a2714051954150312130321021a797835273507391435371a27198a0a940213043a732a721a7a273a073807387a175a154a150a1a471a371) = box27686_10_gram728_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63b996b8b39898b6967563758671762161a5a62121a761a5a271a621984021306320321021a7615252a1a27184a084902130321021a7a2714051954150312130321021a797835273507391435371a27198a0a940213043a732a721a7a273a073807387a175a154a150a1a471a371 box27686_10_gram728_run0_eq (box27686_10_gram728_run32_eq)

def box27686_10_gram728 : Tree 12 := .close 55 0x63b996b8b39898b6967563758671762161a5a62121a761a5a271a621984021306320321021a7615252a1a27184a084902130321021a7a2714051954150312130321021a797835273507391435371a27198a0a940213043a732a721a7a273a073807387a175a154a150a1a471a371
private theorem box27686_10_gram728_checked : box27686_10_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram724_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram728_run (by decide +kernel)

def box27686_10_gram724 : Tree 12 := .split 5 0xa9743270a07297317031 1 10 (100724403282854) box27686_10_gram725 box27686_10_gram728
private theorem box27686_10_gram724_checked : box27686_10_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram718_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram724_run box27686_10_gram724_left_eq box27686_10_gram724_right_eq box27686_10_gram725_checked box27686_10_gram728_checked

def box27686_10_gram718 : Tree 12 := .split 1 0x9230 1 7 (-30660818386996) box27686_10_gram719 box27686_10_gram724
theorem box27686_10_gram718_checked : box27686_10_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram706_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram718_run box27686_10_gram718_left_eq box27686_10_gram718_right_eq box27686_10_gram719_checked box27686_10_gram724_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
