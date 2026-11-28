module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram2333_run : box27686_25_gram2315_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2315_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2315_right

private def box27686_25_gram2333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2315_right 0 0 1 7 (-40156018470962) false).map Grid.toRows)
private def box27686_25_gram2333_left : Option (Grid 12) := box27686_25_gram2333_leftRows.map Grid.ofRows
private theorem box27686_25_gram2333_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2315_right 0 0 1 7 (-40156018470962) false = box27686_25_gram2333_left := by decide +kernel

private def box27686_25_gram2333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2315_right 0 0 1 7 (-40156018470962) true).map Grid.toRows)
private def box27686_25_gram2333_right : Option (Grid 12) := box27686_25_gram2333_rightRows.map Grid.ofRows
private theorem box27686_25_gram2333_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2315_right 0 0 1 7 (-40156018470962) true = box27686_25_gram2333_right := by decide +kernel

private def box27686_25_gram2334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2333_left.bind (run row27686Orientation.signs 9 0x21303210a271a0512130504375a143713271))).map Grid.toRows)
private def box27686_25_gram2334_run0 : Option (Grid 12) := box27686_25_gram2334_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2334_run0_eq : (box27686_25_gram2333_left.bind (run row27686Orientation.signs 9 0x21303210a271a0512130504375a143713271)) = box27686_25_gram2334_run0 := by decide +kernel

private theorem box27686_25_gram2334_run : box27686_25_gram2333_left.bind (run row27686Orientation.signs 9 0x21303210a271a0512130504375a143713271) = box27686_25_gram2334_run0 :=
  box27686_25_gram2334_run0_eq

private def box27686_25_gram2334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2334_run0 0 0 3 7 (125944113576710) false).map Grid.toRows)
private def box27686_25_gram2334_left : Option (Grid 12) := box27686_25_gram2334_leftRows.map Grid.ofRows
private theorem box27686_25_gram2334_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2334_run0 0 0 3 7 (125944113576710) false = box27686_25_gram2334_left := by decide +kernel

private def box27686_25_gram2334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2334_run0 0 0 3 7 (125944113576710) true).map Grid.toRows)
private def box27686_25_gram2334_right : Option (Grid 12) := box27686_25_gram2334_rightRows.map Grid.ofRows
private theorem box27686_25_gram2334_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2334_run0 0 0 3 7 (125944113576710) true = box27686_25_gram2334_right := by decide +kernel

private def box27686_25_gram2335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2334_left.bind (run row27686Orientation.signs 3 0x503153717031))).map Grid.toRows)
private def box27686_25_gram2335_run0 : Option (Grid 12) := box27686_25_gram2335_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2335_run0_eq : (box27686_25_gram2334_left.bind (run row27686Orientation.signs 3 0x503153717031)) = box27686_25_gram2335_run0 := by decide +kernel

private theorem box27686_25_gram2335_run : box27686_25_gram2334_left.bind (run row27686Orientation.signs 3 0x503153717031) = box27686_25_gram2335_run0 :=
  box27686_25_gram2335_run0_eq

private def box27686_25_gram2335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2335_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram2335_left : Option (Grid 12) := box27686_25_gram2335_leftRows.map Grid.ofRows
private theorem box27686_25_gram2335_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2335_run0 0 0 1 10 (106521794291261) false = box27686_25_gram2335_left := by decide +kernel

private def box27686_25_gram2335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2335_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram2335_right : Option (Grid 12) := box27686_25_gram2335_rightRows.map Grid.ofRows
private theorem box27686_25_gram2335_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2335_run0 0 0 1 10 (106521794291261) true = box27686_25_gram2335_right := by decide +kernel

private def box27686_25_gram2336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2335_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_25_gram2336_run0 : Option (Grid 12) := box27686_25_gram2336_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2336_run0_eq : (box27686_25_gram2335_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_25_gram2336_run0 := by decide +kernel

private theorem box27686_25_gram2336_run : box27686_25_gram2335_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_25_gram2336_run0 :=
  box27686_25_gram2336_run0_eq

private def box27686_25_gram2336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2336_run0 0 0 1 7 (-46666535530904) false).map Grid.toRows)
private def box27686_25_gram2336_left : Option (Grid 12) := box27686_25_gram2336_leftRows.map Grid.ofRows
private theorem box27686_25_gram2336_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2336_run0 0 0 1 7 (-46666535530904) false = box27686_25_gram2336_left := by decide +kernel

private def box27686_25_gram2336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2336_run0 0 0 1 7 (-46666535530904) true).map Grid.toRows)
private def box27686_25_gram2336_right : Option (Grid 12) := box27686_25_gram2336_rightRows.map Grid.ofRows
private theorem box27686_25_gram2336_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2336_run0 0 0 1 7 (-46666535530904) true = box27686_25_gram2336_right := by decide +kernel

private def box27686_25_gram2337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2336_left.bind (run row27686Orientation.signs 32 0x86b996b8967586759783957185719541854197318621762198402130615287a152a140815471527184a082a08490327021308173a0738073765391439043637287a175a1a4718471a37153714371327176517051873175317031))).map Grid.toRows)
private def box27686_25_gram2337_run0 : Option (Grid 12) := box27686_25_gram2337_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2337_run0_eq : (box27686_25_gram2336_left.bind (run row27686Orientation.signs 32 0x86b996b8967586759783957185719541854197318621762198402130615287a152a140815471527184a082a08490327021308173a0738073765391439043637287a175a1a4718471a37153714371327176517051873175317031)) = box27686_25_gram2337_run0 := by decide +kernel

private def box27686_25_gram2337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2337_run0.bind (run row27686Orientation.signs 13 0x86b996b896758675978395718571954185419731862176219840))).map Grid.toRows)
private def box27686_25_gram2337_run32 : Option (Grid 12) := box27686_25_gram2337_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2337_run32_eq : (box27686_25_gram2337_run0.bind (run row27686Orientation.signs 13 0x86b996b896758675978395718571954185419731862176219840)) = box27686_25_gram2337_run32 := by decide +kernel

private theorem box27686_25_gram2337_run : box27686_25_gram2336_left.bind (run row27686Orientation.signs 45 0x86b996b8967586759783957185719541854197318621762198402130615287a152a140815471527184a082a08490327021308173a0738073765391439043637287a175a1a4718471a37153714371327176517051873175317031) = box27686_25_gram2337_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x86b996b8967586759783957185719541854197318621762198402130615287a152a140815471527184a082a08490327021308173a0738073765391439043637287a175a1a4718471a37153714371327176517051873175317031 box27686_25_gram2337_run0_eq (box27686_25_gram2337_run32_eq)

def box27686_25_gram2337 : Tree 12 := .close 45 0x86b996b8967586759783957185719541854197318621762198402130615287a152a140815471527184a082a08490327021308173a0738073765391439043637287a175a1a4718471a37153714371327176517051873175317031
private theorem box27686_25_gram2337_checked : box27686_25_gram2337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2336_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2337_run (by decide +kernel)

private def box27686_25_gram2338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2336_right.bind (run row27686Orientation.signs 32 0x8621618086b996b89675867561759783607382718541862176219840632061a576929571857195419731a62184a092a082a08490a980a940213081738073914390436072615287a152a15471a271527170514031602184a021a0327043a7a07375a1a471a37163714371a27187317031))).map Grid.toRows)
private def box27686_25_gram2338_run0 : Option (Grid 12) := box27686_25_gram2338_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2338_run0_eq : (box27686_25_gram2336_right.bind (run row27686Orientation.signs 32 0x8621618086b996b89675867561759783607382718541862176219840632061a576929571857195419731a62184a092a082a08490a980a940213081738073914390436072615287a152a15471a271527170514031602184a021a0327043a7a07375a1a471a37163714371a27187317031)) = box27686_25_gram2338_run0 := by decide +kernel

private def box27686_25_gram2338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2338_run0.bind (run row27686Orientation.signs 24 0x8621618086b996b89675867561759783607382718541862176219840632061a576929571857195419731a62184a092a0))).map Grid.toRows)
private def box27686_25_gram2338_run32 : Option (Grid 12) := box27686_25_gram2338_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2338_run32_eq : (box27686_25_gram2338_run0.bind (run row27686Orientation.signs 24 0x8621618086b996b89675867561759783607382718541862176219840632061a576929571857195419731a62184a092a0)) = box27686_25_gram2338_run32 := by decide +kernel

private theorem box27686_25_gram2338_run : box27686_25_gram2336_right.bind (run row27686Orientation.signs 56 0x8621618086b996b89675867561759783607382718541862176219840632061a576929571857195419731a62184a092a082a08490a980a940213081738073914390436072615287a152a15471a271527170514031602184a021a0327043a7a07375a1a471a37163714371a27187317031) = box27686_25_gram2338_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x8621618086b996b89675867561759783607382718541862176219840632061a576929571857195419731a62184a092a082a08490a980a940213081738073914390436072615287a152a15471a271527170514031602184a021a0327043a7a07375a1a471a37163714371a27187317031 box27686_25_gram2338_run0_eq (box27686_25_gram2338_run32_eq)

def box27686_25_gram2338 : Tree 12 := .close 56 0x8621618086b996b89675867561759783607382718541862176219840632061a576929571857195419731a62184a092a082a08490a980a940213081738073914390436072615287a152a15471a271527170514031602184a021a0327043a7a07375a1a471a37163714371a27187317031
private theorem box27686_25_gram2338_checked : box27686_25_gram2338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2336_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2338_run (by decide +kernel)

def box27686_25_gram2336 : Tree 12 := .split 1 0xa051 1 7 (-46666535530904) box27686_25_gram2337 box27686_25_gram2338
private theorem box27686_25_gram2336_checked : box27686_25_gram2336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2335_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2336_run box27686_25_gram2336_left_eq box27686_25_gram2336_right_eq box27686_25_gram2337_checked box27686_25_gram2338_checked

private def box27686_25_gram2339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2335_right.bind (run row27686Orientation.signs 10 0x327087a17051405187a375a154a1a471a371a051))).map Grid.toRows)
private def box27686_25_gram2339_run0 : Option (Grid 12) := box27686_25_gram2339_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2339_run0_eq : (box27686_25_gram2335_right.bind (run row27686Orientation.signs 10 0x327087a17051405187a375a154a1a471a371a051)) = box27686_25_gram2339_run0 := by decide +kernel

private theorem box27686_25_gram2339_run : box27686_25_gram2335_right.bind (run row27686Orientation.signs 10 0x327087a17051405187a375a154a1a471a371a051) = box27686_25_gram2339_run0 :=
  box27686_25_gram2339_run0_eq

private def box27686_25_gram2339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2339_run0 0 0 1 7 (-46666535530904) false).map Grid.toRows)
private def box27686_25_gram2339_left : Option (Grid 12) := box27686_25_gram2339_leftRows.map Grid.ofRows
private theorem box27686_25_gram2339_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2339_run0 0 0 1 7 (-46666535530904) false = box27686_25_gram2339_left := by decide +kernel

private def box27686_25_gram2339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2339_run0 0 0 1 7 (-46666535530904) true).map Grid.toRows)
private def box27686_25_gram2339_right : Option (Grid 12) := box27686_25_gram2339_rightRows.map Grid.ofRows
private theorem box27686_25_gram2339_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2339_run0 0 0 1 7 (-46666535530904) true = box27686_25_gram2339_right := by decide +kernel

private def box27686_25_gram2340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2339_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867585939753984387a19571435195418621762184a082a02130851081937653984391438043615254715371527143515431503198a084a03270a9402130632043a7a073807375a1a4715471a37153713271705175317031))).map Grid.toRows)
private def box27686_25_gram2340_run0 : Option (Grid 12) := box27686_25_gram2340_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2340_run0_eq : (box27686_25_gram2339_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867585939753984387a19571435195418621762184a082a02130851081937653984391438043615254715371527143515431503198a084a03270a9402130632043a7a073807375a1a4715471a37153713271705175317031)) = box27686_25_gram2340_run0 := by decide +kernel

private def box27686_25_gram2340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2340_run0.bind (run row27686Orientation.signs 16 0x86b996b898b69675867585939753984387a19571435195418621762184a082a0))).map Grid.toRows)
private def box27686_25_gram2340_run32 : Option (Grid 12) := box27686_25_gram2340_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2340_run32_eq : (box27686_25_gram2340_run0.bind (run row27686Orientation.signs 16 0x86b996b898b69675867585939753984387a19571435195418621762184a082a0)) = box27686_25_gram2340_run32 := by decide +kernel

private theorem box27686_25_gram2340_run : box27686_25_gram2339_left.bind (run row27686Orientation.signs 48 0x86b996b898b69675867585939753984387a19571435195418621762184a082a02130851081937653984391438043615254715371527143515431503198a084a03270a9402130632043a7a073807375a1a4715471a37153713271705175317031) = box27686_25_gram2340_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x86b996b898b69675867585939753984387a19571435195418621762184a082a02130851081937653984391438043615254715371527143515431503198a084a03270a9402130632043a7a073807375a1a4715471a37153713271705175317031 box27686_25_gram2340_run0_eq (box27686_25_gram2340_run32_eq)

def box27686_25_gram2340 : Tree 12 := .close 48 0x86b996b898b69675867585939753984387a19571435195418621762184a082a02130851081937653984391438043615254715371527143515431503198a084a03270a9402130632043a7a073807375a1a4715471a37153713271705175317031
private theorem box27686_25_gram2340_checked : box27686_25_gram2340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2339_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2340_run (by decide +kernel)

private def box27686_25_gram2341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2339_right.bind (run row27686Orientation.signs 32 0x108381a280a2a2718261213086b996b89675867561758593954186217621327098402130857390437692615252a19571547153715271705197419231403184a092a082a084903270a940213032a7a0738073914375a1a471a3714371a271705197317031))).map Grid.toRows)
private def box27686_25_gram2341_run0 : Option (Grid 12) := box27686_25_gram2341_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2341_run0_eq : (box27686_25_gram2339_right.bind (run row27686Orientation.signs 32 0x108381a280a2a2718261213086b996b89675867561758593954186217621327098402130857390437692615252a19571547153715271705197419231403184a092a082a084903270a940213032a7a0738073914375a1a471a3714371a271705197317031)) = box27686_25_gram2341_run0 := by decide +kernel

private def box27686_25_gram2341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2341_run0.bind (run row27686Orientation.signs 18 0x108381a280a2a2718261213086b996b89675867561758593954186217621327098402130))).map Grid.toRows)
private def box27686_25_gram2341_run32 : Option (Grid 12) := box27686_25_gram2341_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2341_run32_eq : (box27686_25_gram2341_run0.bind (run row27686Orientation.signs 18 0x108381a280a2a2718261213086b996b89675867561758593954186217621327098402130)) = box27686_25_gram2341_run32 := by decide +kernel

private theorem box27686_25_gram2341_run : box27686_25_gram2339_right.bind (run row27686Orientation.signs 50 0x108381a280a2a2718261213086b996b89675867561758593954186217621327098402130857390437692615252a19571547153715271705197419231403184a092a082a084903270a940213032a7a0738073914375a1a471a3714371a271705197317031) = box27686_25_gram2341_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x108381a280a2a2718261213086b996b89675867561758593954186217621327098402130857390437692615252a19571547153715271705197419231403184a092a082a084903270a940213032a7a0738073914375a1a471a3714371a271705197317031 box27686_25_gram2341_run0_eq (box27686_25_gram2341_run32_eq)

def box27686_25_gram2341 : Tree 12 := .close 50 0x108381a280a2a2718261213086b996b89675867561758593954186217621327098402130857390437692615252a19571547153715271705197419231403184a092a082a084903270a940213032a7a0738073914375a1a471a3714371a271705197317031
private theorem box27686_25_gram2341_checked : box27686_25_gram2341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2339_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2341_run (by decide +kernel)

def box27686_25_gram2339 : Tree 12 := .split 10 0x327087a17051405187a375a154a1a471a371a051 1 7 (-46666535530904) box27686_25_gram2340 box27686_25_gram2341
private theorem box27686_25_gram2339_checked : box27686_25_gram2339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2335_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2339_run box27686_25_gram2339_left_eq box27686_25_gram2339_right_eq box27686_25_gram2340_checked box27686_25_gram2341_checked

def box27686_25_gram2335 : Tree 12 := .split 3 0x503153717031 1 10 (106521794291261) box27686_25_gram2336 box27686_25_gram2339
private theorem box27686_25_gram2335_checked : box27686_25_gram2335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2334_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2335_run box27686_25_gram2335_left_eq box27686_25_gram2335_right_eq box27686_25_gram2336_checked box27686_25_gram2339_checked

private def box27686_25_gram2342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2334_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759541973154318621762198306175827380739143904387a1762121303210765387a26372615282a1a271527182a0213082a7a07380735471a3715371437132717651873175317031))).map Grid.toRows)
private def box27686_25_gram2342_run0 : Option (Grid 12) := box27686_25_gram2342_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2342_run0_eq : (box27686_25_gram2334_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759541973154318621762198306175827380739143904387a1762121303210765387a26372615282a1a271527182a0213082a7a07380735471a3715371437132717651873175317031)) = box27686_25_gram2342_run0 := by decide +kernel

private def box27686_25_gram2342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2342_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696759541973154318621))).map Grid.toRows)
private def box27686_25_gram2342_run32 : Option (Grid 12) := box27686_25_gram2342_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2342_run32_eq : (box27686_25_gram2342_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696759541973154318621)) = box27686_25_gram2342_run32 := by decide +kernel

private theorem box27686_25_gram2342_run : box27686_25_gram2334_right.bind (run row27686Orientation.signs 40 0x86b996b898b696759541973154318621762198306175827380739143904387a1762121303210765387a26372615282a1a271527182a0213082a7a07380735471a3715371437132717651873175317031) = box27686_25_gram2342_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b696759541973154318621762198306175827380739143904387a1762121303210765387a26372615282a1a271527182a0213082a7a07380735471a3715371437132717651873175317031 box27686_25_gram2342_run0_eq (box27686_25_gram2342_run32_eq)

def box27686_25_gram2342 : Tree 12 := .close 40 0x86b996b898b696759541973154318621762198306175827380739143904387a1762121303210765387a26372615282a1a271527182a0213082a7a07380735471a3715371437132717651873175317031
private theorem box27686_25_gram2342_checked : box27686_25_gram2342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2334_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2342_run (by decide +kernel)

def box27686_25_gram2334 : Tree 12 := .split 9 0x21303210a271a0512130504375a143713271 3 7 (125944113576710) box27686_25_gram2335 box27686_25_gram2342
private theorem box27686_25_gram2334_checked : box27686_25_gram2334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2333_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2334_run box27686_25_gram2334_left_eq box27686_25_gram2334_right_eq box27686_25_gram2335_checked box27686_25_gram2342_checked

private theorem box27686_25_gram2343_run : box27686_25_gram2333_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2333_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2333_right

private def box27686_25_gram2343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2333_right 0 0 3 7 (125944113576710) false).map Grid.toRows)
private def box27686_25_gram2343_left : Option (Grid 12) := box27686_25_gram2343_leftRows.map Grid.ofRows
private theorem box27686_25_gram2343_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2333_right 0 0 3 7 (125944113576710) false = box27686_25_gram2343_left := by decide +kernel

private def box27686_25_gram2343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2333_right 0 0 3 7 (125944113576710) true).map Grid.toRows)
private def box27686_25_gram2343_right : Option (Grid 12) := box27686_25_gram2343_rightRows.map Grid.ofRows
private theorem box27686_25_gram2343_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2333_right 0 0 3 7 (125944113576710) true = box27686_25_gram2343_right := by decide +kernel

private def box27686_25_gram2344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2343_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031))).map Grid.toRows)
private def box27686_25_gram2344_run0 : Option (Grid 12) := box27686_25_gram2344_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2344_run0_eq : (box27686_25_gram2343_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031)) = box27686_25_gram2344_run0 := by decide +kernel

private theorem box27686_25_gram2344_run : box27686_25_gram2343_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031) = box27686_25_gram2344_run0 :=
  box27686_25_gram2344_run0_eq

private def box27686_25_gram2344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2344_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram2344_left : Option (Grid 12) := box27686_25_gram2344_leftRows.map Grid.ofRows
private theorem box27686_25_gram2344_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2344_run0 0 0 1 10 (106521794291261) false = box27686_25_gram2344_left := by decide +kernel

private def box27686_25_gram2344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2344_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram2344_right : Option (Grid 12) := box27686_25_gram2344_rightRows.map Grid.ofRows
private theorem box27686_25_gram2344_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2344_run0 0 0 1 10 (106521794291261) true = box27686_25_gram2344_right := by decide +kernel

private def box27686_25_gram2345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2344_left.bind (run row27686Orientation.signs 3 0x4390403143a7))).map Grid.toRows)
private def box27686_25_gram2345_run0 : Option (Grid 12) := box27686_25_gram2345_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2345_run0_eq : (box27686_25_gram2344_left.bind (run row27686Orientation.signs 3 0x4390403143a7)) = box27686_25_gram2345_run0 := by decide +kernel

private theorem box27686_25_gram2345_run : box27686_25_gram2344_left.bind (run row27686Orientation.signs 3 0x4390403143a7) = box27686_25_gram2345_run0 :=
  box27686_25_gram2345_run0_eq

private def box27686_25_gram2345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2345_run0 0 0 1 7 (-33645501411020) false).map Grid.toRows)
private def box27686_25_gram2345_left : Option (Grid 12) := box27686_25_gram2345_leftRows.map Grid.ofRows
private theorem box27686_25_gram2345_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2345_run0 0 0 1 7 (-33645501411020) false = box27686_25_gram2345_left := by decide +kernel

private def box27686_25_gram2345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2345_run0 0 0 1 7 (-33645501411020) true).map Grid.toRows)
private def box27686_25_gram2345_right : Option (Grid 12) := box27686_25_gram2345_rightRows.map Grid.ofRows
private theorem box27686_25_gram2345_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2345_run0 0 0 1 7 (-33645501411020) true = box27686_25_gram2345_right := by decide +kernel

private def box27686_25_gram2346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2345_left.bind (run row27686Orientation.signs 32 0x98b696758671762186b996b8967586756175867363727621984061a576928541a62184a092a0a940615252a18571a27152714051954150312130547153719741327032a78173a0738073914390435043a07287a175a1a471a371637143717031))).map Grid.toRows)
private def box27686_25_gram2346_run0 : Option (Grid 12) := box27686_25_gram2346_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2346_run0_eq : (box27686_25_gram2345_left.bind (run row27686Orientation.signs 32 0x98b696758671762186b996b8967586756175867363727621984061a576928541a62184a092a0a940615252a18571a27152714051954150312130547153719741327032a78173a0738073914390435043a07287a175a1a471a371637143717031)) = box27686_25_gram2346_run0 := by decide +kernel

private def box27686_25_gram2346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2346_run0.bind (run row27686Orientation.signs 16 0x98b696758671762186b996b8967586756175867363727621984061a576928541))).map Grid.toRows)
private def box27686_25_gram2346_run32 : Option (Grid 12) := box27686_25_gram2346_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2346_run32_eq : (box27686_25_gram2346_run0.bind (run row27686Orientation.signs 16 0x98b696758671762186b996b8967586756175867363727621984061a576928541)) = box27686_25_gram2346_run32 := by decide +kernel

private theorem box27686_25_gram2346_run : box27686_25_gram2345_left.bind (run row27686Orientation.signs 48 0x98b696758671762186b996b8967586756175867363727621984061a576928541a62184a092a0a940615252a18571a27152714051954150312130547153719741327032a78173a0738073914390435043a07287a175a1a471a371637143717031) = box27686_25_gram2346_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b696758671762186b996b8967586756175867363727621984061a576928541a62184a092a0a940615252a18571a27152714051954150312130547153719741327032a78173a0738073914390435043a07287a175a1a471a371637143717031 box27686_25_gram2346_run0_eq (box27686_25_gram2346_run32_eq)

def box27686_25_gram2346 : Tree 12 := .close 48 0x98b696758671762186b996b8967586756175867363727621984061a576928541a62184a092a0a940615252a18571a27152714051954150312130547153719741327032a78173a0738073914390435043a07287a175a1a471a371637143717031
private theorem box27686_25_gram2346_checked : box27686_25_gram2346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2345_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2346_run (by decide +kernel)

private def box27686_25_gram2347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2345_right.bind (run row27686Orientation.signs 32 0x98b6967586719571762198a0a9402130321086b996b8967586756175859386736352a9715271974195419731762198a021306320321021a77692615252a1a9719571857154715371a2715271923192a02130321032a721a7a9744093a073807391439043a072607287a175a1a471a37163714371a271974197317031))).map Grid.toRows)
private def box27686_25_gram2347_run0 : Option (Grid 12) := box27686_25_gram2347_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2347_run0_eq : (box27686_25_gram2345_right.bind (run row27686Orientation.signs 32 0x98b6967586719571762198a0a9402130321086b996b8967586756175859386736352a9715271974195419731762198a021306320321021a77692615252a1a9719571857154715371a2715271923192a02130321032a721a7a9744093a073807391439043a072607287a175a1a471a37163714371a271974197317031)) = box27686_25_gram2347_run0 := by decide +kernel

private def box27686_25_gram2347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2347_run0.bind (run row27686Orientation.signs 30 0x98b6967586719571762198a0a9402130321086b996b8967586756175859386736352a9715271974195419731762198a021306320321021a776926152))).map Grid.toRows)
private def box27686_25_gram2347_run32 : Option (Grid 12) := box27686_25_gram2347_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2347_run32_eq : (box27686_25_gram2347_run0.bind (run row27686Orientation.signs 30 0x98b6967586719571762198a0a9402130321086b996b8967586756175859386736352a9715271974195419731762198a021306320321021a776926152)) = box27686_25_gram2347_run32 := by decide +kernel

private theorem box27686_25_gram2347_run : box27686_25_gram2345_right.bind (run row27686Orientation.signs 62 0x98b6967586719571762198a0a9402130321086b996b8967586756175859386736352a9715271974195419731762198a021306320321021a77692615252a1a9719571857154715371a2715271923192a02130321032a721a7a9744093a073807391439043a072607287a175a1a471a37163714371a271974197317031) = box27686_25_gram2347_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x98b6967586719571762198a0a9402130321086b996b8967586756175859386736352a9715271974195419731762198a021306320321021a77692615252a1a9719571857154715371a2715271923192a02130321032a721a7a9744093a073807391439043a072607287a175a1a471a37163714371a271974197317031 box27686_25_gram2347_run0_eq (box27686_25_gram2347_run32_eq)

def box27686_25_gram2347 : Tree 12 := .close 62 0x98b6967586719571762198a0a9402130321086b996b8967586756175859386736352a9715271974195419731762198a021306320321021a77692615252a1a9719571857154715371a2715271923192a02130321032a721a7a9744093a073807391439043a072607287a175a1a471a37163714371a271974197317031
private theorem box27686_25_gram2347_checked : box27686_25_gram2347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2345_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2347_run (by decide +kernel)

def box27686_25_gram2345 : Tree 12 := .split 3 0x4390403143a7 1 7 (-33645501411020) box27686_25_gram2346 box27686_25_gram2347
private theorem box27686_25_gram2345_checked : box27686_25_gram2345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2344_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2345_run box27686_25_gram2345_left_eq box27686_25_gram2345_right_eq box27686_25_gram2346_checked box27686_25_gram2347_checked

private def box27686_25_gram2348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2344_right.bind (run row27686Orientation.signs 32 0x86b996b898b69832967186719731762192a0a940617587a382a38273a073a3727621a3212130321021a7615252a1a2715271a05140512130321021a7507376a2a271213032a775a154a1a471a371a941))).map Grid.toRows)
private def box27686_25_gram2348_run0 : Option (Grid 12) := box27686_25_gram2348_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2348_run0_eq : (box27686_25_gram2344_right.bind (run row27686Orientation.signs 32 0x86b996b898b69832967186719731762192a0a940617587a382a38273a073a3727621a3212130321021a7615252a1a2715271a05140512130321021a7507376a2a271213032a775a154a1a471a371a941)) = box27686_25_gram2348_run0 := by decide +kernel

private def box27686_25_gram2348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2348_run0.bind (run row27686Orientation.signs 8 0x86b996b898b698329671867197317621))).map Grid.toRows)
private def box27686_25_gram2348_run32 : Option (Grid 12) := box27686_25_gram2348_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2348_run32_eq : (box27686_25_gram2348_run0.bind (run row27686Orientation.signs 8 0x86b996b898b698329671867197317621)) = box27686_25_gram2348_run32 := by decide +kernel

private theorem box27686_25_gram2348_run : box27686_25_gram2344_right.bind (run row27686Orientation.signs 40 0x86b996b898b69832967186719731762192a0a940617587a382a38273a073a3727621a3212130321021a7615252a1a2715271a05140512130321021a7507376a2a271213032a775a154a1a471a371a941) = box27686_25_gram2348_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b69832967186719731762192a0a940617587a382a38273a073a3727621a3212130321021a7615252a1a2715271a05140512130321021a7507376a2a271213032a775a154a1a471a371a941 box27686_25_gram2348_run0_eq (box27686_25_gram2348_run32_eq)

def box27686_25_gram2348 : Tree 12 := .close 40 0x86b996b898b69832967186719731762192a0a940617587a382a38273a073a3727621a3212130321021a7615252a1a2715271a05140512130321021a7507376a2a271213032a775a154a1a471a371a941
private theorem box27686_25_gram2348_checked : box27686_25_gram2348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2344_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2348_run (by decide +kernel)

def box27686_25_gram2344 : Tree 12 := .split 5 0x2130327032a7a3717031 1 10 (106521794291261) box27686_25_gram2345 box27686_25_gram2348
private theorem box27686_25_gram2344_checked : box27686_25_gram2344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2343_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2344_run box27686_25_gram2344_left_eq box27686_25_gram2344_right_eq box27686_25_gram2345_checked box27686_25_gram2348_checked

private def box27686_25_gram2349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2343_right.bind (run row27686Orientation.signs 14 0x9741213032102130321091439043213032a75043a371437197317031))).map Grid.toRows)
private def box27686_25_gram2349_run0 : Option (Grid 12) := box27686_25_gram2349_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2349_run0_eq : (box27686_25_gram2343_right.bind (run row27686Orientation.signs 14 0x9741213032102130321091439043213032a75043a371437197317031)) = box27686_25_gram2349_run0 := by decide +kernel

private theorem box27686_25_gram2349_run : box27686_25_gram2343_right.bind (run row27686Orientation.signs 14 0x9741213032102130321091439043213032a75043a371437197317031) = box27686_25_gram2349_run0 :=
  box27686_25_gram2349_run0_eq

private def box27686_25_gram2349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2349_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram2349_left : Option (Grid 12) := box27686_25_gram2349_leftRows.map Grid.ofRows
private theorem box27686_25_gram2349_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2349_run0 0 0 1 10 (106521794291261) false = box27686_25_gram2349_left := by decide +kernel

private def box27686_25_gram2349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2349_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram2349_right : Option (Grid 12) := box27686_25_gram2349_rightRows.map Grid.ofRows
private theorem box27686_25_gram2349_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2349_run0 0 0 1 10 (106521794291261) true = box27686_25_gram2349_right := by decide +kernel

private def box27686_25_gram2350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2349_left.bind (run row27686Orientation.signs 28 0x826186b996b896756175867182717621983061a58073769287a19571a62192a082a08173a0738073615287a175a152a1a971a271a051a941))).map Grid.toRows)
private def box27686_25_gram2350_run0 : Option (Grid 12) := box27686_25_gram2350_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2350_run0_eq : (box27686_25_gram2349_left.bind (run row27686Orientation.signs 28 0x826186b996b896756175867182717621983061a58073769287a19571a62192a082a08173a0738073615287a175a152a1a971a271a051a941)) = box27686_25_gram2350_run0 := by decide +kernel

private theorem box27686_25_gram2350_run : box27686_25_gram2349_left.bind (run row27686Orientation.signs 28 0x826186b996b896756175867182717621983061a58073769287a19571a62192a082a08173a0738073615287a175a152a1a971a271a051a941) = box27686_25_gram2350_run0 :=
  box27686_25_gram2350_run0_eq

def box27686_25_gram2350 : Tree 12 := .close 28 0x826186b996b896756175867182717621983061a58073769287a19571a62192a082a08173a0738073615287a175a152a1a971a271a051a941
private theorem box27686_25_gram2350_checked : box27686_25_gram2350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2349_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2350_run (by decide +kernel)

private def box27686_25_gram2351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2349_right.bind (run row27686Orientation.signs 9 0x321032a721a7a271a3212130321021a7a271))).map Grid.toRows)
private def box27686_25_gram2351_run0 : Option (Grid 12) := box27686_25_gram2351_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2351_run0_eq : (box27686_25_gram2349_right.bind (run row27686Orientation.signs 9 0x321032a721a7a271a3212130321021a7a271)) = box27686_25_gram2351_run0 := by decide +kernel

private theorem box27686_25_gram2351_run : box27686_25_gram2349_right.bind (run row27686Orientation.signs 9 0x321032a721a7a271a3212130321021a7a271) = box27686_25_gram2351_run0 :=
  box27686_25_gram2351_run0_eq

def box27686_25_gram2351 : Tree 12 := .close 9 0x321032a721a7a271a3212130321021a7a271
private theorem box27686_25_gram2351_checked : box27686_25_gram2351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2349_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2351_run (by decide +kernel)

def box27686_25_gram2349 : Tree 12 := .split 14 0x9741213032102130321091439043213032a75043a371437197317031 1 10 (106521794291261) box27686_25_gram2350 box27686_25_gram2351
private theorem box27686_25_gram2349_checked : box27686_25_gram2349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2343_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2349_run box27686_25_gram2349_left_eq box27686_25_gram2349_right_eq box27686_25_gram2350_checked box27686_25_gram2351_checked

def box27686_25_gram2343 : Tree 12 := .split 0 0x0 3 7 (125944113576710) box27686_25_gram2344 box27686_25_gram2349
private theorem box27686_25_gram2343_checked : box27686_25_gram2343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2333_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2343_run box27686_25_gram2343_left_eq box27686_25_gram2343_right_eq box27686_25_gram2344_checked box27686_25_gram2349_checked

def box27686_25_gram2333 : Tree 12 := .split 0 0x0 1 7 (-40156018470962) box27686_25_gram2334 box27686_25_gram2343
theorem box27686_25_gram2333_checked : box27686_25_gram2333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2315_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2333_run box27686_25_gram2333_left_eq box27686_25_gram2333_right_eq box27686_25_gram2334_checked box27686_25_gram2343_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
