module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram2135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2134_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_31_gram2135_run0 : Option (Grid 12) := box27686_31_gram2135_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2135_run0_eq : (box27686_31_gram2134_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_31_gram2135_run0 := by decide +kernel

private theorem box27686_31_gram2135_run : box27686_31_gram2134_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_31_gram2135_run0 :=
  box27686_31_gram2135_run0_eq

private def box27686_31_gram2135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2135_run0 0 0 3 7 (98393156724221) false).map Grid.toRows)
private def box27686_31_gram2135_left : Option (Grid 12) := box27686_31_gram2135_leftRows.map Grid.ofRows
private theorem box27686_31_gram2135_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2135_run0 0 0 3 7 (98393156724221) false = box27686_31_gram2135_left := by decide +kernel

private def box27686_31_gram2135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2135_run0 0 0 3 7 (98393156724221) true).map Grid.toRows)
private def box27686_31_gram2135_right : Option (Grid 12) := box27686_31_gram2135_rightRows.map Grid.ofRows
private theorem box27686_31_gram2135_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2135_run0 0 0 3 7 (98393156724221) true = box27686_31_gram2135_right := by decide +kernel

private def box27686_31_gram2136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2135_left.bind (run row27686Orientation.signs 6 0x765363724031327043717031))).map Grid.toRows)
private def box27686_31_gram2136_run0 : Option (Grid 12) := box27686_31_gram2136_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2136_run0_eq : (box27686_31_gram2135_left.bind (run row27686Orientation.signs 6 0x765363724031327043717031)) = box27686_31_gram2136_run0 := by decide +kernel

private theorem box27686_31_gram2136_run : box27686_31_gram2135_left.bind (run row27686Orientation.signs 6 0x765363724031327043717031) = box27686_31_gram2136_run0 :=
  box27686_31_gram2136_run0_eq

private def box27686_31_gram2136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2136_run0 0 0 1 10 (92051113150987) false).map Grid.toRows)
private def box27686_31_gram2136_left : Option (Grid 12) := box27686_31_gram2136_leftRows.map Grid.ofRows
private theorem box27686_31_gram2136_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2136_run0 0 0 1 10 (92051113150987) false = box27686_31_gram2136_left := by decide +kernel

private def box27686_31_gram2136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2136_run0 0 0 1 10 (92051113150987) true).map Grid.toRows)
private def box27686_31_gram2136_right : Option (Grid 12) := box27686_31_gram2136_rightRows.map Grid.ofRows
private theorem box27686_31_gram2136_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2136_run0 0 0 1 10 (92051113150987) true = box27686_31_gram2136_right := by decide +kernel

private def box27686_31_gram2137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2136_left.bind (run row27686Orientation.signs 32 0x9174819397838173763287a191749783b183817387a1b398b1938193917381739840917497838073607387a184906370819384a09174b793978381738073763287a1b398819398409174978381736072849098407653637287a16371537184a061a5a6758173a07380737653637287a175a184a1a471a371))).map Grid.toRows)
private def box27686_31_gram2137_run0 : Option (Grid 12) := box27686_31_gram2137_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2137_run0_eq : (box27686_31_gram2136_left.bind (run row27686Orientation.signs 32 0x9174819397838173763287a191749783b183817387a1b398b1938193917381739840917497838073607387a184906370819384a09174b793978381738073763287a1b398819398409174978381736072849098407653637287a16371537184a061a5a6758173a07380737653637287a175a184a1a471a371)) = box27686_31_gram2137_run0 := by decide +kernel

private def box27686_31_gram2137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2137_run0.bind (run row27686Orientation.signs 28 0x9174819397838173763287a191749783b183817387a1b398b1938193917381739840917497838073607387a184906370819384a09174b793))).map Grid.toRows)
private def box27686_31_gram2137_run32 : Option (Grid 12) := box27686_31_gram2137_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2137_run32_eq : (box27686_31_gram2137_run0.bind (run row27686Orientation.signs 28 0x9174819397838173763287a191749783b183817387a1b398b1938193917381739840917497838073607387a184906370819384a09174b793)) = box27686_31_gram2137_run32 := by decide +kernel

private theorem box27686_31_gram2137_run : box27686_31_gram2136_left.bind (run row27686Orientation.signs 60 0x9174819397838173763287a191749783b183817387a1b398b1938193917381739840917497838073607387a184906370819384a09174b793978381738073763287a1b398819398409174978381736072849098407653637287a16371537184a061a5a6758173a07380737653637287a175a184a1a471a371) = box27686_31_gram2137_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x9174819397838173763287a191749783b183817387a1b398b1938193917381739840917497838073607387a184906370819384a09174b793978381738073763287a1b398819398409174978381736072849098407653637287a16371537184a061a5a6758173a07380737653637287a175a184a1a471a371 box27686_31_gram2137_run0_eq (box27686_31_gram2137_run32_eq)

private def box27686_31_gram2137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2137_run32 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2137_left : Option (Grid 12) := box27686_31_gram2137_leftRows.map Grid.ofRows
private theorem box27686_31_gram2137_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2137_run32 0 0 1 7 (-46737551794285) false = box27686_31_gram2137_left := by decide +kernel

private def box27686_31_gram2137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2137_run32 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2137_right : Option (Grid 12) := box27686_31_gram2137_rightRows.map Grid.ofRows
private theorem box27686_31_gram2137_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2137_run32 0 0 1 7 (-46737551794285) true = box27686_31_gram2137_right := by decide +kernel

private def box27686_31_gram2138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2137_left.bind (run row27686Orientation.signs 32 0x21b66175b281762182a021a0b198b19761759174819397839183a273827381736173a07398439143763287a175a184a1b781a471a371637143713271973170316370))).map Grid.toRows)
private def box27686_31_gram2138_run0 : Option (Grid 12) := box27686_31_gram2138_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2138_run0_eq : (box27686_31_gram2137_left.bind (run row27686Orientation.signs 32 0x21b66175b281762182a021a0b198b19761759174819397839183a273827381736173a07398439143763287a175a184a1b781a471a371637143713271973170316370)) = box27686_31_gram2138_run0 := by decide +kernel

private def box27686_31_gram2138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2138_run0.bind (run row27686Orientation.signs 1 0x21b6))).map Grid.toRows)
private def box27686_31_gram2138_run32 : Option (Grid 12) := box27686_31_gram2138_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2138_run32_eq : (box27686_31_gram2138_run0.bind (run row27686Orientation.signs 1 0x21b6)) = box27686_31_gram2138_run32 := by decide +kernel

private theorem box27686_31_gram2138_run : box27686_31_gram2137_left.bind (run row27686Orientation.signs 33 0x21b66175b281762182a021a0b198b19761759174819397839183a273827381736173a07398439143763287a175a184a1b781a471a371637143713271973170316370) = box27686_31_gram2138_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x21b66175b281762182a021a0b198b19761759174819397839183a273827381736173a07398439143763287a175a184a1b781a471a371637143713271973170316370 box27686_31_gram2138_run0_eq (box27686_31_gram2138_run32_eq)

def box27686_31_gram2138 : Tree 12 := .close 33 0x21b66175b281762182a021a0b198b19761759174819397839183a273827381736173a07398439143763287a175a184a1b781a471a371637143713271973170316370
private theorem box27686_31_gram2138_checked : box27686_31_gram2138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2137_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2138_run (by decide +kernel)

private def box27686_31_gram2139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2137_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978397539843763287a185a1637153719541854184a032a06370327096b86175917484938193978386738173a0738073984391436072763287a175a154a1a47184715471a3716371437170316370))).map Grid.toRows)
private def box27686_31_gram2139_run0 : Option (Grid 12) := box27686_31_gram2139_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2139_run0_eq : (box27686_31_gram2137_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978397539843763287a185a1637153719541854184a032a06370327096b86175917484938193978386738173a0738073984391436072763287a175a154a1a47184715471a3716371437170316370)) = box27686_31_gram2139_run0 := by decide +kernel

private def box27686_31_gram2139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2139_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696758675978397539843763287a185a16371))).map Grid.toRows)
private def box27686_31_gram2139_run32 : Option (Grid 12) := box27686_31_gram2139_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2139_run32_eq : (box27686_31_gram2139_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696758675978397539843763287a185a16371)) = box27686_31_gram2139_run32 := by decide +kernel

private theorem box27686_31_gram2139_run : box27686_31_gram2137_right.bind (run row27686Orientation.signs 44 0x86b996b898b696758675978397539843763287a185a1637153719541854184a032a06370327096b86175917484938193978386738173a0738073984391436072763287a175a154a1a47184715471a3716371437170316370) = box27686_31_gram2139_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b696758675978397539843763287a185a1637153719541854184a032a06370327096b86175917484938193978386738173a0738073984391436072763287a175a154a1a47184715471a3716371437170316370 box27686_31_gram2139_run0_eq (box27686_31_gram2139_run32_eq)

def box27686_31_gram2139 : Tree 12 := .close 44 0x86b996b898b696758675978397539843763287a185a1637153719541854184a032a06370327096b86175917484938193978386738173a0738073984391436072763287a175a154a1a47184715471a3716371437170316370
private theorem box27686_31_gram2139_checked : box27686_31_gram2139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2137_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2139_run (by decide +kernel)

def box27686_31_gram2137 : Tree 12 := .split 60 0x9174819397838173763287a191749783b183817387a1b398b1938193917381739840917497838073607387a184906370819384a09174b793978381738073763287a1b398819398409174978381736072849098407653637287a16371537184a061a5a6758173a07380737653637287a175a184a1a471a371 1 7 (-46737551794285) box27686_31_gram2138 box27686_31_gram2139
private theorem box27686_31_gram2137_checked : box27686_31_gram2137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2136_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2137_run box27686_31_gram2137_left_eq box27686_31_gram2137_right_eq box27686_31_gram2138_checked box27686_31_gram2139_checked

private def box27686_31_gram2140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2136_right.bind (run row27686Orientation.signs 12 0x984076536372537184a084906173a07380737653637287a1))).map Grid.toRows)
private def box27686_31_gram2140_run0 : Option (Grid 12) := box27686_31_gram2140_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2140_run0_eq : (box27686_31_gram2136_right.bind (run row27686Orientation.signs 12 0x984076536372537184a084906173a07380737653637287a1)) = box27686_31_gram2140_run0 := by decide +kernel

private theorem box27686_31_gram2140_run : box27686_31_gram2136_right.bind (run row27686Orientation.signs 12 0x984076536372537184a084906173a07380737653637287a1) = box27686_31_gram2140_run0 :=
  box27686_31_gram2140_run0_eq

private def box27686_31_gram2140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2140_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2140_left : Option (Grid 12) := box27686_31_gram2140_leftRows.map Grid.ofRows
private theorem box27686_31_gram2140_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2140_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2140_left := by decide +kernel

private def box27686_31_gram2140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2140_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2140_right : Option (Grid 12) := box27686_31_gram2140_rightRows.map Grid.ofRows
private theorem box27686_31_gram2140_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2140_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2140_right := by decide +kernel

private def box27686_31_gram2141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2140_left.bind (run row27686Orientation.signs 32 0x86b996b89675867597838673857397539843763287a185a1857163715371954184a06370327061a5a67581938173a073807391436072763287a175a154a1a471a3716371437132717031))).map Grid.toRows)
private def box27686_31_gram2141_run0 : Option (Grid 12) := box27686_31_gram2141_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2141_run0_eq : (box27686_31_gram2140_left.bind (run row27686Orientation.signs 32 0x86b996b89675867597838673857397539843763287a185a1857163715371954184a06370327061a5a67581938173a073807391436072763287a175a154a1a471a3716371437132717031)) = box27686_31_gram2141_run0 := by decide +kernel

private def box27686_31_gram2141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2141_run0.bind (run row27686Orientation.signs 5 0x86b996b8967586759783))).map Grid.toRows)
private def box27686_31_gram2141_run32 : Option (Grid 12) := box27686_31_gram2141_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2141_run32_eq : (box27686_31_gram2141_run0.bind (run row27686Orientation.signs 5 0x86b996b8967586759783)) = box27686_31_gram2141_run32 := by decide +kernel

private theorem box27686_31_gram2141_run : box27686_31_gram2140_left.bind (run row27686Orientation.signs 37 0x86b996b89675867597838673857397539843763287a185a1857163715371954184a06370327061a5a67581938173a073807391436072763287a175a154a1a471a3716371437132717031) = box27686_31_gram2141_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b89675867597838673857397539843763287a185a1857163715371954184a06370327061a5a67581938173a073807391436072763287a175a154a1a471a3716371437132717031 box27686_31_gram2141_run0_eq (box27686_31_gram2141_run32_eq)

def box27686_31_gram2141 : Tree 12 := .close 37 0x86b996b89675867597838673857397539843763287a185a1857163715371954184a06370327061a5a67581938173a073807391436072763287a175a154a1a471a3716371437132717031
private theorem box27686_31_gram2141_checked : box27686_31_gram2141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2140_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2141_run (by decide +kernel)

private def box27686_31_gram2142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2140_right.bind (run row27686Orientation.signs 32 0x826186b996b89675617597838673827381732173975398436352763287a163715371954184a032a06370327061a5a67581935273a07376539143607275a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram2142_run0 : Option (Grid 12) := box27686_31_gram2142_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2142_run0_eq : (box27686_31_gram2140_right.bind (run row27686Orientation.signs 32 0x826186b996b89675617597838673827381732173975398436352763287a163715371954184a032a06370327061a5a67581935273a07376539143607275a154a1a471a371537143717031)) = box27686_31_gram2142_run0 := by decide +kernel

private def box27686_31_gram2142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2142_run0.bind (run row27686Orientation.signs 5 0x826186b996b896756175))).map Grid.toRows)
private def box27686_31_gram2142_run32 : Option (Grid 12) := box27686_31_gram2142_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2142_run32_eq : (box27686_31_gram2142_run0.bind (run row27686Orientation.signs 5 0x826186b996b896756175)) = box27686_31_gram2142_run32 := by decide +kernel

private theorem box27686_31_gram2142_run : box27686_31_gram2140_right.bind (run row27686Orientation.signs 37 0x826186b996b89675617597838673827381732173975398436352763287a163715371954184a032a06370327061a5a67581935273a07376539143607275a154a1a471a371537143717031) = box27686_31_gram2142_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x826186b996b89675617597838673827381732173975398436352763287a163715371954184a032a06370327061a5a67581935273a07376539143607275a154a1a471a371537143717031 box27686_31_gram2142_run0_eq (box27686_31_gram2142_run32_eq)

def box27686_31_gram2142 : Tree 12 := .close 37 0x826186b996b89675617597838673827381732173975398436352763287a163715371954184a032a06370327061a5a67581935273a07376539143607275a154a1a471a371537143717031
private theorem box27686_31_gram2142_checked : box27686_31_gram2142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2140_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2142_run (by decide +kernel)

def box27686_31_gram2140 : Tree 12 := .split 12 0x984076536372537184a084906173a07380737653637287a1 1 7 (-46737551794285) box27686_31_gram2141 box27686_31_gram2142
private theorem box27686_31_gram2140_checked : box27686_31_gram2140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2136_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2140_run box27686_31_gram2140_left_eq box27686_31_gram2140_right_eq box27686_31_gram2141_checked box27686_31_gram2142_checked

def box27686_31_gram2136 : Tree 12 := .split 6 0x765363724031327043717031 1 10 (92051113150987) box27686_31_gram2137 box27686_31_gram2140
private theorem box27686_31_gram2136_checked : box27686_31_gram2136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2135_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2136_run box27686_31_gram2136_left_eq box27686_31_gram2136_right_eq box27686_31_gram2137_checked box27686_31_gram2140_checked

private def box27686_31_gram2143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2135_right.bind (run row27686Orientation.signs 11 0x2173765363723270a273504360725371437132717031))).map Grid.toRows)
private def box27686_31_gram2143_run0 : Option (Grid 12) := box27686_31_gram2143_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2143_run0_eq : (box27686_31_gram2135_right.bind (run row27686Orientation.signs 11 0x2173765363723270a273504360725371437132717031)) = box27686_31_gram2143_run0 := by decide +kernel

private theorem box27686_31_gram2143_run : box27686_31_gram2135_right.bind (run row27686Orientation.signs 11 0x2173765363723270a273504360725371437132717031) = box27686_31_gram2143_run0 :=
  box27686_31_gram2143_run0_eq

private def box27686_31_gram2143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2143_run0 0 0 1 10 (92051113150987) false).map Grid.toRows)
private def box27686_31_gram2143_left : Option (Grid 12) := box27686_31_gram2143_leftRows.map Grid.ofRows
private theorem box27686_31_gram2143_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2143_run0 0 0 1 10 (92051113150987) false = box27686_31_gram2143_left := by decide +kernel

private def box27686_31_gram2143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2143_run0 0 0 1 10 (92051113150987) true).map Grid.toRows)
private def box27686_31_gram2143_right : Option (Grid 12) := box27686_31_gram2143_rightRows.map Grid.ofRows
private theorem box27686_31_gram2143_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2143_run0 0 0 1 10 (92051113150987) true = box27686_31_gram2143_right := by decide +kernel

private def box27686_31_gram2144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2143_left.bind (run row27686Orientation.signs 29 0x6073763287a184a06370984076328173607376536472637287a142a163715371a271403184a061a5a6758173a07380737653637287a175a184a1))).map Grid.toRows)
private def box27686_31_gram2144_run0 : Option (Grid 12) := box27686_31_gram2144_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2144_run0_eq : (box27686_31_gram2143_left.bind (run row27686Orientation.signs 29 0x6073763287a184a06370984076328173607376536472637287a142a163715371a271403184a061a5a6758173a07380737653637287a175a184a1)) = box27686_31_gram2144_run0 := by decide +kernel

private theorem box27686_31_gram2144_run : box27686_31_gram2143_left.bind (run row27686Orientation.signs 29 0x6073763287a184a06370984076328173607376536472637287a142a163715371a271403184a061a5a6758173a07380737653637287a175a184a1) = box27686_31_gram2144_run0 :=
  box27686_31_gram2144_run0_eq

private def box27686_31_gram2144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2144_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2144_left : Option (Grid 12) := box27686_31_gram2144_leftRows.map Grid.ofRows
private theorem box27686_31_gram2144_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2144_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2144_left := by decide +kernel

private def box27686_31_gram2144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2144_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2144_right : Option (Grid 12) := box27686_31_gram2144_rightRows.map Grid.ofRows
private theorem box27686_31_gram2144_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2144_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2144_right := by decide +kernel

private def box27686_31_gram2145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2144_left.bind (run row27686Orientation.signs 28 0x98b69675954197318621762182a021a096b8617591749783867382736173a0739843763287a175a184715471a37163714371327170316370))).map Grid.toRows)
private def box27686_31_gram2145_run0 : Option (Grid 12) := box27686_31_gram2145_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2145_run0_eq : (box27686_31_gram2144_left.bind (run row27686Orientation.signs 28 0x98b69675954197318621762182a021a096b8617591749783867382736173a0739843763287a175a184715471a37163714371327170316370)) = box27686_31_gram2145_run0 := by decide +kernel

private theorem box27686_31_gram2145_run : box27686_31_gram2144_left.bind (run row27686Orientation.signs 28 0x98b69675954197318621762182a021a096b8617591749783867382736173a0739843763287a175a184715471a37163714371327170316370) = box27686_31_gram2145_run0 :=
  box27686_31_gram2145_run0_eq

def box27686_31_gram2145 : Tree 12 := .close 28 0x98b69675954197318621762182a021a096b8617591749783867382736173a0739843763287a175a184715471a37163714371327170316370
private theorem box27686_31_gram2145_checked : box27686_31_gram2145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2144_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2145_run (by decide +kernel)

private def box27686_31_gram2146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2144_right.bind (run row27686Orientation.signs 32 0x64a06490a6809680a480648084609840864086b960a996b864a596759783867380739753a65398439043763287a15471637153719541403184a063703270a940a6756175608484938193a9838173a0738073645391439043607275a154a1a47184715471a37163715371437170316370))).map Grid.toRows)
private def box27686_31_gram2146_run0 : Option (Grid 12) := box27686_31_gram2146_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2146_run0_eq : (box27686_31_gram2144_right.bind (run row27686Orientation.signs 32 0x64a06490a6809680a480648084609840864086b960a996b864a596759783867380739753a65398439043763287a15471637153719541403184a063703270a940a6756175608484938193a9838173a0738073645391439043607275a154a1a47184715471a37163715371437170316370)) = box27686_31_gram2146_run0 := by decide +kernel

private def box27686_31_gram2146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2146_run0.bind (run row27686Orientation.signs 24 0x64a06490a6809680a480648084609840864086b960a996b864a596759783867380739753a65398439043763287a15471))).map Grid.toRows)
private def box27686_31_gram2146_run32 : Option (Grid 12) := box27686_31_gram2146_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2146_run32_eq : (box27686_31_gram2146_run0.bind (run row27686Orientation.signs 24 0x64a06490a6809680a480648084609840864086b960a996b864a596759783867380739753a65398439043763287a15471)) = box27686_31_gram2146_run32 := by decide +kernel

private theorem box27686_31_gram2146_run : box27686_31_gram2144_right.bind (run row27686Orientation.signs 56 0x64a06490a6809680a480648084609840864086b960a996b864a596759783867380739753a65398439043763287a15471637153719541403184a063703270a940a6756175608484938193a9838173a0738073645391439043607275a154a1a47184715471a37163715371437170316370) = box27686_31_gram2146_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x64a06490a6809680a480648084609840864086b960a996b864a596759783867380739753a65398439043763287a15471637153719541403184a063703270a940a6756175608484938193a9838173a0738073645391439043607275a154a1a47184715471a37163715371437170316370 box27686_31_gram2146_run0_eq (box27686_31_gram2146_run32_eq)

def box27686_31_gram2146 : Tree 12 := .close 56 0x64a06490a6809680a480648084609840864086b960a996b864a596759783867380739753a65398439043763287a15471637153719541403184a063703270a940a6756175608484938193a9838173a0738073645391439043607275a154a1a47184715471a37163715371437170316370
private theorem box27686_31_gram2146_checked : box27686_31_gram2146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2144_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2146_run (by decide +kernel)

def box27686_31_gram2144 : Tree 12 := .split 29 0x6073763287a184a06370984076328173607376536472637287a142a163715371a271403184a061a5a6758173a07380737653637287a175a184a1 1 7 (-46737551794285) box27686_31_gram2145 box27686_31_gram2146
private theorem box27686_31_gram2144_checked : box27686_31_gram2144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2143_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2144_run box27686_31_gram2144_left_eq box27686_31_gram2144_right_eq box27686_31_gram2145_checked box27686_31_gram2146_checked

private def box27686_31_gram2147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2143_right.bind (run row27686Orientation.signs 21 0x637252a1503121a09840765363725371a271403184a021a08490a07380737653637287a175a1a371a271))).map Grid.toRows)
private def box27686_31_gram2147_run0 : Option (Grid 12) := box27686_31_gram2147_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2147_run0_eq : (box27686_31_gram2143_right.bind (run row27686Orientation.signs 21 0x637252a1503121a09840765363725371a271403184a021a08490a07380737653637287a175a1a371a271)) = box27686_31_gram2147_run0 := by decide +kernel

private theorem box27686_31_gram2147_run : box27686_31_gram2143_right.bind (run row27686Orientation.signs 21 0x637252a1503121a09840765363725371a271403184a021a08490a07380737653637287a175a1a371a271) = box27686_31_gram2147_run0 :=
  box27686_31_gram2147_run0_eq

private def box27686_31_gram2147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2147_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2147_left : Option (Grid 12) := box27686_31_gram2147_leftRows.map Grid.ofRows
private theorem box27686_31_gram2147_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2147_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2147_left := by decide +kernel

private def box27686_31_gram2147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2147_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2147_right : Option (Grid 12) := box27686_31_gram2147_rightRows.map Grid.ofRows
private theorem box27686_31_gram2147_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2147_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2147_right := by decide +kernel

private def box27686_31_gram2148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2147_left.bind (run row27686Orientation.signs 32 0x98b696758675978385739753984387a185a1857153719541762184a021a096b861a5a6756175819386738173a07380739843914363526152763287a175a184a154a1a471a371637153714371a271527132717031))).map Grid.toRows)
private def box27686_31_gram2148_run0 : Option (Grid 12) := box27686_31_gram2148_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2148_run0_eq : (box27686_31_gram2147_left.bind (run row27686Orientation.signs 32 0x98b696758675978385739753984387a185a1857153719541762184a021a096b861a5a6756175819386738173a07380739843914363526152763287a175a184a154a1a471a371637153714371a271527132717031)) = box27686_31_gram2148_run0 := by decide +kernel

private def box27686_31_gram2148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2148_run0.bind (run row27686Orientation.signs 10 0x98b696758675978385739753984387a185a18571))).map Grid.toRows)
private def box27686_31_gram2148_run32 : Option (Grid 12) := box27686_31_gram2148_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2148_run32_eq : (box27686_31_gram2148_run0.bind (run row27686Orientation.signs 10 0x98b696758675978385739753984387a185a18571)) = box27686_31_gram2148_run32 := by decide +kernel

private theorem box27686_31_gram2148_run : box27686_31_gram2147_left.bind (run row27686Orientation.signs 42 0x98b696758675978385739753984387a185a1857153719541762184a021a096b861a5a6756175819386738173a07380739843914363526152763287a175a184a154a1a471a371637153714371a271527132717031) = box27686_31_gram2148_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b696758675978385739753984387a185a1857153719541762184a021a096b861a5a6756175819386738173a07380739843914363526152763287a175a184a154a1a471a371637153714371a271527132717031 box27686_31_gram2148_run0_eq (box27686_31_gram2148_run32_eq)

def box27686_31_gram2148 : Tree 12 := .close 42 0x98b696758675978385739753984387a185a1857153719541762184a021a096b861a5a6756175819386738173a07380739843914363526152763287a175a184a154a1a471a371637153714371a271527132717031
private theorem box27686_31_gram2148_checked : box27686_31_gram2148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2147_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2148_run (by decide +kernel)

private def box27686_31_gram2149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2147_right.bind (run row27686Orientation.signs 32 0x826186b996b896756175819397838673827381739753984391436352763252a163715371954184a032a021a06370327043a761a5a675607587a35273a073807376539143607275a154a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_31_gram2149_run0 : Option (Grid 12) := box27686_31_gram2149_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2149_run0_eq : (box27686_31_gram2147_right.bind (run row27686Orientation.signs 32 0x826186b996b896756175819397838673827381739753984391436352763252a163715371954184a032a021a06370327043a761a5a675607587a35273a073807376539143607275a154a1a4715471a371537143717031)) = box27686_31_gram2149_run0 := by decide +kernel

private def box27686_31_gram2149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2149_run0.bind (run row27686Orientation.signs 11 0x826186b996b896756175819397838673827381739753))).map Grid.toRows)
private def box27686_31_gram2149_run32 : Option (Grid 12) := box27686_31_gram2149_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2149_run32_eq : (box27686_31_gram2149_run0.bind (run row27686Orientation.signs 11 0x826186b996b896756175819397838673827381739753)) = box27686_31_gram2149_run32 := by decide +kernel

private theorem box27686_31_gram2149_run : box27686_31_gram2147_right.bind (run row27686Orientation.signs 43 0x826186b996b896756175819397838673827381739753984391436352763252a163715371954184a032a021a06370327043a761a5a675607587a35273a073807376539143607275a154a1a4715471a371537143717031) = box27686_31_gram2149_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x826186b996b896756175819397838673827381739753984391436352763252a163715371954184a032a021a06370327043a761a5a675607587a35273a073807376539143607275a154a1a4715471a371537143717031 box27686_31_gram2149_run0_eq (box27686_31_gram2149_run32_eq)

def box27686_31_gram2149 : Tree 12 := .close 43 0x826186b996b896756175819397838673827381739753984391436352763252a163715371954184a032a021a06370327043a761a5a675607587a35273a073807376539143607275a154a1a4715471a371537143717031
private theorem box27686_31_gram2149_checked : box27686_31_gram2149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2147_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2149_run (by decide +kernel)

def box27686_31_gram2147 : Tree 12 := .split 21 0x637252a1503121a09840765363725371a271403184a021a08490a07380737653637287a175a1a371a271 1 7 (-46737551794285) box27686_31_gram2148 box27686_31_gram2149
private theorem box27686_31_gram2147_checked : box27686_31_gram2147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2143_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2147_run box27686_31_gram2147_left_eq box27686_31_gram2147_right_eq box27686_31_gram2148_checked box27686_31_gram2149_checked

def box27686_31_gram2143 : Tree 12 := .split 11 0x2173765363723270a273504360725371437132717031 1 10 (92051113150987) box27686_31_gram2144 box27686_31_gram2147
private theorem box27686_31_gram2143_checked : box27686_31_gram2143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2135_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2143_run box27686_31_gram2143_left_eq box27686_31_gram2143_right_eq box27686_31_gram2144_checked box27686_31_gram2147_checked

def box27686_31_gram2135 : Tree 12 := .split 4 0x43a775a1a471a371 3 7 (98393156724221) box27686_31_gram2136 box27686_31_gram2143
theorem box27686_31_gram2135_checked : box27686_31_gram2135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2134_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2135_run box27686_31_gram2135_left_eq box27686_31_gram2135_right_eq box27686_31_gram2136_checked box27686_31_gram2143_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
