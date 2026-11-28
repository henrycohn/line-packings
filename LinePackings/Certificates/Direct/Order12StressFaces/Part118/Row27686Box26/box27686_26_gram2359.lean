module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram2359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2358_left.bind (run row27686Orientation.signs 2 0xa0727031))).map Grid.toRows)
private def box27686_26_gram2359_run0 : Option (Grid 12) := box27686_26_gram2359_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2359_run0_eq : (box27686_26_gram2358_left.bind (run row27686Orientation.signs 2 0xa0727031)) = box27686_26_gram2359_run0 := by decide +kernel

private theorem box27686_26_gram2359_run : box27686_26_gram2358_left.bind (run row27686Orientation.signs 2 0xa0727031) = box27686_26_gram2359_run0 :=
  box27686_26_gram2359_run0_eq

private def box27686_26_gram2359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2359_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram2359_left : Option (Grid 12) := box27686_26_gram2359_leftRows.map Grid.ofRows
private theorem box27686_26_gram2359_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2359_run0 0 0 1 10 (129547090978453) false = box27686_26_gram2359_left := by decide +kernel

private def box27686_26_gram2359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2359_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram2359_right : Option (Grid 12) := box27686_26_gram2359_rightRows.map Grid.ofRows
private theorem box27686_26_gram2359_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2359_run0 0 0 1 10 (129547090978453) true = box27686_26_gram2359_right := by decide +kernel

private def box27686_26_gram2360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2359_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_26_gram2360_run0 : Option (Grid 12) := box27686_26_gram2360_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2360_run0_eq : (box27686_26_gram2359_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_26_gram2360_run0 := by decide +kernel

private theorem box27686_26_gram2360_run : box27686_26_gram2359_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_26_gram2360_run0 :=
  box27686_26_gram2360_run0_eq

private def box27686_26_gram2360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2360_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram2360_left : Option (Grid 12) := box27686_26_gram2360_leftRows.map Grid.ofRows
private theorem box27686_26_gram2360_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2360_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram2360_left := by decide +kernel

private def box27686_26_gram2360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2360_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram2360_right : Option (Grid 12) := box27686_26_gram2360_rightRows.map Grid.ofRows
private theorem box27686_26_gram2360_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2360_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram2360_right := by decide +kernel

private def box27686_26_gram2361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2360_left.bind (run row27686Orientation.signs 10 0x63727653637287a1327043a775a1a471a3717031))).map Grid.toRows)
private def box27686_26_gram2361_run0 : Option (Grid 12) := box27686_26_gram2361_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2361_run0_eq : (box27686_26_gram2360_left.bind (run row27686Orientation.signs 10 0x63727653637287a1327043a775a1a471a3717031)) = box27686_26_gram2361_run0 := by decide +kernel

private theorem box27686_26_gram2361_run : box27686_26_gram2360_left.bind (run row27686Orientation.signs 10 0x63727653637287a1327043a775a1a471a3717031) = box27686_26_gram2361_run0 :=
  box27686_26_gram2361_run0_eq

private def box27686_26_gram2361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2361_run0 0 0 3 7 (73170009526101) false).map Grid.toRows)
private def box27686_26_gram2361_left : Option (Grid 12) := box27686_26_gram2361_leftRows.map Grid.ofRows
private theorem box27686_26_gram2361_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2361_run0 0 0 3 7 (73170009526101) false = box27686_26_gram2361_left := by decide +kernel

private def box27686_26_gram2361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2361_run0 0 0 3 7 (73170009526101) true).map Grid.toRows)
private def box27686_26_gram2361_right : Option (Grid 12) := box27686_26_gram2361_rightRows.map Grid.ofRows
private theorem box27686_26_gram2361_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2361_run0 0 0 3 7 (73170009526101) true = box27686_26_gram2361_right := by decide +kernel

private def box27686_26_gram2362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2361_left.bind (run row27686Orientation.signs 32 0x2186617575a382a3a2738173a38261828732826186b996b898b6617581939671862176219840617581939731762198a084a0a94061a58493a273827321738073a653765391439043635282a14031327043a787a352732173a073a072a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram2362_run0 : Option (Grid 12) := box27686_26_gram2362_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2362_run0_eq : (box27686_26_gram2361_left.bind (run row27686Orientation.signs 32 0x2186617575a382a3a2738173a38261828732826186b996b898b6617581939671862176219840617581939731762198a084a0a94061a58493a273827321738073a653765391439043635282a14031327043a787a352732173a073a072a3715371437170313270)) = box27686_26_gram2362_run0 := by decide +kernel

private def box27686_26_gram2362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2362_run0.bind (run row27686Orientation.signs 19 0x2186617575a382a3a2738173a38261828732826186b996b898b6617581939671862176219840))).map Grid.toRows)
private def box27686_26_gram2362_run32 : Option (Grid 12) := box27686_26_gram2362_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2362_run32_eq : (box27686_26_gram2362_run0.bind (run row27686Orientation.signs 19 0x2186617575a382a3a2738173a38261828732826186b996b898b6617581939671862176219840)) = box27686_26_gram2362_run32 := by decide +kernel

private theorem box27686_26_gram2362_run : box27686_26_gram2361_left.bind (run row27686Orientation.signs 51 0x2186617575a382a3a2738173a38261828732826186b996b898b6617581939671862176219840617581939731762198a084a0a94061a58493a273827321738073a653765391439043635282a14031327043a787a352732173a073a072a3715371437170313270) = box27686_26_gram2362_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x2186617575a382a3a2738173a38261828732826186b996b898b6617581939671862176219840617581939731762198a084a0a94061a58493a273827321738073a653765391439043635282a14031327043a787a352732173a073a072a3715371437170313270 box27686_26_gram2362_run0_eq (box27686_26_gram2362_run32_eq)

def box27686_26_gram2362 : Tree 12 := .close 51 0x2186617575a382a3a2738173a38261828732826186b996b898b6617581939671862176219840617581939731762198a084a0a94061a58493a273827321738073a653765391439043635282a14031327043a787a352732173a073a072a3715371437170313270
private theorem box27686_26_gram2362_checked : box27686_26_gram2362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2361_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2362_run (by decide +kernel)

private def box27686_26_gram2363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2361_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186716371762186b996b861759671862176219840617581938273807387a19731762184a0984061a5817321738073a6537653914363524031327084a743a787a35273a073a072a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram2363_run0 : Option (Grid 12) := box27686_26_gram2363_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2363_run0_eq : (box27686_26_gram2361_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186716371762186b996b861759671862176219840617581938273807387a19731762184a0984061a5817321738073a6537653914363524031327084a743a787a35273a073a072a3715371437170313270)) = box27686_26_gram2363_run0 := by decide +kernel

private def box27686_26_gram2363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2363_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6967186716371762186b996b8617596718621))).map Grid.toRows)
private def box27686_26_gram2363_run32 : Option (Grid 12) := box27686_26_gram2363_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2363_run32_eq : (box27686_26_gram2363_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6967186716371762186b996b8617596718621)) = box27686_26_gram2363_run32 := by decide +kernel

private theorem box27686_26_gram2363_run : box27686_26_gram2361_right.bind (run row27686Orientation.signs 45 0x63b996b8b39898b6967186716371762186b996b861759671862176219840617581938273807387a19731762184a0984061a5817321738073a6537653914363524031327084a743a787a35273a073a072a3715371437170313270) = box27686_26_gram2363_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b6967186716371762186b996b861759671862176219840617581938273807387a19731762184a0984061a5817321738073a6537653914363524031327084a743a787a35273a073a072a3715371437170313270 box27686_26_gram2363_run0_eq (box27686_26_gram2363_run32_eq)

def box27686_26_gram2363 : Tree 12 := .close 45 0x63b996b8b39898b6967186716371762186b996b861759671862176219840617581938273807387a19731762184a0984061a5817321738073a6537653914363524031327084a743a787a35273a073a072a3715371437170313270
private theorem box27686_26_gram2363_checked : box27686_26_gram2363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2361_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2363_run (by decide +kernel)

def box27686_26_gram2361 : Tree 12 := .split 10 0x63727653637287a1327043a775a1a471a3717031 3 7 (73170009526101) box27686_26_gram2362 box27686_26_gram2363
private theorem box27686_26_gram2361_checked : box27686_26_gram2361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2360_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2361_run box27686_26_gram2361_left_eq box27686_26_gram2361_right_eq box27686_26_gram2362_checked box27686_26_gram2363_checked

private def box27686_26_gram2364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2360_right.bind (run row27686Orientation.signs 29 0x6175762161752173762132a061a5a2732173a6537653635287a132a06320a27352735371327087a3a073a072607275a1a4715471a37143717031))).map Grid.toRows)
private def box27686_26_gram2364_run0 : Option (Grid 12) := box27686_26_gram2364_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2364_run0_eq : (box27686_26_gram2360_right.bind (run row27686Orientation.signs 29 0x6175762161752173762132a061a5a2732173a6537653635287a132a06320a27352735371327087a3a073a072607275a1a4715471a37143717031)) = box27686_26_gram2364_run0 := by decide +kernel

private theorem box27686_26_gram2364_run : box27686_26_gram2360_right.bind (run row27686Orientation.signs 29 0x6175762161752173762132a061a5a2732173a6537653635287a132a06320a27352735371327087a3a073a072607275a1a4715471a37143717031) = box27686_26_gram2364_run0 :=
  box27686_26_gram2364_run0_eq

private def box27686_26_gram2364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2364_run0 0 0 3 7 (73170009526101) false).map Grid.toRows)
private def box27686_26_gram2364_left : Option (Grid 12) := box27686_26_gram2364_leftRows.map Grid.ofRows
private theorem box27686_26_gram2364_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2364_run0 0 0 3 7 (73170009526101) false = box27686_26_gram2364_left := by decide +kernel

private def box27686_26_gram2364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2364_run0 0 0 3 7 (73170009526101) true).map Grid.toRows)
private def box27686_26_gram2364_right : Option (Grid 12) := box27686_26_gram2364_rightRows.map Grid.ofRows
private theorem box27686_26_gram2364_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2364_run0 0 0 3 7 (73170009526101) true = box27686_26_gram2364_right := by decide +kernel

private def box27686_26_gram2365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2364_left.bind (run row27686Orientation.signs 29 0x867176219840617581732173807387a195419731762184a032a0a2738173217380739143403132a084a743a787a3a273a073a072a37153717031))).map Grid.toRows)
private def box27686_26_gram2365_run0 : Option (Grid 12) := box27686_26_gram2365_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2365_run0_eq : (box27686_26_gram2364_left.bind (run row27686Orientation.signs 29 0x867176219840617581732173807387a195419731762184a032a0a2738173217380739143403132a084a743a787a3a273a073a072a37153717031)) = box27686_26_gram2365_run0 := by decide +kernel

private theorem box27686_26_gram2365_run : box27686_26_gram2364_left.bind (run row27686Orientation.signs 29 0x867176219840617581732173807387a195419731762184a032a0a2738173217380739143403132a084a743a787a3a273a073a072a37153717031) = box27686_26_gram2365_run0 :=
  box27686_26_gram2365_run0_eq

private def box27686_26_gram2365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2365_run0 0 0 1 10 (123887935485335) false).map Grid.toRows)
private def box27686_26_gram2365_left : Option (Grid 12) := box27686_26_gram2365_leftRows.map Grid.ofRows
private theorem box27686_26_gram2365_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2365_run0 0 0 1 10 (123887935485335) false = box27686_26_gram2365_left := by decide +kernel

private def box27686_26_gram2365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2365_run0 0 0 1 10 (123887935485335) true).map Grid.toRows)
private def box27686_26_gram2365_right : Option (Grid 12) := box27686_26_gram2365_rightRows.map Grid.ofRows
private theorem box27686_26_gram2365_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2365_run0 0 0 1 10 (123887935485335) true = box27686_26_gram2365_right := by decide +kernel

private def box27686_26_gram2366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2365_left.bind (run row27686Orientation.signs 29 0x70627681608186b996b898b6967581738073975387a1867153719541984096b898b69675617587a381738073975387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram2366_run0 : Option (Grid 12) := box27686_26_gram2366_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2366_run0_eq : (box27686_26_gram2365_left.bind (run row27686Orientation.signs 29 0x70627681608186b996b898b6967581738073975387a1867153719541984096b898b69675617587a381738073975387a175a184a154a1a471a371)) = box27686_26_gram2366_run0 := by decide +kernel

private theorem box27686_26_gram2366_run : box27686_26_gram2365_left.bind (run row27686Orientation.signs 29 0x70627681608186b996b898b6967581738073975387a1867153719541984096b898b69675617587a381738073975387a175a184a154a1a471a371) = box27686_26_gram2366_run0 :=
  box27686_26_gram2366_run0_eq

def box27686_26_gram2366 : Tree 12 := .close 29 0x70627681608186b996b898b6967581738073975387a1867153719541984096b898b69675617587a381738073975387a175a184a154a1a471a371
private theorem box27686_26_gram2366_checked : box27686_26_gram2366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2365_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2366_run (by decide +kernel)

private def box27686_26_gram2367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2365_right.bind (run row27686Orientation.signs 30 0x8162826186b996b898b69675827381732173975395438671537132a0984096b884a743a798b69675617587a38173a0739753954387a175a154a1a371))).map Grid.toRows)
private def box27686_26_gram2367_run0 : Option (Grid 12) := box27686_26_gram2367_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2367_run0_eq : (box27686_26_gram2365_right.bind (run row27686Orientation.signs 30 0x8162826186b996b898b69675827381732173975395438671537132a0984096b884a743a798b69675617587a38173a0739753954387a175a154a1a371)) = box27686_26_gram2367_run0 := by decide +kernel

private theorem box27686_26_gram2367_run : box27686_26_gram2365_right.bind (run row27686Orientation.signs 30 0x8162826186b996b898b69675827381732173975395438671537132a0984096b884a743a798b69675617587a38173a0739753954387a175a154a1a371) = box27686_26_gram2367_run0 :=
  box27686_26_gram2367_run0_eq

def box27686_26_gram2367 : Tree 12 := .close 30 0x8162826186b996b898b69675827381732173975395438671537132a0984096b884a743a798b69675617587a38173a0739753954387a175a154a1a371
private theorem box27686_26_gram2367_checked : box27686_26_gram2367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2365_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2367_run (by decide +kernel)

def box27686_26_gram2365 : Tree 12 := .split 29 0x867176219840617581732173807387a195419731762184a032a0a2738173217380739143403132a084a743a787a3a273a073a072a37153717031 1 10 (123887935485335) box27686_26_gram2366 box27686_26_gram2367
private theorem box27686_26_gram2365_checked : box27686_26_gram2365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2364_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2365_run box27686_26_gram2365_left_eq box27686_26_gram2365_right_eq box27686_26_gram2366_checked box27686_26_gram2367_checked

private def box27686_26_gram2368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2364_right.bind (run row27686Orientation.signs 32 0x816281326132826186b963b996b8b39898b69675827397538671984086b996b898b6957696756175975386b996b898b6957696758671762184a096b898b695769675617521738671762132a0984096b898b696756175a27381732173807387a18671762184a032a0984096b86175a273817321738073975387a186719541762198a084a032a0a94097406175a273817321738073914387a14031762132a084a743a787a3a27381732173a073a072a371537143717031))).map Grid.toRows)
private def box27686_26_gram2368_run0 : Option (Grid 12) := box27686_26_gram2368_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2368_run0_eq : (box27686_26_gram2364_right.bind (run row27686Orientation.signs 32 0x816281326132826186b963b996b8b39898b69675827397538671984086b996b898b6957696756175975386b996b898b6957696758671762184a096b898b695769675617521738671762132a0984096b898b696756175a27381732173807387a18671762184a032a0984096b86175a273817321738073975387a186719541762198a084a032a0a94097406175a273817321738073914387a14031762132a084a743a787a3a27381732173a073a072a371537143717031)) = box27686_26_gram2368_run0 := by decide +kernel

private def box27686_26_gram2368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2368_run0.bind (run row27686Orientation.signs 32 0x816281326132826186b963b996b8b39898b69675827397538671984086b996b898b6957696756175975386b996b898b6957696758671762184a096b898b695769675617521738671762132a0984096b898b696756175a27381732173807387a18671762184a032a0984096b86175a273817321738073))).map Grid.toRows)
private def box27686_26_gram2368_run32 : Option (Grid 12) := box27686_26_gram2368_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2368_run32_eq : (box27686_26_gram2368_run0.bind (run row27686Orientation.signs 32 0x816281326132826186b963b996b8b39898b69675827397538671984086b996b898b6957696756175975386b996b898b6957696758671762184a096b898b695769675617521738671762132a0984096b898b696756175a27381732173807387a18671762184a032a0984096b86175a273817321738073)) = box27686_26_gram2368_run32 := by decide +kernel

private def box27686_26_gram2368_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2368_run32.bind (run row27686Orientation.signs 27 0x816281326132826186b963b996b8b39898b69675827397538671984086b996b898b6957696756175975386b996b898b6957696758671))).map Grid.toRows)
private def box27686_26_gram2368_run64 : Option (Grid 12) := box27686_26_gram2368_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2368_run64_eq : (box27686_26_gram2368_run32.bind (run row27686Orientation.signs 27 0x816281326132826186b963b996b8b39898b69675827397538671984086b996b898b6957696756175975386b996b898b6957696758671)) = box27686_26_gram2368_run64 := by decide +kernel

private theorem box27686_26_gram2368_run : box27686_26_gram2364_right.bind (run row27686Orientation.signs 91 0x816281326132826186b963b996b8b39898b69675827397538671984086b996b898b6957696756175975386b996b898b6957696758671762184a096b898b695769675617521738671762132a0984096b898b696756175a27381732173807387a18671762184a032a0984096b86175a273817321738073975387a186719541762198a084a032a0a94097406175a273817321738073914387a14031762132a084a743a787a3a27381732173a073a072a371537143717031) = box27686_26_gram2368_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x816281326132826186b963b996b8b39898b69675827397538671984086b996b898b6957696756175975386b996b898b6957696758671762184a096b898b695769675617521738671762132a0984096b898b696756175a27381732173807387a18671762184a032a0984096b86175a273817321738073975387a186719541762198a084a032a0a94097406175a273817321738073914387a14031762132a084a743a787a3a27381732173a073a072a371537143717031 box27686_26_gram2368_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x816281326132826186b963b996b8b39898b69675827397538671984086b996b898b6957696756175975386b996b898b6957696758671762184a096b898b695769675617521738671762132a0984096b898b696756175a27381732173807387a18671762184a032a0984096b86175a273817321738073 box27686_26_gram2368_run32_eq (box27686_26_gram2368_run64_eq))

def box27686_26_gram2368 : Tree 12 := .close 91 0x816281326132826186b963b996b8b39898b69675827397538671984086b996b898b6957696756175975386b996b898b6957696758671762184a096b898b695769675617521738671762132a0984096b898b696756175a27381732173807387a18671762184a032a0984096b86175a273817321738073975387a186719541762198a084a032a0a94097406175a273817321738073914387a14031762132a084a743a787a3a27381732173a073a072a371537143717031
private theorem box27686_26_gram2368_checked : box27686_26_gram2368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2364_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2368_run (by decide +kernel)

def box27686_26_gram2364 : Tree 12 := .split 29 0x6175762161752173762132a061a5a2732173a6537653635287a132a06320a27352735371327087a3a073a072607275a1a4715471a37143717031 3 7 (73170009526101) box27686_26_gram2365 box27686_26_gram2368
private theorem box27686_26_gram2364_checked : box27686_26_gram2364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2360_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2364_run box27686_26_gram2364_left_eq box27686_26_gram2364_right_eq box27686_26_gram2365_checked box27686_26_gram2368_checked

def box27686_26_gram2360 : Tree 12 := .split 1 0x54a1 1 7 (-38946335238856) box27686_26_gram2361 box27686_26_gram2364
private theorem box27686_26_gram2360_checked : box27686_26_gram2360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2359_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2360_run box27686_26_gram2360_left_eq box27686_26_gram2360_right_eq box27686_26_gram2361_checked box27686_26_gram2364_checked

private def box27686_26_gram2369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2359_right.bind (run row27686Orientation.signs 15 0xa27332a0a273a05132a05073537143a7a273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram2369_run0 : Option (Grid 12) := box27686_26_gram2369_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2369_run0_eq : (box27686_26_gram2359_right.bind (run row27686Orientation.signs 15 0xa27332a0a273a05132a05073537143a7a273a07387a175a154a1a471a371)) = box27686_26_gram2369_run0 := by decide +kernel

private theorem box27686_26_gram2369_run : box27686_26_gram2359_right.bind (run row27686Orientation.signs 15 0xa27332a0a273a05132a05073537143a7a273a07387a175a154a1a471a371) = box27686_26_gram2369_run0 :=
  box27686_26_gram2369_run0_eq

private def box27686_26_gram2369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2369_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram2369_left : Option (Grid 12) := box27686_26_gram2369_leftRows.map Grid.ofRows
private theorem box27686_26_gram2369_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2369_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram2369_left := by decide +kernel

private def box27686_26_gram2369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2369_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram2369_right : Option (Grid 12) := box27686_26_gram2369_rightRows.map Grid.ofRows
private theorem box27686_26_gram2369_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2369_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram2369_right := by decide +kernel

private def box27686_26_gram2370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2369_left.bind (run row27686Orientation.signs 19 0x32a0a273527332a0a273a05170515031637254715371327076536372a07275a1a471a3717031))).map Grid.toRows)
private def box27686_26_gram2370_run0 : Option (Grid 12) := box27686_26_gram2370_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2370_run0_eq : (box27686_26_gram2369_left.bind (run row27686Orientation.signs 19 0x32a0a273527332a0a273a05170515031637254715371327076536372a07275a1a471a3717031)) = box27686_26_gram2370_run0 := by decide +kernel

private theorem box27686_26_gram2370_run : box27686_26_gram2369_left.bind (run row27686Orientation.signs 19 0x32a0a273527332a0a273a05170515031637254715371327076536372a07275a1a471a3717031) = box27686_26_gram2370_run0 :=
  box27686_26_gram2370_run0_eq

private def box27686_26_gram2370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2370_run0 0 0 3 7 (73170009526101) false).map Grid.toRows)
private def box27686_26_gram2370_left : Option (Grid 12) := box27686_26_gram2370_leftRows.map Grid.ofRows
private theorem box27686_26_gram2370_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2370_run0 0 0 3 7 (73170009526101) false = box27686_26_gram2370_left := by decide +kernel

private def box27686_26_gram2370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2370_run0 0 0 3 7 (73170009526101) true).map Grid.toRows)
private def box27686_26_gram2370_right : Option (Grid 12) := box27686_26_gram2370_rightRows.map Grid.ofRows
private theorem box27686_26_gram2370_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2370_run0 0 0 3 7 (73170009526101) true = box27686_26_gram2370_right := by decide +kernel

private def box27686_26_gram2371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2370_left.bind (run row27686Orientation.signs 32 0x769197619631763163b996b8b39898b6862186b996b898b6967163718261862186b996b898b66175967182618621762186b998b6617582a3a273217396718621762198a032a0617582a3a273827381732173807387a1762132a0a9406175a27381732173a073975382a170519541973150314031762132a061a587a3a2732173a073a65376539143a0726352a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram2371_run0 : Option (Grid 12) := box27686_26_gram2371_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2371_run0_eq : (box27686_26_gram2370_left.bind (run row27686Orientation.signs 32 0x769197619631763163b996b8b39898b6862186b996b898b6967163718261862186b996b898b66175967182618621762186b998b6617582a3a273217396718621762198a032a0617582a3a273827381732173807387a1762132a0a9406175a27381732173a073975382a170519541973150314031762132a061a587a3a2732173a073a65376539143a0726352a3715371437170313270)) = box27686_26_gram2371_run0 := by decide +kernel

private def box27686_26_gram2371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2371_run0.bind (run row27686Orientation.signs 32 0x769197619631763163b996b8b39898b6862186b996b898b6967163718261862186b996b898b66175967182618621762186b998b6617582a3a273217396718621762198a032a0617582a3a273827381732173807387a1))).map Grid.toRows)
private def box27686_26_gram2371_run32 : Option (Grid 12) := box27686_26_gram2371_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2371_run32_eq : (box27686_26_gram2371_run0.bind (run row27686Orientation.signs 32 0x769197619631763163b996b8b39898b6862186b996b898b6967163718261862186b996b898b66175967182618621762186b998b6617582a3a273217396718621762198a032a0617582a3a273827381732173807387a1)) = box27686_26_gram2371_run32 := by decide +kernel

private def box27686_26_gram2371_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2371_run32.bind (run row27686Orientation.signs 11 0x769197619631763163b996b8b39898b6862186b996b8))).map Grid.toRows)
private def box27686_26_gram2371_run64 : Option (Grid 12) := box27686_26_gram2371_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2371_run64_eq : (box27686_26_gram2371_run32.bind (run row27686Orientation.signs 11 0x769197619631763163b996b8b39898b6862186b996b8)) = box27686_26_gram2371_run64 := by decide +kernel

private theorem box27686_26_gram2371_run : box27686_26_gram2370_left.bind (run row27686Orientation.signs 75 0x769197619631763163b996b8b39898b6862186b996b898b6967163718261862186b996b898b66175967182618621762186b998b6617582a3a273217396718621762198a032a0617582a3a273827381732173807387a1762132a0a9406175a27381732173a073975382a170519541973150314031762132a061a587a3a2732173a073a65376539143a0726352a3715371437170313270) = box27686_26_gram2371_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x769197619631763163b996b8b39898b6862186b996b898b6967163718261862186b996b898b66175967182618621762186b998b6617582a3a273217396718621762198a032a0617582a3a273827381732173807387a1762132a0a9406175a27381732173a073975382a170519541973150314031762132a061a587a3a2732173a073a65376539143a0726352a3715371437170313270 box27686_26_gram2371_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x769197619631763163b996b8b39898b6862186b996b898b6967163718261862186b996b898b66175967182618621762186b998b6617582a3a273217396718621762198a032a0617582a3a273827381732173807387a1 box27686_26_gram2371_run32_eq (box27686_26_gram2371_run64_eq))

def box27686_26_gram2371 : Tree 12 := .close 75 0x769197619631763163b996b8b39898b6862186b996b898b6967163718261862186b996b898b66175967182618621762186b998b6617582a3a273217396718621762198a032a0617582a3a273827381732173807387a1762132a0a9406175a27381732173a073975382a170519541973150314031762132a061a587a3a2732173a073a65376539143a0726352a3715371437170313270
private theorem box27686_26_gram2371_checked : box27686_26_gram2371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2370_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2371_run (by decide +kernel)

private def box27686_26_gram2372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2370_right.bind (run row27686Orientation.signs 32 0xa653a682a3826382a6328261862186b963b996b8b39898b6967182618621762186b996b898b6617582a3a273217396718621762198a032a021a7617582a3a273827381732173807387a182a1762132a0a94021a76175a27381732173a073975370519541973150314031762132a032a721a761a587a3a2732173a073a65376539143a0726352a371537143717031))).map Grid.toRows)
private def box27686_26_gram2372_run0 : Option (Grid 12) := box27686_26_gram2372_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2372_run0_eq : (box27686_26_gram2370_right.bind (run row27686Orientation.signs 32 0xa653a682a3826382a6328261862186b963b996b8b39898b6967182618621762186b996b898b6617582a3a273217396718621762198a032a021a7617582a3a273827381732173807387a182a1762132a0a94021a76175a27381732173a073975370519541973150314031762132a032a721a761a587a3a2732173a073a65376539143a0726352a371537143717031)) = box27686_26_gram2372_run0 := by decide +kernel

private def box27686_26_gram2372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2372_run0.bind (run row27686Orientation.signs 32 0xa653a682a3826382a6328261862186b963b996b8b39898b6967182618621762186b996b898b6617582a3a273217396718621762198a032a021a7617582a3a273827381732173807387a182a17621))).map Grid.toRows)
private def box27686_26_gram2372_run32 : Option (Grid 12) := box27686_26_gram2372_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2372_run32_eq : (box27686_26_gram2372_run0.bind (run row27686Orientation.signs 32 0xa653a682a3826382a6328261862186b963b996b8b39898b6967182618621762186b996b898b6617582a3a273217396718621762198a032a021a7617582a3a273827381732173807387a182a17621)) = box27686_26_gram2372_run32 := by decide +kernel

private def box27686_26_gram2372_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2372_run32.bind (run row27686Orientation.signs 7 0xa653a682a3826382a63282618621))).map Grid.toRows)
private def box27686_26_gram2372_run64 : Option (Grid 12) := box27686_26_gram2372_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2372_run64_eq : (box27686_26_gram2372_run32.bind (run row27686Orientation.signs 7 0xa653a682a3826382a63282618621)) = box27686_26_gram2372_run64 := by decide +kernel

private theorem box27686_26_gram2372_run : box27686_26_gram2370_right.bind (run row27686Orientation.signs 71 0xa653a682a3826382a6328261862186b963b996b8b39898b6967182618621762186b996b898b6617582a3a273217396718621762198a032a021a7617582a3a273827381732173807387a182a1762132a0a94021a76175a27381732173a073975370519541973150314031762132a032a721a761a587a3a2732173a073a65376539143a0726352a371537143717031) = box27686_26_gram2372_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0xa653a682a3826382a6328261862186b963b996b8b39898b6967182618621762186b996b898b6617582a3a273217396718621762198a032a021a7617582a3a273827381732173807387a182a1762132a0a94021a76175a27381732173a073975370519541973150314031762132a032a721a761a587a3a2732173a073a65376539143a0726352a371537143717031 box27686_26_gram2372_run0_eq (run_from_eq row27686Orientation.signs 32 7 0xa653a682a3826382a6328261862186b963b996b8b39898b6967182618621762186b996b898b6617582a3a273217396718621762198a032a021a7617582a3a273827381732173807387a182a17621 box27686_26_gram2372_run32_eq (box27686_26_gram2372_run64_eq))

def box27686_26_gram2372 : Tree 12 := .close 71 0xa653a682a3826382a6328261862186b963b996b8b39898b6967182618621762186b996b898b6617582a3a273217396718621762198a032a021a7617582a3a273827381732173807387a182a1762132a0a94021a76175a27381732173a073975370519541973150314031762132a032a721a761a587a3a2732173a073a65376539143a0726352a371537143717031
private theorem box27686_26_gram2372_checked : box27686_26_gram2372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2370_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2372_run (by decide +kernel)

def box27686_26_gram2370 : Tree 12 := .split 19 0x32a0a273527332a0a273a05170515031637254715371327076536372a07275a1a471a3717031 3 7 (73170009526101) box27686_26_gram2371 box27686_26_gram2372
private theorem box27686_26_gram2370_checked : box27686_26_gram2370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2369_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2370_run box27686_26_gram2370_left_eq box27686_26_gram2370_right_eq box27686_26_gram2371_checked box27686_26_gram2372_checked

private def box27686_26_gram2373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2369_right.bind (run row27686Orientation.signs 32 0x2173a37232a0a273a051503132a061a5a273a653765363525341403132a063203210a27352732173a073a072607275a1a4715471a371537143717651703132a0))).map Grid.toRows)
private def box27686_26_gram2373_run0 : Option (Grid 12) := box27686_26_gram2373_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2373_run0_eq : (box27686_26_gram2369_right.bind (run row27686Orientation.signs 32 0x2173a37232a0a273a051503132a061a5a273a653765363525341403132a063203210a27352732173a073a072607275a1a4715471a371537143717651703132a0)) = box27686_26_gram2373_run0 := by decide +kernel

private theorem box27686_26_gram2373_run : box27686_26_gram2369_right.bind (run row27686Orientation.signs 32 0x2173a37232a0a273a051503132a061a5a273a653765363525341403132a063203210a27352732173a073a072607275a1a4715471a371537143717651703132a0) = box27686_26_gram2373_run0 :=
  box27686_26_gram2373_run0_eq

private def box27686_26_gram2373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2373_run0 0 0 3 7 (73170009526101) false).map Grid.toRows)
private def box27686_26_gram2373_left : Option (Grid 12) := box27686_26_gram2373_leftRows.map Grid.ofRows
private theorem box27686_26_gram2373_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2373_run0 0 0 3 7 (73170009526101) false = box27686_26_gram2373_left := by decide +kernel

private def box27686_26_gram2373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2373_run0 0 0 3 7 (73170009526101) true).map Grid.toRows)
private def box27686_26_gram2373_right : Option (Grid 12) := box27686_26_gram2373_rightRows.map Grid.ofRows
private theorem box27686_26_gram2373_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2373_run0 0 0 3 7 (73170009526101) true = box27686_26_gram2373_right := by decide +kernel

private def box27686_26_gram2374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2373_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a3a27381739753a372954197318621762132a0984084a782a721a7617587a382a380a3a273827381732173a07380739143a37287a14031762132a043a7617587a3a273a073a072a37170317621))).map Grid.toRows)
private def box27686_26_gram2374_run0 : Option (Grid 12) := box27686_26_gram2374_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2374_run0_eq : (box27686_26_gram2373_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a3a27381739753a372954197318621762132a0984084a782a721a7617587a382a380a3a273827381732173a07380739143a37287a14031762132a043a7617587a3a273a073a072a37170317621)) = box27686_26_gram2374_run0 := by decide +kernel

private def box27686_26_gram2374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2374_run0.bind (run row27686Orientation.signs 13 0x826186b996b898b69675617582a3a27381739753a37295419731))).map Grid.toRows)
private def box27686_26_gram2374_run32 : Option (Grid 12) := box27686_26_gram2374_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2374_run32_eq : (box27686_26_gram2374_run0.bind (run row27686Orientation.signs 13 0x826186b996b898b69675617582a3a27381739753a37295419731)) = box27686_26_gram2374_run32 := by decide +kernel

private theorem box27686_26_gram2374_run : box27686_26_gram2373_left.bind (run row27686Orientation.signs 45 0x826186b996b898b69675617582a3a27381739753a372954197318621762132a0984084a782a721a7617587a382a380a3a273827381732173a07380739143a37287a14031762132a043a7617587a3a273a073a072a37170317621) = box27686_26_gram2374_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x826186b996b898b69675617582a3a27381739753a372954197318621762132a0984084a782a721a7617587a382a380a3a273827381732173a07380739143a37287a14031762132a043a7617587a3a273a073a072a37170317621 box27686_26_gram2374_run0_eq (box27686_26_gram2374_run32_eq)

def box27686_26_gram2374 : Tree 12 := .close 45 0x826186b996b898b69675617582a3a27381739753a372954197318621762132a0984084a782a721a7617587a382a380a3a273827381732173a07380739143a37287a14031762132a043a7617587a3a273a073a072a37170317621
private theorem box27686_26_gram2374_checked : box27686_26_gram2374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2373_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2374_run (by decide +kernel)

private def box27686_26_gram2375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2373_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b882a721a798b696758675617587a385a382a38573a2738273817397539543a37287a1954185415341762198a032a0a94097402130321084a743a732a721a7617587a380a3a2732173a0739143a372a072a3715371437170317621))).map Grid.toRows)
private def box27686_26_gram2375_run0 : Option (Grid 12) := box27686_26_gram2375_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2375_run0_eq : (box27686_26_gram2373_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b882a721a798b696758675617587a385a382a38573a2738273817397539543a37287a1954185415341762198a032a0a94097402130321084a743a732a721a7617587a380a3a2732173a0739143a372a072a3715371437170317621)) = box27686_26_gram2375_run0 := by decide +kernel

private def box27686_26_gram2375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2375_run0.bind (run row27686Orientation.signs 18 0x86212130321086b996b882a721a798b696758675617587a385a382a38573a27382738173))).map Grid.toRows)
private def box27686_26_gram2375_run32 : Option (Grid 12) := box27686_26_gram2375_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2375_run32_eq : (box27686_26_gram2375_run0.bind (run row27686Orientation.signs 18 0x86212130321086b996b882a721a798b696758675617587a385a382a38573a27382738173)) = box27686_26_gram2375_run32 := by decide +kernel

private theorem box27686_26_gram2375_run : box27686_26_gram2373_right.bind (run row27686Orientation.signs 50 0x86212130321086b996b882a721a798b696758675617587a385a382a38573a2738273817397539543a37287a1954185415341762198a032a0a94097402130321084a743a732a721a7617587a380a3a2732173a0739143a372a072a3715371437170317621) = box27686_26_gram2375_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x86212130321086b996b882a721a798b696758675617587a385a382a38573a2738273817397539543a37287a1954185415341762198a032a0a94097402130321084a743a732a721a7617587a380a3a2732173a0739143a372a072a3715371437170317621 box27686_26_gram2375_run0_eq (box27686_26_gram2375_run32_eq)

def box27686_26_gram2375 : Tree 12 := .close 50 0x86212130321086b996b882a721a798b696758675617587a385a382a38573a2738273817397539543a37287a1954185415341762198a032a0a94097402130321084a743a732a721a7617587a380a3a2732173a0739143a372a072a3715371437170317621
private theorem box27686_26_gram2375_checked : box27686_26_gram2375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2373_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2375_run (by decide +kernel)

def box27686_26_gram2373 : Tree 12 := .split 32 0x2173a37232a0a273a051503132a061a5a273a653765363525341403132a063203210a27352732173a073a072607275a1a4715471a371537143717651703132a0 3 7 (73170009526101) box27686_26_gram2374 box27686_26_gram2375
private theorem box27686_26_gram2373_checked : box27686_26_gram2373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2369_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2373_run box27686_26_gram2373_left_eq box27686_26_gram2373_right_eq box27686_26_gram2374_checked box27686_26_gram2375_checked

def box27686_26_gram2369 : Tree 12 := .split 15 0xa27332a0a273a05132a05073537143a7a273a07387a175a154a1a471a371 1 7 (-38946335238856) box27686_26_gram2370 box27686_26_gram2373
private theorem box27686_26_gram2369_checked : box27686_26_gram2369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2359_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2369_run box27686_26_gram2369_left_eq box27686_26_gram2369_right_eq box27686_26_gram2370_checked box27686_26_gram2373_checked

def box27686_26_gram2359 : Tree 12 := .split 2 0xa0727031 1 10 (129547090978453) box27686_26_gram2360 box27686_26_gram2369
theorem box27686_26_gram2359_checked : box27686_26_gram2359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2358_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2359_run box27686_26_gram2359_left_eq box27686_26_gram2359_right_eq box27686_26_gram2360_checked box27686_26_gram2369_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
