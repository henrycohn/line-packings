module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram2937_run : box27686_29_gram2909_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2909_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2909_right

private def box27686_29_gram2937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2909_right 0 0 3 7 (103608754035414) false).map Grid.toRows)
private def box27686_29_gram2937_left : Option (Grid 12) := box27686_29_gram2937_leftRows.map Grid.ofRows
private theorem box27686_29_gram2937_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2909_right 0 0 3 7 (103608754035414) false = box27686_29_gram2937_left := by decide +kernel

private def box27686_29_gram2937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2909_right 0 0 3 7 (103608754035414) true).map Grid.toRows)
private def box27686_29_gram2937_right : Option (Grid 12) := box27686_29_gram2937_rightRows.map Grid.ofRows
private theorem box27686_29_gram2937_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2909_right 0 0 3 7 (103608754035414) true = box27686_29_gram2937_right := by decide +kernel

private def box27686_29_gram2938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2937_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_29_gram2938_run0 : Option (Grid 12) := box27686_29_gram2938_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2938_run0_eq : (box27686_29_gram2937_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_29_gram2938_run0 := by decide +kernel

private theorem box27686_29_gram2938_run : box27686_29_gram2937_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_29_gram2938_run0 :=
  box27686_29_gram2938_run0_eq

private def box27686_29_gram2938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2938_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram2938_left : Option (Grid 12) := box27686_29_gram2938_leftRows.map Grid.ofRows
private theorem box27686_29_gram2938_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2938_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2938_left := by decide +kernel

private def box27686_29_gram2938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2938_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram2938_right : Option (Grid 12) := box27686_29_gram2938_rightRows.map Grid.ofRows
private theorem box27686_29_gram2938_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2938_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2938_right := by decide +kernel

private def box27686_29_gram2939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2938_left.bind (run row27686Orientation.signs 4 0x43a754a1a471a371))).map Grid.toRows)
private def box27686_29_gram2939_run0 : Option (Grid 12) := box27686_29_gram2939_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2939_run0_eq : (box27686_29_gram2938_left.bind (run row27686Orientation.signs 4 0x43a754a1a471a371)) = box27686_29_gram2939_run0 := by decide +kernel

private theorem box27686_29_gram2939_run : box27686_29_gram2938_left.bind (run row27686Orientation.signs 4 0x43a754a1a471a371) = box27686_29_gram2939_run0 :=
  box27686_29_gram2939_run0_eq

private def box27686_29_gram2939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2939_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2939_left : Option (Grid 12) := box27686_29_gram2939_leftRows.map Grid.ofRows
private theorem box27686_29_gram2939_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2939_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram2939_left := by decide +kernel

private def box27686_29_gram2939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2939_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2939_right : Option (Grid 12) := box27686_29_gram2939_rightRows.map Grid.ofRows
private theorem box27686_29_gram2939_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2939_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram2939_right := by decide +kernel

private def box27686_29_gram2940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2939_left.bind (run row27686Orientation.signs 4 0x507375a1a4717031))).map Grid.toRows)
private def box27686_29_gram2940_run0 : Option (Grid 12) := box27686_29_gram2940_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2940_run0_eq : (box27686_29_gram2939_left.bind (run row27686Orientation.signs 4 0x507375a1a4717031)) = box27686_29_gram2940_run0 := by decide +kernel

private theorem box27686_29_gram2940_run : box27686_29_gram2939_left.bind (run row27686Orientation.signs 4 0x507375a1a4717031) = box27686_29_gram2940_run0 :=
  box27686_29_gram2940_run0_eq

private def box27686_29_gram2940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2940_run0 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram2940_left : Option (Grid 12) := box27686_29_gram2940_leftRows.map Grid.ofRows
private theorem box27686_29_gram2940_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2940_run0 0 0 3 7 (97735383607242) false = box27686_29_gram2940_left := by decide +kernel

private def box27686_29_gram2940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2940_run0 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram2940_right : Option (Grid 12) := box27686_29_gram2940_rightRows.map Grid.ofRows
private theorem box27686_29_gram2940_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2940_run0 0 0 3 7 (97735383607242) true = box27686_29_gram2940_right := by decide +kernel

private def box27686_29_gram2941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2940_left.bind (run row27686Orientation.signs 15 0x6372213052738073765363724031327032a787a3a072a371537143717031))).map Grid.toRows)
private def box27686_29_gram2941_run0 : Option (Grid 12) := box27686_29_gram2941_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2941_run0_eq : (box27686_29_gram2940_left.bind (run row27686Orientation.signs 15 0x6372213052738073765363724031327032a787a3a072a371537143717031)) = box27686_29_gram2941_run0 := by decide +kernel

private theorem box27686_29_gram2941_run : box27686_29_gram2940_left.bind (run row27686Orientation.signs 15 0x6372213052738073765363724031327032a787a3a072a371537143717031) = box27686_29_gram2941_run0 :=
  box27686_29_gram2941_run0_eq

private def box27686_29_gram2941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2941_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2941_left : Option (Grid 12) := box27686_29_gram2941_leftRows.map Grid.ofRows
private theorem box27686_29_gram2941_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2941_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2941_left := by decide +kernel

private def box27686_29_gram2941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2941_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2941_right : Option (Grid 12) := box27686_29_gram2941_rightRows.map Grid.ofRows
private theorem box27686_29_gram2941_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2941_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2941_right := by decide +kernel

private def box27686_29_gram2942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2941_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967598a3867195717621a94086b996b896758675617598a39753984385a19571a051954150318621762184a0a940974061a584938193857382738073914353714031a62198a0a94043a761a587a3a273a073a6537653635275a154a152a1a471a371))).map Grid.toRows)
private def box27686_29_gram2942_run0 : Option (Grid 12) := box27686_29_gram2942_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2942_run0_eq : (box27686_29_gram2941_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967598a3867195717621a94086b996b896758675617598a39753984385a19571a051954150318621762184a0a940974061a584938193857382738073914353714031a62198a0a94043a761a587a3a273a073a6537653635275a154a152a1a471a371)) = box27686_29_gram2942_run0 := by decide +kernel

private def box27686_29_gram2942_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2942_run0.bind (run row27686Orientation.signs 20 0x86b996b898b6967598a3867195717621a94086b996b896758675617598a39753984385a19571a051))).map Grid.toRows)
private def box27686_29_gram2942_run32 : Option (Grid 12) := box27686_29_gram2942_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2942_run32_eq : (box27686_29_gram2942_run0.bind (run row27686Orientation.signs 20 0x86b996b898b6967598a3867195717621a94086b996b896758675617598a39753984385a19571a051)) = box27686_29_gram2942_run32 := by decide +kernel

private theorem box27686_29_gram2942_run : box27686_29_gram2941_left.bind (run row27686Orientation.signs 52 0x86b996b898b6967598a3867195717621a94086b996b896758675617598a39753984385a19571a051954150318621762184a0a940974061a584938193857382738073914353714031a62198a0a94043a761a587a3a273a073a6537653635275a154a152a1a471a371) = box27686_29_gram2942_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x86b996b898b6967598a3867195717621a94086b996b896758675617598a39753984385a19571a051954150318621762184a0a940974061a584938193857382738073914353714031a62198a0a94043a761a587a3a273a073a6537653635275a154a152a1a471a371 box27686_29_gram2942_run0_eq (box27686_29_gram2942_run32_eq)

def box27686_29_gram2942 : Tree 12 := .close 52 0x86b996b898b6967598a3867195717621a94086b996b896758675617598a39753984385a19571a051954150318621762184a0a940974061a584938193857382738073914353714031a62198a0a94043a761a587a3a273a073a6537653635275a154a152a1a471a371
private theorem box27686_29_gram2942_checked : box27686_29_gram2942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2941_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2942_run (by decide +kernel)

private def box27686_29_gram2943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2941_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671957176219840974021a76175a273807397539541762184a061a58493a6539143635252a1213043a732a721a787a3a2735273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram2943_run0 : Option (Grid 12) := box27686_29_gram2943_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2943_run0_eq : (box27686_29_gram2941_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671957176219840974021a76175a273807397539541762184a061a58493a6539143635252a1213043a732a721a787a3a2735273a07375a154a1a471a371)) = box27686_29_gram2943_run0 := by decide +kernel

private def box27686_29_gram2943_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2943_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_29_gram2943_run32 : Option (Grid 12) := box27686_29_gram2943_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2943_run32_eq : (box27686_29_gram2943_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_29_gram2943_run32 := by decide +kernel

private theorem box27686_29_gram2943_run : box27686_29_gram2941_right.bind (run row27686Orientation.signs 35 0x86b996b898b696758671957176219840974021a76175a273807397539541762184a061a58493a6539143635252a1213043a732a721a787a3a2735273a07375a154a1a471a371) = box27686_29_gram2943_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b696758671957176219840974021a76175a273807397539541762184a061a58493a6539143635252a1213043a732a721a787a3a2735273a07375a154a1a471a371 box27686_29_gram2943_run0_eq (box27686_29_gram2943_run32_eq)

def box27686_29_gram2943 : Tree 12 := .close 35 0x86b996b898b696758671957176219840974021a76175a273807397539541762184a061a58493a6539143635252a1213043a732a721a787a3a2735273a07375a154a1a471a371
private theorem box27686_29_gram2943_checked : box27686_29_gram2943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2941_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2943_run (by decide +kernel)

def box27686_29_gram2941 : Tree 12 := .split 15 0x6372213052738073765363724031327032a787a3a072a371537143717031 1 10 (124953344986881) box27686_29_gram2942 box27686_29_gram2943
private theorem box27686_29_gram2941_checked : box27686_29_gram2941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2940_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2941_run box27686_29_gram2941_left_eq box27686_29_gram2941_right_eq box27686_29_gram2942_checked box27686_29_gram2943_checked

private def box27686_29_gram2944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2940_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b8967561758621762161757621984076536352615252a1957184a097402130632082735273807391439541403160213270213084a743a732a787a3a0739143a0726072a37153714371973170313270))).map Grid.toRows)
private def box27686_29_gram2944_run0 : Option (Grid 12) := box27686_29_gram2944_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2944_run0_eq : (box27686_29_gram2940_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b8967561758621762161757621984076536352615252a1957184a097402130632082735273807391439541403160213270213084a743a732a787a3a0739143a0726072a37153714371973170313270)) = box27686_29_gram2944_run0 := by decide +kernel

private def box27686_29_gram2944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2944_run0.bind (run row27686Orientation.signs 15 0x86b996b898b696718671762186b996b89675617586217621617576219840))).map Grid.toRows)
private def box27686_29_gram2944_run32 : Option (Grid 12) := box27686_29_gram2944_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2944_run32_eq : (box27686_29_gram2944_run0.bind (run row27686Orientation.signs 15 0x86b996b898b696718671762186b996b89675617586217621617576219840)) = box27686_29_gram2944_run32 := by decide +kernel

private theorem box27686_29_gram2944_run : box27686_29_gram2940_right.bind (run row27686Orientation.signs 47 0x86b996b898b696718671762186b996b8967561758621762161757621984076536352615252a1957184a097402130632082735273807391439541403160213270213084a743a732a787a3a0739143a0726072a37153714371973170313270) = box27686_29_gram2944_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86b996b898b696718671762186b996b8967561758621762161757621984076536352615252a1957184a097402130632082735273807391439541403160213270213084a743a732a787a3a0739143a0726072a37153714371973170313270 box27686_29_gram2944_run0_eq (box27686_29_gram2944_run32_eq)

def box27686_29_gram2944 : Tree 12 := .close 47 0x86b996b898b696718671762186b996b8967561758621762161757621984076536352615252a1957184a097402130632082735273807391439541403160213270213084a743a732a787a3a0739143a0726072a37153714371973170313270
private theorem box27686_29_gram2944_checked : box27686_29_gram2944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2940_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2944_run (by decide +kernel)

def box27686_29_gram2940 : Tree 12 := .split 4 0x507375a1a4717031 3 7 (97735383607242) box27686_29_gram2941 box27686_29_gram2944
private theorem box27686_29_gram2940_checked : box27686_29_gram2940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2939_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2940_run box27686_29_gram2940_left_eq box27686_29_gram2940_right_eq box27686_29_gram2941_checked box27686_29_gram2944_checked

private def box27686_29_gram2945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2939_right.bind (run row27686Orientation.signs 32 0x21a7a2712130321021a7a27121306320321021a7a27160212130321021a76152a27152712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a271213021a7a273527350735371327032a7607275a1a4715471a3717031))).map Grid.toRows)
private def box27686_29_gram2945_run0 : Option (Grid 12) := box27686_29_gram2945_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2945_run0_eq : (box27686_29_gram2939_right.bind (run row27686Orientation.signs 32 0x21a7a2712130321021a7a27121306320321021a7a27160212130321021a76152a27152712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a271213021a7a273527350735371327032a7607275a1a4715471a3717031)) = box27686_29_gram2945_run0 := by decide +kernel

private def box27686_29_gram2945_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2945_run0.bind (run row27686Orientation.signs 20 0x21a7a2712130321021a7a27121306320321021a7a27160212130321021a76152a271527121303210))).map Grid.toRows)
private def box27686_29_gram2945_run32 : Option (Grid 12) := box27686_29_gram2945_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2945_run32_eq : (box27686_29_gram2945_run0.bind (run row27686Orientation.signs 20 0x21a7a2712130321021a7a27121306320321021a7a27160212130321021a76152a271527121303210)) = box27686_29_gram2945_run32 := by decide +kernel

private theorem box27686_29_gram2945_run : box27686_29_gram2939_right.bind (run row27686Orientation.signs 52 0x21a7a2712130321021a7a27121306320321021a7a27160212130321021a76152a27152712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a271213021a7a273527350735371327032a7607275a1a4715471a3717031) = box27686_29_gram2945_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x21a7a2712130321021a7a27121306320321021a7a27160212130321021a76152a27152712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a271213021a7a273527350735371327032a7607275a1a4715471a3717031 box27686_29_gram2945_run0_eq (box27686_29_gram2945_run32_eq)

private def box27686_29_gram2945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2945_run32 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram2945_left : Option (Grid 12) := box27686_29_gram2945_leftRows.map Grid.ofRows
private theorem box27686_29_gram2945_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2945_run32 0 0 3 7 (97735383607242) false = box27686_29_gram2945_left := by decide +kernel

private def box27686_29_gram2945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2945_run32 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram2945_right : Option (Grid 12) := box27686_29_gram2945_rightRows.map Grid.ofRows
private theorem box27686_29_gram2945_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2945_run32 0 0 3 7 (97735383607242) true = box27686_29_gram2945_right := by decide +kernel

private def box27686_29_gram2946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2945_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a3a273827381739753a37287a18671a2719541762198a0a94097402130321021a7617587a3a273817380739143a372a27140515031762132a02130321043a732a721a787a3a273a0737653a07263526152a37153715271703121303210))).map Grid.toRows)
private def box27686_29_gram2946_run0 : Option (Grid 12) := box27686_29_gram2946_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2946_run0_eq : (box27686_29_gram2945_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a3a273827381739753a37287a18671a2719541762198a0a94097402130321021a7617587a3a273817380739143a372a27140515031762132a02130321043a732a721a787a3a273a0737653a07263526152a37153715271703121303210)) = box27686_29_gram2946_run0 := by decide +kernel

private def box27686_29_gram2946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2946_run0.bind (run row27686Orientation.signs 21 0x826186b996b898b69675617582a3a273827381739753a37287a18671a2719541762198a0a94097402130))).map Grid.toRows)
private def box27686_29_gram2946_run32 : Option (Grid 12) := box27686_29_gram2946_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2946_run32_eq : (box27686_29_gram2946_run0.bind (run row27686Orientation.signs 21 0x826186b996b898b69675617582a3a273827381739753a37287a18671a2719541762198a0a94097402130)) = box27686_29_gram2946_run32 := by decide +kernel

private theorem box27686_29_gram2946_run : box27686_29_gram2945_left.bind (run row27686Orientation.signs 53 0x826186b996b898b69675617582a3a273827381739753a37287a18671a2719541762198a0a94097402130321021a7617587a3a273817380739143a372a27140515031762132a02130321043a732a721a787a3a273a0737653a07263526152a37153715271703121303210) = box27686_29_gram2946_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x826186b996b898b69675617582a3a273827381739753a37287a18671a2719541762198a0a94097402130321021a7617587a3a273817380739143a372a27140515031762132a02130321043a732a721a787a3a273a0737653a07263526152a37153715271703121303210 box27686_29_gram2946_run0_eq (box27686_29_gram2946_run32_eq)

def box27686_29_gram2946 : Tree 12 := .close 53 0x826186b996b898b69675617582a3a273827381739753a37287a18671a2719541762198a0a94097402130321021a7617587a3a273817380739143a372a27140515031762132a02130321043a732a721a787a3a273a0737653a07263526152a37153715271703121303210
private theorem box27686_29_gram2946_checked : box27686_29_gram2946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2945_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2946_run (by decide +kernel)

private def box27686_29_gram2947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2945_right.bind (run row27686Orientation.signs 12 0x312021a7a273a372a27132712130321032a721a7a273a371))).map Grid.toRows)
private def box27686_29_gram2947_run0 : Option (Grid 12) := box27686_29_gram2947_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2947_run0_eq : (box27686_29_gram2945_right.bind (run row27686Orientation.signs 12 0x312021a7a273a372a27132712130321032a721a7a273a371)) = box27686_29_gram2947_run0 := by decide +kernel

private theorem box27686_29_gram2947_run : box27686_29_gram2945_right.bind (run row27686Orientation.signs 12 0x312021a7a273a372a27132712130321032a721a7a273a371) = box27686_29_gram2947_run0 :=
  box27686_29_gram2947_run0_eq

def box27686_29_gram2947 : Tree 12 := .close 12 0x312021a7a273a372a27132712130321032a721a7a273a371
private theorem box27686_29_gram2947_checked : box27686_29_gram2947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2945_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2947_run (by decide +kernel)

def box27686_29_gram2945 : Tree 12 := .split 52 0x21a7a2712130321021a7a27121306320321021a7a27160212130321021a76152a27152712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a271213021a7a273527350735371327032a7607275a1a4715471a3717031 3 7 (97735383607242) box27686_29_gram2946 box27686_29_gram2947
private theorem box27686_29_gram2945_checked : box27686_29_gram2945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2939_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2945_run box27686_29_gram2945_left_eq box27686_29_gram2945_right_eq box27686_29_gram2946_checked box27686_29_gram2947_checked

def box27686_29_gram2939 : Tree 12 := .split 4 0x43a754a1a471a371 1 7 (-40357871039510) box27686_29_gram2940 box27686_29_gram2945
private theorem box27686_29_gram2939_checked : box27686_29_gram2939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2938_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2939_run box27686_29_gram2939_left_eq box27686_29_gram2939_right_eq box27686_29_gram2940_checked box27686_29_gram2945_checked

private def box27686_29_gram2948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2938_right.bind (run row27686Orientation.signs 7 0x2130327043a732a7a273a471a371))).map Grid.toRows)
private def box27686_29_gram2948_run0 : Option (Grid 12) := box27686_29_gram2948_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2948_run0_eq : (box27686_29_gram2938_right.bind (run row27686Orientation.signs 7 0x2130327043a732a7a273a471a371)) = box27686_29_gram2948_run0 := by decide +kernel

private theorem box27686_29_gram2948_run : box27686_29_gram2938_right.bind (run row27686Orientation.signs 7 0x2130327043a732a7a273a471a371) = box27686_29_gram2948_run0 :=
  box27686_29_gram2948_run0_eq

private def box27686_29_gram2948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2948_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2948_left : Option (Grid 12) := box27686_29_gram2948_leftRows.map Grid.ofRows
private theorem box27686_29_gram2948_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2948_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram2948_left := by decide +kernel

private def box27686_29_gram2948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2948_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2948_right : Option (Grid 12) := box27686_29_gram2948_rightRows.map Grid.ofRows
private theorem box27686_29_gram2948_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2948_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram2948_right := by decide +kernel

private def box27686_29_gram2949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2948_left.bind (run row27686Orientation.signs 32 0x21a761a5a671a27176212130321021a761a5a671a27176212130321021a761a5a271a6212130321021a761a5a271a6212130321021a761a5a271a6212130321021a7a2712130321021a7a271213021a76152a2715271327021a7527370a2a271a051954150312130632054715371327032a79143504375a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram2949_run0 : Option (Grid 12) := box27686_29_gram2949_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2949_run0_eq : (box27686_29_gram2948_left.bind (run row27686Orientation.signs 32 0x21a761a5a671a27176212130321021a761a5a671a27176212130321021a761a5a271a6212130321021a761a5a271a6212130321021a761a5a271a6212130321021a7a2712130321021a7a271213021a76152a2715271327021a7527370a2a271a051954150312130632054715371327032a79143504375a1a471a37143717031)) = box27686_29_gram2949_run0 := by decide +kernel

private def box27686_29_gram2949_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2949_run0.bind (run row27686Orientation.signs 32 0x21a761a5a671a27176212130321021a761a5a671a27176212130321021a761a5a271a6212130321021a761a5a271a6212130321021a761a5a271a62121303210))).map Grid.toRows)
private def box27686_29_gram2949_run32 : Option (Grid 12) := box27686_29_gram2949_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2949_run32_eq : (box27686_29_gram2949_run0.bind (run row27686Orientation.signs 32 0x21a761a5a671a27176212130321021a761a5a671a27176212130321021a761a5a271a6212130321021a761a5a271a6212130321021a761a5a271a62121303210)) = box27686_29_gram2949_run32 := by decide +kernel

private theorem box27686_29_gram2949_run : box27686_29_gram2948_left.bind (run row27686Orientation.signs 64 0x21a761a5a671a27176212130321021a761a5a671a27176212130321021a761a5a271a6212130321021a761a5a271a6212130321021a761a5a271a6212130321021a7a2712130321021a7a271213021a76152a2715271327021a7527370a2a271a051954150312130632054715371327032a79143504375a1a471a37143717031) = box27686_29_gram2949_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x21a761a5a671a27176212130321021a761a5a671a27176212130321021a761a5a271a6212130321021a761a5a271a6212130321021a761a5a271a6212130321021a7a2712130321021a7a271213021a76152a2715271327021a7527370a2a271a051954150312130632054715371327032a79143504375a1a471a37143717031 box27686_29_gram2949_run0_eq (box27686_29_gram2949_run32_eq)

private def box27686_29_gram2949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2949_run32 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram2949_left : Option (Grid 12) := box27686_29_gram2949_leftRows.map Grid.ofRows
private theorem box27686_29_gram2949_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2949_run32 0 0 3 7 (97735383607242) false = box27686_29_gram2949_left := by decide +kernel

private def box27686_29_gram2949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2949_run32 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram2949_right : Option (Grid 12) := box27686_29_gram2949_rightRows.map Grid.ofRows
private theorem box27686_29_gram2949_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2949_run32 0 0 3 7 (97735383607242) true = box27686_29_gram2949_right := by decide +kernel

private def box27686_29_gram2950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2949_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba8686a38673a372a67196716371a271a6217621a321632198a0a94097402130321021a761a5a273a0738073a3727032a671a2713271403176212130321032a721a761a587a3a27397539143a072a671a37143717031762121303210))).map Grid.toRows)
private def box27686_29_gram2950_run0 : Option (Grid 12) := box27686_29_gram2950_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2950_run0_eq : (box27686_29_gram2949_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba8686a38673a372a67196716371a271a6217621a321632198a0a94097402130321021a761a5a273a0738073a3727032a671a2713271403176212130321032a721a761a587a3a27397539143a072a671a37143717031762121303210)) = box27686_29_gram2950_run0 := by decide +kernel

private def box27686_29_gram2950_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2950_run0.bind (run row27686Orientation.signs 18 0x63b996b898b6b3a6ba8686a38673a372a67196716371a271a6217621a321632198a0a940))).map Grid.toRows)
private def box27686_29_gram2950_run32 : Option (Grid 12) := box27686_29_gram2950_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2950_run32_eq : (box27686_29_gram2950_run0.bind (run row27686Orientation.signs 18 0x63b996b898b6b3a6ba8686a38673a372a67196716371a271a6217621a321632198a0a940)) = box27686_29_gram2950_run32 := by decide +kernel

private theorem box27686_29_gram2950_run : box27686_29_gram2949_left.bind (run row27686Orientation.signs 50 0x63b996b898b6b3a6ba8686a38673a372a67196716371a271a6217621a321632198a0a94097402130321021a761a5a273a0738073a3727032a671a2713271403176212130321032a721a761a587a3a27397539143a072a671a37143717031762121303210) = box27686_29_gram2950_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b996b898b6b3a6ba8686a38673a372a67196716371a271a6217621a321632198a0a94097402130321021a761a5a273a0738073a3727032a671a2713271403176212130321032a721a761a587a3a27397539143a072a671a37143717031762121303210 box27686_29_gram2950_run0_eq (box27686_29_gram2950_run32_eq)

def box27686_29_gram2950 : Tree 12 := .close 50 0x63b996b898b6b3a6ba8686a38673a372a67196716371a271a6217621a321632198a0a94097402130321021a761a5a273a0738073a3727032a671a2713271403176212130321032a721a761a587a3a27397539143a072a671a37143717031762121303210
private theorem box27686_29_gram2950_checked : box27686_29_gram2950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2949_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2950_run (by decide +kernel)

private def box27686_29_gram2951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2949_right.bind (run row27686Orientation.signs 14 0x321021a7a273a372a27132712130321032a721a7a273a372a3713210))).map Grid.toRows)
private def box27686_29_gram2951_run0 : Option (Grid 12) := box27686_29_gram2951_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2951_run0_eq : (box27686_29_gram2949_right.bind (run row27686Orientation.signs 14 0x321021a7a273a372a27132712130321032a721a7a273a372a3713210)) = box27686_29_gram2951_run0 := by decide +kernel

private theorem box27686_29_gram2951_run : box27686_29_gram2949_right.bind (run row27686Orientation.signs 14 0x321021a7a273a372a27132712130321032a721a7a273a372a3713210) = box27686_29_gram2951_run0 :=
  box27686_29_gram2951_run0_eq

def box27686_29_gram2951 : Tree 12 := .close 14 0x321021a7a273a372a27132712130321032a721a7a273a372a3713210
private theorem box27686_29_gram2951_checked : box27686_29_gram2951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2949_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2951_run (by decide +kernel)

def box27686_29_gram2949 : Tree 12 := .split 64 0x21a761a5a671a27176212130321021a761a5a671a27176212130321021a761a5a271a6212130321021a761a5a271a6212130321021a761a5a271a6212130321021a7a2712130321021a7a271213021a76152a2715271327021a7527370a2a271a051954150312130632054715371327032a79143504375a1a471a37143717031 3 7 (97735383607242) box27686_29_gram2950 box27686_29_gram2951
private theorem box27686_29_gram2949_checked : box27686_29_gram2949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2948_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2949_run box27686_29_gram2949_left_eq box27686_29_gram2949_right_eq box27686_29_gram2950_checked box27686_29_gram2951_checked

private def box27686_29_gram2952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2948_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_29_gram2952_run0 : Option (Grid 12) := box27686_29_gram2952_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2952_run0_eq : (box27686_29_gram2948_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271)) = box27686_29_gram2952_run0 := by decide +kernel

private theorem box27686_29_gram2952_run : box27686_29_gram2948_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271) = box27686_29_gram2952_run0 :=
  box27686_29_gram2952_run0_eq

def box27686_29_gram2952 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a371a271
private theorem box27686_29_gram2952_checked : box27686_29_gram2952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2948_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2952_run (by decide +kernel)

def box27686_29_gram2948 : Tree 12 := .split 7 0x2130327043a732a7a273a471a371 1 7 (-40357871039510) box27686_29_gram2949 box27686_29_gram2952
private theorem box27686_29_gram2948_checked : box27686_29_gram2948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2938_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2948_run box27686_29_gram2948_left_eq box27686_29_gram2948_right_eq box27686_29_gram2949_checked box27686_29_gram2952_checked

def box27686_29_gram2938 : Tree 12 := .split 1 0x7031 1 10 (130578416770589) box27686_29_gram2939 box27686_29_gram2948
private theorem box27686_29_gram2938_checked : box27686_29_gram2938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2937_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2938_run box27686_29_gram2938_left_eq box27686_29_gram2938_right_eq box27686_29_gram2939_checked box27686_29_gram2948_checked

private def box27686_29_gram2953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2937_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031))).map Grid.toRows)
private def box27686_29_gram2953_run0 : Option (Grid 12) := box27686_29_gram2953_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2953_run0_eq : (box27686_29_gram2937_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031)) = box27686_29_gram2953_run0 := by decide +kernel

private theorem box27686_29_gram2953_run : box27686_29_gram2937_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031) = box27686_29_gram2953_run0 :=
  box27686_29_gram2953_run0_eq

private def box27686_29_gram2953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2953_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram2953_left : Option (Grid 12) := box27686_29_gram2953_leftRows.map Grid.ofRows
private theorem box27686_29_gram2953_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2953_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2953_left := by decide +kernel

private def box27686_29_gram2953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2953_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram2953_right : Option (Grid 12) := box27686_29_gram2953_rightRows.map Grid.ofRows
private theorem box27686_29_gram2953_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2953_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2953_right := by decide +kernel

private theorem box27686_29_gram2954_run : box27686_29_gram2953_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2953_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2953_left

private def box27686_29_gram2954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2953_left 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2954_left : Option (Grid 12) := box27686_29_gram2954_leftRows.map Grid.ofRows
private theorem box27686_29_gram2954_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2953_left 0 0 1 7 (-40357871039510) false = box27686_29_gram2954_left := by decide +kernel

private def box27686_29_gram2954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2953_left 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2954_right : Option (Grid 12) := box27686_29_gram2954_rightRows.map Grid.ofRows
private theorem box27686_29_gram2954_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2953_left 0 0 1 7 (-40357871039510) true = box27686_29_gram2954_right := by decide +kernel

private def box27686_29_gram2955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2954_left.bind (run row27686Orientation.signs 15 0xa0519541602121305471327043a732a75073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram2955_run0 : Option (Grid 12) := box27686_29_gram2955_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2955_run0_eq : (box27686_29_gram2954_left.bind (run row27686Orientation.signs 15 0xa0519541602121305471327043a732a75073914375a1a471a37143717031)) = box27686_29_gram2955_run0 := by decide +kernel

private theorem box27686_29_gram2955_run : box27686_29_gram2954_left.bind (run row27686Orientation.signs 15 0xa0519541602121305471327043a732a75073914375a1a471a37143717031) = box27686_29_gram2955_run0 :=
  box27686_29_gram2955_run0_eq

private def box27686_29_gram2955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2955_run0 0 0 3 7 (109482124463586) false).map Grid.toRows)
private def box27686_29_gram2955_left : Option (Grid 12) := box27686_29_gram2955_leftRows.map Grid.ofRows
private theorem box27686_29_gram2955_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2955_run0 0 0 3 7 (109482124463586) false = box27686_29_gram2955_left := by decide +kernel

private def box27686_29_gram2955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2955_run0 0 0 3 7 (109482124463586) true).map Grid.toRows)
private def box27686_29_gram2955_right : Option (Grid 12) := box27686_29_gram2955_rightRows.map Grid.ofRows
private theorem box27686_29_gram2955_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2955_run0 0 0 3 7 (109482124463586) true = box27686_29_gram2955_right := by decide +kernel

private def box27686_29_gram2956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2955_left.bind (run row27686Orientation.signs 32 0x98b686a585a38573a382a6719671826186b996b898b6967561758621762182a098406175a271762184a0974021308273807376536352615252a19571403132702130632084a743a732a787a35273a07397539143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2956_run0 : Option (Grid 12) := box27686_29_gram2956_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2956_run0_eq : (box27686_29_gram2955_left.bind (run row27686Orientation.signs 32 0x98b686a585a38573a382a6719671826186b996b898b6967561758621762182a098406175a271762184a0974021308273807376536352615252a19571403132702130632084a743a732a787a35273a07397539143a0726072a3715371437170313270)) = box27686_29_gram2956_run0 := by decide +kernel

private def box27686_29_gram2956_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2956_run0.bind (run row27686Orientation.signs 17 0x98b686a585a38573a382a6719671826186b996b898b6967561758621762182a09840))).map Grid.toRows)
private def box27686_29_gram2956_run32 : Option (Grid 12) := box27686_29_gram2956_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2956_run32_eq : (box27686_29_gram2956_run0.bind (run row27686Orientation.signs 17 0x98b686a585a38573a382a6719671826186b996b898b6967561758621762182a09840)) = box27686_29_gram2956_run32 := by decide +kernel

private theorem box27686_29_gram2956_run : box27686_29_gram2955_left.bind (run row27686Orientation.signs 49 0x98b686a585a38573a382a6719671826186b996b898b6967561758621762182a098406175a271762184a0974021308273807376536352615252a19571403132702130632084a743a732a787a35273a07397539143a0726072a3715371437170313270) = box27686_29_gram2956_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x98b686a585a38573a382a6719671826186b996b898b6967561758621762182a098406175a271762184a0974021308273807376536352615252a19571403132702130632084a743a732a787a35273a07397539143a0726072a3715371437170313270 box27686_29_gram2956_run0_eq (box27686_29_gram2956_run32_eq)

def box27686_29_gram2956 : Tree 12 := .close 49 0x98b686a585a38573a382a6719671826186b996b898b6967561758621762182a098406175a271762184a0974021308273807376536352615252a19571403132702130632084a743a732a787a35273a07397539143a0726072a3715371437170313270
private theorem box27686_29_gram2956_checked : box27686_29_gram2956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2955_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2956_run (by decide +kernel)

private def box27686_29_gram2957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2955_right.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b6617596718621762182a098406175762184a0807397537653615252a1a271527140312130632084a732a787a3a073a371537143717031))).map Grid.toRows)
private def box27686_29_gram2957_run0 : Option (Grid 12) := box27686_29_gram2957_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2957_run0_eq : (box27686_29_gram2955_right.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b6617596718621762182a098406175762184a0807397537653615252a1a271527140312130632084a732a787a3a073a371537143717031)) = box27686_29_gram2957_run0 := by decide +kernel

private def box27686_29_gram2957_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2957_run0.bind (run row27686Orientation.signs 2 0x108381a2))).map Grid.toRows)
private def box27686_29_gram2957_run32 : Option (Grid 12) := box27686_29_gram2957_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2957_run32_eq : (box27686_29_gram2957_run0.bind (run row27686Orientation.signs 2 0x108381a2)) = box27686_29_gram2957_run32 := by decide +kernel

private theorem box27686_29_gram2957_run : box27686_29_gram2955_right.bind (run row27686Orientation.signs 34 0x108381a280a2826186b996b898b6617596718621762182a098406175762184a0807397537653615252a1a271527140312130632084a732a787a3a073a371537143717031) = box27686_29_gram2957_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x108381a280a2826186b996b898b6617596718621762182a098406175762184a0807397537653615252a1a271527140312130632084a732a787a3a073a371537143717031 box27686_29_gram2957_run0_eq (box27686_29_gram2957_run32_eq)

def box27686_29_gram2957 : Tree 12 := .close 34 0x108381a280a2826186b996b898b6617596718621762182a098406175762184a0807397537653615252a1a271527140312130632084a732a787a3a073a371537143717031
private theorem box27686_29_gram2957_checked : box27686_29_gram2957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2955_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2957_run (by decide +kernel)

def box27686_29_gram2955 : Tree 12 := .split 15 0xa0519541602121305471327043a732a75073914375a1a471a37143717031 3 7 (109482124463586) box27686_29_gram2956 box27686_29_gram2957
private theorem box27686_29_gram2955_checked : box27686_29_gram2955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2954_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2955_run box27686_29_gram2955_left_eq box27686_29_gram2955_right_eq box27686_29_gram2956_checked box27686_29_gram2957_checked

private def box27686_29_gram2958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2954_right.bind (run row27686Orientation.signs 13 0x321021a7a2712130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_29_gram2958_run0 : Option (Grid 12) := box27686_29_gram2958_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2958_run0_eq : (box27686_29_gram2954_right.bind (run row27686Orientation.signs 13 0x321021a7a2712130321021a7a2712130321032a721a7a371a271)) = box27686_29_gram2958_run0 := by decide +kernel

private theorem box27686_29_gram2958_run : box27686_29_gram2954_right.bind (run row27686Orientation.signs 13 0x321021a7a2712130321021a7a2712130321032a721a7a371a271) = box27686_29_gram2958_run0 :=
  box27686_29_gram2958_run0_eq

def box27686_29_gram2958 : Tree 12 := .close 13 0x321021a7a2712130321021a7a2712130321032a721a7a371a271
private theorem box27686_29_gram2958_checked : box27686_29_gram2958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2954_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2958_run (by decide +kernel)

def box27686_29_gram2954 : Tree 12 := .split 0 0x0 1 7 (-40357871039510) box27686_29_gram2955 box27686_29_gram2958
private theorem box27686_29_gram2954_checked : box27686_29_gram2954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2953_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2954_run box27686_29_gram2954_left_eq box27686_29_gram2954_right_eq box27686_29_gram2955_checked box27686_29_gram2958_checked

private def box27686_29_gram2959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2953_right.bind (run row27686Orientation.signs 5 0x21303210213032a7a371))).map Grid.toRows)
private def box27686_29_gram2959_run0 : Option (Grid 12) := box27686_29_gram2959_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2959_run0_eq : (box27686_29_gram2953_right.bind (run row27686Orientation.signs 5 0x21303210213032a7a371)) = box27686_29_gram2959_run0 := by decide +kernel

private theorem box27686_29_gram2959_run : box27686_29_gram2953_right.bind (run row27686Orientation.signs 5 0x21303210213032a7a371) = box27686_29_gram2959_run0 :=
  box27686_29_gram2959_run0_eq

private def box27686_29_gram2959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2959_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2959_left : Option (Grid 12) := box27686_29_gram2959_leftRows.map Grid.ofRows
private theorem box27686_29_gram2959_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2959_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram2959_left := by decide +kernel

private def box27686_29_gram2959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2959_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2959_right : Option (Grid 12) := box27686_29_gram2959_rightRows.map Grid.ofRows
private theorem box27686_29_gram2959_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2959_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram2959_right := by decide +kernel

private def box27686_29_gram2960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2959_left.bind (run row27686Orientation.signs 11 0x10a3a372321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_29_gram2960_run0 : Option (Grid 12) := box27686_29_gram2960_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2960_run0_eq : (box27686_29_gram2959_left.bind (run row27686Orientation.signs 11 0x10a3a372321021a7a2712130321032a721a7a371a271)) = box27686_29_gram2960_run0 := by decide +kernel

private theorem box27686_29_gram2960_run : box27686_29_gram2959_left.bind (run row27686Orientation.signs 11 0x10a3a372321021a7a2712130321032a721a7a371a271) = box27686_29_gram2960_run0 :=
  box27686_29_gram2960_run0_eq

def box27686_29_gram2960 : Tree 12 := .close 11 0x10a3a372321021a7a2712130321032a721a7a371a271
private theorem box27686_29_gram2960_checked : box27686_29_gram2960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2959_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2960_run (by decide +kernel)

private def box27686_29_gram2961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2959_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271))).map Grid.toRows)
private def box27686_29_gram2961_run0 : Option (Grid 12) := box27686_29_gram2961_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2961_run0_eq : (box27686_29_gram2959_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271)) = box27686_29_gram2961_run0 := by decide +kernel

private theorem box27686_29_gram2961_run : box27686_29_gram2959_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271) = box27686_29_gram2961_run0 :=
  box27686_29_gram2961_run0_eq

def box27686_29_gram2961 : Tree 12 := .close 5 0x321032a721a7a371a271
private theorem box27686_29_gram2961_checked : box27686_29_gram2961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2959_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2961_run (by decide +kernel)

def box27686_29_gram2959 : Tree 12 := .split 5 0x21303210213032a7a371 1 7 (-40357871039510) box27686_29_gram2960 box27686_29_gram2961
private theorem box27686_29_gram2959_checked : box27686_29_gram2959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2953_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2959_run box27686_29_gram2959_left_eq box27686_29_gram2959_right_eq box27686_29_gram2960_checked box27686_29_gram2961_checked

def box27686_29_gram2953 : Tree 12 := .split 6 0x2130327032a7a273a3717031 1 10 (130578416770589) box27686_29_gram2954 box27686_29_gram2959
private theorem box27686_29_gram2953_checked : box27686_29_gram2953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2937_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2953_run box27686_29_gram2953_left_eq box27686_29_gram2953_right_eq box27686_29_gram2954_checked box27686_29_gram2959_checked

def box27686_29_gram2937 : Tree 12 := .split 0 0x0 3 7 (103608754035414) box27686_29_gram2938 box27686_29_gram2953
theorem box27686_29_gram2937_checked : box27686_29_gram2937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2909_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2937_run box27686_29_gram2937_left_eq box27686_29_gram2937_right_eq box27686_29_gram2938_checked box27686_29_gram2953_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
