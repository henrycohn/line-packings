module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram2160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2138_right.bind (run row27686Orientation.signs 4 0x9143a27354a1a371))).map Grid.toRows)
private def box27686_30_gram2160_run0 : Option (Grid 12) := box27686_30_gram2160_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2160_run0_eq : (box27686_30_gram2138_right.bind (run row27686Orientation.signs 4 0x9143a27354a1a371)) = box27686_30_gram2160_run0 := by decide +kernel

private theorem box27686_30_gram2160_run : box27686_30_gram2138_right.bind (run row27686Orientation.signs 4 0x9143a27354a1a371) = box27686_30_gram2160_run0 :=
  box27686_30_gram2160_run0_eq

private def box27686_30_gram2160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2160_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram2160_left : Option (Grid 12) := box27686_30_gram2160_leftRows.map Grid.ofRows
private theorem box27686_30_gram2160_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2160_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram2160_left := by decide +kernel

private def box27686_30_gram2160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2160_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram2160_right : Option (Grid 12) := box27686_30_gram2160_rightRows.map Grid.ofRows
private theorem box27686_30_gram2160_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2160_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram2160_right := by decide +kernel

private def box27686_30_gram2161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2160_left.bind (run row27686Orientation.signs 7 0xa0514031504375a1a47184714371))).map Grid.toRows)
private def box27686_30_gram2161_run0 : Option (Grid 12) := box27686_30_gram2161_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2161_run0_eq : (box27686_30_gram2160_left.bind (run row27686Orientation.signs 7 0xa0514031504375a1a47184714371)) = box27686_30_gram2161_run0 := by decide +kernel

private theorem box27686_30_gram2161_run : box27686_30_gram2160_left.bind (run row27686Orientation.signs 7 0xa0514031504375a1a47184714371) = box27686_30_gram2161_run0 :=
  box27686_30_gram2161_run0_eq

private def box27686_30_gram2161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2161_run0 0 0 3 7 (109795548201526) false).map Grid.toRows)
private def box27686_30_gram2161_left : Option (Grid 12) := box27686_30_gram2161_leftRows.map Grid.ofRows
private theorem box27686_30_gram2161_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2161_run0 0 0 3 7 (109795548201526) false = box27686_30_gram2161_left := by decide +kernel

private def box27686_30_gram2161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2161_run0 0 0 3 7 (109795548201526) true).map Grid.toRows)
private def box27686_30_gram2161_right : Option (Grid 12) := box27686_30_gram2161_rightRows.map Grid.ofRows
private theorem box27686_30_gram2161_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2161_run0 0 0 3 7 (109795548201526) true = box27686_30_gram2161_right := by decide +kernel

private def box27686_30_gram2162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2161_left.bind (run row27686Orientation.signs 11 0x76536372213076536372327032a7a072a37153717031))).map Grid.toRows)
private def box27686_30_gram2162_run0 : Option (Grid 12) := box27686_30_gram2162_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2162_run0_eq : (box27686_30_gram2161_left.bind (run row27686Orientation.signs 11 0x76536372213076536372327032a7a072a37153717031)) = box27686_30_gram2162_run0 := by decide +kernel

private theorem box27686_30_gram2162_run : box27686_30_gram2161_left.bind (run row27686Orientation.signs 11 0x76536372213076536372327032a7a072a37153717031) = box27686_30_gram2162_run0 :=
  box27686_30_gram2162_run0_eq

private def box27686_30_gram2162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2162_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram2162_left : Option (Grid 12) := box27686_30_gram2162_leftRows.map Grid.ofRows
private theorem box27686_30_gram2162_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2162_run0 0 0 1 10 (114081575582837) false = box27686_30_gram2162_left := by decide +kernel

private def box27686_30_gram2162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2162_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram2162_right : Option (Grid 12) := box27686_30_gram2162_rightRows.map Grid.ofRows
private theorem box27686_30_gram2162_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2162_run0 0 0 1 10 (114081575582837) true = box27686_30_gram2162_right := by decide +kernel

private def box27686_30_gram2163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2162_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b8967561758671762161757621984061a5765363529571a62184a08273527380739753914390436372615253719541403143a787a35273a0737653637275a154a152a1a471a371a271))).map Grid.toRows)
private def box27686_30_gram2163_run0 : Option (Grid 12) := box27686_30_gram2163_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2163_run0_eq : (box27686_30_gram2162_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b8967561758671762161757621984061a5765363529571a62184a08273527380739753914390436372615253719541403143a787a35273a0737653637275a154a152a1a471a371a271)) = box27686_30_gram2163_run0 := by decide +kernel

private def box27686_30_gram2163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2163_run0.bind (run row27686Orientation.signs 9 0x81628132826186b996b89675617586717621))).map Grid.toRows)
private def box27686_30_gram2163_run32 : Option (Grid 12) := box27686_30_gram2163_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2163_run32_eq : (box27686_30_gram2163_run0.bind (run row27686Orientation.signs 9 0x81628132826186b996b89675617586717621)) = box27686_30_gram2163_run32 := by decide +kernel

private theorem box27686_30_gram2163_run : box27686_30_gram2162_left.bind (run row27686Orientation.signs 41 0x81628132826186b996b8967561758671762161757621984061a5765363529571a62184a08273527380739753914390436372615253719541403143a787a35273a0737653637275a154a152a1a471a371a271) = box27686_30_gram2163_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x81628132826186b996b8967561758671762161757621984061a5765363529571a62184a08273527380739753914390436372615253719541403143a787a35273a0737653637275a154a152a1a471a371a271 box27686_30_gram2163_run0_eq (box27686_30_gram2163_run32_eq)

def box27686_30_gram2163 : Tree 12 := .close 41 0x81628132826186b996b8967561758671762161757621984061a5765363529571a62184a08273527380739753914390436372615253719541403143a787a35273a0737653637275a154a152a1a471a371a271
private theorem box27686_30_gram2163_checked : box27686_30_gram2163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2162_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2163_run (by decide +kernel)

private def box27686_30_gram2164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2162_right.bind (run row27686Orientation.signs 28 0x86b996b898b696758671762198406175762184a0807397539043615252a1537195414031213043a732a787a35273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram2164_run0 : Option (Grid 12) := box27686_30_gram2164_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2164_run0_eq : (box27686_30_gram2162_right.bind (run row27686Orientation.signs 28 0x86b996b898b696758671762198406175762184a0807397539043615252a1537195414031213043a732a787a35273a07375a154a1a471a371)) = box27686_30_gram2164_run0 := by decide +kernel

private theorem box27686_30_gram2164_run : box27686_30_gram2162_right.bind (run row27686Orientation.signs 28 0x86b996b898b696758671762198406175762184a0807397539043615252a1537195414031213043a732a787a35273a07375a154a1a471a371) = box27686_30_gram2164_run0 :=
  box27686_30_gram2164_run0_eq

def box27686_30_gram2164 : Tree 12 := .close 28 0x86b996b898b696758671762198406175762184a0807397539043615252a1537195414031213043a732a787a35273a07375a154a1a471a371
private theorem box27686_30_gram2164_checked : box27686_30_gram2164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2162_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2164_run (by decide +kernel)

def box27686_30_gram2162 : Tree 12 := .split 11 0x76536372213076536372327032a7a072a37153717031 1 10 (114081575582837) box27686_30_gram2163 box27686_30_gram2164
private theorem box27686_30_gram2162_checked : box27686_30_gram2162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2161_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2162_run box27686_30_gram2162_left_eq box27686_30_gram2162_right_eq box27686_30_gram2163_checked box27686_30_gram2164_checked

private def box27686_30_gram2165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2161_right.bind (run row27686Orientation.signs 32 0x409898b696718671762186b996b896756175862176216175762161a576a2a62182a09840615252a19571a27184a0213084935273807391439043403198a03270a94043a732a787a3a0738073a3715371437197317031))).map Grid.toRows)
private def box27686_30_gram2165_run0 : Option (Grid 12) := box27686_30_gram2165_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2165_run0_eq : (box27686_30_gram2161_right.bind (run row27686Orientation.signs 32 0x409898b696718671762186b996b896756175862176216175762161a576a2a62182a09840615252a19571a27184a0213084935273807391439043403198a03270a94043a732a787a3a0738073a3715371437197317031)) = box27686_30_gram2165_run0 := by decide +kernel

private def box27686_30_gram2165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2165_run0.bind (run row27686Orientation.signs 11 0x409898b696718671762186b996b89675617586217621))).map Grid.toRows)
private def box27686_30_gram2165_run32 : Option (Grid 12) := box27686_30_gram2165_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2165_run32_eq : (box27686_30_gram2165_run0.bind (run row27686Orientation.signs 11 0x409898b696718671762186b996b89675617586217621)) = box27686_30_gram2165_run32 := by decide +kernel

private theorem box27686_30_gram2165_run : box27686_30_gram2161_right.bind (run row27686Orientation.signs 43 0x409898b696718671762186b996b896756175862176216175762161a576a2a62182a09840615252a19571a27184a0213084935273807391439043403198a03270a94043a732a787a3a0738073a3715371437197317031) = box27686_30_gram2165_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x409898b696718671762186b996b896756175862176216175762161a576a2a62182a09840615252a19571a27184a0213084935273807391439043403198a03270a94043a732a787a3a0738073a3715371437197317031 box27686_30_gram2165_run0_eq (box27686_30_gram2165_run32_eq)

def box27686_30_gram2165 : Tree 12 := .close 43 0x409898b696718671762186b996b896756175862176216175762161a576a2a62182a09840615252a19571a27184a0213084935273807391439043403198a03270a94043a732a787a3a0738073a3715371437197317031
private theorem box27686_30_gram2165_checked : box27686_30_gram2165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2161_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2165_run (by decide +kernel)

def box27686_30_gram2161 : Tree 12 := .split 7 0xa0514031504375a1a47184714371 3 7 (109795548201526) box27686_30_gram2162 box27686_30_gram2165
private theorem box27686_30_gram2161_checked : box27686_30_gram2161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2160_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2161_run box27686_30_gram2161_left_eq box27686_30_gram2161_right_eq box27686_30_gram2162_checked box27686_30_gram2165_checked

private def box27686_30_gram2166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2160_right.bind (run row27686Orientation.signs 9 0x3270a974927375a1a4715471765197417031))).map Grid.toRows)
private def box27686_30_gram2166_run0 : Option (Grid 12) := box27686_30_gram2166_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2166_run0_eq : (box27686_30_gram2160_right.bind (run row27686Orientation.signs 9 0x3270a974927375a1a4715471765197417031)) = box27686_30_gram2166_run0 := by decide +kernel

private theorem box27686_30_gram2166_run : box27686_30_gram2160_right.bind (run row27686Orientation.signs 9 0x3270a974927375a1a4715471765197417031) = box27686_30_gram2166_run0 :=
  box27686_30_gram2166_run0_eq

private def box27686_30_gram2166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2166_run0 0 0 3 7 (109795548201526) false).map Grid.toRows)
private def box27686_30_gram2166_left : Option (Grid 12) := box27686_30_gram2166_leftRows.map Grid.ofRows
private theorem box27686_30_gram2166_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2166_run0 0 0 3 7 (109795548201526) false = box27686_30_gram2166_left := by decide +kernel

private def box27686_30_gram2166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2166_run0 0 0 3 7 (109795548201526) true).map Grid.toRows)
private def box27686_30_gram2166_right : Option (Grid 12) := box27686_30_gram2166_rightRows.map Grid.ofRows
private theorem box27686_30_gram2166_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2166_run0 0 0 3 7 (109795548201526) true = box27686_30_gram2166_right := by decide +kernel

private def box27686_30_gram2167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2166_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762196b898b696756175867176216175762121a77692615252a1a271974195419731923192a09830213021a7527380739143a27192313270a940213043a732a787a3a073a072a371537170313270))).map Grid.toRows)
private def box27686_30_gram2167_run0 : Option (Grid 12) := box27686_30_gram2167_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2167_run0_eq : (box27686_30_gram2166_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762196b898b696756175867176216175762121a77692615252a1a271974195419731923192a09830213021a7527380739143a27192313270a940213043a732a787a3a073a072a371537170313270)) = box27686_30_gram2167_run0 := by decide +kernel

private def box27686_30_gram2167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2167_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696718671762196b898b69675617586717621))).map Grid.toRows)
private def box27686_30_gram2167_run32 : Option (Grid 12) := box27686_30_gram2167_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2167_run32_eq : (box27686_30_gram2167_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696718671762196b898b69675617586717621)) = box27686_30_gram2167_run32 := by decide +kernel

private theorem box27686_30_gram2167_run : box27686_30_gram2166_left.bind (run row27686Orientation.signs 44 0x86b996b898b696718671762196b898b696756175867176216175762121a77692615252a1a271974195419731923192a09830213021a7527380739143a27192313270a940213043a732a787a3a073a072a371537170313270) = box27686_30_gram2167_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b696718671762196b898b696756175867176216175762121a77692615252a1a271974195419731923192a09830213021a7527380739143a27192313270a940213043a732a787a3a073a072a371537170313270 box27686_30_gram2167_run0_eq (box27686_30_gram2167_run32_eq)

def box27686_30_gram2167 : Tree 12 := .close 44 0x86b996b898b696718671762196b898b696756175867176216175762121a77692615252a1a271974195419731923192a09830213021a7527380739143a27192313270a940213043a732a787a3a073a072a371537170313270
private theorem box27686_30_gram2167_checked : box27686_30_gram2167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2166_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2167_run (by decide +kernel)

private def box27686_30_gram2168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2166_right.bind (run row27686Orientation.signs 32 0x816281328261321086b996b821a798b6967561758671a271974195419731762198302130321021a761759143a27176212130321021a782738073615252a1a27152713270213032a787a3a37143717031))).map Grid.toRows)
private def box27686_30_gram2168_run0 : Option (Grid 12) := box27686_30_gram2168_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2168_run0_eq : (box27686_30_gram2166_right.bind (run row27686Orientation.signs 32 0x816281328261321086b996b821a798b6967561758671a271974195419731762198302130321021a761759143a27176212130321021a782738073615252a1a27152713270213032a787a3a37143717031)) = box27686_30_gram2168_run0 := by decide +kernel

private def box27686_30_gram2168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2168_run0.bind (run row27686Orientation.signs 8 0x816281328261321086b996b821a798b6))).map Grid.toRows)
private def box27686_30_gram2168_run32 : Option (Grid 12) := box27686_30_gram2168_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2168_run32_eq : (box27686_30_gram2168_run0.bind (run row27686Orientation.signs 8 0x816281328261321086b996b821a798b6)) = box27686_30_gram2168_run32 := by decide +kernel

private theorem box27686_30_gram2168_run : box27686_30_gram2166_right.bind (run row27686Orientation.signs 40 0x816281328261321086b996b821a798b6967561758671a271974195419731762198302130321021a761759143a27176212130321021a782738073615252a1a27152713270213032a787a3a37143717031) = box27686_30_gram2168_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x816281328261321086b996b821a798b6967561758671a271974195419731762198302130321021a761759143a27176212130321021a782738073615252a1a27152713270213032a787a3a37143717031 box27686_30_gram2168_run0_eq (box27686_30_gram2168_run32_eq)

def box27686_30_gram2168 : Tree 12 := .close 40 0x816281328261321086b996b821a798b6967561758671a271974195419731762198302130321021a761759143a27176212130321021a782738073615252a1a27152713270213032a787a3a37143717031
private theorem box27686_30_gram2168_checked : box27686_30_gram2168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2166_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2168_run (by decide +kernel)

def box27686_30_gram2166 : Tree 12 := .split 9 0x3270a974927375a1a4715471765197417031 3 7 (109795548201526) box27686_30_gram2167 box27686_30_gram2168
private theorem box27686_30_gram2166_checked : box27686_30_gram2166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2160_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2166_run box27686_30_gram2166_left_eq box27686_30_gram2166_right_eq box27686_30_gram2167_checked box27686_30_gram2168_checked

def box27686_30_gram2160 : Tree 12 := .split 4 0x9143a27354a1a371 1 7 (-40828986136859) box27686_30_gram2161 box27686_30_gram2166
theorem box27686_30_gram2160_checked : box27686_30_gram2160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2138_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2160_run box27686_30_gram2160_left_eq box27686_30_gram2160_right_eq box27686_30_gram2161_checked box27686_30_gram2166_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
