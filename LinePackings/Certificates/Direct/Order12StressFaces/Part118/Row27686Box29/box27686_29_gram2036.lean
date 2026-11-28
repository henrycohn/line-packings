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
private def box27686_29_gram2036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2014_right.bind (run row27686Orientation.signs 2 0xa27354a1))).map Grid.toRows)
private def box27686_29_gram2036_run0 : Option (Grid 12) := box27686_29_gram2036_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2036_run0_eq : (box27686_29_gram2014_right.bind (run row27686Orientation.signs 2 0xa27354a1)) = box27686_29_gram2036_run0 := by decide +kernel

private theorem box27686_29_gram2036_run : box27686_29_gram2014_right.bind (run row27686Orientation.signs 2 0xa27354a1) = box27686_29_gram2036_run0 :=
  box27686_29_gram2036_run0_eq

private def box27686_29_gram2036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2036_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2036_left : Option (Grid 12) := box27686_29_gram2036_leftRows.map Grid.ofRows
private theorem box27686_29_gram2036_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2036_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram2036_left := by decide +kernel

private def box27686_29_gram2036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2036_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2036_right : Option (Grid 12) := box27686_29_gram2036_rightRows.map Grid.ofRows
private theorem box27686_29_gram2036_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2036_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram2036_right := by decide +kernel

private def box27686_29_gram2037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2036_left.bind (run row27686Orientation.signs 8 0xa0514031547143a787a375a1a471a371))).map Grid.toRows)
private def box27686_29_gram2037_run0 : Option (Grid 12) := box27686_29_gram2037_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2037_run0_eq : (box27686_29_gram2036_left.bind (run row27686Orientation.signs 8 0xa0514031547143a787a375a1a471a371)) = box27686_29_gram2037_run0 := by decide +kernel

private theorem box27686_29_gram2037_run : box27686_29_gram2036_left.bind (run row27686Orientation.signs 8 0xa0514031547143a787a375a1a471a371) = box27686_29_gram2037_run0 :=
  box27686_29_gram2037_run0_eq

private def box27686_29_gram2037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2037_run0 0 0 3 7 (109482124463586) false).map Grid.toRows)
private def box27686_29_gram2037_left : Option (Grid 12) := box27686_29_gram2037_leftRows.map Grid.ofRows
private theorem box27686_29_gram2037_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2037_run0 0 0 3 7 (109482124463586) false = box27686_29_gram2037_left := by decide +kernel

private def box27686_29_gram2037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2037_run0 0 0 3 7 (109482124463586) true).map Grid.toRows)
private def box27686_29_gram2037_right : Option (Grid 12) := box27686_29_gram2037_rightRows.map Grid.ofRows
private theorem box27686_29_gram2037_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2037_run0 0 0 3 7 (109482124463586) true = box27686_29_gram2037_right := by decide +kernel

private def box27686_29_gram2038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2037_left.bind (run row27686Orientation.signs 19 0x7653637221308493807376539143637298a03270a94032a787a3a0738073a072a37153717031))).map Grid.toRows)
private def box27686_29_gram2038_run0 : Option (Grid 12) := box27686_29_gram2038_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2038_run0_eq : (box27686_29_gram2037_left.bind (run row27686Orientation.signs 19 0x7653637221308493807376539143637298a03270a94032a787a3a0738073a072a37153717031)) = box27686_29_gram2038_run0 := by decide +kernel

private theorem box27686_29_gram2038_run : box27686_29_gram2037_left.bind (run row27686Orientation.signs 19 0x7653637221308493807376539143637298a03270a94032a787a3a0738073a072a37153717031) = box27686_29_gram2038_run0 :=
  box27686_29_gram2038_run0_eq

private def box27686_29_gram2038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2038_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram2038_left : Option (Grid 12) := box27686_29_gram2038_leftRows.map Grid.ofRows
private theorem box27686_29_gram2038_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2038_run0 0 0 1 10 (113703201419464) false = box27686_29_gram2038_left := by decide +kernel

private def box27686_29_gram2038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2038_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram2038_right : Option (Grid 12) := box27686_29_gram2038_rightRows.map Grid.ofRows
private theorem box27686_29_gram2038_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2038_run0 0 0 1 10 (113703201419464) true = box27686_29_gram2038_right := by decide +kernel

private def box27686_29_gram2039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2038_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6967561758671762121a0617597837621984061a5765363529571a62184a082a084939783827352738073914390436372615252a15371a2719541403121a043a787a35273a0737653637275a154a1a471a371a271))).map Grid.toRows)
private def box27686_29_gram2039_run0 : Option (Grid 12) := box27686_29_gram2039_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2039_run0_eq : (box27686_29_gram2038_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6967561758671762121a0617597837621984061a5765363529571a62184a082a084939783827352738073914390436372615252a15371a2719541403121a043a787a35273a0737653637275a154a1a471a371a271)) = box27686_29_gram2039_run0 := by decide +kernel

private def box27686_29_gram2039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2039_run0.bind (run row27686Orientation.signs 14 0x862186b996b898b6967561758671762121a0617597837621984061a5))).map Grid.toRows)
private def box27686_29_gram2039_run32 : Option (Grid 12) := box27686_29_gram2039_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2039_run32_eq : (box27686_29_gram2039_run0.bind (run row27686Orientation.signs 14 0x862186b996b898b6967561758671762121a0617597837621984061a5)) = box27686_29_gram2039_run32 := by decide +kernel

private theorem box27686_29_gram2039_run : box27686_29_gram2038_left.bind (run row27686Orientation.signs 46 0x862186b996b898b6967561758671762121a0617597837621984061a5765363529571a62184a082a084939783827352738073914390436372615252a15371a2719541403121a043a787a35273a0737653637275a154a1a471a371a271) = box27686_29_gram2039_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862186b996b898b6967561758671762121a0617597837621984061a5765363529571a62184a082a084939783827352738073914390436372615252a15371a2719541403121a043a787a35273a0737653637275a154a1a471a371a271 box27686_29_gram2039_run0_eq (box27686_29_gram2039_run32_eq)

def box27686_29_gram2039 : Tree 12 := .close 46 0x862186b996b898b6967561758671762121a0617597837621984061a5765363529571a62184a082a084939783827352738073914390436372615252a15371a2719541403121a043a787a35273a0737653637275a154a1a471a371a271
private theorem box27686_29_gram2039_checked : box27686_29_gram2039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2038_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2039_run (by decide +kernel)

private def box27686_29_gram2040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2038_right.bind (run row27686Orientation.signs 32 0x96b898b6967586717621984086b996b896758675617595718621762184a0984097408493857382738073975391439043615252a153719541403184a0213043a732a787a3527375a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram2040_run0 : Option (Grid 12) := box27686_29_gram2040_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2040_run0_eq : (box27686_29_gram2038_right.bind (run row27686Orientation.signs 32 0x96b898b6967586717621984086b996b896758675617595718621762184a0984097408493857382738073975391439043615252a153719541403184a0213043a732a787a3527375a154a1a471a371)) = box27686_29_gram2040_run0 := by decide +kernel

private def box27686_29_gram2040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2040_run0.bind (run row27686Orientation.signs 7 0x96b898b6967586717621984086b9))).map Grid.toRows)
private def box27686_29_gram2040_run32 : Option (Grid 12) := box27686_29_gram2040_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2040_run32_eq : (box27686_29_gram2040_run0.bind (run row27686Orientation.signs 7 0x96b898b6967586717621984086b9)) = box27686_29_gram2040_run32 := by decide +kernel

private theorem box27686_29_gram2040_run : box27686_29_gram2038_right.bind (run row27686Orientation.signs 39 0x96b898b6967586717621984086b996b896758675617595718621762184a0984097408493857382738073975391439043615252a153719541403184a0213043a732a787a3527375a154a1a471a371) = box27686_29_gram2040_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x96b898b6967586717621984086b996b896758675617595718621762184a0984097408493857382738073975391439043615252a153719541403184a0213043a732a787a3527375a154a1a471a371 box27686_29_gram2040_run0_eq (box27686_29_gram2040_run32_eq)

def box27686_29_gram2040 : Tree 12 := .close 39 0x96b898b6967586717621984086b996b896758675617595718621762184a0984097408493857382738073975391439043615252a153719541403184a0213043a732a787a3527375a154a1a471a371
private theorem box27686_29_gram2040_checked : box27686_29_gram2040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2038_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2040_run (by decide +kernel)

def box27686_29_gram2038 : Tree 12 := .split 19 0x7653637221308493807376539143637298a03270a94032a787a3a0738073a072a37153717031 1 10 (113703201419464) box27686_29_gram2039 box27686_29_gram2040
private theorem box27686_29_gram2038_checked : box27686_29_gram2038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2037_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2038_run box27686_29_gram2038_left_eq box27686_29_gram2038_right_eq box27686_29_gram2039_checked box27686_29_gram2040_checked

private def box27686_29_gram2041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2037_right.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b696756175867176216175762161a576a2a62182a09840615252a19571a27184a0213084935273807397539143904395415431403198a03270a94043a732a787a3a07380739143a371537143717031))).map Grid.toRows)
private def box27686_29_gram2041_run0 : Option (Grid 12) := box27686_29_gram2041_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2041_run0_eq : (box27686_29_gram2037_right.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b696756175867176216175762161a576a2a62182a09840615252a19571a27184a0213084935273807397539143904395415431403198a03270a94043a732a787a3a07380739143a371537143717031)) = box27686_29_gram2041_run0 := by decide +kernel

private def box27686_29_gram2041_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2041_run0.bind (run row27686Orientation.signs 14 0x108381a280a2826186b996b898b696756175867176216175762161a5))).map Grid.toRows)
private def box27686_29_gram2041_run32 : Option (Grid 12) := box27686_29_gram2041_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2041_run32_eq : (box27686_29_gram2041_run0.bind (run row27686Orientation.signs 14 0x108381a280a2826186b996b898b696756175867176216175762161a5)) = box27686_29_gram2041_run32 := by decide +kernel

private theorem box27686_29_gram2041_run : box27686_29_gram2037_right.bind (run row27686Orientation.signs 46 0x108381a280a2826186b996b898b696756175867176216175762161a576a2a62182a09840615252a19571a27184a0213084935273807397539143904395415431403198a03270a94043a732a787a3a07380739143a371537143717031) = box27686_29_gram2041_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x108381a280a2826186b996b898b696756175867176216175762161a576a2a62182a09840615252a19571a27184a0213084935273807397539143904395415431403198a03270a94043a732a787a3a07380739143a371537143717031 box27686_29_gram2041_run0_eq (box27686_29_gram2041_run32_eq)

def box27686_29_gram2041 : Tree 12 := .close 46 0x108381a280a2826186b996b898b696756175867176216175762161a576a2a62182a09840615252a19571a27184a0213084935273807397539143904395415431403198a03270a94043a732a787a3a07380739143a371537143717031
private theorem box27686_29_gram2041_checked : box27686_29_gram2041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2037_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2041_run (by decide +kernel)

def box27686_29_gram2037 : Tree 12 := .split 8 0xa0514031547143a787a375a1a471a371 3 7 (109482124463586) box27686_29_gram2038 box27686_29_gram2041
private theorem box27686_29_gram2037_checked : box27686_29_gram2037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2036_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2037_run box27686_29_gram2037_left_eq box27686_29_gram2037_right_eq box27686_29_gram2038_checked box27686_29_gram2041_checked

private def box27686_29_gram2042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2036_right.bind (run row27686Orientation.signs 8 0xa974927375a1a4718471547176517031))).map Grid.toRows)
private def box27686_29_gram2042_run0 : Option (Grid 12) := box27686_29_gram2042_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2042_run0_eq : (box27686_29_gram2036_right.bind (run row27686Orientation.signs 8 0xa974927375a1a4718471547176517031)) = box27686_29_gram2042_run0 := by decide +kernel

private theorem box27686_29_gram2042_run : box27686_29_gram2036_right.bind (run row27686Orientation.signs 8 0xa974927375a1a4718471547176517031) = box27686_29_gram2042_run0 :=
  box27686_29_gram2042_run0_eq

private def box27686_29_gram2042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2042_run0 0 0 3 7 (109482124463586) false).map Grid.toRows)
private def box27686_29_gram2042_left : Option (Grid 12) := box27686_29_gram2042_leftRows.map Grid.ofRows
private theorem box27686_29_gram2042_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2042_run0 0 0 3 7 (109482124463586) false = box27686_29_gram2042_left := by decide +kernel

private def box27686_29_gram2042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2042_run0 0 0 3 7 (109482124463586) true).map Grid.toRows)
private def box27686_29_gram2042_right : Option (Grid 12) := box27686_29_gram2042_rightRows.map Grid.ofRows
private theorem box27686_29_gram2042_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2042_run0 0 0 3 7 (109482124463586) true = box27686_29_gram2042_right := by decide +kernel

private def box27686_29_gram2043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2042_left.bind (run row27686Orientation.signs 32 0xa09898b696718671762186b996b898b6967561758671762198406175762184a0a940974021a77692615252a1a271405195419731923192a0213021a752738073914350a1a2713270a9409740213043a732a787a3a073a072a371537170313270))).map Grid.toRows)
private def box27686_29_gram2043_run0 : Option (Grid 12) := box27686_29_gram2043_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2043_run0_eq : (box27686_29_gram2042_left.bind (run row27686Orientation.signs 32 0xa09898b696718671762186b996b898b6967561758671762198406175762184a0a940974021a77692615252a1a271405195419731923192a0213021a752738073914350a1a2713270a9409740213043a732a787a3a073a072a371537170313270)) = box27686_29_gram2043_run0 := by decide +kernel

private def box27686_29_gram2043_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2043_run0.bind (run row27686Orientation.signs 16 0xa09898b696718671762186b996b898b6967561758671762198406175762184a0))).map Grid.toRows)
private def box27686_29_gram2043_run32 : Option (Grid 12) := box27686_29_gram2043_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2043_run32_eq : (box27686_29_gram2043_run0.bind (run row27686Orientation.signs 16 0xa09898b696718671762186b996b898b6967561758671762198406175762184a0)) = box27686_29_gram2043_run32 := by decide +kernel

private theorem box27686_29_gram2043_run : box27686_29_gram2042_left.bind (run row27686Orientation.signs 48 0xa09898b696718671762186b996b898b6967561758671762198406175762184a0a940974021a77692615252a1a271405195419731923192a0213021a752738073914350a1a2713270a9409740213043a732a787a3a073a072a371537170313270) = box27686_29_gram2043_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xa09898b696718671762186b996b898b6967561758671762198406175762184a0a940974021a77692615252a1a271405195419731923192a0213021a752738073914350a1a2713270a9409740213043a732a787a3a073a072a371537170313270 box27686_29_gram2043_run0_eq (box27686_29_gram2043_run32_eq)

def box27686_29_gram2043 : Tree 12 := .close 48 0xa09898b696718671762186b996b898b6967561758671762198406175762184a0a940974021a77692615252a1a271405195419731923192a0213021a752738073914350a1a2713270a9409740213043a732a787a3a073a072a371537170313270
private theorem box27686_29_gram2043_checked : box27686_29_gram2043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2042_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2043_run (by decide +kernel)

private def box27686_29_gram2044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2042_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b898b69675617582a38273a372867176212130321021a76175a271974195419731762198302130321021a7807391439043615252a1a2715271213043a732a787a3a37170313270))).map Grid.toRows)
private def box27686_29_gram2044_run0 : Option (Grid 12) := box27686_29_gram2044_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2044_run0_eq : (box27686_29_gram2042_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b898b69675617582a38273a372867176212130321021a76175a271974195419731762198302130321021a7807391439043615252a1a2715271213043a732a787a3a37170313270)) = box27686_29_gram2044_run0 := by decide +kernel

private def box27686_29_gram2044_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2044_run0.bind (run row27686Orientation.signs 8 0x86212130321086b996b898b696756175))).map Grid.toRows)
private def box27686_29_gram2044_run32 : Option (Grid 12) := box27686_29_gram2044_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2044_run32_eq : (box27686_29_gram2044_run0.bind (run row27686Orientation.signs 8 0x86212130321086b996b898b696756175)) = box27686_29_gram2044_run32 := by decide +kernel

private theorem box27686_29_gram2044_run : box27686_29_gram2042_right.bind (run row27686Orientation.signs 40 0x86212130321086b996b898b69675617582a38273a372867176212130321021a76175a271974195419731762198302130321021a7807391439043615252a1a2715271213043a732a787a3a37170313270) = box27686_29_gram2044_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86212130321086b996b898b69675617582a38273a372867176212130321021a76175a271974195419731762198302130321021a7807391439043615252a1a2715271213043a732a787a3a37170313270 box27686_29_gram2044_run0_eq (box27686_29_gram2044_run32_eq)

def box27686_29_gram2044 : Tree 12 := .close 40 0x86212130321086b996b898b69675617582a38273a372867176212130321021a76175a271974195419731762198302130321021a7807391439043615252a1a2715271213043a732a787a3a37170313270
private theorem box27686_29_gram2044_checked : box27686_29_gram2044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2042_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2044_run (by decide +kernel)

def box27686_29_gram2042 : Tree 12 := .split 8 0xa974927375a1a4718471547176517031 3 7 (109482124463586) box27686_29_gram2043 box27686_29_gram2044
private theorem box27686_29_gram2042_checked : box27686_29_gram2042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2036_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2042_run box27686_29_gram2042_left_eq box27686_29_gram2042_right_eq box27686_29_gram2043_checked box27686_29_gram2044_checked

def box27686_29_gram2036 : Tree 12 := .split 2 0xa27354a1 1 7 (-40357871039510) box27686_29_gram2037 box27686_29_gram2042
theorem box27686_29_gram2036_checked : box27686_29_gram2036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2014_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2036_run box27686_29_gram2036_left_eq box27686_29_gram2036_right_eq box27686_29_gram2037_checked box27686_29_gram2042_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
