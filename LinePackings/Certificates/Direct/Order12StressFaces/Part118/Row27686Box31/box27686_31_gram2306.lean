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
private def box27686_31_gram2306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2282_right.bind (run row27686Orientation.signs 4 0x9143a27354a1a371))).map Grid.toRows)
private def box27686_31_gram2306_run0 : Option (Grid 12) := box27686_31_gram2306_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2306_run0_eq : (box27686_31_gram2282_right.bind (run row27686Orientation.signs 4 0x9143a27354a1a371)) = box27686_31_gram2306_run0 := by decide +kernel

private theorem box27686_31_gram2306_run : box27686_31_gram2282_right.bind (run row27686Orientation.signs 4 0x9143a27354a1a371) = box27686_31_gram2306_run0 :=
  box27686_31_gram2306_run0_eq

private def box27686_31_gram2306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2306_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram2306_left : Option (Grid 12) := box27686_31_gram2306_leftRows.map Grid.ofRows
private theorem box27686_31_gram2306_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2306_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram2306_left := by decide +kernel

private def box27686_31_gram2306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2306_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram2306_right : Option (Grid 12) := box27686_31_gram2306_rightRows.map Grid.ofRows
private theorem box27686_31_gram2306_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2306_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram2306_right := by decide +kernel

private def box27686_31_gram2307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2306_left.bind (run row27686Orientation.signs 9 0xa051403143a787a3504375a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram2307_run0 : Option (Grid 12) := box27686_31_gram2307_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2307_run0_eq : (box27686_31_gram2306_left.bind (run row27686Orientation.signs 9 0xa051403143a787a3504375a154a1a471a371)) = box27686_31_gram2307_run0 := by decide +kernel

private theorem box27686_31_gram2307_run : box27686_31_gram2306_left.bind (run row27686Orientation.signs 9 0xa051403143a787a3504375a154a1a471a371) = box27686_31_gram2307_run0 :=
  box27686_31_gram2307_run0_eq

private def box27686_31_gram2307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2307_run0 0 0 3 7 (110109546295297) false).map Grid.toRows)
private def box27686_31_gram2307_left : Option (Grid 12) := box27686_31_gram2307_leftRows.map Grid.ofRows
private theorem box27686_31_gram2307_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2307_run0 0 0 3 7 (110109546295297) false = box27686_31_gram2307_left := by decide +kernel

private def box27686_31_gram2307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2307_run0 0 0 3 7 (110109546295297) true).map Grid.toRows)
private def box27686_31_gram2307_right : Option (Grid 12) := box27686_31_gram2307_rightRows.map Grid.ofRows
private theorem box27686_31_gram2307_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2307_run0 0 0 3 7 (110109546295297) true = box27686_31_gram2307_right := by decide +kernel

private def box27686_31_gram2308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2307_left.bind (run row27686Orientation.signs 20 0x7653637276536372984084a021308493807398a03270a94032a787a3a0738073a371537143717031))).map Grid.toRows)
private def box27686_31_gram2308_run0 : Option (Grid 12) := box27686_31_gram2308_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2308_run0_eq : (box27686_31_gram2307_left.bind (run row27686Orientation.signs 20 0x7653637276536372984084a021308493807398a03270a94032a787a3a0738073a371537143717031)) = box27686_31_gram2308_run0 := by decide +kernel

private theorem box27686_31_gram2308_run : box27686_31_gram2307_left.bind (run row27686Orientation.signs 20 0x7653637276536372984084a021308493807398a03270a94032a787a3a0738073a371537143717031) = box27686_31_gram2308_run0 :=
  box27686_31_gram2308_run0_eq

private def box27686_31_gram2308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2308_run0 0 0 1 10 (114460207341168) false).map Grid.toRows)
private def box27686_31_gram2308_left : Option (Grid 12) := box27686_31_gram2308_leftRows.map Grid.ofRows
private theorem box27686_31_gram2308_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2308_run0 0 0 1 10 (114460207341168) false = box27686_31_gram2308_left := by decide +kernel

private def box27686_31_gram2308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2308_run0 0 0 1 10 (114460207341168) true).map Grid.toRows)
private def box27686_31_gram2308_right : Option (Grid 12) := box27686_31_gram2308_rightRows.map Grid.ofRows
private theorem box27686_31_gram2308_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2308_run0 0 0 1 10 (114460207341168) true = box27686_31_gram2308_right := by decide +kernel

private def box27686_31_gram2309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2308_left.bind (run row27686Orientation.signs 32 0x108381a28072826186b996b8967561758621762161757621984061a5765363529571a62184a082a0974084938273527380739753914390436372615253719541403143a787a352737653637275a154a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_31_gram2309_run0 : Option (Grid 12) := box27686_31_gram2309_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2309_run0_eq : (box27686_31_gram2308_left.bind (run row27686Orientation.signs 32 0x108381a28072826186b996b8967561758621762161757621984061a5765363529571a62184a082a0974084938273527380739753914390436372615253719541403143a787a352737653637275a154a152a1a471a371a271a051)) = box27686_31_gram2309_run0 := by decide +kernel

private def box27686_31_gram2309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2309_run0.bind (run row27686Orientation.signs 13 0x108381a28072826186b996b89675617586217621617576219840))).map Grid.toRows)
private def box27686_31_gram2309_run32 : Option (Grid 12) := box27686_31_gram2309_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2309_run32_eq : (box27686_31_gram2309_run0.bind (run row27686Orientation.signs 13 0x108381a28072826186b996b89675617586217621617576219840)) = box27686_31_gram2309_run32 := by decide +kernel

private theorem box27686_31_gram2309_run : box27686_31_gram2308_left.bind (run row27686Orientation.signs 45 0x108381a28072826186b996b8967561758621762161757621984061a5765363529571a62184a082a0974084938273527380739753914390436372615253719541403143a787a352737653637275a154a152a1a471a371a271a051) = box27686_31_gram2309_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x108381a28072826186b996b8967561758621762161757621984061a5765363529571a62184a082a0974084938273527380739753914390436372615253719541403143a787a352737653637275a154a152a1a471a371a271a051 box27686_31_gram2309_run0_eq (box27686_31_gram2309_run32_eq)

def box27686_31_gram2309 : Tree 12 := .close 45 0x108381a28072826186b996b8967561758621762161757621984061a5765363529571a62184a082a0974084938273527380739753914390436372615253719541403143a787a352737653637275a154a152a1a471a371a271a051
private theorem box27686_31_gram2309_checked : box27686_31_gram2309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2308_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2309_run (by decide +kernel)

private def box27686_31_gram2310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2308_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967598a386717621a94086b99675617598a395717621975398439143615252a153719541403184a0a940213043a732a787a35273a07375a154a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram2310_run0 : Option (Grid 12) := box27686_31_gram2310_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2310_run0_eq : (box27686_31_gram2308_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967598a386717621a94086b99675617598a395717621975398439143615252a153719541403184a0a940213043a732a787a35273a07375a154a1a471a371a051)) = box27686_31_gram2310_run0 := by decide +kernel

private def box27686_31_gram2310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2310_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_31_gram2310_run32 : Option (Grid 12) := box27686_31_gram2310_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2310_run32_eq : (box27686_31_gram2310_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_31_gram2310_run32 := by decide +kernel

private theorem box27686_31_gram2310_run : box27686_31_gram2308_right.bind (run row27686Orientation.signs 35 0x86b996b898b6967598a386717621a94086b99675617598a395717621975398439143615252a153719541403184a0a940213043a732a787a35273a07375a154a1a471a371a051) = box27686_31_gram2310_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b6967598a386717621a94086b99675617598a395717621975398439143615252a153719541403184a0a940213043a732a787a35273a07375a154a1a471a371a051 box27686_31_gram2310_run0_eq (box27686_31_gram2310_run32_eq)

def box27686_31_gram2310 : Tree 12 := .close 35 0x86b996b898b6967598a386717621a94086b99675617598a395717621975398439143615252a153719541403184a0a940213043a732a787a35273a07375a154a1a471a371a051
private theorem box27686_31_gram2310_checked : box27686_31_gram2310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2308_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2310_run (by decide +kernel)

def box27686_31_gram2308 : Tree 12 := .split 20 0x7653637276536372984084a021308493807398a03270a94032a787a3a0738073a371537143717031 1 10 (114460207341168) box27686_31_gram2309 box27686_31_gram2310
private theorem box27686_31_gram2308_checked : box27686_31_gram2308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2307_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2308_run box27686_31_gram2308_left_eq box27686_31_gram2308_right_eq box27686_31_gram2309_checked box27686_31_gram2310_checked

private def box27686_31_gram2311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2307_right.bind (run row27686Orientation.signs 32 0x90a898b696718671762186b996b861759671862176216175762161a576a2a62161a5a62182a09840615252a1a271527184a0a94021308493807397539143904395415431403198a03270a94043a732a787a3a0738073a371537143717031))).map Grid.toRows)
private def box27686_31_gram2311_run0 : Option (Grid 12) := box27686_31_gram2311_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2311_run0_eq : (box27686_31_gram2307_right.bind (run row27686Orientation.signs 32 0x90a898b696718671762186b996b861759671862176216175762161a576a2a62161a5a62182a09840615252a1a271527184a0a94021308493807397539143904395415431403198a03270a94043a732a787a3a0738073a371537143717031)) = box27686_31_gram2311_run0 := by decide +kernel

private def box27686_31_gram2311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2311_run0.bind (run row27686Orientation.signs 15 0x90a898b696718671762186b996b861759671862176216175762161a576a2))).map Grid.toRows)
private def box27686_31_gram2311_run32 : Option (Grid 12) := box27686_31_gram2311_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2311_run32_eq : (box27686_31_gram2311_run0.bind (run row27686Orientation.signs 15 0x90a898b696718671762186b996b861759671862176216175762161a576a2)) = box27686_31_gram2311_run32 := by decide +kernel

private theorem box27686_31_gram2311_run : box27686_31_gram2307_right.bind (run row27686Orientation.signs 47 0x90a898b696718671762186b996b861759671862176216175762161a576a2a62161a5a62182a09840615252a1a271527184a0a94021308493807397539143904395415431403198a03270a94043a732a787a3a0738073a371537143717031) = box27686_31_gram2311_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x90a898b696718671762186b996b861759671862176216175762161a576a2a62161a5a62182a09840615252a1a271527184a0a94021308493807397539143904395415431403198a03270a94043a732a787a3a0738073a371537143717031 box27686_31_gram2311_run0_eq (box27686_31_gram2311_run32_eq)

def box27686_31_gram2311 : Tree 12 := .close 47 0x90a898b696718671762186b996b861759671862176216175762161a576a2a62161a5a62182a09840615252a1a271527184a0a94021308493807397539143904395415431403198a03270a94043a732a787a3a0738073a371537143717031
private theorem box27686_31_gram2311_checked : box27686_31_gram2311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2307_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2311_run (by decide +kernel)

def box27686_31_gram2307 : Tree 12 := .split 9 0xa051403143a787a3504375a154a1a471a371 3 7 (110109546295297) box27686_31_gram2308 box27686_31_gram2311
private theorem box27686_31_gram2307_checked : box27686_31_gram2307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2306_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2307_run box27686_31_gram2307_left_eq box27686_31_gram2307_right_eq box27686_31_gram2308_checked box27686_31_gram2311_checked

private def box27686_31_gram2312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2306_right.bind (run row27686Orientation.signs 9 0x3270a974927375a1a4715471765197417031))).map Grid.toRows)
private def box27686_31_gram2312_run0 : Option (Grid 12) := box27686_31_gram2312_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2312_run0_eq : (box27686_31_gram2306_right.bind (run row27686Orientation.signs 9 0x3270a974927375a1a4715471765197417031)) = box27686_31_gram2312_run0 := by decide +kernel

private theorem box27686_31_gram2312_run : box27686_31_gram2306_right.bind (run row27686Orientation.signs 9 0x3270a974927375a1a4715471765197417031) = box27686_31_gram2312_run0 :=
  box27686_31_gram2312_run0_eq

private def box27686_31_gram2312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2312_run0 0 0 3 7 (110109546295297) false).map Grid.toRows)
private def box27686_31_gram2312_left : Option (Grid 12) := box27686_31_gram2312_leftRows.map Grid.ofRows
private theorem box27686_31_gram2312_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2312_run0 0 0 3 7 (110109546295297) false = box27686_31_gram2312_left := by decide +kernel

private def box27686_31_gram2312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2312_run0 0 0 3 7 (110109546295297) true).map Grid.toRows)
private def box27686_31_gram2312_right : Option (Grid 12) := box27686_31_gram2312_rightRows.map Grid.ofRows
private theorem box27686_31_gram2312_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2312_run0 0 0 3 7 (110109546295297) true = box27686_31_gram2312_right := by decide +kernel

private def box27686_31_gram2313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2312_left.bind (run row27686Orientation.signs 32 0x81628132826182a086b996b898b696718671762196b86175867176216175762121a77692615252a1a2719731923192a0a94098302130527380739143a27192313270213043a732a787a3a073a072a37153717031))).map Grid.toRows)
private def box27686_31_gram2313_run0 : Option (Grid 12) := box27686_31_gram2313_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2313_run0_eq : (box27686_31_gram2312_left.bind (run row27686Orientation.signs 32 0x81628132826182a086b996b898b696718671762196b86175867176216175762121a77692615252a1a2719731923192a0a94098302130527380739143a27192313270213043a732a787a3a073a072a37153717031)) = box27686_31_gram2313_run0 := by decide +kernel

private def box27686_31_gram2313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2313_run0.bind (run row27686Orientation.signs 10 0x81628132826182a086b996b898b6967186717621))).map Grid.toRows)
private def box27686_31_gram2313_run32 : Option (Grid 12) := box27686_31_gram2313_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2313_run32_eq : (box27686_31_gram2313_run0.bind (run row27686Orientation.signs 10 0x81628132826182a086b996b898b6967186717621)) = box27686_31_gram2313_run32 := by decide +kernel

private theorem box27686_31_gram2313_run : box27686_31_gram2312_left.bind (run row27686Orientation.signs 42 0x81628132826182a086b996b898b696718671762196b86175867176216175762121a77692615252a1a2719731923192a0a94098302130527380739143a27192313270213043a732a787a3a073a072a37153717031) = box27686_31_gram2313_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x81628132826182a086b996b898b696718671762196b86175867176216175762121a77692615252a1a2719731923192a0a94098302130527380739143a27192313270213043a732a787a3a073a072a37153717031 box27686_31_gram2313_run0_eq (box27686_31_gram2313_run32_eq)

def box27686_31_gram2313 : Tree 12 := .close 42 0x81628132826182a086b996b898b696718671762196b86175867176216175762121a77692615252a1a2719731923192a0a94098302130527380739143a27192313270213043a732a787a3a073a072a37153717031
private theorem box27686_31_gram2313_checked : box27686_31_gram2313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2312_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2313_run (by decide +kernel)

private def box27686_31_gram2314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2312_right.bind (run row27686Orientation.signs 32 0x108381a280a2a082a271826186b996b821a798b6967561758671a271974195419731762198302130321021a7617591439043a2717621213021a782738073615252a1a27152713270213032a787a3a072a37143717031))).map Grid.toRows)
private def box27686_31_gram2314_run0 : Option (Grid 12) := box27686_31_gram2314_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2314_run0_eq : (box27686_31_gram2312_right.bind (run row27686Orientation.signs 32 0x108381a280a2a082a271826186b996b821a798b6967561758671a271974195419731762198302130321021a7617591439043a2717621213021a782738073615252a1a27152713270213032a787a3a072a37143717031)) = box27686_31_gram2314_run0 := by decide +kernel

private def box27686_31_gram2314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2314_run0.bind (run row27686Orientation.signs 11 0x108381a280a2a082a271826186b996b821a798b69675))).map Grid.toRows)
private def box27686_31_gram2314_run32 : Option (Grid 12) := box27686_31_gram2314_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2314_run32_eq : (box27686_31_gram2314_run0.bind (run row27686Orientation.signs 11 0x108381a280a2a082a271826186b996b821a798b69675)) = box27686_31_gram2314_run32 := by decide +kernel

private theorem box27686_31_gram2314_run : box27686_31_gram2312_right.bind (run row27686Orientation.signs 43 0x108381a280a2a082a271826186b996b821a798b6967561758671a271974195419731762198302130321021a7617591439043a2717621213021a782738073615252a1a27152713270213032a787a3a072a37143717031) = box27686_31_gram2314_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x108381a280a2a082a271826186b996b821a798b6967561758671a271974195419731762198302130321021a7617591439043a2717621213021a782738073615252a1a27152713270213032a787a3a072a37143717031 box27686_31_gram2314_run0_eq (box27686_31_gram2314_run32_eq)

def box27686_31_gram2314 : Tree 12 := .close 43 0x108381a280a2a082a271826186b996b821a798b6967561758671a271974195419731762198302130321021a7617591439043a2717621213021a782738073615252a1a27152713270213032a787a3a072a37143717031
private theorem box27686_31_gram2314_checked : box27686_31_gram2314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2312_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2314_run (by decide +kernel)

def box27686_31_gram2312 : Tree 12 := .split 9 0x3270a974927375a1a4715471765197417031 3 7 (110109546295297) box27686_31_gram2313 box27686_31_gram2314
private theorem box27686_31_gram2312_checked : box27686_31_gram2312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2306_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2312_run box27686_31_gram2312_left_eq box27686_31_gram2312_right_eq box27686_31_gram2313_checked box27686_31_gram2314_checked

def box27686_31_gram2306 : Tree 12 := .split 4 0x9143a27354a1a371 1 7 (-41300402572187) box27686_31_gram2307 box27686_31_gram2312
theorem box27686_31_gram2306_checked : box27686_31_gram2306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2282_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2306_run box27686_31_gram2306_left_eq box27686_31_gram2306_right_eq box27686_31_gram2307_checked box27686_31_gram2312_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
