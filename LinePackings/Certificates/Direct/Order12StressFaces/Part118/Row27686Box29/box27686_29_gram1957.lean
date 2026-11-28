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
private def box27686_29_gram1957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1933_right.bind (run row27686Orientation.signs 11 0x32102130321021303210213032102130807332717031))).map Grid.toRows)
private def box27686_29_gram1957_run0 : Option (Grid 12) := box27686_29_gram1957_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1957_run0_eq : (box27686_29_gram1933_right.bind (run row27686Orientation.signs 11 0x32102130321021303210213032102130807332717031)) = box27686_29_gram1957_run0 := by decide +kernel

private theorem box27686_29_gram1957_run : box27686_29_gram1933_right.bind (run row27686Orientation.signs 11 0x32102130321021303210213032102130807332717031) = box27686_29_gram1957_run0 :=
  box27686_29_gram1957_run0_eq

private def box27686_29_gram1957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1957_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram1957_left : Option (Grid 12) := box27686_29_gram1957_leftRows.map Grid.ofRows
private theorem box27686_29_gram1957_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1957_run0 0 0 1 10 (108078129635756) false = box27686_29_gram1957_left := by decide +kernel

private def box27686_29_gram1957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1957_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram1957_right : Option (Grid 12) := box27686_29_gram1957_rightRows.map Grid.ofRows
private theorem box27686_29_gram1957_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1957_run0 0 0 1 10 (108078129635756) true = box27686_29_gram1957_right := by decide +kernel

private def box27686_29_gram1958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1957_left.bind (run row27686Orientation.signs 10 0x87a282a1a94182a0a07375a1a471a371a271a051))).map Grid.toRows)
private def box27686_29_gram1958_run0 : Option (Grid 12) := box27686_29_gram1958_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1958_run0_eq : (box27686_29_gram1957_left.bind (run row27686Orientation.signs 10 0x87a282a1a94182a0a07375a1a471a371a271a051)) = box27686_29_gram1958_run0 := by decide +kernel

private theorem box27686_29_gram1958_run : box27686_29_gram1957_left.bind (run row27686Orientation.signs 10 0x87a282a1a94182a0a07375a1a471a371a271a051) = box27686_29_gram1958_run0 :=
  box27686_29_gram1958_run0_eq

private def box27686_29_gram1958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1958_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram1958_left : Option (Grid 12) := box27686_29_gram1958_leftRows.map Grid.ofRows
private theorem box27686_29_gram1958_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1958_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram1958_left := by decide +kernel

private def box27686_29_gram1958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1958_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram1958_right : Option (Grid 12) := box27686_29_gram1958_rightRows.map Grid.ofRows
private theorem box27686_29_gram1958_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1958_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram1958_right := by decide +kernel

private def box27686_29_gram1959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1958_left.bind (run row27686Orientation.signs 32 0x862086b996b896759783827380736073984387a195714351954197318621762184a082a08490213063203210917497839183817380739143615287a152a15471a2715271405154315031602198a087a0a94082302130a073807375a1a4715471a37163715371437132717651705175317031))).map Grid.toRows)
private def box27686_29_gram1959_run0 : Option (Grid 12) := box27686_29_gram1959_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1959_run0_eq : (box27686_29_gram1958_left.bind (run row27686Orientation.signs 32 0x862086b996b896759783827380736073984387a195714351954197318621762184a082a08490213063203210917497839183817380739143615287a152a15471a2715271405154315031602198a087a0a94082302130a073807375a1a4715471a37163715371437132717651705175317031)) = box27686_29_gram1959_run0 := by decide +kernel

private def box27686_29_gram1959_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1959_run0.bind (run row27686Orientation.signs 25 0x862086b996b896759783827380736073984387a195714351954197318621762184a082a08490213063203210917497839183))).map Grid.toRows)
private def box27686_29_gram1959_run32 : Option (Grid 12) := box27686_29_gram1959_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1959_run32_eq : (box27686_29_gram1959_run0.bind (run row27686Orientation.signs 25 0x862086b996b896759783827380736073984387a195714351954197318621762184a082a08490213063203210917497839183)) = box27686_29_gram1959_run32 := by decide +kernel

private theorem box27686_29_gram1959_run : box27686_29_gram1958_left.bind (run row27686Orientation.signs 57 0x862086b996b896759783827380736073984387a195714351954197318621762184a082a08490213063203210917497839183817380739143615287a152a15471a2715271405154315031602198a087a0a94082302130a073807375a1a4715471a37163715371437132717651705175317031) = box27686_29_gram1959_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x862086b996b896759783827380736073984387a195714351954197318621762184a082a08490213063203210917497839183817380739143615287a152a15471a2715271405154315031602198a087a0a94082302130a073807375a1a4715471a37163715371437132717651705175317031 box27686_29_gram1959_run0_eq (box27686_29_gram1959_run32_eq)

def box27686_29_gram1959 : Tree 12 := .close 57 0x862086b996b896759783827380736073984387a195714351954197318621762184a082a08490213063203210917497839183817380739143615287a152a15471a2715271405154315031602198a087a0a94082302130a073807375a1a4715471a37163715371437132717651705175317031
private theorem box27686_29_gram1959_checked : box27686_29_gram1959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1958_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1959_run (by decide +kernel)

private def box27686_29_gram1960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1958_right.bind (run row27686Orientation.signs 7 0x403184a087a175a154a1a4714371))).map Grid.toRows)
private def box27686_29_gram1960_run0 : Option (Grid 12) := box27686_29_gram1960_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1960_run0_eq : (box27686_29_gram1958_right.bind (run row27686Orientation.signs 7 0x403184a087a175a154a1a4714371)) = box27686_29_gram1960_run0 := by decide +kernel

private theorem box27686_29_gram1960_run : box27686_29_gram1958_right.bind (run row27686Orientation.signs 7 0x403184a087a175a154a1a4714371) = box27686_29_gram1960_run0 :=
  box27686_29_gram1960_run0_eq

private def box27686_29_gram1960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1960_run0 0 0 3 7 (109482124463586) false).map Grid.toRows)
private def box27686_29_gram1960_left : Option (Grid 12) := box27686_29_gram1960_leftRows.map Grid.ofRows
private theorem box27686_29_gram1960_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1960_run0 0 0 3 7 (109482124463586) false = box27686_29_gram1960_left := by decide +kernel

private def box27686_29_gram1960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1960_run0 0 0 3 7 (109482124463586) true).map Grid.toRows)
private def box27686_29_gram1960_right : Option (Grid 12) := box27686_29_gram1960_rightRows.map Grid.ofRows
private theorem box27686_29_gram1960_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1960_run0 0 0 3 7 (109482124463586) true = box27686_29_gram1960_right := by decide +kernel

private def box27686_29_gram1961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1960_left.bind (run row27686Orientation.signs 14 0x637298407653637284a0849021303270807376539143637253717031))).map Grid.toRows)
private def box27686_29_gram1961_run0 : Option (Grid 12) := box27686_29_gram1961_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1961_run0_eq : (box27686_29_gram1960_left.bind (run row27686Orientation.signs 14 0x637298407653637284a0849021303270807376539143637253717031)) = box27686_29_gram1961_run0 := by decide +kernel

private theorem box27686_29_gram1961_run : box27686_29_gram1960_left.bind (run row27686Orientation.signs 14 0x637298407653637284a0849021303270807376539143637253717031) = box27686_29_gram1961_run0 :=
  box27686_29_gram1961_run0_eq

private def box27686_29_gram1961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1961_run0 0 0 1 10 (102453057852047) false).map Grid.toRows)
private def box27686_29_gram1961_left : Option (Grid 12) := box27686_29_gram1961_leftRows.map Grid.ofRows
private theorem box27686_29_gram1961_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1961_run0 0 0 1 10 (102453057852047) false = box27686_29_gram1961_left := by decide +kernel

private def box27686_29_gram1961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1961_run0 0 0 1 10 (102453057852047) true).map Grid.toRows)
private def box27686_29_gram1961_right : Option (Grid 12) := box27686_29_gram1961_rightRows.map Grid.ofRows
private theorem box27686_29_gram1961_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1961_run0 0 0 1 10 (102453057852047) true = box27686_29_gram1961_right := by decide +kernel

private def box27686_29_gram1962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1961_left.bind (run row27686Orientation.signs 32 0x826186b996b89675867561758193978382738173984387a185a195719541854197318621762184a082a021a0849043a79174978391838173a07380737653615287a175a154a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_29_gram1962_run0 : Option (Grid 12) := box27686_29_gram1962_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1962_run0_eq : (box27686_29_gram1961_left.bind (run row27686Orientation.signs 32 0x826186b996b89675867561758193978382738173984387a185a195719541854197318621762184a082a021a0849043a79174978391838173a07380737653615287a175a154a152a1a471a371a271a051)) = box27686_29_gram1962_run0 := by decide +kernel

private def box27686_29_gram1962_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1962_run0.bind (run row27686Orientation.signs 8 0x826186b996b896758675617581939783))).map Grid.toRows)
private def box27686_29_gram1962_run32 : Option (Grid 12) := box27686_29_gram1962_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1962_run32_eq : (box27686_29_gram1962_run0.bind (run row27686Orientation.signs 8 0x826186b996b896758675617581939783)) = box27686_29_gram1962_run32 := by decide +kernel

private theorem box27686_29_gram1962_run : box27686_29_gram1961_left.bind (run row27686Orientation.signs 40 0x826186b996b89675867561758193978382738173984387a185a195719541854197318621762184a082a021a0849043a79174978391838173a07380737653615287a175a154a152a1a471a371a271a051) = box27686_29_gram1962_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x826186b996b89675867561758193978382738173984387a185a195719541854197318621762184a082a021a0849043a79174978391838173a07380737653615287a175a154a152a1a471a371a271a051 box27686_29_gram1962_run0_eq (box27686_29_gram1962_run32_eq)

def box27686_29_gram1962 : Tree 12 := .close 40 0x826186b996b89675867561758193978382738173984387a185a195719541854197318621762184a082a021a0849043a79174978391838173a07380737653615287a175a154a152a1a471a371a271a051
private theorem box27686_29_gram1962_checked : box27686_29_gram1962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1961_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1962_run (by decide +kernel)

private def box27686_29_gram1963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1961_right.bind (run row27686Orientation.signs 28 0x862186b996b896756175957186217621984061a59783817397539541a62184a082a021a08490a073615275a154a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_29_gram1963_run0 : Option (Grid 12) := box27686_29_gram1963_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1963_run0_eq : (box27686_29_gram1961_right.bind (run row27686Orientation.signs 28 0x862186b996b896756175957186217621984061a59783817397539541a62184a082a021a08490a073615275a154a152a1a471a371a271a051)) = box27686_29_gram1963_run0 := by decide +kernel

private theorem box27686_29_gram1963_run : box27686_29_gram1961_right.bind (run row27686Orientation.signs 28 0x862186b996b896756175957186217621984061a59783817397539541a62184a082a021a08490a073615275a154a152a1a471a371a271a051) = box27686_29_gram1963_run0 :=
  box27686_29_gram1963_run0_eq

def box27686_29_gram1963 : Tree 12 := .close 28 0x862186b996b896756175957186217621984061a59783817397539541a62184a082a021a08490a073615275a154a152a1a471a371a271a051
private theorem box27686_29_gram1963_checked : box27686_29_gram1963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1961_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1963_run (by decide +kernel)

def box27686_29_gram1961 : Tree 12 := .split 14 0x637298407653637284a0849021303270807376539143637253717031 1 10 (102453057852047) box27686_29_gram1962 box27686_29_gram1963
private theorem box27686_29_gram1961_checked : box27686_29_gram1961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1960_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1961_run box27686_29_gram1961_left_eq box27686_29_gram1961_right_eq box27686_29_gram1962_checked box27686_29_gram1963_checked

private def box27686_29_gram1964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1960_right.bind (run row27686Orientation.signs 32 0x856285a182618541862186b996b896756175978386738173635252a195715271762182a0984021306320321080737653914390436372615287a152a14081a2715271954197315431602184a08490213043a791738173a0738073765390436372a37163715371437132717031))).map Grid.toRows)
private def box27686_29_gram1964_run0 : Option (Grid 12) := box27686_29_gram1964_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1964_run0_eq : (box27686_29_gram1960_right.bind (run row27686Orientation.signs 32 0x856285a182618541862186b996b896756175978386738173635252a195715271762182a0984021306320321080737653914390436372615287a152a14081a2715271954197315431602184a08490213043a791738173a0738073765390436372a37163715371437132717031)) = box27686_29_gram1964_run0 := by decide +kernel

private def box27686_29_gram1964_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1964_run0.bind (run row27686Orientation.signs 22 0x856285a182618541862186b996b896756175978386738173635252a195715271762182a09840213063203210))).map Grid.toRows)
private def box27686_29_gram1964_run32 : Option (Grid 12) := box27686_29_gram1964_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1964_run32_eq : (box27686_29_gram1964_run0.bind (run row27686Orientation.signs 22 0x856285a182618541862186b996b896756175978386738173635252a195715271762182a09840213063203210)) = box27686_29_gram1964_run32 := by decide +kernel

private theorem box27686_29_gram1964_run : box27686_29_gram1960_right.bind (run row27686Orientation.signs 54 0x856285a182618541862186b996b896756175978386738173635252a195715271762182a0984021306320321080737653914390436372615287a152a14081a2715271954197315431602184a08490213043a791738173a0738073765390436372a37163715371437132717031) = box27686_29_gram1964_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x856285a182618541862186b996b896756175978386738173635252a195715271762182a0984021306320321080737653914390436372615287a152a14081a2715271954197315431602184a08490213043a791738173a0738073765390436372a37163715371437132717031 box27686_29_gram1964_run0_eq (box27686_29_gram1964_run32_eq)

def box27686_29_gram1964 : Tree 12 := .close 54 0x856285a182618541862186b996b896756175978386738173635252a195715271762182a0984021306320321080737653914390436372615287a152a14081a2715271954197315431602184a08490213043a791738173a0738073765390436372a37163715371437132717031
private theorem box27686_29_gram1964_checked : box27686_29_gram1964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1960_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1964_run (by decide +kernel)

def box27686_29_gram1960 : Tree 12 := .split 7 0x403184a087a175a154a1a4714371 3 7 (109482124463586) box27686_29_gram1961 box27686_29_gram1964
private theorem box27686_29_gram1960_checked : box27686_29_gram1960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1958_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1960_run box27686_29_gram1960_left_eq box27686_29_gram1960_right_eq box27686_29_gram1961_checked box27686_29_gram1964_checked

def box27686_29_gram1958 : Tree 12 := .split 10 0x87a282a1a94182a0a07375a1a471a371a271a051 1 7 (-62419363790849) box27686_29_gram1959 box27686_29_gram1960
private theorem box27686_29_gram1958_checked : box27686_29_gram1958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1957_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1958_run box27686_29_gram1958_left_eq box27686_29_gram1958_right_eq box27686_29_gram1959_checked box27686_29_gram1960_checked

private def box27686_29_gram1965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1957_right.bind (run row27686Orientation.signs 3 0xa94175a1a051))).map Grid.toRows)
private def box27686_29_gram1965_run0 : Option (Grid 12) := box27686_29_gram1965_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1965_run0_eq : (box27686_29_gram1957_right.bind (run row27686Orientation.signs 3 0xa94175a1a051)) = box27686_29_gram1965_run0 := by decide +kernel

private theorem box27686_29_gram1965_run : box27686_29_gram1957_right.bind (run row27686Orientation.signs 3 0xa94175a1a051) = box27686_29_gram1965_run0 :=
  box27686_29_gram1965_run0_eq

private def box27686_29_gram1965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1965_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram1965_left : Option (Grid 12) := box27686_29_gram1965_leftRows.map Grid.ofRows
private theorem box27686_29_gram1965_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1965_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram1965_left := by decide +kernel

private def box27686_29_gram1965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1965_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram1965_right : Option (Grid 12) := box27686_29_gram1965_rightRows.map Grid.ofRows
private theorem box27686_29_gram1965_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1965_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram1965_right := by decide +kernel

private def box27686_29_gram1966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1965_left.bind (run row27686Orientation.signs 32 0x86b996b898b686a5a675967597539843854395714351a621762184a09540213032106175849380736152763254715371a2715271435140519541543198a087a0a940213063209173a0738073607350737653637275a1a4715471a37163715371437132717651705175317031))).map Grid.toRows)
private def box27686_29_gram1966_run0 : Option (Grid 12) := box27686_29_gram1966_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1966_run0_eq : (box27686_29_gram1965_left.bind (run row27686Orientation.signs 32 0x86b996b898b686a5a675967597539843854395714351a621762184a09540213032106175849380736152763254715371a2715271435140519541543198a087a0a940213063209173a0738073607350737653637275a1a4715471a37163715371437132717651705175317031)) = box27686_29_gram1966_run0 := by decide +kernel

private def box27686_29_gram1966_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1966_run0.bind (run row27686Orientation.signs 22 0x86b996b898b686a5a675967597539843854395714351a621762184a095402130321061758493807361527632))).map Grid.toRows)
private def box27686_29_gram1966_run32 : Option (Grid 12) := box27686_29_gram1966_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1966_run32_eq : (box27686_29_gram1966_run0.bind (run row27686Orientation.signs 22 0x86b996b898b686a5a675967597539843854395714351a621762184a095402130321061758493807361527632)) = box27686_29_gram1966_run32 := by decide +kernel

private theorem box27686_29_gram1966_run : box27686_29_gram1965_left.bind (run row27686Orientation.signs 54 0x86b996b898b686a5a675967597539843854395714351a621762184a09540213032106175849380736152763254715371a2715271435140519541543198a087a0a940213063209173a0738073607350737653637275a1a4715471a37163715371437132717651705175317031) = box27686_29_gram1966_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x86b996b898b686a5a675967597539843854395714351a621762184a09540213032106175849380736152763254715371a2715271435140519541543198a087a0a940213063209173a0738073607350737653637275a1a4715471a37163715371437132717651705175317031 box27686_29_gram1966_run0_eq (box27686_29_gram1966_run32_eq)

def box27686_29_gram1966 : Tree 12 := .close 54 0x86b996b898b686a5a675967597539843854395714351a621762184a09540213032106175849380736152763254715371a2715271435140519541543198a087a0a940213063209173a0738073607350737653637275a1a4715471a37163715371437132717651705175317031
private theorem box27686_29_gram1966_checked : box27686_29_gram1966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1965_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1966_run (by decide +kernel)

private def box27686_29_gram1967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1965_right.bind (run row27686Orientation.signs 23 0x87a1602187a09840804384a0804384a03270849380737051403198a0a94043a787a3a07375a154a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram1967_run0 : Option (Grid 12) := box27686_29_gram1967_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1967_run0_eq : (box27686_29_gram1965_right.bind (run row27686Orientation.signs 23 0x87a1602187a09840804384a0804384a03270849380737051403198a0a94043a787a3a07375a154a1a471a3717031)) = box27686_29_gram1967_run0 := by decide +kernel

private theorem box27686_29_gram1967_run : box27686_29_gram1965_right.bind (run row27686Orientation.signs 23 0x87a1602187a09840804384a0804384a03270849380737051403198a0a94043a787a3a07375a154a1a471a3717031) = box27686_29_gram1967_run0 :=
  box27686_29_gram1967_run0_eq

private def box27686_29_gram1967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1967_run0 0 0 3 7 (109482124463586) false).map Grid.toRows)
private def box27686_29_gram1967_left : Option (Grid 12) := box27686_29_gram1967_leftRows.map Grid.ofRows
private theorem box27686_29_gram1967_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1967_run0 0 0 3 7 (109482124463586) false = box27686_29_gram1967_left := by decide +kernel

private def box27686_29_gram1967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1967_run0 0 0 3 7 (109482124463586) true).map Grid.toRows)
private def box27686_29_gram1967_right : Option (Grid 12) := box27686_29_gram1967_rightRows.map Grid.ofRows
private theorem box27686_29_gram1967_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1967_run0 0 0 3 7 (109482124463586) true = box27686_29_gram1967_right := by decide +kernel

private def box27686_29_gram1968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1967_left.bind (run row27686Orientation.signs 32 0x98b696759783984387618621762184a082a086b996b896756175984380438621762184a082a061a576a2a62161a59571a271a6212130975395439143615252a1a2719541543140313270213043a75273a0738073a371537170313270))).map Grid.toRows)
private def box27686_29_gram1968_run0 : Option (Grid 12) := box27686_29_gram1968_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1968_run0_eq : (box27686_29_gram1967_left.bind (run row27686Orientation.signs 32 0x98b696759783984387618621762184a082a086b996b896756175984380438621762184a082a061a576a2a62161a59571a271a6212130975395439143615252a1a2719541543140313270213043a75273a0738073a371537170313270)) = box27686_29_gram1968_run0 := by decide +kernel

private def box27686_29_gram1968_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1968_run0.bind (run row27686Orientation.signs 14 0x98b696759783984387618621762184a082a086b996b8967561759843))).map Grid.toRows)
private def box27686_29_gram1968_run32 : Option (Grid 12) := box27686_29_gram1968_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1968_run32_eq : (box27686_29_gram1968_run0.bind (run row27686Orientation.signs 14 0x98b696759783984387618621762184a082a086b996b8967561759843)) = box27686_29_gram1968_run32 := by decide +kernel

private theorem box27686_29_gram1968_run : box27686_29_gram1967_left.bind (run row27686Orientation.signs 46 0x98b696759783984387618621762184a082a086b996b896756175984380438621762184a082a061a576a2a62161a59571a271a6212130975395439143615252a1a2719541543140313270213043a75273a0738073a371537170313270) = box27686_29_gram1968_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b696759783984387618621762184a082a086b996b896756175984380438621762184a082a061a576a2a62161a59571a271a6212130975395439143615252a1a2719541543140313270213043a75273a0738073a371537170313270 box27686_29_gram1968_run0_eq (box27686_29_gram1968_run32_eq)

def box27686_29_gram1968 : Tree 12 := .close 46 0x98b696759783984387618621762184a082a086b996b896756175984380438621762184a082a061a576a2a62161a59571a271a6212130975395439143615252a1a2719541543140313270213043a75273a0738073a371537170313270
private theorem box27686_29_gram1968_checked : box27686_29_gram1968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1967_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1968_run (by decide +kernel)

private def box27686_29_gram1969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1967_right.bind (run row27686Orientation.signs 32 0x85628261862182a0851086b996b89675617585938193984380439571a2718621762184a082a0213043a79753765391438043615252a1a2715271a451954154315031403184a032702130632043a7a07380739143a3715371327175317031))).map Grid.toRows)
private def box27686_29_gram1969_run0 : Option (Grid 12) := box27686_29_gram1969_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1969_run0_eq : (box27686_29_gram1967_right.bind (run row27686Orientation.signs 32 0x85628261862182a0851086b996b89675617585938193984380439571a2718621762184a082a0213043a79753765391438043615252a1a2715271a451954154315031403184a032702130632043a7a07380739143a3715371327175317031)) = box27686_29_gram1969_run0 := by decide +kernel

private def box27686_29_gram1969_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1969_run0.bind (run row27686Orientation.signs 15 0x85628261862182a0851086b996b89675617585938193984380439571a271))).map Grid.toRows)
private def box27686_29_gram1969_run32 : Option (Grid 12) := box27686_29_gram1969_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1969_run32_eq : (box27686_29_gram1969_run0.bind (run row27686Orientation.signs 15 0x85628261862182a0851086b996b89675617585938193984380439571a271)) = box27686_29_gram1969_run32 := by decide +kernel

private theorem box27686_29_gram1969_run : box27686_29_gram1967_right.bind (run row27686Orientation.signs 47 0x85628261862182a0851086b996b89675617585938193984380439571a2718621762184a082a0213043a79753765391438043615252a1a2715271a451954154315031403184a032702130632043a7a07380739143a3715371327175317031) = box27686_29_gram1969_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x85628261862182a0851086b996b89675617585938193984380439571a2718621762184a082a0213043a79753765391438043615252a1a2715271a451954154315031403184a032702130632043a7a07380739143a3715371327175317031 box27686_29_gram1969_run0_eq (box27686_29_gram1969_run32_eq)

def box27686_29_gram1969 : Tree 12 := .close 47 0x85628261862182a0851086b996b89675617585938193984380439571a2718621762184a082a0213043a79753765391438043615252a1a2715271a451954154315031403184a032702130632043a7a07380739143a3715371327175317031
private theorem box27686_29_gram1969_checked : box27686_29_gram1969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1967_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1969_run (by decide +kernel)

def box27686_29_gram1967 : Tree 12 := .split 23 0x87a1602187a09840804384a0804384a03270849380737051403198a0a94043a787a3a07375a154a1a471a3717031 3 7 (109482124463586) box27686_29_gram1968 box27686_29_gram1969
private theorem box27686_29_gram1967_checked : box27686_29_gram1967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1965_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1967_run box27686_29_gram1967_left_eq box27686_29_gram1967_right_eq box27686_29_gram1968_checked box27686_29_gram1969_checked

def box27686_29_gram1965 : Tree 12 := .split 3 0xa94175a1a051 1 7 (-62419363790849) box27686_29_gram1966 box27686_29_gram1967
private theorem box27686_29_gram1965_checked : box27686_29_gram1965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1957_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1965_run box27686_29_gram1965_left_eq box27686_29_gram1965_right_eq box27686_29_gram1966_checked box27686_29_gram1967_checked

def box27686_29_gram1957 : Tree 12 := .split 11 0x32102130321021303210213032102130807332717031 1 10 (108078129635756) box27686_29_gram1958 box27686_29_gram1965
theorem box27686_29_gram1957_checked : box27686_29_gram1957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1933_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1957_run box27686_29_gram1957_left_eq box27686_29_gram1957_right_eq box27686_29_gram1958_checked box27686_29_gram1965_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
