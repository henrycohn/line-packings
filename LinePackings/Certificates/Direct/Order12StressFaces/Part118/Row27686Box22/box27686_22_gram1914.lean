module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1874_right.bind (run row27686Orientation.signs 3 0x327043717031))).map Grid.toRows)
private def box27686_22_gram1914_run0 : Option (Grid 12) := box27686_22_gram1914_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1914_run0_eq : (box27686_22_gram1874_right.bind (run row27686Orientation.signs 3 0x327043717031)) = box27686_22_gram1914_run0 := by decide +kernel

private theorem box27686_22_gram1914_run : box27686_22_gram1874_right.bind (run row27686Orientation.signs 3 0x327043717031) = box27686_22_gram1914_run0 :=
  box27686_22_gram1914_run0_eq

private def box27686_22_gram1914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1914_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
private def box27686_22_gram1914_left : Option (Grid 12) := box27686_22_gram1914_leftRows.map Grid.ofRows
private theorem box27686_22_gram1914_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1914_run0 0 0 1 10 (139583736444561) false = box27686_22_gram1914_left := by decide +kernel

private def box27686_22_gram1914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1914_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
private def box27686_22_gram1914_right : Option (Grid 12) := box27686_22_gram1914_rightRows.map Grid.ofRows
private theorem box27686_22_gram1914_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1914_run0 0 0 1 10 (139583736444561) true = box27686_22_gram1914_right := by decide +kernel

private def box27686_22_gram1915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1914_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_22_gram1915_run0 : Option (Grid 12) := box27686_22_gram1915_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1915_run0_eq : (box27686_22_gram1914_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_22_gram1915_run0 := by decide +kernel

private theorem box27686_22_gram1915_run : box27686_22_gram1914_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_22_gram1915_run0 :=
  box27686_22_gram1915_run0_eq

private def box27686_22_gram1915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1915_run0 0 0 3 7 (101378774236981) false).map Grid.toRows)
private def box27686_22_gram1915_left : Option (Grid 12) := box27686_22_gram1915_leftRows.map Grid.ofRows
private theorem box27686_22_gram1915_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1915_run0 0 0 3 7 (101378774236981) false = box27686_22_gram1915_left := by decide +kernel

private def box27686_22_gram1915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1915_run0 0 0 3 7 (101378774236981) true).map Grid.toRows)
private def box27686_22_gram1915_right : Option (Grid 12) := box27686_22_gram1915_rightRows.map Grid.ofRows
private theorem box27686_22_gram1915_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1915_run0 0 0 3 7 (101378774236981) true = box27686_22_gram1915_right := by decide +kernel

private def box27686_22_gram1916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1915_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_22_gram1916_run0 : Option (Grid 12) := box27686_22_gram1916_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1916_run0_eq : (box27686_22_gram1915_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_22_gram1916_run0 := by decide +kernel

private theorem box27686_22_gram1916_run : box27686_22_gram1915_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_22_gram1916_run0 :=
  box27686_22_gram1916_run0_eq

private def box27686_22_gram1916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1916_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram1916_left : Option (Grid 12) := box27686_22_gram1916_leftRows.map Grid.ofRows
private theorem box27686_22_gram1916_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1916_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram1916_left := by decide +kernel

private def box27686_22_gram1916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1916_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram1916_right : Option (Grid 12) := box27686_22_gram1916_rightRows.map Grid.ofRows
private theorem box27686_22_gram1916_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1916_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram1916_right := by decide +kernel

private def box27686_22_gram1917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1916_left.bind (run row27686Orientation.signs 7 0x4031327032a79143a37143717031))).map Grid.toRows)
private def box27686_22_gram1917_run0 : Option (Grid 12) := box27686_22_gram1917_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1917_run0_eq : (box27686_22_gram1916_left.bind (run row27686Orientation.signs 7 0x4031327032a79143a37143717031)) = box27686_22_gram1917_run0 := by decide +kernel

private theorem box27686_22_gram1917_run : box27686_22_gram1916_left.bind (run row27686Orientation.signs 7 0x4031327032a79143a37143717031) = box27686_22_gram1917_run0 :=
  box27686_22_gram1917_run0_eq

private def box27686_22_gram1917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1917_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1917_left : Option (Grid 12) := box27686_22_gram1917_leftRows.map Grid.ofRows
private theorem box27686_22_gram1917_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1917_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1917_left := by decide +kernel

private def box27686_22_gram1917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1917_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1917_right : Option (Grid 12) := box27686_22_gram1917_rightRows.map Grid.ofRows
private theorem box27686_22_gram1917_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1917_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1917_right := by decide +kernel

private def box27686_22_gram1918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1917_left.bind (run row27686Orientation.signs 10 0x76536372765363725471537187a375a1a471a371))).map Grid.toRows)
private def box27686_22_gram1918_run0 : Option (Grid 12) := box27686_22_gram1918_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1918_run0_eq : (box27686_22_gram1917_left.bind (run row27686Orientation.signs 10 0x76536372765363725471537187a375a1a471a371)) = box27686_22_gram1918_run0 := by decide +kernel

private theorem box27686_22_gram1918_run : box27686_22_gram1917_left.bind (run row27686Orientation.signs 10 0x76536372765363725471537187a375a1a471a371) = box27686_22_gram1918_run0 :=
  box27686_22_gram1918_run0_eq

private def box27686_22_gram1918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1918_run0 0 0 3 7 (95453350801911) false).map Grid.toRows)
private def box27686_22_gram1918_left : Option (Grid 12) := box27686_22_gram1918_leftRows.map Grid.ofRows
private theorem box27686_22_gram1918_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1918_run0 0 0 3 7 (95453350801911) false = box27686_22_gram1918_left := by decide +kernel

private def box27686_22_gram1918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1918_run0 0 0 3 7 (95453350801911) true).map Grid.toRows)
private def box27686_22_gram1918_right : Option (Grid 12) := box27686_22_gram1918_rightRows.map Grid.ofRows
private theorem box27686_22_gram1918_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1918_run0 0 0 3 7 (95453350801911) true = box27686_22_gram1918_right := by decide +kernel

private def box27686_22_gram1919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1918_left.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b89675617586217621984061a59571a62184a061a5827380739753a653635295419740213021a784938193a273527391436372403198a03270a94043a732a787a3a073807376536372a072a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1919_run0 : Option (Grid 12) := box27686_22_gram1919_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1919_run0_eq : (box27686_22_gram1918_left.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b89675617586217621984061a59571a62184a061a5827380739753a653635295419740213021a784938193a273527391436372403198a03270a94043a732a787a3a073807376536372a072a3715371437170313270)) = box27686_22_gram1919_run0 := by decide +kernel

private def box27686_22_gram1919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1919_run0.bind (run row27686Orientation.signs 19 0x608280726072768160818261862186b996b89675617586217621984061a59571a62184a061a5))).map Grid.toRows)
private def box27686_22_gram1919_run32 : Option (Grid 12) := box27686_22_gram1919_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1919_run32_eq : (box27686_22_gram1919_run0.bind (run row27686Orientation.signs 19 0x608280726072768160818261862186b996b89675617586217621984061a59571a62184a061a5)) = box27686_22_gram1919_run32 := by decide +kernel

private theorem box27686_22_gram1919_run : box27686_22_gram1918_left.bind (run row27686Orientation.signs 51 0x608280726072768160818261862186b996b89675617586217621984061a59571a62184a061a5827380739753a653635295419740213021a784938193a273527391436372403198a03270a94043a732a787a3a073807376536372a072a3715371437170313270) = box27686_22_gram1919_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x608280726072768160818261862186b996b89675617586217621984061a59571a62184a061a5827380739753a653635295419740213021a784938193a273527391436372403198a03270a94043a732a787a3a073807376536372a072a3715371437170313270 box27686_22_gram1919_run0_eq (box27686_22_gram1919_run32_eq)

def box27686_22_gram1919 : Tree 12 := .close 51 0x608280726072768160818261862186b996b89675617586217621984061a59571a62184a061a5827380739753a653635295419740213021a784938193a273527391436372403198a03270a94043a732a787a3a073807376536372a072a3715371437170313270
private theorem box27686_22_gram1919_checked : box27686_22_gram1919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1918_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1919_run (by decide +kernel)

private def box27686_22_gram1920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1918_right.bind (run row27686Orientation.signs 32 0x409898b696758671762186b996b896758675617586217621984061a59753a6537653635252a1954184a09740213021a784938573a2738273527380739143637285714031327043a732a787a3a073a072a37153717031))).map Grid.toRows)
private def box27686_22_gram1920_run0 : Option (Grid 12) := box27686_22_gram1920_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1920_run0_eq : (box27686_22_gram1918_right.bind (run row27686Orientation.signs 32 0x409898b696758671762186b996b896758675617586217621984061a59753a6537653635252a1954184a09740213021a784938573a2738273527380739143637285714031327043a732a787a3a073a072a37153717031)) = box27686_22_gram1920_run0 := by decide +kernel

private def box27686_22_gram1920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1920_run0.bind (run row27686Orientation.signs 11 0x409898b696758671762186b996b89675867561758621))).map Grid.toRows)
private def box27686_22_gram1920_run32 : Option (Grid 12) := box27686_22_gram1920_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1920_run32_eq : (box27686_22_gram1920_run0.bind (run row27686Orientation.signs 11 0x409898b696758671762186b996b89675867561758621)) = box27686_22_gram1920_run32 := by decide +kernel

private theorem box27686_22_gram1920_run : box27686_22_gram1918_right.bind (run row27686Orientation.signs 43 0x409898b696758671762186b996b896758675617586217621984061a59753a6537653635252a1954184a09740213021a784938573a2738273527380739143637285714031327043a732a787a3a073a072a37153717031) = box27686_22_gram1920_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x409898b696758671762186b996b896758675617586217621984061a59753a6537653635252a1954184a09740213021a784938573a2738273527380739143637285714031327043a732a787a3a073a072a37153717031 box27686_22_gram1920_run0_eq (box27686_22_gram1920_run32_eq)

def box27686_22_gram1920 : Tree 12 := .close 43 0x409898b696758671762186b996b896758675617586217621984061a59753a6537653635252a1954184a09740213021a784938573a2738273527380739143637285714031327043a732a787a3a073a072a37153717031
private theorem box27686_22_gram1920_checked : box27686_22_gram1920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1918_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1920_run (by decide +kernel)

def box27686_22_gram1918 : Tree 12 := .split 10 0x76536372765363725471537187a375a1a471a371 3 7 (95453350801911) box27686_22_gram1919 box27686_22_gram1920
private theorem box27686_22_gram1918_checked : box27686_22_gram1918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1917_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1918_run box27686_22_gram1918_left_eq box27686_22_gram1918_right_eq box27686_22_gram1919_checked box27686_22_gram1920_checked

private def box27686_22_gram1921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1917_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba869675a6718671a62176216321984097402130321084a721a7617587a380a3a27370a2a3729571a2717621a3212130321021a761a5a271a05195415031a62121306320321021a75073975376a2615254715371a27152719541213032a721a7a27387a175a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram1921_run0 : Option (Grid 12) := box27686_22_gram1921_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1921_run0_eq : (box27686_22_gram1917_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba869675a6718671a62176216321984097402130321084a721a7617587a380a3a27370a2a3729571a2717621a3212130321021a761a5a271a05195415031a62121306320321021a75073975376a2615254715371a27152719541213032a721a7a27387a175a154a1a471a371)) = box27686_22_gram1921_run0 := by decide +kernel

private def box27686_22_gram1921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1921_run0.bind (run row27686Orientation.signs 26 0x63b996b898b6b3a6ba869675a6718671a62176216321984097402130321084a721a7617587a380a3a27370a2a3729571a2717621))).map Grid.toRows)
private def box27686_22_gram1921_run32 : Option (Grid 12) := box27686_22_gram1921_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1921_run32_eq : (box27686_22_gram1921_run0.bind (run row27686Orientation.signs 26 0x63b996b898b6b3a6ba869675a6718671a62176216321984097402130321084a721a7617587a380a3a27370a2a3729571a2717621)) = box27686_22_gram1921_run32 := by decide +kernel

private theorem box27686_22_gram1921_run : box27686_22_gram1917_right.bind (run row27686Orientation.signs 58 0x63b996b898b6b3a6ba869675a6718671a62176216321984097402130321084a721a7617587a380a3a27370a2a3729571a2717621a3212130321021a761a5a271a05195415031a62121306320321021a75073975376a2615254715371a27152719541213032a721a7a27387a175a154a1a471a371) = box27686_22_gram1921_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63b996b898b6b3a6ba869675a6718671a62176216321984097402130321084a721a7617587a380a3a27370a2a3729571a2717621a3212130321021a761a5a271a05195415031a62121306320321021a75073975376a2615254715371a27152719541213032a721a7a27387a175a154a1a471a371 box27686_22_gram1921_run0_eq (box27686_22_gram1921_run32_eq)

def box27686_22_gram1921 : Tree 12 := .close 58 0x63b996b898b6b3a6ba869675a6718671a62176216321984097402130321084a721a7617587a380a3a27370a2a3729571a2717621a3212130321021a761a5a271a05195415031a62121306320321021a75073975376a2615254715371a27152719541213032a721a7a27387a175a154a1a471a371
private theorem box27686_22_gram1921_checked : box27686_22_gram1921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1917_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1921_run (by decide +kernel)

def box27686_22_gram1917 : Tree 12 := .split 7 0x4031327032a79143a37143717031 1 10 (128174959840615) box27686_22_gram1918 box27686_22_gram1921
private theorem box27686_22_gram1917_checked : box27686_22_gram1917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1916_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1917_run box27686_22_gram1917_left_eq box27686_22_gram1917_right_eq box27686_22_gram1918_checked box27686_22_gram1921_checked

private def box27686_22_gram1922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1916_right.bind (run row27686Orientation.signs 19 0x32a021a7a273a37232a0a27391435371327043a732a7a073a072607275a15471a37143717031))).map Grid.toRows)
private def box27686_22_gram1922_run0 : Option (Grid 12) := box27686_22_gram1922_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1922_run0_eq : (box27686_22_gram1916_right.bind (run row27686Orientation.signs 19 0x32a021a7a273a37232a0a27391435371327043a732a7a073a072607275a15471a37143717031)) = box27686_22_gram1922_run0 := by decide +kernel

private theorem box27686_22_gram1922_run : box27686_22_gram1916_right.bind (run row27686Orientation.signs 19 0x32a021a7a273a37232a0a27391435371327043a732a7a073a072607275a15471a37143717031) = box27686_22_gram1922_run0 :=
  box27686_22_gram1922_run0_eq

private def box27686_22_gram1922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1922_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1922_left : Option (Grid 12) := box27686_22_gram1922_leftRows.map Grid.ofRows
private theorem box27686_22_gram1922_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1922_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1922_left := by decide +kernel

private def box27686_22_gram1922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1922_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1922_right : Option (Grid 12) := box27686_22_gram1922_rightRows.map Grid.ofRows
private theorem box27686_22_gram1922_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1922_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1922_right := by decide +kernel

private def box27686_22_gram1923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1922_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b821a798b69675617582a3a3728671a271762198a0a94097402130321021a7617587a382738073a372a271a05170514051503176212130321021a761a550739753a653765363525371a2715271954121306320321021a787a3527387a175a154a150a1a471a371a2712130))).map Grid.toRows)
private def box27686_22_gram1923_run0 : Option (Grid 12) := box27686_22_gram1923_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1923_run0_eq : (box27686_22_gram1922_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b821a798b69675617582a3a3728671a271762198a0a94097402130321021a7617587a382738073a372a271a05170514051503176212130321021a761a550739753a653765363525371a2715271954121306320321021a787a3527387a175a154a150a1a471a371a2712130)) = box27686_22_gram1923_run0 := by decide +kernel

private def box27686_22_gram1923_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1923_run0.bind (run row27686Orientation.signs 26 0x81628132826186b996b821a798b69675617582a3a3728671a271762198a0a94097402130321021a7617587a382738073a372a271))).map Grid.toRows)
private def box27686_22_gram1923_run32 : Option (Grid 12) := box27686_22_gram1923_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1923_run32_eq : (box27686_22_gram1923_run0.bind (run row27686Orientation.signs 26 0x81628132826186b996b821a798b69675617582a3a3728671a271762198a0a94097402130321021a7617587a382738073a372a271)) = box27686_22_gram1923_run32 := by decide +kernel

private theorem box27686_22_gram1923_run : box27686_22_gram1922_left.bind (run row27686Orientation.signs 58 0x81628132826186b996b821a798b69675617582a3a3728671a271762198a0a94097402130321021a7617587a382738073a372a271a05170514051503176212130321021a761a550739753a653765363525371a2715271954121306320321021a787a3527387a175a154a150a1a471a371a2712130) = box27686_22_gram1923_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x81628132826186b996b821a798b69675617582a3a3728671a271762198a0a94097402130321021a7617587a382738073a372a271a05170514051503176212130321021a761a550739753a653765363525371a2715271954121306320321021a787a3527387a175a154a150a1a471a371a2712130 box27686_22_gram1923_run0_eq (box27686_22_gram1923_run32_eq)

def box27686_22_gram1923 : Tree 12 := .close 58 0x81628132826186b996b821a798b69675617582a3a3728671a271762198a0a94097402130321021a7617587a382738073a372a271a05170514051503176212130321021a761a550739753a653765363525371a2715271954121306320321021a787a3527387a175a154a150a1a471a371a2712130
private theorem box27686_22_gram1923_checked : box27686_22_gram1923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1922_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1923_run (by decide +kernel)

private def box27686_22_gram1924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1922_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_22_gram1924_run0 : Option (Grid 12) := box27686_22_gram1924_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1924_run0_eq : (box27686_22_gram1922_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_22_gram1924_run0 := by decide +kernel

private theorem box27686_22_gram1924_run : box27686_22_gram1922_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_22_gram1924_run0 :=
  box27686_22_gram1924_run0_eq

def box27686_22_gram1924 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_22_gram1924_checked : box27686_22_gram1924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1922_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1924_run (by decide +kernel)

def box27686_22_gram1922 : Tree 12 := .split 19 0x32a021a7a273a37232a0a27391435371327043a732a7a073a072607275a15471a37143717031 1 10 (128174959840615) box27686_22_gram1923 box27686_22_gram1924
private theorem box27686_22_gram1922_checked : box27686_22_gram1922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1916_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1922_run box27686_22_gram1922_left_eq box27686_22_gram1922_right_eq box27686_22_gram1923_checked box27686_22_gram1924_checked

def box27686_22_gram1916 : Tree 12 := .split 2 0x43a7a371 1 7 (-36904747009045) box27686_22_gram1917 box27686_22_gram1922
private theorem box27686_22_gram1916_checked : box27686_22_gram1916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1915_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1916_run box27686_22_gram1916_left_eq box27686_22_gram1916_right_eq box27686_22_gram1917_checked box27686_22_gram1922_checked

private def box27686_22_gram1925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1915_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031))).map Grid.toRows)
private def box27686_22_gram1925_run0 : Option (Grid 12) := box27686_22_gram1925_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1925_run0_eq : (box27686_22_gram1915_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031)) = box27686_22_gram1925_run0 := by decide +kernel

private theorem box27686_22_gram1925_run : box27686_22_gram1915_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031) = box27686_22_gram1925_run0 :=
  box27686_22_gram1925_run0_eq

private def box27686_22_gram1925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1925_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram1925_left : Option (Grid 12) := box27686_22_gram1925_leftRows.map Grid.ofRows
private theorem box27686_22_gram1925_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1925_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram1925_left := by decide +kernel

private def box27686_22_gram1925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1925_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram1925_right : Option (Grid 12) := box27686_22_gram1925_rightRows.map Grid.ofRows
private theorem box27686_22_gram1925_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1925_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram1925_right := by decide +kernel

private def box27686_22_gram1926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1925_left.bind (run row27686Orientation.signs 6 0x21309143327032a7a3717031))).map Grid.toRows)
private def box27686_22_gram1926_run0 : Option (Grid 12) := box27686_22_gram1926_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1926_run0_eq : (box27686_22_gram1925_left.bind (run row27686Orientation.signs 6 0x21309143327032a7a3717031)) = box27686_22_gram1926_run0 := by decide +kernel

private theorem box27686_22_gram1926_run : box27686_22_gram1925_left.bind (run row27686Orientation.signs 6 0x21309143327032a7a3717031) = box27686_22_gram1926_run0 :=
  box27686_22_gram1926_run0_eq

private def box27686_22_gram1926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1926_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1926_left : Option (Grid 12) := box27686_22_gram1926_leftRows.map Grid.ofRows
private theorem box27686_22_gram1926_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1926_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1926_left := by decide +kernel

private def box27686_22_gram1926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1926_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1926_right : Option (Grid 12) := box27686_22_gram1926_rightRows.map Grid.ofRows
private theorem box27686_22_gram1926_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1926_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1926_right := by decide +kernel

private def box27686_22_gram1927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1926_left.bind (run row27686Orientation.signs 13 0x602121a75471a271954184a721a787a375a154a1a471a371a271))).map Grid.toRows)
private def box27686_22_gram1927_run0 : Option (Grid 12) := box27686_22_gram1927_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1927_run0_eq : (box27686_22_gram1926_left.bind (run row27686Orientation.signs 13 0x602121a75471a271954184a721a787a375a154a1a471a371a271)) = box27686_22_gram1927_run0 := by decide +kernel

private theorem box27686_22_gram1927_run : box27686_22_gram1926_left.bind (run row27686Orientation.signs 13 0x602121a75471a271954184a721a787a375a154a1a471a371a271) = box27686_22_gram1927_run0 :=
  box27686_22_gram1927_run0_eq

private def box27686_22_gram1927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1927_run0 0 0 3 7 (107304197672051) false).map Grid.toRows)
private def box27686_22_gram1927_left : Option (Grid 12) := box27686_22_gram1927_leftRows.map Grid.ofRows
private theorem box27686_22_gram1927_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1927_run0 0 0 3 7 (107304197672051) false = box27686_22_gram1927_left := by decide +kernel

private def box27686_22_gram1927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1927_run0 0 0 3 7 (107304197672051) true).map Grid.toRows)
private def box27686_22_gram1927_right : Option (Grid 12) := box27686_22_gram1927_rightRows.map Grid.ofRows
private theorem box27686_22_gram1927_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1927_run0 0 0 3 7 (107304197672051) true = box27686_22_gram1927_right := by decide +kernel

private def box27686_22_gram1928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1927_left.bind (run row27686Orientation.signs 32 0x98b698a3a382967186718261762186b996b89675867561759571a2718621762198a0a9409740213021a761a5857382738073a65376539143635252a18571a271403132702130632043a732a787a35273a0739753a0726072a371537170313270))).map Grid.toRows)
private def box27686_22_gram1928_run0 : Option (Grid 12) := box27686_22_gram1928_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1928_run0_eq : (box27686_22_gram1927_left.bind (run row27686Orientation.signs 32 0x98b698a3a382967186718261762186b996b89675867561759571a2718621762198a0a9409740213021a761a5857382738073a65376539143635252a18571a271403132702130632043a732a787a35273a0739753a0726072a371537170313270)) = box27686_22_gram1928_run0 := by decide +kernel

private def box27686_22_gram1928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1928_run0.bind (run row27686Orientation.signs 16 0x98b698a3a382967186718261762186b996b89675867561759571a27186217621))).map Grid.toRows)
private def box27686_22_gram1928_run32 : Option (Grid 12) := box27686_22_gram1928_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1928_run32_eq : (box27686_22_gram1928_run0.bind (run row27686Orientation.signs 16 0x98b698a3a382967186718261762186b996b89675867561759571a27186217621)) = box27686_22_gram1928_run32 := by decide +kernel

private theorem box27686_22_gram1928_run : box27686_22_gram1927_left.bind (run row27686Orientation.signs 48 0x98b698a3a382967186718261762186b996b89675867561759571a2718621762198a0a9409740213021a761a5857382738073a65376539143635252a18571a271403132702130632043a732a787a35273a0739753a0726072a371537170313270) = box27686_22_gram1928_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b698a3a382967186718261762186b996b89675867561759571a2718621762198a0a9409740213021a761a5857382738073a65376539143635252a18571a271403132702130632043a732a787a35273a0739753a0726072a371537170313270 box27686_22_gram1928_run0_eq (box27686_22_gram1928_run32_eq)

def box27686_22_gram1928 : Tree 12 := .close 48 0x98b698a3a382967186718261762186b996b89675867561759571a2718621762198a0a9409740213021a761a5857382738073a65376539143635252a18571a271403132702130632043a732a787a35273a0739753a0726072a371537170313270
private theorem box27686_22_gram1928_checked : box27686_22_gram1928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1927_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1928_run (by decide +kernel)

private def box27686_22_gram1929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1927_right.bind (run row27686Orientation.signs 32 0x762176802130321086b996b821a798b696758675617598a387a386738073a3726352703252a19571a27176216021a940984097402130321021a7857376539143615252a18571a27152719541403184a02130632043a732a787a3a07380739753a0726072a37153717031))).map Grid.toRows)
private def box27686_22_gram1929_run0 : Option (Grid 12) := box27686_22_gram1929_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1929_run0_eq : (box27686_22_gram1927_right.bind (run row27686Orientation.signs 32 0x762176802130321086b996b821a798b696758675617598a387a386738073a3726352703252a19571a27176216021a940984097402130321021a7857376539143615252a18571a27152719541403184a02130632043a732a787a3a07380739753a0726072a37153717031)) = box27686_22_gram1929_run0 := by decide +kernel

private def box27686_22_gram1929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1929_run0.bind (run row27686Orientation.signs 21 0x762176802130321086b996b821a798b696758675617598a387a386738073a3726352703252a19571a271))).map Grid.toRows)
private def box27686_22_gram1929_run32 : Option (Grid 12) := box27686_22_gram1929_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1929_run32_eq : (box27686_22_gram1929_run0.bind (run row27686Orientation.signs 21 0x762176802130321086b996b821a798b696758675617598a387a386738073a3726352703252a19571a271)) = box27686_22_gram1929_run32 := by decide +kernel

private theorem box27686_22_gram1929_run : box27686_22_gram1927_right.bind (run row27686Orientation.signs 53 0x762176802130321086b996b821a798b696758675617598a387a386738073a3726352703252a19571a27176216021a940984097402130321021a7857376539143615252a18571a27152719541403184a02130632043a732a787a3a07380739753a0726072a37153717031) = box27686_22_gram1929_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x762176802130321086b996b821a798b696758675617598a387a386738073a3726352703252a19571a27176216021a940984097402130321021a7857376539143615252a18571a27152719541403184a02130632043a732a787a3a07380739753a0726072a37153717031 box27686_22_gram1929_run0_eq (box27686_22_gram1929_run32_eq)

def box27686_22_gram1929 : Tree 12 := .close 53 0x762176802130321086b996b821a798b696758675617598a387a386738073a3726352703252a19571a27176216021a940984097402130321021a7857376539143615252a18571a27152719541403184a02130632043a732a787a3a07380739753a0726072a37153717031
private theorem box27686_22_gram1929_checked : box27686_22_gram1929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1927_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1929_run (by decide +kernel)

def box27686_22_gram1927 : Tree 12 := .split 13 0x602121a75471a271954184a721a787a375a154a1a471a371a271 3 7 (107304197672051) box27686_22_gram1928 box27686_22_gram1929
private theorem box27686_22_gram1927_checked : box27686_22_gram1927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1926_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1927_run box27686_22_gram1927_left_eq box27686_22_gram1927_right_eq box27686_22_gram1928_checked box27686_22_gram1929_checked

private def box27686_22_gram1930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1926_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_22_gram1930_run0 : Option (Grid 12) := box27686_22_gram1930_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1930_run0_eq : (box27686_22_gram1926_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271)) = box27686_22_gram1930_run0 := by decide +kernel

private theorem box27686_22_gram1930_run : box27686_22_gram1926_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271) = box27686_22_gram1930_run0 :=
  box27686_22_gram1930_run0_eq

def box27686_22_gram1930 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a371a271
private theorem box27686_22_gram1930_checked : box27686_22_gram1930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1926_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1930_run (by decide +kernel)

def box27686_22_gram1926 : Tree 12 := .split 6 0x21309143327032a7a3717031 1 10 (128174959840615) box27686_22_gram1927 box27686_22_gram1930
private theorem box27686_22_gram1926_checked : box27686_22_gram1926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1925_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1926_run box27686_22_gram1926_left_eq box27686_22_gram1926_right_eq box27686_22_gram1927_checked box27686_22_gram1930_checked

private def box27686_22_gram1931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1925_right.bind (run row27686Orientation.signs 14 0x321021a7a273a3722130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_22_gram1931_run0 : Option (Grid 12) := box27686_22_gram1931_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1931_run0_eq : (box27686_22_gram1925_right.bind (run row27686Orientation.signs 14 0x321021a7a273a3722130321021a7a2712130321032a721a7a371a271)) = box27686_22_gram1931_run0 := by decide +kernel

private theorem box27686_22_gram1931_run : box27686_22_gram1925_right.bind (run row27686Orientation.signs 14 0x321021a7a273a3722130321021a7a2712130321032a721a7a371a271) = box27686_22_gram1931_run0 :=
  box27686_22_gram1931_run0_eq

def box27686_22_gram1931 : Tree 12 := .close 14 0x321021a7a273a3722130321021a7a2712130321032a721a7a371a271
private theorem box27686_22_gram1931_checked : box27686_22_gram1931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1925_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1931_run (by decide +kernel)

def box27686_22_gram1925 : Tree 12 := .split 6 0x2130327032a7a273a3717031 1 7 (-36904747009045) box27686_22_gram1926 box27686_22_gram1931
private theorem box27686_22_gram1925_checked : box27686_22_gram1925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1915_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1925_run box27686_22_gram1925_left_eq box27686_22_gram1925_right_eq box27686_22_gram1926_checked box27686_22_gram1931_checked

def box27686_22_gram1915 : Tree 12 := .split 1 0xa471 3 7 (101378774236981) box27686_22_gram1916 box27686_22_gram1925
private theorem box27686_22_gram1915_checked : box27686_22_gram1915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1914_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1915_run box27686_22_gram1915_left_eq box27686_22_gram1915_right_eq box27686_22_gram1916_checked box27686_22_gram1925_checked

private def box27686_22_gram1932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1914_right.bind (run row27686Orientation.signs 11 0x70a2a271a05150312130534132a7a273504354a1a371))).map Grid.toRows)
private def box27686_22_gram1932_run0 : Option (Grid 12) := box27686_22_gram1932_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1932_run0_eq : (box27686_22_gram1914_right.bind (run row27686Orientation.signs 11 0x70a2a271a05150312130534132a7a273504354a1a371)) = box27686_22_gram1932_run0 := by decide +kernel

private theorem box27686_22_gram1932_run : box27686_22_gram1914_right.bind (run row27686Orientation.signs 11 0x70a2a271a05150312130534132a7a273504354a1a371) = box27686_22_gram1932_run0 :=
  box27686_22_gram1932_run0_eq

private def box27686_22_gram1932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1932_run0 0 0 3 7 (101378774236981) false).map Grid.toRows)
private def box27686_22_gram1932_left : Option (Grid 12) := box27686_22_gram1932_leftRows.map Grid.ofRows
private theorem box27686_22_gram1932_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1932_run0 0 0 3 7 (101378774236981) false = box27686_22_gram1932_left := by decide +kernel

private def box27686_22_gram1932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1932_run0 0 0 3 7 (101378774236981) true).map Grid.toRows)
private def box27686_22_gram1932_right : Option (Grid 12) := box27686_22_gram1932_rightRows.map Grid.ofRows
private theorem box27686_22_gram1932_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1932_run0 0 0 3 7 (101378774236981) true = box27686_22_gram1932_right := by decide +kernel

private def box27686_22_gram1933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1932_left.bind (run row27686Orientation.signs 15 0x321032a721a7a273a372a3212130321021a7a2733271213032a7a3713271))).map Grid.toRows)
private def box27686_22_gram1933_run0 : Option (Grid 12) := box27686_22_gram1933_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1933_run0_eq : (box27686_22_gram1932_left.bind (run row27686Orientation.signs 15 0x321032a721a7a273a372a3212130321021a7a2733271213032a7a3713271)) = box27686_22_gram1933_run0 := by decide +kernel

private theorem box27686_22_gram1933_run : box27686_22_gram1932_left.bind (run row27686Orientation.signs 15 0x321032a721a7a273a372a3212130321021a7a2733271213032a7a3713271) = box27686_22_gram1933_run0 :=
  box27686_22_gram1933_run0_eq

def box27686_22_gram1933 : Tree 12 := .close 15 0x321032a721a7a273a372a3212130321021a7a2733271213032a7a3713271
private theorem box27686_22_gram1933_checked : box27686_22_gram1933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1932_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1933_run (by decide +kernel)

private def box27686_22_gram1934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1932_right.bind (run row27686Orientation.signs 10 0x321021a7a273a372a2713271213032a7a3713270))).map Grid.toRows)
private def box27686_22_gram1934_run0 : Option (Grid 12) := box27686_22_gram1934_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1934_run0_eq : (box27686_22_gram1932_right.bind (run row27686Orientation.signs 10 0x321021a7a273a372a2713271213032a7a3713270)) = box27686_22_gram1934_run0 := by decide +kernel

private theorem box27686_22_gram1934_run : box27686_22_gram1932_right.bind (run row27686Orientation.signs 10 0x321021a7a273a372a2713271213032a7a3713270) = box27686_22_gram1934_run0 :=
  box27686_22_gram1934_run0_eq

def box27686_22_gram1934 : Tree 12 := .close 10 0x321021a7a273a372a2713271213032a7a3713270
private theorem box27686_22_gram1934_checked : box27686_22_gram1934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1932_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1934_run (by decide +kernel)

def box27686_22_gram1932 : Tree 12 := .split 11 0x70a2a271a05150312130534132a7a273504354a1a371 3 7 (101378774236981) box27686_22_gram1933 box27686_22_gram1934
private theorem box27686_22_gram1932_checked : box27686_22_gram1932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1914_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1932_run box27686_22_gram1932_left_eq box27686_22_gram1932_right_eq box27686_22_gram1933_checked box27686_22_gram1934_checked

def box27686_22_gram1914 : Tree 12 := .split 3 0x327043717031 1 10 (139583736444561) box27686_22_gram1915 box27686_22_gram1932
theorem box27686_22_gram1914_checked : box27686_22_gram1914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1874_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1914_run box27686_22_gram1914_left_eq box27686_22_gram1914_right_eq box27686_22_gram1915_checked box27686_22_gram1932_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
