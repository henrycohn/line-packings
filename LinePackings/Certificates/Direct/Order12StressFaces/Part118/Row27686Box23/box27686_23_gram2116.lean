module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_23_gram2116_run : box27686_23_gram2048_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram2048_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram2048_right

private def box27686_23_gram2116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2048_right 0 0 1 7 (-81991264393301) false).map Grid.toRows)
private def box27686_23_gram2116_left : Option (Grid 12) := box27686_23_gram2116_leftRows.map Grid.ofRows
private theorem box27686_23_gram2116_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2048_right 0 0 1 7 (-81991264393301) false = box27686_23_gram2116_left := by decide +kernel

private def box27686_23_gram2116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2048_right 0 0 1 7 (-81991264393301) true).map Grid.toRows)
private def box27686_23_gram2116_right : Option (Grid 12) := box27686_23_gram2116_rightRows.map Grid.ofRows
private theorem box27686_23_gram2116_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2048_right 0 0 1 7 (-81991264393301) true = box27686_23_gram2116_right := by decide +kernel

private def box27686_23_gram2117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2116_left.bind (run row27686Orientation.signs 3 0x71a571327531))).map Grid.toRows)
private def box27686_23_gram2117_run0 : Option (Grid 12) := box27686_23_gram2117_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2117_run0_eq : (box27686_23_gram2116_left.bind (run row27686Orientation.signs 3 0x71a571327531)) = box27686_23_gram2117_run0 := by decide +kernel

private theorem box27686_23_gram2117_run : box27686_23_gram2116_left.bind (run row27686Orientation.signs 3 0x71a571327531) = box27686_23_gram2117_run0 :=
  box27686_23_gram2117_run0_eq

def box27686_23_gram2117 : Tree 12 := .close 3 0x71a571327531
private theorem box27686_23_gram2117_checked : box27686_23_gram2117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2116_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2117_run (by decide +kernel)

private theorem box27686_23_gram2118_run : box27686_23_gram2116_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram2116_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram2116_right

private def box27686_23_gram2118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2116_right 0 0 3 7 (160876408654127) false).map Grid.toRows)
private def box27686_23_gram2118_left : Option (Grid 12) := box27686_23_gram2118_leftRows.map Grid.ofRows
private theorem box27686_23_gram2118_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2116_right 0 0 3 7 (160876408654127) false = box27686_23_gram2118_left := by decide +kernel

private def box27686_23_gram2118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2116_right 0 0 3 7 (160876408654127) true).map Grid.toRows)
private def box27686_23_gram2118_right : Option (Grid 12) := box27686_23_gram2118_rightRows.map Grid.ofRows
private theorem box27686_23_gram2118_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2116_right 0 0 3 7 (160876408654127) true = box27686_23_gram2118_right := by decide +kernel

private theorem box27686_23_gram2119_run : box27686_23_gram2118_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram2118_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram2118_left

private def box27686_23_gram2119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2118_left 0 0 1 10 (162676291391895) false).map Grid.toRows)
private def box27686_23_gram2119_left : Option (Grid 12) := box27686_23_gram2119_leftRows.map Grid.ofRows
private theorem box27686_23_gram2119_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2118_left 0 0 1 10 (162676291391895) false = box27686_23_gram2119_left := by decide +kernel

private def box27686_23_gram2119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2118_left 0 0 1 10 (162676291391895) true).map Grid.toRows)
private def box27686_23_gram2119_right : Option (Grid 12) := box27686_23_gram2119_rightRows.map Grid.ofRows
private theorem box27686_23_gram2119_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2118_left 0 0 1 10 (162676291391895) true = box27686_23_gram2119_right := by decide +kernel

private theorem box27686_23_gram2120_run : box27686_23_gram2119_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram2119_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram2119_left

private def box27686_23_gram2120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2119_left 0 0 1 7 (-54016543947882) false).map Grid.toRows)
private def box27686_23_gram2120_left : Option (Grid 12) := box27686_23_gram2120_leftRows.map Grid.ofRows
private theorem box27686_23_gram2120_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2119_left 0 0 1 7 (-54016543947882) false = box27686_23_gram2120_left := by decide +kernel

private def box27686_23_gram2120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2119_left 0 0 1 7 (-54016543947882) true).map Grid.toRows)
private def box27686_23_gram2120_right : Option (Grid 12) := box27686_23_gram2120_rightRows.map Grid.ofRows
private theorem box27686_23_gram2120_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2119_left 0 0 1 7 (-54016543947882) true = box27686_23_gram2120_right := by decide +kernel

private def box27686_23_gram2121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2120_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531))).map Grid.toRows)
private def box27686_23_gram2121_run0 : Option (Grid 12) := box27686_23_gram2121_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2121_run0_eq : (box27686_23_gram2120_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531)) = box27686_23_gram2121_run0 := by decide +kernel

private theorem box27686_23_gram2121_run : box27686_23_gram2120_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531) = box27686_23_gram2121_run0 :=
  box27686_23_gram2121_run0_eq

def box27686_23_gram2121 : Tree 12 := .close 5 0xa751753171a575a17531
private theorem box27686_23_gram2121_checked : box27686_23_gram2121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2120_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2121_run (by decide +kernel)

private def box27686_23_gram2122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2120_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_23_gram2122_run0 : Option (Grid 12) := box27686_23_gram2122_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2122_run0_eq : (box27686_23_gram2120_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_23_gram2122_run0 := by decide +kernel

private theorem box27686_23_gram2122_run : box27686_23_gram2120_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_23_gram2122_run0 :=
  box27686_23_gram2122_run0_eq

private def box27686_23_gram2122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2122_run0 0 0 3 7 (137204055970337) false).map Grid.toRows)
private def box27686_23_gram2122_left : Option (Grid 12) := box27686_23_gram2122_leftRows.map Grid.ofRows
private theorem box27686_23_gram2122_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2122_run0 0 0 3 7 (137204055970337) false = box27686_23_gram2122_left := by decide +kernel

private def box27686_23_gram2122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2122_run0 0 0 3 7 (137204055970337) true).map Grid.toRows)
private def box27686_23_gram2122_right : Option (Grid 12) := box27686_23_gram2122_rightRows.map Grid.ofRows
private theorem box27686_23_gram2122_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2122_run0 0 0 3 7 (137204055970337) true = box27686_23_gram2122_right := by decide +kernel

private def box27686_23_gram2123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2122_left.bind (run row27686Orientation.signs 9 0x32102130321021303210213032a7a273a371))).map Grid.toRows)
private def box27686_23_gram2123_run0 : Option (Grid 12) := box27686_23_gram2123_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2123_run0_eq : (box27686_23_gram2122_left.bind (run row27686Orientation.signs 9 0x32102130321021303210213032a7a273a371)) = box27686_23_gram2123_run0 := by decide +kernel

private theorem box27686_23_gram2123_run : box27686_23_gram2122_left.bind (run row27686Orientation.signs 9 0x32102130321021303210213032a7a273a371) = box27686_23_gram2123_run0 :=
  box27686_23_gram2123_run0_eq

private def box27686_23_gram2123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2123_run0 0 0 1 10 (139903880076989) false).map Grid.toRows)
private def box27686_23_gram2123_left : Option (Grid 12) := box27686_23_gram2123_leftRows.map Grid.ofRows
private theorem box27686_23_gram2123_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2123_run0 0 0 1 10 (139903880076989) false = box27686_23_gram2123_left := by decide +kernel

private def box27686_23_gram2123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2123_run0 0 0 1 10 (139903880076989) true).map Grid.toRows)
private def box27686_23_gram2123_right : Option (Grid 12) := box27686_23_gram2123_rightRows.map Grid.ofRows
private theorem box27686_23_gram2123_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2123_run0 0 0 1 10 (139903880076989) true = box27686_23_gram2123_right := by decide +kernel

private theorem box27686_23_gram2124_run : box27686_23_gram2123_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram2123_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram2123_left

private def box27686_23_gram2124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2123_left 0 0 1 7 (-40029183725172) false).map Grid.toRows)
private def box27686_23_gram2124_left : Option (Grid 12) := box27686_23_gram2124_leftRows.map Grid.ofRows
private theorem box27686_23_gram2124_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2123_left 0 0 1 7 (-40029183725172) false = box27686_23_gram2124_left := by decide +kernel

private def box27686_23_gram2124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2123_left 0 0 1 7 (-40029183725172) true).map Grid.toRows)
private def box27686_23_gram2124_right : Option (Grid 12) := box27686_23_gram2124_rightRows.map Grid.ofRows
private theorem box27686_23_gram2124_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2123_left 0 0 1 7 (-40029183725172) true = box27686_23_gram2124_right := by decide +kernel

private def box27686_23_gram2125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2124_left.bind (run row27686Orientation.signs 2 0x504375a1))).map Grid.toRows)
private def box27686_23_gram2125_run0 : Option (Grid 12) := box27686_23_gram2125_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2125_run0_eq : (box27686_23_gram2124_left.bind (run row27686Orientation.signs 2 0x504375a1)) = box27686_23_gram2125_run0 := by decide +kernel

private theorem box27686_23_gram2125_run : box27686_23_gram2124_left.bind (run row27686Orientation.signs 2 0x504375a1) = box27686_23_gram2125_run0 :=
  box27686_23_gram2125_run0_eq

private def box27686_23_gram2125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2125_run0 0 0 3 7 (125367879628442) false).map Grid.toRows)
private def box27686_23_gram2125_left : Option (Grid 12) := box27686_23_gram2125_leftRows.map Grid.ofRows
private theorem box27686_23_gram2125_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2125_run0 0 0 3 7 (125367879628442) false = box27686_23_gram2125_left := by decide +kernel

private def box27686_23_gram2125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2125_run0 0 0 3 7 (125367879628442) true).map Grid.toRows)
private def box27686_23_gram2125_right : Option (Grid 12) := box27686_23_gram2125_rightRows.map Grid.ofRows
private theorem box27686_23_gram2125_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2125_run0 0 0 3 7 (125367879628442) true = box27686_23_gram2125_right := by decide +kernel

private def box27686_23_gram2126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2125_left.bind (run row27686Orientation.signs 11 0x213032102130321050318230213032a7a37153717031))).map Grid.toRows)
private def box27686_23_gram2126_run0 : Option (Grid 12) := box27686_23_gram2126_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2126_run0_eq : (box27686_23_gram2125_left.bind (run row27686Orientation.signs 11 0x213032102130321050318230213032a7a37153717031)) = box27686_23_gram2126_run0 := by decide +kernel

private theorem box27686_23_gram2126_run : box27686_23_gram2125_left.bind (run row27686Orientation.signs 11 0x213032102130321050318230213032a7a37153717031) = box27686_23_gram2126_run0 :=
  box27686_23_gram2126_run0_eq

private def box27686_23_gram2126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2126_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram2126_left : Option (Grid 12) := box27686_23_gram2126_leftRows.map Grid.ofRows
private theorem box27686_23_gram2126_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2126_run0 0 0 1 10 (128517674419536) false = box27686_23_gram2126_left := by decide +kernel

private def box27686_23_gram2126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2126_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram2126_right : Option (Grid 12) := box27686_23_gram2126_rightRows.map Grid.ofRows
private theorem box27686_23_gram2126_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2126_run0 0 0 1 10 (128517674419536) true = box27686_23_gram2126_right := by decide +kernel

private def box27686_23_gram2127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2126_left.bind (run row27686Orientation.signs 32 0x862182a086b996b898b661a58193807387a281a2a671967182618621762186b996b898b661a5a671967182618621762198a082a0a940213061759753a271a05140519541503176213270213061a58073914376a25471537170515431a62132a043a787a3615275a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_23_gram2127_run0 : Option (Grid 12) := box27686_23_gram2127_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2127_run0_eq : (box27686_23_gram2126_left.bind (run row27686Orientation.signs 32 0x862182a086b996b898b661a58193807387a281a2a671967182618621762186b996b898b661a5a671967182618621762198a082a0a940213061759753a271a05140519541503176213270213061a58073914376a25471537170515431a62132a043a787a3615275a152a1a471a371a271a051)) = box27686_23_gram2127_run0 := by decide +kernel

private def box27686_23_gram2127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2127_run0.bind (run row27686Orientation.signs 25 0x862182a086b996b898b661a58193807387a281a2a671967182618621762186b996b898b661a5a671967182618621762198a0))).map Grid.toRows)
private def box27686_23_gram2127_run32 : Option (Grid 12) := box27686_23_gram2127_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2127_run32_eq : (box27686_23_gram2127_run0.bind (run row27686Orientation.signs 25 0x862182a086b996b898b661a58193807387a281a2a671967182618621762186b996b898b661a5a671967182618621762198a0)) = box27686_23_gram2127_run32 := by decide +kernel

private theorem box27686_23_gram2127_run : box27686_23_gram2126_left.bind (run row27686Orientation.signs 57 0x862182a086b996b898b661a58193807387a281a2a671967182618621762186b996b898b661a5a671967182618621762198a082a0a940213061759753a271a05140519541503176213270213061a58073914376a25471537170515431a62132a043a787a3615275a152a1a471a371a271a051) = box27686_23_gram2127_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x862182a086b996b898b661a58193807387a281a2a671967182618621762186b996b898b661a5a671967182618621762198a082a0a940213061759753a271a05140519541503176213270213061a58073914376a25471537170515431a62132a043a787a3615275a152a1a471a371a271a051 box27686_23_gram2127_run0_eq (box27686_23_gram2127_run32_eq)

def box27686_23_gram2127 : Tree 12 := .close 57 0x862182a086b996b898b661a58193807387a281a2a671967182618621762186b996b898b661a5a671967182618621762198a082a0a940213061759753a271a05140519541503176213270213061a58073914376a25471537170515431a62132a043a787a3615275a152a1a471a371a271a051
private theorem box27686_23_gram2127_checked : box27686_23_gram2127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2126_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2127_run (by decide +kernel)

private def box27686_23_gram2128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2126_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_23_gram2128_run0 : Option (Grid 12) := box27686_23_gram2128_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2128_run0_eq : (box27686_23_gram2126_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271)) = box27686_23_gram2128_run0 := by decide +kernel

private theorem box27686_23_gram2128_run : box27686_23_gram2126_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271) = box27686_23_gram2128_run0 :=
  box27686_23_gram2128_run0_eq

def box27686_23_gram2128 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a371a271
private theorem box27686_23_gram2128_checked : box27686_23_gram2128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2126_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2128_run (by decide +kernel)

def box27686_23_gram2126 : Tree 12 := .split 11 0x213032102130321050318230213032a7a37153717031 1 10 (128517674419536) box27686_23_gram2127 box27686_23_gram2128
private theorem box27686_23_gram2126_checked : box27686_23_gram2126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2125_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2126_run box27686_23_gram2126_left_eq box27686_23_gram2126_right_eq box27686_23_gram2127_checked box27686_23_gram2128_checked

private def box27686_23_gram2129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2125_right.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_23_gram2129_run0 : Option (Grid 12) := box27686_23_gram2129_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2129_run0_eq : (box27686_23_gram2125_right.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_23_gram2129_run0 := by decide +kernel

private theorem box27686_23_gram2129_run : box27686_23_gram2125_right.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_23_gram2129_run0 :=
  box27686_23_gram2129_run0_eq

def box27686_23_gram2129 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_23_gram2129_checked : box27686_23_gram2129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2125_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2129_run (by decide +kernel)

def box27686_23_gram2125 : Tree 12 := .split 2 0x504375a1 3 7 (125367879628442) box27686_23_gram2126 box27686_23_gram2129
private theorem box27686_23_gram2125_checked : box27686_23_gram2125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2124_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2125_run box27686_23_gram2125_left_eq box27686_23_gram2125_right_eq box27686_23_gram2126_checked box27686_23_gram2129_checked

private def box27686_23_gram2130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2124_right.bind (run row27686Orientation.signs 12 0x312032a721a7a271a3212130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_23_gram2130_run0 : Option (Grid 12) := box27686_23_gram2130_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2130_run0_eq : (box27686_23_gram2124_right.bind (run row27686Orientation.signs 12 0x312032a721a7a271a3212130321021a7a271213032a7a371)) = box27686_23_gram2130_run0 := by decide +kernel

private theorem box27686_23_gram2130_run : box27686_23_gram2124_right.bind (run row27686Orientation.signs 12 0x312032a721a7a271a3212130321021a7a271213032a7a371) = box27686_23_gram2130_run0 :=
  box27686_23_gram2130_run0_eq

def box27686_23_gram2130 : Tree 12 := .close 12 0x312032a721a7a271a3212130321021a7a271213032a7a371
private theorem box27686_23_gram2130_checked : box27686_23_gram2130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2124_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2130_run (by decide +kernel)

def box27686_23_gram2124 : Tree 12 := .split 0 0x0 1 7 (-40029183725172) box27686_23_gram2125 box27686_23_gram2130
private theorem box27686_23_gram2124_checked : box27686_23_gram2124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2123_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2124_run box27686_23_gram2124_left_eq box27686_23_gram2124_right_eq box27686_23_gram2125_checked box27686_23_gram2130_checked

private def box27686_23_gram2131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2123_right.bind (run row27686Orientation.signs 32 0xa5415431a421432142302130321042a732a721a7a273a372a271a45140515431a321432142302130321042a732a7a271405154315031a3215321432142302130321042a732a7a2715271a3212130321032a7a271a3514031532150212130321032a75271a35143515341213032a775a154a1a471a351))).map Grid.toRows)
private def box27686_23_gram2131_run0 : Option (Grid 12) := box27686_23_gram2131_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2131_run0_eq : (box27686_23_gram2123_right.bind (run row27686Orientation.signs 32 0xa5415431a421432142302130321042a732a721a7a273a372a271a45140515431a321432142302130321042a732a7a271405154315031a3215321432142302130321042a732a7a2715271a3212130321032a7a271a3514031532150212130321032a75271a35143515341213032a775a154a1a471a351)) = box27686_23_gram2131_run0 := by decide +kernel

private def box27686_23_gram2131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2131_run0.bind (run row27686Orientation.signs 27 0xa5415431a421432142302130321042a732a721a7a273a372a271a45140515431a321432142302130321042a732a7a271405154315031))).map Grid.toRows)
private def box27686_23_gram2131_run32 : Option (Grid 12) := box27686_23_gram2131_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2131_run32_eq : (box27686_23_gram2131_run0.bind (run row27686Orientation.signs 27 0xa5415431a421432142302130321042a732a721a7a273a372a271a45140515431a321432142302130321042a732a7a271405154315031)) = box27686_23_gram2131_run32 := by decide +kernel

private theorem box27686_23_gram2131_run : box27686_23_gram2123_right.bind (run row27686Orientation.signs 59 0xa5415431a421432142302130321042a732a721a7a273a372a271a45140515431a321432142302130321042a732a7a271405154315031a3215321432142302130321042a732a7a2715271a3212130321032a7a271a3514031532150212130321032a75271a35143515341213032a775a154a1a471a351) = box27686_23_gram2131_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xa5415431a421432142302130321042a732a721a7a273a372a271a45140515431a321432142302130321042a732a7a271405154315031a3215321432142302130321042a732a7a2715271a3212130321032a7a271a3514031532150212130321032a75271a35143515341213032a775a154a1a471a351 box27686_23_gram2131_run0_eq (box27686_23_gram2131_run32_eq)

def box27686_23_gram2131 : Tree 12 := .close 59 0xa5415431a421432142302130321042a732a721a7a273a372a271a45140515431a321432142302130321042a732a7a271405154315031a3215321432142302130321042a732a7a2715271a3212130321032a7a271a3514031532150212130321032a75271a35143515341213032a775a154a1a471a351
private theorem box27686_23_gram2131_checked : box27686_23_gram2131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2123_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2131_run (by decide +kernel)

def box27686_23_gram2123 : Tree 12 := .split 9 0x32102130321021303210213032a7a273a371 1 10 (139903880076989) box27686_23_gram2124 box27686_23_gram2131
private theorem box27686_23_gram2123_checked : box27686_23_gram2123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2122_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2123_run box27686_23_gram2123_left_eq box27686_23_gram2123_right_eq box27686_23_gram2124_checked box27686_23_gram2131_checked

private def box27686_23_gram2132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2122_right.bind (run row27686Orientation.signs 27 0xa072a032a271a25152312130321032a7a073a3212130321032a7a372a271a32121303210a2712130321032a77093a2732173a3713271))).map Grid.toRows)
private def box27686_23_gram2132_run0 : Option (Grid 12) := box27686_23_gram2132_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2132_run0_eq : (box27686_23_gram2122_right.bind (run row27686Orientation.signs 27 0xa072a032a271a25152312130321032a7a073a3212130321032a7a372a271a32121303210a2712130321032a77093a2732173a3713271)) = box27686_23_gram2132_run0 := by decide +kernel

private theorem box27686_23_gram2132_run : box27686_23_gram2122_right.bind (run row27686Orientation.signs 27 0xa072a032a271a25152312130321032a7a073a3212130321032a7a372a271a32121303210a2712130321032a77093a2732173a3713271) = box27686_23_gram2132_run0 :=
  box27686_23_gram2132_run0_eq

def box27686_23_gram2132 : Tree 12 := .close 27 0xa072a032a271a25152312130321032a7a073a3212130321032a7a372a271a32121303210a2712130321032a77093a2732173a3713271
private theorem box27686_23_gram2132_checked : box27686_23_gram2132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2122_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2132_run (by decide +kernel)

def box27686_23_gram2122 : Tree 12 := .split 1 0x4371 3 7 (137204055970337) box27686_23_gram2123 box27686_23_gram2132
private theorem box27686_23_gram2122_checked : box27686_23_gram2122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2120_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2122_run box27686_23_gram2122_left_eq box27686_23_gram2122_right_eq box27686_23_gram2123_checked box27686_23_gram2132_checked

def box27686_23_gram2120 : Tree 12 := .split 0 0x0 1 7 (-54016543947882) box27686_23_gram2121 box27686_23_gram2122
private theorem box27686_23_gram2120_checked : box27686_23_gram2120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2119_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2120_run box27686_23_gram2120_left_eq box27686_23_gram2120_right_eq box27686_23_gram2121_checked box27686_23_gram2122_checked

private def box27686_23_gram2133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2119_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_23_gram2133_run0 : Option (Grid 12) := box27686_23_gram2133_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2133_run0_eq : (box27686_23_gram2119_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_23_gram2133_run0 := by decide +kernel

private theorem box27686_23_gram2133_run : box27686_23_gram2119_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_23_gram2133_run0 :=
  box27686_23_gram2133_run0_eq

def box27686_23_gram2133 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_23_gram2133_checked : box27686_23_gram2133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2119_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2133_run (by decide +kernel)

def box27686_23_gram2119 : Tree 12 := .split 0 0x0 1 10 (162676291391895) box27686_23_gram2120 box27686_23_gram2133
private theorem box27686_23_gram2119_checked : box27686_23_gram2119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2118_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2119_run box27686_23_gram2119_left_eq box27686_23_gram2119_right_eq box27686_23_gram2120_checked box27686_23_gram2133_checked

private def box27686_23_gram2134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2118_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_23_gram2134_run0 : Option (Grid 12) := box27686_23_gram2134_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2134_run0_eq : (box27686_23_gram2118_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_23_gram2134_run0 := by decide +kernel

private theorem box27686_23_gram2134_run : box27686_23_gram2118_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_23_gram2134_run0 :=
  box27686_23_gram2134_run0_eq

def box27686_23_gram2134 : Tree 12 := .close 1 0x7043
private theorem box27686_23_gram2134_checked : box27686_23_gram2134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2118_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2134_run (by decide +kernel)

def box27686_23_gram2118 : Tree 12 := .split 0 0x0 3 7 (160876408654127) box27686_23_gram2119 box27686_23_gram2134
private theorem box27686_23_gram2118_checked : box27686_23_gram2118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2116_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2118_run box27686_23_gram2118_left_eq box27686_23_gram2118_right_eq box27686_23_gram2119_checked box27686_23_gram2134_checked

def box27686_23_gram2116 : Tree 12 := .split 0 0x0 1 7 (-81991264393301) box27686_23_gram2117 box27686_23_gram2118
theorem box27686_23_gram2116_checked : box27686_23_gram2116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2048_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2116_run box27686_23_gram2116_left_eq box27686_23_gram2116_right_eq box27686_23_gram2117_checked box27686_23_gram2118_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
