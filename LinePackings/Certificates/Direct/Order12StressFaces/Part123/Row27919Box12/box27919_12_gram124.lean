module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds

/-! # Gram checks for row 27919 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram123_left.bind (run row27919Orientation.signs 7 0x9875437597838573985397535371))).map Grid.toRows)
private def box27919_12_gram124_run0 : Option (Grid 12) := box27919_12_gram124_run0Rows.map Grid.ofRows
private theorem box27919_12_gram124_run0_eq : (box27919_12_gram123_left.bind (run row27919Orientation.signs 7 0x9875437597838573985397535371)) = box27919_12_gram124_run0 := by decide +kernel

private theorem box27919_12_gram124_run : box27919_12_gram123_left.bind (run row27919Orientation.signs 7 0x9875437597838573985397535371) = box27919_12_gram124_run0 :=
  box27919_12_gram124_run0_eq

private def box27919_12_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram124_run0 0 0 1 7 (-81929460027095) false).map Grid.toRows)
private def box27919_12_gram124_left : Option (Grid 12) := box27919_12_gram124_leftRows.map Grid.ofRows
private theorem box27919_12_gram124_left_eq : splitChild? row27919Orientation.signs box27919_12_gram124_run0 0 0 1 7 (-81929460027095) false = box27919_12_gram124_left := by decide +kernel

private def box27919_12_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram124_run0 0 0 1 7 (-81929460027095) true).map Grid.toRows)
private def box27919_12_gram124_right : Option (Grid 12) := box27919_12_gram124_rightRows.map Grid.ofRows
private theorem box27919_12_gram124_right_eq : splitChild? row27919Orientation.signs box27919_12_gram124_run0 0 0 1 7 (-81929460027095) true = box27919_12_gram124_right := by decide +kernel

private def box27919_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram124_left.bind (run row27919Orientation.signs 8 0x42313270213043718271327170313210))).map Grid.toRows)
private def box27919_12_gram125_run0 : Option (Grid 12) := box27919_12_gram125_run0Rows.map Grid.ofRows
private theorem box27919_12_gram125_run0_eq : (box27919_12_gram124_left.bind (run row27919Orientation.signs 8 0x42313270213043718271327170313210)) = box27919_12_gram125_run0 := by decide +kernel

private theorem box27919_12_gram125_run : box27919_12_gram124_left.bind (run row27919Orientation.signs 8 0x42313270213043718271327170313210) = box27919_12_gram125_run0 :=
  box27919_12_gram125_run0_eq

private def box27919_12_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram125_run0 0 0 3 7 (77450452920549) false).map Grid.toRows)
private def box27919_12_gram125_left : Option (Grid 12) := box27919_12_gram125_leftRows.map Grid.ofRows
private theorem box27919_12_gram125_left_eq : splitChild? row27919Orientation.signs box27919_12_gram125_run0 0 0 3 7 (77450452920549) false = box27919_12_gram125_left := by decide +kernel

private def box27919_12_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram125_run0 0 0 3 7 (77450452920549) true).map Grid.toRows)
private def box27919_12_gram125_right : Option (Grid 12) := box27919_12_gram125_rightRows.map Grid.ofRows
private theorem box27919_12_gram125_right_eq : splitChild? row27919Orientation.signs box27919_12_gram125_run0 0 0 3 7 (77450452920549) true = box27919_12_gram125_right := by decide +kernel

private def box27919_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram125_left.bind (run row27919Orientation.signs 2 0x97838273))).map Grid.toRows)
private def box27919_12_gram126_run0 : Option (Grid 12) := box27919_12_gram126_run0Rows.map Grid.ofRows
private theorem box27919_12_gram126_run0_eq : (box27919_12_gram125_left.bind (run row27919Orientation.signs 2 0x97838273)) = box27919_12_gram126_run0 := by decide +kernel

private theorem box27919_12_gram126_run : box27919_12_gram125_left.bind (run row27919Orientation.signs 2 0x97838273) = box27919_12_gram126_run0 :=
  box27919_12_gram126_run0_eq

private def box27919_12_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram126_run0 0 0 1 7 (-87463589881359) false).map Grid.toRows)
private def box27919_12_gram126_left : Option (Grid 12) := box27919_12_gram126_leftRows.map Grid.ofRows
private theorem box27919_12_gram126_left_eq : splitChild? row27919Orientation.signs box27919_12_gram126_run0 0 0 1 7 (-87463589881359) false = box27919_12_gram126_left := by decide +kernel

private def box27919_12_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram126_run0 0 0 1 7 (-87463589881359) true).map Grid.toRows)
private def box27919_12_gram126_right : Option (Grid 12) := box27919_12_gram126_rightRows.map Grid.ofRows
private theorem box27919_12_gram126_right_eq : splitChild? row27919Orientation.signs box27919_12_gram126_run0 0 0 1 7 (-87463589881359) true = box27919_12_gram126_right := by decide +kernel

private def box27919_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram126_left.bind (run row27919Orientation.signs 32 0xa7323271a721a7902130972092a532a5a395a295a095a174a793a593a543a062a352a281608161a8a395a174a593a543a352a842a891a791a391a840a295a095a574a174a06261526052a791a2914271a0412130a8b9528750876184a1749873857382739253a7918471534140313270a1945273917381739073807397539453547153714371827132717031))).map Grid.toRows)
private def box27919_12_gram127_run0 : Option (Grid 12) := box27919_12_gram127_run0Rows.map Grid.ofRows
private theorem box27919_12_gram127_run0_eq : (box27919_12_gram126_left.bind (run row27919Orientation.signs 32 0xa7323271a721a7902130972092a532a5a395a295a095a174a793a593a543a062a352a281608161a8a395a174a593a543a352a842a891a791a391a840a295a095a574a174a06261526052a791a2914271a0412130a8b9528750876184a1749873857382739253a7918471534140313270a1945273917381739073807397539453547153714371827132717031)) = box27919_12_gram127_run0 := by decide +kernel

private def box27919_12_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram127_run0.bind (run row27919Orientation.signs 32 0xa7323271a721a7902130972092a532a5a395a295a095a174a793a593a543a062a352a281608161a8a395a174a593a543a352a842a891a791a391a840a295a095a574a174a06261526052a791))).map Grid.toRows)
private def box27919_12_gram127_run32 : Option (Grid 12) := box27919_12_gram127_run32Rows.map Grid.ofRows
private theorem box27919_12_gram127_run32_eq : (box27919_12_gram127_run0.bind (run row27919Orientation.signs 32 0xa7323271a721a7902130972092a532a5a395a295a095a174a793a593a543a062a352a281608161a8a395a174a593a543a352a842a891a791a391a840a295a095a574a174a06261526052a791)) = box27919_12_gram127_run32 := by decide +kernel

private def box27919_12_gram127_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram127_run32.bind (run row27919Orientation.signs 6 0xa7323271a721a79021309720))).map Grid.toRows)
private def box27919_12_gram127_run64 : Option (Grid 12) := box27919_12_gram127_run64Rows.map Grid.ofRows
private theorem box27919_12_gram127_run64_eq : (box27919_12_gram127_run32.bind (run row27919Orientation.signs 6 0xa7323271a721a79021309720)) = box27919_12_gram127_run64 := by decide +kernel

private theorem box27919_12_gram127_run : box27919_12_gram126_left.bind (run row27919Orientation.signs 70 0xa7323271a721a7902130972092a532a5a395a295a095a174a793a593a543a062a352a281608161a8a395a174a593a543a352a842a891a791a391a840a295a095a574a174a06261526052a791a2914271a0412130a8b9528750876184a1749873857382739253a7918471534140313270a1945273917381739073807397539453547153714371827132717031) = box27919_12_gram127_run64 :=
  run_from_eq row27919Orientation.signs 32 38 0xa7323271a721a7902130972092a532a5a395a295a095a174a793a593a543a062a352a281608161a8a395a174a593a543a352a842a891a791a391a840a295a095a574a174a06261526052a791a2914271a0412130a8b9528750876184a1749873857382739253a7918471534140313270a1945273917381739073807397539453547153714371827132717031 box27919_12_gram127_run0_eq (run_from_eq row27919Orientation.signs 32 6 0xa7323271a721a7902130972092a532a5a395a295a095a174a793a593a543a062a352a281608161a8a395a174a593a543a352a842a891a791a391a840a295a095a574a174a06261526052a791 box27919_12_gram127_run32_eq (box27919_12_gram127_run64_eq))

def box27919_12_gram127 : Tree 12 := .close 70 0xa7323271a721a7902130972092a532a5a395a295a095a174a793a593a543a062a352a281608161a8a395a174a593a543a352a842a891a791a391a840a295a095a574a174a06261526052a791a2914271a0412130a8b9528750876184a1749873857382739253a7918471534140313270a1945273917381739073807397539453547153714371827132717031
private theorem box27919_12_gram127_checked : box27919_12_gram127.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram126_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram127_run (by decide +kernel)

private def box27919_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram126_right.bind (run row27919Orientation.signs 32 0xa174a754a593a192a3529132a2818271a821a721213092a532a5a395a174a893a793a593a753a253a543a352a395a295a574a593a352a791a391a2912130a574a274a1749273a79142712180827032705287a19485739173817380739753945392535471537143717031))).map Grid.toRows)
private def box27919_12_gram128_run0 : Option (Grid 12) := box27919_12_gram128_run0Rows.map Grid.ofRows
private theorem box27919_12_gram128_run0_eq : (box27919_12_gram126_right.bind (run row27919Orientation.signs 32 0xa174a754a593a192a3529132a2818271a821a721213092a532a5a395a174a893a793a593a753a253a543a352a395a295a574a593a352a791a391a2912130a574a274a1749273a79142712180827032705287a19485739173817380739753945392535471537143717031)) = box27919_12_gram128_run0 := by decide +kernel

private def box27919_12_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram128_run0.bind (run row27919Orientation.signs 21 0xa174a754a593a192a3529132a2818271a821a721213092a532a5a395a174a893a793a593a753a253a543))).map Grid.toRows)
private def box27919_12_gram128_run32 : Option (Grid 12) := box27919_12_gram128_run32Rows.map Grid.ofRows
private theorem box27919_12_gram128_run32_eq : (box27919_12_gram128_run0.bind (run row27919Orientation.signs 21 0xa174a754a593a192a3529132a2818271a821a721213092a532a5a395a174a893a793a593a753a253a543)) = box27919_12_gram128_run32 := by decide +kernel

private theorem box27919_12_gram128_run : box27919_12_gram126_right.bind (run row27919Orientation.signs 53 0xa174a754a593a192a3529132a2818271a821a721213092a532a5a395a174a893a793a593a753a253a543a352a395a295a574a593a352a791a391a2912130a574a274a1749273a79142712180827032705287a19485739173817380739753945392535471537143717031) = box27919_12_gram128_run32 :=
  run_from_eq row27919Orientation.signs 32 21 0xa174a754a593a192a3529132a2818271a821a721213092a532a5a395a174a893a793a593a753a253a543a352a395a295a574a593a352a791a391a2912130a574a274a1749273a79142712180827032705287a19485739173817380739753945392535471537143717031 box27919_12_gram128_run0_eq (box27919_12_gram128_run32_eq)

def box27919_12_gram128 : Tree 12 := .close 53 0xa174a754a593a192a3529132a2818271a821a721213092a532a5a395a174a893a793a593a753a253a543a352a395a295a574a593a352a791a391a2912130a574a274a1749273a79142712180827032705287a19485739173817380739753945392535471537143717031
private theorem box27919_12_gram128_checked : box27919_12_gram128.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram126_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram128_run (by decide +kernel)

def box27919_12_gram126 : Tree 12 := .split 2 0x97838273 1 7 (-87463589881359) box27919_12_gram127 box27919_12_gram128
private theorem box27919_12_gram126_checked : box27919_12_gram126.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram125_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram126_run box27919_12_gram126_left_eq box27919_12_gram126_right_eq box27919_12_gram127_checked box27919_12_gram128_checked

private def box27919_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram125_right.bind (run row27919Orientation.signs 2 0x97838273))).map Grid.toRows)
private def box27919_12_gram129_run0 : Option (Grid 12) := box27919_12_gram129_run0Rows.map Grid.ofRows
private theorem box27919_12_gram129_run0_eq : (box27919_12_gram125_right.bind (run row27919Orientation.signs 2 0x97838273)) = box27919_12_gram129_run0 := by decide +kernel

private theorem box27919_12_gram129_run : box27919_12_gram125_right.bind (run row27919Orientation.signs 2 0x97838273) = box27919_12_gram129_run0 :=
  box27919_12_gram129_run0_eq

private def box27919_12_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram129_run0 0 0 1 7 (-87463589881359) false).map Grid.toRows)
private def box27919_12_gram129_left : Option (Grid 12) := box27919_12_gram129_leftRows.map Grid.ofRows
private theorem box27919_12_gram129_left_eq : splitChild? row27919Orientation.signs box27919_12_gram129_run0 0 0 1 7 (-87463589881359) false = box27919_12_gram129_left := by decide +kernel

private def box27919_12_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram129_run0 0 0 1 7 (-87463589881359) true).map Grid.toRows)
private def box27919_12_gram129_right : Option (Grid 12) := box27919_12_gram129_rightRows.map Grid.ofRows
private theorem box27919_12_gram129_right_eq : splitChild? row27919Orientation.signs box27919_12_gram129_run0 0 0 1 7 (-87463589881359) true = box27919_12_gram129_right := by decide +kernel

private def box27919_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram129_left.bind (run row27919Orientation.signs 32 0x917494a0a062a281608161a8a184a842a891a2914271a8412130a17492738273a791a1746152a791847140313270a1946184987391738173907380739753945354715371437132717031))).map Grid.toRows)
private def box27919_12_gram130_run0 : Option (Grid 12) := box27919_12_gram130_run0Rows.map Grid.ofRows
private theorem box27919_12_gram130_run0_eq : (box27919_12_gram129_left.bind (run row27919Orientation.signs 32 0x917494a0a062a281608161a8a184a842a891a2914271a8412130a17492738273a791a1746152a791847140313270a1946184987391738173907380739753945354715371437132717031)) = box27919_12_gram130_run0 := by decide +kernel

private def box27919_12_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram130_run0.bind (run row27919Orientation.signs 5 0x917494a0a062a2816081))).map Grid.toRows)
private def box27919_12_gram130_run32 : Option (Grid 12) := box27919_12_gram130_run32Rows.map Grid.ofRows
private theorem box27919_12_gram130_run32_eq : (box27919_12_gram130_run0.bind (run row27919Orientation.signs 5 0x917494a0a062a2816081)) = box27919_12_gram130_run32 := by decide +kernel

private theorem box27919_12_gram130_run : box27919_12_gram129_left.bind (run row27919Orientation.signs 37 0x917494a0a062a281608161a8a184a842a891a2914271a8412130a17492738273a791a1746152a791847140313270a1946184987391738173907380739753945354715371437132717031) = box27919_12_gram130_run32 :=
  run_from_eq row27919Orientation.signs 32 5 0x917494a0a062a281608161a8a184a842a891a2914271a8412130a17492738273a791a1746152a791847140313270a1946184987391738173907380739753945354715371437132717031 box27919_12_gram130_run0_eq (box27919_12_gram130_run32_eq)

def box27919_12_gram130 : Tree 12 := .close 37 0x917494a0a062a281608161a8a184a842a891a2914271a8412130a17492738273a791a1746152a791847140313270a1946184987391738173907380739753945354715371437132717031
private theorem box27919_12_gram130_checked : box27919_12_gram130.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram129_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram130_run (by decide +kernel)

private def box27919_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram129_right.bind (run row27919Orientation.signs 32 0x321021a9329792a5a574a174a793a19392739173a592a352972092a5a395a593a753a543a352a395a295a574a274a791a391a1749273a7914271218032705287a19485739173907380739753945392535471537143717031))).map Grid.toRows)
private def box27919_12_gram131_run0 : Option (Grid 12) := box27919_12_gram131_run0Rows.map Grid.ofRows
private theorem box27919_12_gram131_run0_eq : (box27919_12_gram129_right.bind (run row27919Orientation.signs 32 0x321021a9329792a5a574a174a793a19392739173a592a352972092a5a395a593a753a543a352a395a295a574a274a791a391a1749273a7914271218032705287a19485739173907380739753945392535471537143717031)) = box27919_12_gram131_run0 := by decide +kernel

private def box27919_12_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram131_run0.bind (run row27919Orientation.signs 12 0x321021a9329792a5a574a174a793a19392739173a592a352))).map Grid.toRows)
private def box27919_12_gram131_run32 : Option (Grid 12) := box27919_12_gram131_run32Rows.map Grid.ofRows
private theorem box27919_12_gram131_run32_eq : (box27919_12_gram131_run0.bind (run row27919Orientation.signs 12 0x321021a9329792a5a574a174a793a19392739173a592a352)) = box27919_12_gram131_run32 := by decide +kernel

private theorem box27919_12_gram131_run : box27919_12_gram129_right.bind (run row27919Orientation.signs 44 0x321021a9329792a5a574a174a793a19392739173a592a352972092a5a395a593a753a543a352a395a295a574a274a791a391a1749273a7914271218032705287a19485739173907380739753945392535471537143717031) = box27919_12_gram131_run32 :=
  run_from_eq row27919Orientation.signs 32 12 0x321021a9329792a5a574a174a793a19392739173a592a352972092a5a395a593a753a543a352a395a295a574a274a791a391a1749273a7914271218032705287a19485739173907380739753945392535471537143717031 box27919_12_gram131_run0_eq (box27919_12_gram131_run32_eq)

def box27919_12_gram131 : Tree 12 := .close 44 0x321021a9329792a5a574a174a793a19392739173a592a352972092a5a395a593a753a543a352a395a295a574a274a791a391a1749273a7914271218032705287a19485739173907380739753945392535471537143717031
private theorem box27919_12_gram131_checked : box27919_12_gram131.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram129_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram131_run (by decide +kernel)

def box27919_12_gram129 : Tree 12 := .split 2 0x97838273 1 7 (-87463589881359) box27919_12_gram130 box27919_12_gram131
private theorem box27919_12_gram129_checked : box27919_12_gram129.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram125_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram129_run box27919_12_gram129_left_eq box27919_12_gram129_right_eq box27919_12_gram130_checked box27919_12_gram131_checked

def box27919_12_gram125 : Tree 12 := .split 8 0x42313270213043718271327170313210 3 7 (77450452920549) box27919_12_gram126 box27919_12_gram129
private theorem box27919_12_gram125_checked : box27919_12_gram125.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram124_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram125_run box27919_12_gram125_left_eq box27919_12_gram125_right_eq box27919_12_gram126_checked box27919_12_gram129_checked

private def box27919_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram124_right.bind (run row27919Orientation.signs 4 0x4253327043717031))).map Grid.toRows)
private def box27919_12_gram132_run0 : Option (Grid 12) := box27919_12_gram132_run0Rows.map Grid.ofRows
private theorem box27919_12_gram132_run0_eq : (box27919_12_gram124_right.bind (run row27919Orientation.signs 4 0x4253327043717031)) = box27919_12_gram132_run0 := by decide +kernel

private theorem box27919_12_gram132_run : box27919_12_gram124_right.bind (run row27919Orientation.signs 4 0x4253327043717031) = box27919_12_gram132_run0 :=
  box27919_12_gram132_run0_eq

private def box27919_12_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram132_run0 0 0 3 7 (77450452920549) false).map Grid.toRows)
private def box27919_12_gram132_left : Option (Grid 12) := box27919_12_gram132_leftRows.map Grid.ofRows
private theorem box27919_12_gram132_left_eq : splitChild? row27919Orientation.signs box27919_12_gram132_run0 0 0 3 7 (77450452920549) false = box27919_12_gram132_left := by decide +kernel

private def box27919_12_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram132_run0 0 0 3 7 (77450452920549) true).map Grid.toRows)
private def box27919_12_gram132_right : Option (Grid 12) := box27919_12_gram132_rightRows.map Grid.ofRows
private theorem box27919_12_gram132_right_eq : splitChild? row27919Orientation.signs box27919_12_gram132_run0 0 0 3 7 (77450452920549) true = box27919_12_gram132_right := by decide +kernel

private def box27919_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram132_left.bind (run row27919Orientation.signs 2 0x97838273))).map Grid.toRows)
private def box27919_12_gram133_run0 : Option (Grid 12) := box27919_12_gram133_run0Rows.map Grid.ofRows
private theorem box27919_12_gram133_run0_eq : (box27919_12_gram132_left.bind (run row27919Orientation.signs 2 0x97838273)) = box27919_12_gram133_run0 := by decide +kernel

private theorem box27919_12_gram133_run : box27919_12_gram132_left.bind (run row27919Orientation.signs 2 0x97838273) = box27919_12_gram133_run0 :=
  box27919_12_gram133_run0_eq

private def box27919_12_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram133_run0 0 0 1 7 (-76395330172831) false).map Grid.toRows)
private def box27919_12_gram133_left : Option (Grid 12) := box27919_12_gram133_leftRows.map Grid.ofRows
private theorem box27919_12_gram133_left_eq : splitChild? row27919Orientation.signs box27919_12_gram133_run0 0 0 1 7 (-76395330172831) false = box27919_12_gram133_left := by decide +kernel

private def box27919_12_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram133_run0 0 0 1 7 (-76395330172831) true).map Grid.toRows)
private def box27919_12_gram133_right : Option (Grid 12) := box27919_12_gram133_rightRows.map Grid.ofRows
private theorem box27919_12_gram133_right_eq : splitChild? row27919Orientation.signs box27919_12_gram133_run0 0 0 1 7 (-76395330172831) true = box27919_12_gram133_right := by decide +kernel

private def box27919_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram133_left.bind (run row27919Orientation.signs 32 0xa1929172a13291323271213092a532a5a395a574a174a793a593a753a253a543a352a395a295a574a593a352a791a295a574a274a174a79142712180a174927352739253a7913270a194917380739753945354715371437132717031))).map Grid.toRows)
private def box27919_12_gram134_run0 : Option (Grid 12) := box27919_12_gram134_run0Rows.map Grid.ofRows
private theorem box27919_12_gram134_run0_eq : (box27919_12_gram133_left.bind (run row27919Orientation.signs 32 0xa1929172a13291323271213092a532a5a395a574a174a793a593a753a253a543a352a395a295a574a593a352a791a295a574a274a174a79142712180a174927352739253a7913270a194917380739753945354715371437132717031)) = box27919_12_gram134_run0 := by decide +kernel

private def box27919_12_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram134_run0.bind (run row27919Orientation.signs 14 0xa1929172a13291323271213092a532a5a395a574a174a793a593a753))).map Grid.toRows)
private def box27919_12_gram134_run32 : Option (Grid 12) := box27919_12_gram134_run32Rows.map Grid.ofRows
private theorem box27919_12_gram134_run32_eq : (box27919_12_gram134_run0.bind (run row27919Orientation.signs 14 0xa1929172a13291323271213092a532a5a395a574a174a793a593a753)) = box27919_12_gram134_run32 := by decide +kernel

private theorem box27919_12_gram134_run : box27919_12_gram133_left.bind (run row27919Orientation.signs 46 0xa1929172a13291323271213092a532a5a395a574a174a793a593a753a253a543a352a395a295a574a593a352a791a295a574a274a174a79142712180a174927352739253a7913270a194917380739753945354715371437132717031) = box27919_12_gram134_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0xa1929172a13291323271213092a532a5a395a574a174a793a593a753a253a543a352a395a295a574a593a352a791a295a574a274a174a79142712180a174927352739253a7913270a194917380739753945354715371437132717031 box27919_12_gram134_run0_eq (box27919_12_gram134_run32_eq)

def box27919_12_gram134 : Tree 12 := .close 46 0xa1929172a13291323271213092a532a5a395a574a174a793a593a753a253a543a352a395a295a574a593a352a791a295a574a274a174a79142712180a174927352739253a7913270a194917380739753945354715371437132717031
private theorem box27919_12_gram134_checked : box27919_12_gram134.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram133_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram134_run (by decide +kernel)

private def box27919_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram133_right.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a793a593a193a753a253a543a352a281a395a184a574a793a593a352a891a391a2912180a840a095a574a274a17490839873927382735273a791847142715341a041403121803270a19491738173807350739753945392535471537143717031))).map Grid.toRows)
private def box27919_12_gram135_run0 : Option (Grid 12) := box27919_12_gram135_run0Rows.map Grid.ofRows
private theorem box27919_12_gram135_run0_eq : (box27919_12_gram133_right.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a793a593a193a753a253a543a352a281a395a184a574a793a593a352a891a391a2912180a840a095a574a274a17490839873927382735273a791847142715341a041403121803270a19491738173807350739753945392535471537143717031)) = box27919_12_gram135_run0 := by decide +kernel

private def box27919_12_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram135_run0.bind (run row27919Orientation.signs 23 0x321021a992a532a5a395a574a174a793a593a193a753a253a543a352a281a395a184a574a793a593a352a891a391))).map Grid.toRows)
private def box27919_12_gram135_run32 : Option (Grid 12) := box27919_12_gram135_run32Rows.map Grid.ofRows
private theorem box27919_12_gram135_run32_eq : (box27919_12_gram135_run0.bind (run row27919Orientation.signs 23 0x321021a992a532a5a395a574a174a793a593a193a753a253a543a352a281a395a184a574a793a593a352a891a391)) = box27919_12_gram135_run32 := by decide +kernel

private theorem box27919_12_gram135_run : box27919_12_gram133_right.bind (run row27919Orientation.signs 55 0x321021a992a532a5a395a574a174a793a593a193a753a253a543a352a281a395a184a574a793a593a352a891a391a2912180a840a095a574a274a17490839873927382735273a791847142715341a041403121803270a19491738173807350739753945392535471537143717031) = box27919_12_gram135_run32 :=
  run_from_eq row27919Orientation.signs 32 23 0x321021a992a532a5a395a574a174a793a593a193a753a253a543a352a281a395a184a574a793a593a352a891a391a2912180a840a095a574a274a17490839873927382735273a791847142715341a041403121803270a19491738173807350739753945392535471537143717031 box27919_12_gram135_run0_eq (box27919_12_gram135_run32_eq)

def box27919_12_gram135 : Tree 12 := .close 55 0x321021a992a532a5a395a574a174a793a593a193a753a253a543a352a281a395a184a574a793a593a352a891a391a2912180a840a095a574a274a17490839873927382735273a791847142715341a041403121803270a19491738173807350739753945392535471537143717031
private theorem box27919_12_gram135_checked : box27919_12_gram135.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram133_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram135_run (by decide +kernel)

def box27919_12_gram133 : Tree 12 := .split 2 0x97838273 1 7 (-76395330172831) box27919_12_gram134 box27919_12_gram135
private theorem box27919_12_gram133_checked : box27919_12_gram133.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram132_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram133_run box27919_12_gram133_left_eq box27919_12_gram133_right_eq box27919_12_gram134_checked box27919_12_gram135_checked

private def box27919_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram132_right.bind (run row27919Orientation.signs 6 0x827391739753978353713271))).map Grid.toRows)
private def box27919_12_gram136_run0 : Option (Grid 12) := box27919_12_gram136_run0Rows.map Grid.ofRows
private theorem box27919_12_gram136_run0_eq : (box27919_12_gram132_right.bind (run row27919Orientation.signs 6 0x827391739753978353713271)) = box27919_12_gram136_run0 := by decide +kernel

private theorem box27919_12_gram136_run : box27919_12_gram132_right.bind (run row27919Orientation.signs 6 0x827391739753978353713271) = box27919_12_gram136_run0 :=
  box27919_12_gram136_run0_eq

private def box27919_12_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram136_run0 0 0 1 7 (-76395330172831) false).map Grid.toRows)
private def box27919_12_gram136_left : Option (Grid 12) := box27919_12_gram136_leftRows.map Grid.ofRows
private theorem box27919_12_gram136_left_eq : splitChild? row27919Orientation.signs box27919_12_gram136_run0 0 0 1 7 (-76395330172831) false = box27919_12_gram136_left := by decide +kernel

private def box27919_12_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram136_run0 0 0 1 7 (-76395330172831) true).map Grid.toRows)
private def box27919_12_gram136_right : Option (Grid 12) := box27919_12_gram136_rightRows.map Grid.ofRows
private theorem box27919_12_gram136_right_eq : splitChild? row27919Orientation.signs box27919_12_gram136_run0 0 0 1 7 (-76395330172831) true = box27919_12_gram136_right := by decide +kernel

private def box27919_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram136_left.bind (run row27919Orientation.signs 32 0x80a4a89380737092a372a072a281a721a890a79092a532a5a395a084a574a274a174a893a793a593a753a543a062a352a281608161a8a395a184a574a842a742a891a791a2914271a841218061b852876184a17492738273a79185718471827140313270a19498739173817390738073975394539253947154715371437132717031))).map Grid.toRows)
private def box27919_12_gram137_run0 : Option (Grid 12) := box27919_12_gram137_run0Rows.map Grid.ofRows
private theorem box27919_12_gram137_run0_eq : (box27919_12_gram136_left.bind (run row27919Orientation.signs 32 0x80a4a89380737092a372a072a281a721a890a79092a532a5a395a084a574a274a174a893a793a593a753a543a062a352a281608161a8a395a184a574a842a742a891a791a2914271a841218061b852876184a17492738273a79185718471827140313270a19498739173817390738073975394539253947154715371437132717031)) = box27919_12_gram137_run0 := by decide +kernel

private def box27919_12_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram137_run0.bind (run row27919Orientation.signs 32 0x80a4a89380737092a372a072a281a721a890a79092a532a5a395a084a574a274a174a893a793a593a753a543a062a352a281608161a8a395a184a574a842a742a891))).map Grid.toRows)
private def box27919_12_gram137_run32 : Option (Grid 12) := box27919_12_gram137_run32Rows.map Grid.ofRows
private theorem box27919_12_gram137_run32_eq : (box27919_12_gram137_run0.bind (run row27919Orientation.signs 32 0x80a4a89380737092a372a072a281a721a890a79092a532a5a395a084a574a274a174a893a793a593a753a543a062a352a281608161a8a395a184a574a842a742a891)) = box27919_12_gram137_run32 := by decide +kernel

private def box27919_12_gram137_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram137_run32.bind (run row27919Orientation.signs 1 0x80a4))).map Grid.toRows)
private def box27919_12_gram137_run64 : Option (Grid 12) := box27919_12_gram137_run64Rows.map Grid.ofRows
private theorem box27919_12_gram137_run64_eq : (box27919_12_gram137_run32.bind (run row27919Orientation.signs 1 0x80a4)) = box27919_12_gram137_run64 := by decide +kernel

private theorem box27919_12_gram137_run : box27919_12_gram136_left.bind (run row27919Orientation.signs 65 0x80a4a89380737092a372a072a281a721a890a79092a532a5a395a084a574a274a174a893a793a593a753a543a062a352a281608161a8a395a184a574a842a742a891a791a2914271a841218061b852876184a17492738273a79185718471827140313270a19498739173817390738073975394539253947154715371437132717031) = box27919_12_gram137_run64 :=
  run_from_eq row27919Orientation.signs 32 33 0x80a4a89380737092a372a072a281a721a890a79092a532a5a395a084a574a274a174a893a793a593a753a543a062a352a281608161a8a395a184a574a842a742a891a791a2914271a841218061b852876184a17492738273a79185718471827140313270a19498739173817390738073975394539253947154715371437132717031 box27919_12_gram137_run0_eq (run_from_eq row27919Orientation.signs 32 1 0x80a4a89380737092a372a072a281a721a890a79092a532a5a395a084a574a274a174a893a793a593a753a543a062a352a281608161a8a395a184a574a842a742a891 box27919_12_gram137_run32_eq (box27919_12_gram137_run64_eq))

def box27919_12_gram137 : Tree 12 := .close 65 0x80a4a89380737092a372a072a281a721a890a79092a532a5a395a084a574a274a174a893a793a593a753a543a062a352a281608161a8a395a184a574a842a742a891a791a2914271a841218061b852876184a17492738273a79185718471827140313270a19498739173817390738073975394539253947154715371437132717031
private theorem box27919_12_gram137_checked : box27919_12_gram137.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram136_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram137_run (by decide +kernel)

private def box27919_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram136_right.bind (run row27919Orientation.signs 32 0x80a4a89398738073a0927092a0729072a352a721213052a992a532a5a395a574a274a174a793a593a193a753a543a352a395a295a574a27492735273a7918471427153414031218092703270a1949173817390738073975394535471537143717031))).map Grid.toRows)
private def box27919_12_gram138_run0 : Option (Grid 12) := box27919_12_gram138_run0Rows.map Grid.ofRows
private theorem box27919_12_gram138_run0_eq : (box27919_12_gram136_right.bind (run row27919Orientation.signs 32 0x80a4a89398738073a0927092a0729072a352a721213052a992a532a5a395a574a274a174a793a593a193a753a543a352a395a295a574a27492735273a7918471427153414031218092703270a1949173817390738073975394535471537143717031)) = box27919_12_gram138_run0 := by decide +kernel

private def box27919_12_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram138_run0.bind (run row27919Orientation.signs 17 0x80a4a89398738073a0927092a0729072a352a721213052a992a532a5a395a574a274))).map Grid.toRows)
private def box27919_12_gram138_run32 : Option (Grid 12) := box27919_12_gram138_run32Rows.map Grid.ofRows
private theorem box27919_12_gram138_run32_eq : (box27919_12_gram138_run0.bind (run row27919Orientation.signs 17 0x80a4a89398738073a0927092a0729072a352a721213052a992a532a5a395a574a274)) = box27919_12_gram138_run32 := by decide +kernel

private theorem box27919_12_gram138_run : box27919_12_gram136_right.bind (run row27919Orientation.signs 49 0x80a4a89398738073a0927092a0729072a352a721213052a992a532a5a395a574a274a174a793a593a193a753a543a352a395a295a574a27492735273a7918471427153414031218092703270a1949173817390738073975394535471537143717031) = box27919_12_gram138_run32 :=
  run_from_eq row27919Orientation.signs 32 17 0x80a4a89398738073a0927092a0729072a352a721213052a992a532a5a395a574a274a174a793a593a193a753a543a352a395a295a574a27492735273a7918471427153414031218092703270a1949173817390738073975394535471537143717031 box27919_12_gram138_run0_eq (box27919_12_gram138_run32_eq)

def box27919_12_gram138 : Tree 12 := .close 49 0x80a4a89398738073a0927092a0729072a352a721213052a992a532a5a395a574a274a174a793a593a193a753a543a352a395a295a574a27492735273a7918471427153414031218092703270a1949173817390738073975394535471537143717031
private theorem box27919_12_gram138_checked : box27919_12_gram138.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram136_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram138_run (by decide +kernel)

def box27919_12_gram136 : Tree 12 := .split 6 0x827391739753978353713271 1 7 (-76395330172831) box27919_12_gram137 box27919_12_gram138
private theorem box27919_12_gram136_checked : box27919_12_gram136.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram132_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram136_run box27919_12_gram136_left_eq box27919_12_gram136_right_eq box27919_12_gram137_checked box27919_12_gram138_checked

def box27919_12_gram132 : Tree 12 := .split 4 0x4253327043717031 3 7 (77450452920549) box27919_12_gram133 box27919_12_gram136
private theorem box27919_12_gram132_checked : box27919_12_gram132.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram124_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram132_run box27919_12_gram132_left_eq box27919_12_gram132_right_eq box27919_12_gram133_checked box27919_12_gram136_checked

def box27919_12_gram124 : Tree 12 := .split 7 0x9875437597838573985397535371 1 7 (-81929460027095) box27919_12_gram125 box27919_12_gram132
theorem box27919_12_gram124_checked : box27919_12_gram124.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram123_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram124_run box27919_12_gram124_left_eq box27919_12_gram124_right_eq box27919_12_gram125_checked box27919_12_gram132_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
