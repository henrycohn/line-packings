module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_25_gram120_run : box12112_25_gram119_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram119_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram119_left

private def box12112_25_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram119_left 0 0 2 3 (39795909543796) false).map Grid.toRows)
private def box12112_25_gram120_left : Option (Grid 12) := box12112_25_gram120_leftRows.map Grid.ofRows
private theorem box12112_25_gram120_left_eq : splitChild? row12112Orientation.signs box12112_25_gram119_left 0 0 2 3 (39795909543796) false = box12112_25_gram120_left := by decide +kernel

private def box12112_25_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram119_left 0 0 2 3 (39795909543796) true).map Grid.toRows)
private def box12112_25_gram120_right : Option (Grid 12) := box12112_25_gram120_rightRows.map Grid.ofRows
private theorem box12112_25_gram120_right_eq : splitChild? row12112Orientation.signs box12112_25_gram119_left 0 0 2 3 (39795909543796) true = box12112_25_gram120_right := by decide +kernel

private def box12112_25_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram120_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_25_gram121_run0 : Option (Grid 12) := box12112_25_gram121_run0Rows.map Grid.ofRows
private theorem box12112_25_gram121_run0_eq : (box12112_25_gram120_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_25_gram121_run0 := by decide +kernel

private theorem box12112_25_gram121_run : box12112_25_gram120_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_25_gram121_run0 :=
  box12112_25_gram121_run0_eq

private def box12112_25_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram121_run0 0 0 3 6 (-39348759127148) false).map Grid.toRows)
private def box12112_25_gram121_left : Option (Grid 12) := box12112_25_gram121_leftRows.map Grid.ofRows
private theorem box12112_25_gram121_left_eq : splitChild? row12112Orientation.signs box12112_25_gram121_run0 0 0 3 6 (-39348759127148) false = box12112_25_gram121_left := by decide +kernel

private def box12112_25_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram121_run0 0 0 3 6 (-39348759127148) true).map Grid.toRows)
private def box12112_25_gram121_right : Option (Grid 12) := box12112_25_gram121_rightRows.map Grid.ofRows
private theorem box12112_25_gram121_right_eq : splitChild? row12112Orientation.signs box12112_25_gram121_run0 0 0 3 6 (-39348759127148) true = box12112_25_gram121_right := by decide +kernel

private def box12112_25_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram121_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_25_gram122_run0 : Option (Grid 12) := box12112_25_gram122_run0Rows.map Grid.ofRows
private theorem box12112_25_gram122_run0_eq : (box12112_25_gram121_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_25_gram122_run0 := by decide +kernel

private theorem box12112_25_gram122_run : box12112_25_gram121_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_25_gram122_run0 :=
  box12112_25_gram122_run0_eq

private def box12112_25_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram122_run0 0 0 2 8 (-150475240676888) false).map Grid.toRows)
private def box12112_25_gram122_left : Option (Grid 12) := box12112_25_gram122_leftRows.map Grid.ofRows
private theorem box12112_25_gram122_left_eq : splitChild? row12112Orientation.signs box12112_25_gram122_run0 0 0 2 8 (-150475240676888) false = box12112_25_gram122_left := by decide +kernel

private def box12112_25_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram122_run0 0 0 2 8 (-150475240676888) true).map Grid.toRows)
private def box12112_25_gram122_right : Option (Grid 12) := box12112_25_gram122_rightRows.map Grid.ofRows
private theorem box12112_25_gram122_right_eq : splitChild? row12112Orientation.signs box12112_25_gram122_run0 0 0 2 8 (-150475240676888) true = box12112_25_gram122_right := by decide +kernel

private def box12112_25_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram122_left.bind (run row12112Orientation.signs 6 0x917271329286a28572838632))).map Grid.toRows)
private def box12112_25_gram123_run0 : Option (Grid 12) := box12112_25_gram123_run0Rows.map Grid.ofRows
private theorem box12112_25_gram123_run0_eq : (box12112_25_gram122_left.bind (run row12112Orientation.signs 6 0x917271329286a28572838632)) = box12112_25_gram123_run0 := by decide +kernel

private theorem box12112_25_gram123_run : box12112_25_gram122_left.bind (run row12112Orientation.signs 6 0x917271329286a28572838632) = box12112_25_gram123_run0 :=
  box12112_25_gram123_run0_eq

private def box12112_25_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram123_run0 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram123_left : Option (Grid 12) := box12112_25_gram123_leftRows.map Grid.ofRows
private theorem box12112_25_gram123_left_eq : splitChild? row12112Orientation.signs box12112_25_gram123_run0 0 0 2 3 (33465446947437) false = box12112_25_gram123_left := by decide +kernel

private def box12112_25_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram123_run0 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram123_right : Option (Grid 12) := box12112_25_gram123_rightRows.map Grid.ofRows
private theorem box12112_25_gram123_right_eq : splitChild? row12112Orientation.signs box12112_25_gram123_run0 0 0 2 3 (33465446947437) true = box12112_25_gram123_right := by decide +kernel

private def box12112_25_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram123_left.bind (run row12112Orientation.signs 15 0x936595829276a19476327132927191767683728365327132613280322130))).map Grid.toRows)
private def box12112_25_gram124_run0 : Option (Grid 12) := box12112_25_gram124_run0Rows.map Grid.ofRows
private theorem box12112_25_gram124_run0_eq : (box12112_25_gram123_left.bind (run row12112Orientation.signs 15 0x936595829276a19476327132927191767683728365327132613280322130)) = box12112_25_gram124_run0 := by decide +kernel

private theorem box12112_25_gram124_run : box12112_25_gram123_left.bind (run row12112Orientation.signs 15 0x936595829276a19476327132927191767683728365327132613280322130) = box12112_25_gram124_run0 :=
  box12112_25_gram124_run0_eq

private def box12112_25_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram124_run0 0 0 3 6 (-45252076009429) false).map Grid.toRows)
private def box12112_25_gram124_left : Option (Grid 12) := box12112_25_gram124_leftRows.map Grid.ofRows
private theorem box12112_25_gram124_left_eq : splitChild? row12112Orientation.signs box12112_25_gram124_run0 0 0 3 6 (-45252076009429) false = box12112_25_gram124_left := by decide +kernel

private def box12112_25_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram124_run0 0 0 3 6 (-45252076009429) true).map Grid.toRows)
private def box12112_25_gram124_right : Option (Grid 12) := box12112_25_gram124_rightRows.map Grid.ofRows
private theorem box12112_25_gram124_right_eq : splitChild? row12112Orientation.signs box12112_25_gram124_run0 0 0 3 6 (-45252076009429) true = box12112_25_gram124_right := by decide +kernel

private def box12112_25_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram124_left.bind (run row12112Orientation.signs 6 0x329692639271928686938632))).map Grid.toRows)
private def box12112_25_gram125_run0 : Option (Grid 12) := box12112_25_gram125_run0Rows.map Grid.ofRows
private theorem box12112_25_gram125_run0_eq : (box12112_25_gram124_left.bind (run row12112Orientation.signs 6 0x329692639271928686938632)) = box12112_25_gram125_run0 := by decide +kernel

private theorem box12112_25_gram125_run : box12112_25_gram124_left.bind (run row12112Orientation.signs 6 0x329692639271928686938632) = box12112_25_gram125_run0 :=
  box12112_25_gram125_run0_eq

def box12112_25_gram125 : Tree 12 := .close 6 0x329692639271928686938632
private theorem box12112_25_gram125_checked : box12112_25_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram124_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram125_run (by decide +kernel)

private def box12112_25_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram124_right.bind (run row12112Orientation.signs 32 0x7432432174ba42a5a274546342634372743264324231a721432174ba42632163a2534372a172a341a721432174ba619442632163a2534372713264814361a341a7214321849074ba6194426381632163a253b43271326481428140814361a34142314321849043986194748384634263648140814361849064804210439893658163216384539582906243619031a721648043104081927140314398619784919286917693659783b2638163958286329271a3b76197b376927691769365768386527632653261326032))).map Grid.toRows)
private def box12112_25_gram126_run0 : Option (Grid 12) := box12112_25_gram126_run0Rows.map Grid.ofRows
private theorem box12112_25_gram126_run0_eq : (box12112_25_gram124_right.bind (run row12112Orientation.signs 32 0x7432432174ba42a5a274546342634372743264324231a721432174ba42632163a2534372a172a341a721432174ba619442632163a2534372713264814361a341a7214321849074ba6194426381632163a253b43271326481428140814361a34142314321849043986194748384634263648140814361849064804210439893658163216384539582906243619031a721648043104081927140314398619784919286917693659783b2638163958286329271a3b76197b376927691769365768386527632653261326032)) = box12112_25_gram126_run0 := by decide +kernel

private def box12112_25_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram126_run0.bind (run row12112Orientation.signs 32 0x7432432174ba42a5a274546342634372743264324231a721432174ba42632163a2534372a172a341a721432174ba619442632163a2534372713264814361a341a7214321849074ba6194426381632163a253b43271326481428140814361a341423143218490439861947483846342636481408143618490648042104398936581632163845395829062))).map Grid.toRows)
private def box12112_25_gram126_run32 : Option (Grid 12) := box12112_25_gram126_run32Rows.map Grid.ofRows
private theorem box12112_25_gram126_run32_eq : (box12112_25_gram126_run0.bind (run row12112Orientation.signs 32 0x7432432174ba42a5a274546342634372743264324231a721432174ba42632163a2534372a172a341a721432174ba619442632163a2534372713264814361a341a7214321849074ba6194426381632163a253b43271326481428140814361a341423143218490439861947483846342636481408143618490648042104398936581632163845395829062)) = box12112_25_gram126_run32 := by decide +kernel

private def box12112_25_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram126_run32.bind (run row12112Orientation.signs 32 0x7432432174ba42a5a274546342634372743264324231a721432174ba42632163a2534372a172a341a721432174ba619442632163a2534372713264814361a341a7214321849074ba6194))).map Grid.toRows)
private def box12112_25_gram126_run64 : Option (Grid 12) := box12112_25_gram126_run64Rows.map Grid.ofRows
private theorem box12112_25_gram126_run64_eq : (box12112_25_gram126_run32.bind (run row12112Orientation.signs 32 0x7432432174ba42a5a274546342634372743264324231a721432174ba42632163a2534372a172a341a721432174ba619442632163a2534372713264814361a341a7214321849074ba6194)) = box12112_25_gram126_run64 := by decide +kernel

private def box12112_25_gram126_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram126_run64.bind (run row12112Orientation.signs 5 0x7432432174ba42a5a274))).map Grid.toRows)
private def box12112_25_gram126_run96 : Option (Grid 12) := box12112_25_gram126_run96Rows.map Grid.ofRows
private theorem box12112_25_gram126_run96_eq : (box12112_25_gram126_run64.bind (run row12112Orientation.signs 5 0x7432432174ba42a5a274)) = box12112_25_gram126_run96 := by decide +kernel

private theorem box12112_25_gram126_run : box12112_25_gram124_right.bind (run row12112Orientation.signs 101 0x7432432174ba42a5a274546342634372743264324231a721432174ba42632163a2534372a172a341a721432174ba619442632163a2534372713264814361a341a7214321849074ba6194426381632163a253b43271326481428140814361a34142314321849043986194748384634263648140814361849064804210439893658163216384539582906243619031a721648043104081927140314398619784919286917693659783b2638163958286329271a3b76197b376927691769365768386527632653261326032) = box12112_25_gram126_run96 :=
  run_from_eq row12112Orientation.signs 32 69 0x7432432174ba42a5a274546342634372743264324231a721432174ba42632163a2534372a172a341a721432174ba619442632163a2534372713264814361a341a7214321849074ba6194426381632163a253b43271326481428140814361a34142314321849043986194748384634263648140814361849064804210439893658163216384539582906243619031a721648043104081927140314398619784919286917693659783b2638163958286329271a3b76197b376927691769365768386527632653261326032 box12112_25_gram126_run0_eq (run_from_eq row12112Orientation.signs 32 37 0x7432432174ba42a5a274546342634372743264324231a721432174ba42632163a2534372a172a341a721432174ba619442632163a2534372713264814361a341a7214321849074ba6194426381632163a253b43271326481428140814361a341423143218490439861947483846342636481408143618490648042104398936581632163845395829062 box12112_25_gram126_run32_eq (run_from_eq row12112Orientation.signs 32 5 0x7432432174ba42a5a274546342634372743264324231a721432174ba42632163a2534372a172a341a721432174ba619442632163a2534372713264814361a341a7214321849074ba6194 box12112_25_gram126_run64_eq (box12112_25_gram126_run96_eq)))

def box12112_25_gram126 : Tree 12 := .close 101 0x7432432174ba42a5a274546342634372743264324231a721432174ba42632163a2534372a172a341a721432174ba619442632163a2534372713264814361a341a7214321849074ba6194426381632163a253b43271326481428140814361a34142314321849043986194748384634263648140814361849064804210439893658163216384539582906243619031a721648043104081927140314398619784919286917693659783b2638163958286329271a3b76197b376927691769365768386527632653261326032
private theorem box12112_25_gram126_checked : box12112_25_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram124_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram126_run (by decide +kernel)

def box12112_25_gram124 : Tree 12 := .split 15 0x936595829276a19476327132927191767683728365327132613280322130 3 6 (-45252076009429) box12112_25_gram125 box12112_25_gram126
private theorem box12112_25_gram124_checked : box12112_25_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram123_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram124_run box12112_25_gram124_left_eq box12112_25_gram124_right_eq box12112_25_gram125_checked box12112_25_gram126_checked

private def box12112_25_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram123_right.bind (run row12112Orientation.signs 5 0x82969263936292712130))).map Grid.toRows)
private def box12112_25_gram127_run0 : Option (Grid 12) := box12112_25_gram127_run0Rows.map Grid.ofRows
private theorem box12112_25_gram127_run0_eq : (box12112_25_gram123_right.bind (run row12112Orientation.signs 5 0x82969263936292712130)) = box12112_25_gram127_run0 := by decide +kernel

private theorem box12112_25_gram127_run : box12112_25_gram123_right.bind (run row12112Orientation.signs 5 0x82969263936292712130) = box12112_25_gram127_run0 :=
  box12112_25_gram127_run0_eq

def box12112_25_gram127 : Tree 12 := .close 5 0x82969263936292712130
private theorem box12112_25_gram127_checked : box12112_25_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram123_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram127_run (by decide +kernel)

def box12112_25_gram123 : Tree 12 := .split 6 0x917271329286a28572838632 2 3 (33465446947437) box12112_25_gram124 box12112_25_gram127
private theorem box12112_25_gram123_checked : box12112_25_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram122_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram123_run box12112_25_gram123_left_eq box12112_25_gram123_right_eq box12112_25_gram124_checked box12112_25_gram127_checked

private def box12112_25_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram122_right.bind (run row12112Orientation.signs 8 0x93659582917265327132928672838632))).map Grid.toRows)
private def box12112_25_gram128_run0 : Option (Grid 12) := box12112_25_gram128_run0Rows.map Grid.ofRows
private theorem box12112_25_gram128_run0_eq : (box12112_25_gram122_right.bind (run row12112Orientation.signs 8 0x93659582917265327132928672838632)) = box12112_25_gram128_run0 := by decide +kernel

private theorem box12112_25_gram128_run : box12112_25_gram122_right.bind (run row12112Orientation.signs 8 0x93659582917265327132928672838632) = box12112_25_gram128_run0 :=
  box12112_25_gram128_run0_eq

private def box12112_25_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram128_run0 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram128_left : Option (Grid 12) := box12112_25_gram128_leftRows.map Grid.ofRows
private theorem box12112_25_gram128_left_eq : splitChild? row12112Orientation.signs box12112_25_gram128_run0 0 0 2 3 (33465446947437) false = box12112_25_gram128_left := by decide +kernel

private def box12112_25_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram128_run0 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram128_right : Option (Grid 12) := box12112_25_gram128_rightRows.map Grid.ofRows
private theorem box12112_25_gram128_right_eq : splitChild? row12112Orientation.signs box12112_25_gram128_run0 0 0 2 3 (33465446947437) true = box12112_25_gram128_right := by decide +kernel

private def box12112_25_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram128_left.bind (run row12112Orientation.signs 7 0x9862863282969263936292839271))).map Grid.toRows)
private def box12112_25_gram129_run0 : Option (Grid 12) := box12112_25_gram129_run0Rows.map Grid.ofRows
private theorem box12112_25_gram129_run0_eq : (box12112_25_gram128_left.bind (run row12112Orientation.signs 7 0x9862863282969263936292839271)) = box12112_25_gram129_run0 := by decide +kernel

private theorem box12112_25_gram129_run : box12112_25_gram128_left.bind (run row12112Orientation.signs 7 0x9862863282969263936292839271) = box12112_25_gram129_run0 :=
  box12112_25_gram129_run0_eq

def box12112_25_gram129 : Tree 12 := .close 7 0x9862863282969263936292839271
private theorem box12112_25_gram129_checked : box12112_25_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram128_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram129_run (by decide +kernel)

private def box12112_25_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram128_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130))).map Grid.toRows)
private def box12112_25_gram130_run0 : Option (Grid 12) := box12112_25_gram130_run0Rows.map Grid.ofRows
private theorem box12112_25_gram130_run0_eq : (box12112_25_gram128_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130)) = box12112_25_gram130_run0 := by decide +kernel

private theorem box12112_25_gram130_run : box12112_25_gram128_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130) = box12112_25_gram130_run0 :=
  box12112_25_gram130_run0_eq

def box12112_25_gram130 : Tree 12 := .close 6 0x829692639362863292712130
private theorem box12112_25_gram130_checked : box12112_25_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram128_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram130_run (by decide +kernel)

def box12112_25_gram128 : Tree 12 := .split 8 0x93659582917265327132928672838632 2 3 (33465446947437) box12112_25_gram129 box12112_25_gram130
private theorem box12112_25_gram128_checked : box12112_25_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram122_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram128_run box12112_25_gram128_left_eq box12112_25_gram128_right_eq box12112_25_gram129_checked box12112_25_gram130_checked

def box12112_25_gram122 : Tree 12 := .split 2 0x86737263 2 8 (-150475240676888) box12112_25_gram123 box12112_25_gram128
private theorem box12112_25_gram122_checked : box12112_25_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram121_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram122_run box12112_25_gram122_left_eq box12112_25_gram122_right_eq box12112_25_gram123_checked box12112_25_gram128_checked

private def box12112_25_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram121_right.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_25_gram131_run0 : Option (Grid 12) := box12112_25_gram131_run0Rows.map Grid.ofRows
private theorem box12112_25_gram131_run0_eq : (box12112_25_gram121_right.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_25_gram131_run0 := by decide +kernel

private theorem box12112_25_gram131_run : box12112_25_gram121_right.bind (run row12112Orientation.signs 2 0x65326132) = box12112_25_gram131_run0 :=
  box12112_25_gram131_run0_eq

private def box12112_25_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram131_run0 0 0 2 8 (-150475240676888) false).map Grid.toRows)
private def box12112_25_gram131_left : Option (Grid 12) := box12112_25_gram131_leftRows.map Grid.ofRows
private theorem box12112_25_gram131_left_eq : splitChild? row12112Orientation.signs box12112_25_gram131_run0 0 0 2 8 (-150475240676888) false = box12112_25_gram131_left := by decide +kernel

private def box12112_25_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram131_run0 0 0 2 8 (-150475240676888) true).map Grid.toRows)
private def box12112_25_gram131_right : Option (Grid 12) := box12112_25_gram131_rightRows.map Grid.ofRows
private theorem box12112_25_gram131_right_eq : splitChild? row12112Orientation.signs box12112_25_gram131_run0 0 0 2 8 (-150475240676888) true = box12112_25_gram131_right := by decide +kernel

private def box12112_25_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram131_left.bind (run row12112Orientation.signs 2 0x72835082))).map Grid.toRows)
private def box12112_25_gram132_run0 : Option (Grid 12) := box12112_25_gram132_run0Rows.map Grid.ofRows
private theorem box12112_25_gram132_run0_eq : (box12112_25_gram131_left.bind (run row12112Orientation.signs 2 0x72835082)) = box12112_25_gram132_run0 := by decide +kernel

private theorem box12112_25_gram132_run : box12112_25_gram131_left.bind (run row12112Orientation.signs 2 0x72835082) = box12112_25_gram132_run0 :=
  box12112_25_gram132_run0_eq

private def box12112_25_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram132_run0 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram132_left : Option (Grid 12) := box12112_25_gram132_leftRows.map Grid.ofRows
private theorem box12112_25_gram132_left_eq : splitChild? row12112Orientation.signs box12112_25_gram132_run0 0 0 2 3 (33465446947437) false = box12112_25_gram132_left := by decide +kernel

private def box12112_25_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram132_run0 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram132_right : Option (Grid 12) := box12112_25_gram132_rightRows.map Grid.ofRows
private theorem box12112_25_gram132_right_eq : splitChild? row12112Orientation.signs box12112_25_gram132_run0 0 0 2 3 (33465446947437) true = box12112_25_gram132_right := by decide +kernel

private def box12112_25_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram132_left.bind (run row12112Orientation.signs 6 0x7132b1657283865265322130))).map Grid.toRows)
private def box12112_25_gram133_run0 : Option (Grid 12) := box12112_25_gram133_run0Rows.map Grid.ofRows
private theorem box12112_25_gram133_run0_eq : (box12112_25_gram132_left.bind (run row12112Orientation.signs 6 0x7132b1657283865265322130)) = box12112_25_gram133_run0 := by decide +kernel

private theorem box12112_25_gram133_run : box12112_25_gram132_left.bind (run row12112Orientation.signs 6 0x7132b1657283865265322130) = box12112_25_gram133_run0 :=
  box12112_25_gram133_run0_eq

private def box12112_25_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram133_run0 0 0 3 6 (-33445442244867) false).map Grid.toRows)
private def box12112_25_gram133_left : Option (Grid 12) := box12112_25_gram133_leftRows.map Grid.ofRows
private theorem box12112_25_gram133_left_eq : splitChild? row12112Orientation.signs box12112_25_gram133_run0 0 0 3 6 (-33445442244867) false = box12112_25_gram133_left := by decide +kernel

private def box12112_25_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram133_run0 0 0 3 6 (-33445442244867) true).map Grid.toRows)
private def box12112_25_gram133_right : Option (Grid 12) := box12112_25_gram133_rightRows.map Grid.ofRows
private theorem box12112_25_gram133_right_eq : splitChild? row12112Orientation.signs box12112_25_gram133_run0 0 0 3 6 (-33445442244867) true = box12112_25_gram133_right := by decide +kernel

private def box12112_25_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram133_left.bind (run row12112Orientation.signs 6 0xa19491729271928686326132))).map Grid.toRows)
private def box12112_25_gram134_run0 : Option (Grid 12) := box12112_25_gram134_run0Rows.map Grid.ofRows
private theorem box12112_25_gram134_run0_eq : (box12112_25_gram133_left.bind (run row12112Orientation.signs 6 0xa19491729271928686326132)) = box12112_25_gram134_run0 := by decide +kernel

private theorem box12112_25_gram134_run : box12112_25_gram133_left.bind (run row12112Orientation.signs 6 0xa19491729271928686326132) = box12112_25_gram134_run0 :=
  box12112_25_gram134_run0_eq

private def box12112_25_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram134_run0 0 0 2 8 (-155910652933060) false).map Grid.toRows)
private def box12112_25_gram134_left : Option (Grid 12) := box12112_25_gram134_leftRows.map Grid.ofRows
private theorem box12112_25_gram134_left_eq : splitChild? row12112Orientation.signs box12112_25_gram134_run0 0 0 2 8 (-155910652933060) false = box12112_25_gram134_left := by decide +kernel

private def box12112_25_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram134_run0 0 0 2 8 (-155910652933060) true).map Grid.toRows)
private def box12112_25_gram134_right : Option (Grid 12) := box12112_25_gram134_rightRows.map Grid.ofRows
private theorem box12112_25_gram134_right_eq : splitChild? row12112Orientation.signs box12112_25_gram134_run0 0 0 2 8 (-155910652933060) true = box12112_25_gram134_right := by decide +kernel

private def box12112_25_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram134_left.bind (run row12112Orientation.signs 32 0x9654956354636453654343525342432154bab56342632163b372b432643242314321439893656194b263426321639582b3726481927143616431849064804310421043986197936590659783b26381639582b37271328491408192719071619793659783b26381632163958291726532713270328491903161979286b3769176936576837283816395825382508286328032))).map Grid.toRows)
private def box12112_25_gram135_run0 : Option (Grid 12) := box12112_25_gram135_run0Rows.map Grid.ofRows
private theorem box12112_25_gram135_run0_eq : (box12112_25_gram134_left.bind (run row12112Orientation.signs 32 0x9654956354636453654343525342432154bab56342632163b372b432643242314321439893656194b263426321639582b3726481927143616431849064804310421043986197936590659783b26381639582b37271328491408192719071619793659783b26381632163958291726532713270328491903161979286b3769176936576837283816395825382508286328032)) = box12112_25_gram135_run0 := by decide +kernel

private def box12112_25_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram135_run0.bind (run row12112Orientation.signs 32 0x9654956354636453654343525342432154bab56342632163b372b432643242314321439893656194b263426321639582b3726481927143616431849064804310421043986197936590659783b26381639582))).map Grid.toRows)
private def box12112_25_gram135_run32 : Option (Grid 12) := box12112_25_gram135_run32Rows.map Grid.ofRows
private theorem box12112_25_gram135_run32_eq : (box12112_25_gram135_run0.bind (run row12112Orientation.signs 32 0x9654956354636453654343525342432154bab56342632163b372b432643242314321439893656194b263426321639582b3726481927143616431849064804310421043986197936590659783b26381639582)) = box12112_25_gram135_run32 := by decide +kernel

private def box12112_25_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram135_run32.bind (run row12112Orientation.signs 9 0x9654956354636453654343525342432154ba))).map Grid.toRows)
private def box12112_25_gram135_run64 : Option (Grid 12) := box12112_25_gram135_run64Rows.map Grid.ofRows
private theorem box12112_25_gram135_run64_eq : (box12112_25_gram135_run32.bind (run row12112Orientation.signs 9 0x9654956354636453654343525342432154ba)) = box12112_25_gram135_run64 := by decide +kernel

private theorem box12112_25_gram135_run : box12112_25_gram134_left.bind (run row12112Orientation.signs 73 0x9654956354636453654343525342432154bab56342632163b372b432643242314321439893656194b263426321639582b3726481927143616431849064804310421043986197936590659783b26381639582b37271328491408192719071619793659783b26381632163958291726532713270328491903161979286b3769176936576837283816395825382508286328032) = box12112_25_gram135_run64 :=
  run_from_eq row12112Orientation.signs 32 41 0x9654956354636453654343525342432154bab56342632163b372b432643242314321439893656194b263426321639582b3726481927143616431849064804310421043986197936590659783b26381639582b37271328491408192719071619793659783b26381632163958291726532713270328491903161979286b3769176936576837283816395825382508286328032 box12112_25_gram135_run0_eq (run_from_eq row12112Orientation.signs 32 9 0x9654956354636453654343525342432154bab56342632163b372b432643242314321439893656194b263426321639582b3726481927143616431849064804310421043986197936590659783b26381639582 box12112_25_gram135_run32_eq (box12112_25_gram135_run64_eq))

def box12112_25_gram135 : Tree 12 := .close 73 0x9654956354636453654343525342432154bab56342632163b372b432643242314321439893656194b263426321639582b3726481927143616431849064804310421043986197936590659783b26381639582b37271328491408192719071619793659783b26381632163958291726532713270328491903161979286b3769176936576837283816395825382508286328032
private theorem box12112_25_gram135_checked : box12112_25_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram134_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram135_run (by decide +kernel)

private def box12112_25_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram134_right.bind (run row12112Orientation.signs 32 0x21baa1b8a8b5b1a5a285b563b263b16381635163b372a8b1b8716197b1a59783b563b263b16381635163b372b17291726532713261979286b2769176936576837283958265825382b8628632))).map Grid.toRows)
private def box12112_25_gram136_run0 : Option (Grid 12) := box12112_25_gram136_run0Rows.map Grid.ofRows
private theorem box12112_25_gram136_run0_eq : (box12112_25_gram134_right.bind (run row12112Orientation.signs 32 0x21baa1b8a8b5b1a5a285b563b263b16381635163b372a8b1b8716197b1a59783b563b263b16381635163b372b17291726532713261979286b2769176936576837283958265825382b8628632)) = box12112_25_gram136_run0 := by decide +kernel

private def box12112_25_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram136_run0.bind (run row12112Orientation.signs 6 0x21baa1b8a8b5b1a5a285b563))).map Grid.toRows)
private def box12112_25_gram136_run32 : Option (Grid 12) := box12112_25_gram136_run32Rows.map Grid.ofRows
private theorem box12112_25_gram136_run32_eq : (box12112_25_gram136_run0.bind (run row12112Orientation.signs 6 0x21baa1b8a8b5b1a5a285b563)) = box12112_25_gram136_run32 := by decide +kernel

private theorem box12112_25_gram136_run : box12112_25_gram134_right.bind (run row12112Orientation.signs 38 0x21baa1b8a8b5b1a5a285b563b263b16381635163b372a8b1b8716197b1a59783b563b263b16381635163b372b17291726532713261979286b2769176936576837283958265825382b8628632) = box12112_25_gram136_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x21baa1b8a8b5b1a5a285b563b263b16381635163b372a8b1b8716197b1a59783b563b263b16381635163b372b17291726532713261979286b2769176936576837283958265825382b8628632 box12112_25_gram136_run0_eq (box12112_25_gram136_run32_eq)

def box12112_25_gram136 : Tree 12 := .close 38 0x21baa1b8a8b5b1a5a285b563b263b16381635163b372a8b1b8716197b1a59783b563b263b16381635163b372b17291726532713261979286b2769176936576837283958265825382b8628632
private theorem box12112_25_gram136_checked : box12112_25_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram134_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram136_run (by decide +kernel)

def box12112_25_gram134 : Tree 12 := .split 6 0xa19491729271928686326132 2 8 (-155910652933060) box12112_25_gram135 box12112_25_gram136
private theorem box12112_25_gram134_checked : box12112_25_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram133_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram134_run box12112_25_gram134_left_eq box12112_25_gram134_right_eq box12112_25_gram135_checked box12112_25_gram136_checked

private def box12112_25_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram133_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372a051a1949783b263b37291729365b2639582b372b263b3729286b2638163a05286329271b3765163506286527632653261326032))).map Grid.toRows)
private def box12112_25_gram137_run0 : Option (Grid 12) := box12112_25_gram137_run0Rows.map Grid.ofRows
private theorem box12112_25_gram137_run0_eq : (box12112_25_gram133_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372a051a1949783b263b37291729365b2639582b372b263b3729286b2638163a05286329271b3765163506286527632653261326032)) = box12112_25_gram137_run0 := by decide +kernel

private def box12112_25_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram137_run0.bind (run row12112Orientation.signs 6 0xb263b372b263b372b263b372))).map Grid.toRows)
private def box12112_25_gram137_run32 : Option (Grid 12) := box12112_25_gram137_run32Rows.map Grid.ofRows
private theorem box12112_25_gram137_run32_eq : (box12112_25_gram137_run0.bind (run row12112Orientation.signs 6 0xb263b372b263b372b263b372)) = box12112_25_gram137_run32 := by decide +kernel

private theorem box12112_25_gram137_run : box12112_25_gram133_right.bind (run row12112Orientation.signs 38 0xb263b372b263b372b263b372b263b372b263b372b263b372a051a1949783b263b37291729365b2639582b372b263b3729286b2638163a05286329271b3765163506286527632653261326032) = box12112_25_gram137_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb263b372b263b372b263b372b263b372b263b372b263b372a051a1949783b263b37291729365b2639582b372b263b3729286b2638163a05286329271b3765163506286527632653261326032 box12112_25_gram137_run0_eq (box12112_25_gram137_run32_eq)

private def box12112_25_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram137_run32 0 0 2 8 (-155910652933060) false).map Grid.toRows)
private def box12112_25_gram137_left : Option (Grid 12) := box12112_25_gram137_leftRows.map Grid.ofRows
private theorem box12112_25_gram137_left_eq : splitChild? row12112Orientation.signs box12112_25_gram137_run32 0 0 2 8 (-155910652933060) false = box12112_25_gram137_left := by decide +kernel

private def box12112_25_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram137_run32 0 0 2 8 (-155910652933060) true).map Grid.toRows)
private def box12112_25_gram137_right : Option (Grid 12) := box12112_25_gram137_rightRows.map Grid.ofRows
private theorem box12112_25_gram137_right_eq : splitChild? row12112Orientation.signs box12112_25_gram137_run32 0 0 2 8 (-155910652933060) true = box12112_25_gram137_right := by decide +kernel

private def box12112_25_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram137_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b532a941a721a15051baa0b8a8b5b1a5a285a194b563b2635163b872b3729172b5326532b1327132a051a150a0b8619792869176a8b576837283b2635163b06353825082b372b8328632b532b0328032))).map Grid.toRows)
private def box12112_25_gram138_run0 : Option (Grid 12) := box12112_25_gram138_run0Rows.map Grid.ofRows
private theorem box12112_25_gram138_run0_eq : (box12112_25_gram137_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b532a941a721a15051baa0b8a8b5b1a5a285a194b563b2635163b872b3729172b5326532b1327132a051a150a0b8619792869176a8b576837283b2635163b06353825082b372b8328632b532b0328032)) = box12112_25_gram138_run0 := by decide +kernel

private def box12112_25_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram138_run0.bind (run row12112Orientation.signs 12 0x51baa1b7b1a5a194b532a941a721a15051baa0b8a8b5b1a5))).map Grid.toRows)
private def box12112_25_gram138_run32 : Option (Grid 12) := box12112_25_gram138_run32Rows.map Grid.ofRows
private theorem box12112_25_gram138_run32_eq : (box12112_25_gram138_run0.bind (run row12112Orientation.signs 12 0x51baa1b7b1a5a194b532a941a721a15051baa0b8a8b5b1a5)) = box12112_25_gram138_run32 := by decide +kernel

private theorem box12112_25_gram138_run : box12112_25_gram137_left.bind (run row12112Orientation.signs 44 0x51baa1b7b1a5a194b532a941a721a15051baa0b8a8b5b1a5a285a194b563b2635163b872b3729172b5326532b1327132a051a150a0b8619792869176a8b576837283b2635163b06353825082b372b8328632b532b0328032) = box12112_25_gram138_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x51baa1b7b1a5a194b532a941a721a15051baa0b8a8b5b1a5a285a194b563b2635163b872b3729172b5326532b1327132a051a150a0b8619792869176a8b576837283b2635163b06353825082b372b8328632b532b0328032 box12112_25_gram138_run0_eq (box12112_25_gram138_run32_eq)

def box12112_25_gram138 : Tree 12 := .close 44 0x51baa1b7b1a5a194b532a941a721a15051baa0b8a8b5b1a5a285a194b563b2635163b872b3729172b5326532b1327132a051a150a0b8619792869176a8b576837283b2635163b06353825082b372b8328632b532b0328032
private theorem box12112_25_gram138_checked : box12112_25_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram137_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram138_run (by decide +kernel)

private def box12112_25_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram137_right.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b1a5a194b863b5635163b372b172917272835382))).map Grid.toRows)
private def box12112_25_gram139_run0 : Option (Grid 12) := box12112_25_gram139_run0Rows.map Grid.ofRows
private theorem box12112_25_gram139_run0_eq : (box12112_25_gram137_right.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b1a5a194b863b5635163b372b172917272835382)) = box12112_25_gram139_run0 := by decide +kernel

private theorem box12112_25_gram139_run : box12112_25_gram137_right.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b1a5a194b863b5635163b372b172917272835382) = box12112_25_gram139_run0 :=
  box12112_25_gram139_run0_eq

def box12112_25_gram139 : Tree 12 := .close 13 0x51baa1b8a8b5b1a5a194b863b5635163b372b172917272835382
private theorem box12112_25_gram139_checked : box12112_25_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram137_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram139_run (by decide +kernel)

def box12112_25_gram137 : Tree 12 := .split 38 0xb263b372b263b372b263b372b263b372b263b372b263b372a051a1949783b263b37291729365b2639582b372b263b3729286b2638163a05286329271b3765163506286527632653261326032 2 8 (-155910652933060) box12112_25_gram138 box12112_25_gram139
private theorem box12112_25_gram137_checked : box12112_25_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram133_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram137_run box12112_25_gram137_left_eq box12112_25_gram137_right_eq box12112_25_gram138_checked box12112_25_gram139_checked

def box12112_25_gram133 : Tree 12 := .split 6 0x7132b1657283865265322130 3 6 (-33445442244867) box12112_25_gram134 box12112_25_gram137
private theorem box12112_25_gram133_checked : box12112_25_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram132_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram133_run box12112_25_gram133_left_eq box12112_25_gram133_right_eq box12112_25_gram134_checked box12112_25_gram137_checked

private def box12112_25_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram132_right.bind (run row12112Orientation.signs 20 0x61946481862181968491619781969176768391839362865281528632813271326132513292712130))).map Grid.toRows)
private def box12112_25_gram140_run0 : Option (Grid 12) := box12112_25_gram140_run0Rows.map Grid.ofRows
private theorem box12112_25_gram140_run0_eq : (box12112_25_gram132_right.bind (run row12112Orientation.signs 20 0x61946481862181968491619781969176768391839362865281528632813271326132513292712130)) = box12112_25_gram140_run0 := by decide +kernel

private theorem box12112_25_gram140_run : box12112_25_gram132_right.bind (run row12112Orientation.signs 20 0x61946481862181968491619781969176768391839362865281528632813271326132513292712130) = box12112_25_gram140_run0 :=
  box12112_25_gram140_run0_eq

def box12112_25_gram140 : Tree 12 := .close 20 0x61946481862181968491619781969176768391839362865281528632813271326132513292712130
private theorem box12112_25_gram140_checked : box12112_25_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram132_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram140_run (by decide +kernel)

def box12112_25_gram132 : Tree 12 := .split 2 0x72835082 2 3 (33465446947437) box12112_25_gram133 box12112_25_gram140
private theorem box12112_25_gram132_checked : box12112_25_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram131_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram132_run box12112_25_gram132_left_eq box12112_25_gram132_right_eq box12112_25_gram133_checked box12112_25_gram140_checked

private def box12112_25_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram131_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b3729286b276b16576838163917286327132728353828652))).map Grid.toRows)
private def box12112_25_gram141_run0 : Option (Grid 12) := box12112_25_gram141_run0Rows.map Grid.ofRows
private theorem box12112_25_gram141_run0_eq : (box12112_25_gram131_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b3729286b276b16576838163917286327132728353828652)) = box12112_25_gram141_run0 := by decide +kernel

private theorem box12112_25_gram141_run : box12112_25_gram131_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b3729286b276b16576838163917286327132728353828652) = box12112_25_gram141_run0 :=
  box12112_25_gram141_run0_eq

private def box12112_25_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram141_run0 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram141_left : Option (Grid 12) := box12112_25_gram141_leftRows.map Grid.ofRows
private theorem box12112_25_gram141_left_eq : splitChild? row12112Orientation.signs box12112_25_gram141_run0 0 0 2 3 (33465446947437) false = box12112_25_gram141_left := by decide +kernel

private def box12112_25_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram141_run0 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram141_right : Option (Grid 12) := box12112_25_gram141_rightRows.map Grid.ofRows
private theorem box12112_25_gram141_right_eq : splitChild? row12112Orientation.signs box12112_25_gram141_run0 0 0 2 3 (33465446947437) true = box12112_25_gram141_right := by decide +kernel

private def box12112_25_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram141_left.bind (run row12112Orientation.signs 24 0x51baa1b8a187a8b5a7b5b1a5a1949172b832b532b132b2635163b37275327132513292867283b2635382863281322130))).map Grid.toRows)
private def box12112_25_gram142_run0 : Option (Grid 12) := box12112_25_gram142_run0Rows.map Grid.ofRows
private theorem box12112_25_gram142_run0_eq : (box12112_25_gram141_left.bind (run row12112Orientation.signs 24 0x51baa1b8a187a8b5a7b5b1a5a1949172b832b532b132b2635163b37275327132513292867283b2635382863281322130)) = box12112_25_gram142_run0 := by decide +kernel

private theorem box12112_25_gram142_run : box12112_25_gram141_left.bind (run row12112Orientation.signs 24 0x51baa1b8a187a8b5a7b5b1a5a1949172b832b532b132b2635163b37275327132513292867283b2635382863281322130) = box12112_25_gram142_run0 :=
  box12112_25_gram142_run0_eq

def box12112_25_gram142 : Tree 12 := .close 24 0x51baa1b8a187a8b5a7b5b1a5a1949172b832b532b132b2635163b37275327132513292867283b2635382863281322130
private theorem box12112_25_gram142_checked : box12112_25_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram141_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram142_run (by decide +kernel)

private def box12112_25_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram141_right.bind (run row12112Orientation.signs 24 0xb1a5a1949172b532b1327132b32151bab1a5a19472839183b563b2635382b3729362b5326532b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram143_run0 : Option (Grid 12) := box12112_25_gram143_run0Rows.map Grid.ofRows
private theorem box12112_25_gram143_run0_eq : (box12112_25_gram141_right.bind (run row12112Orientation.signs 24 0xb1a5a1949172b532b1327132b32151bab1a5a19472839183b563b2635382b3729362b5326532b1328132513292712130)) = box12112_25_gram143_run0 := by decide +kernel

private theorem box12112_25_gram143_run : box12112_25_gram141_right.bind (run row12112Orientation.signs 24 0xb1a5a1949172b532b1327132b32151bab1a5a19472839183b563b2635382b3729362b5326532b1328132513292712130) = box12112_25_gram143_run0 :=
  box12112_25_gram143_run0_eq

def box12112_25_gram143 : Tree 12 := .close 24 0xb1a5a1949172b532b1327132b32151bab1a5a19472839183b563b2635382b3729362b5326532b1328132513292712130
private theorem box12112_25_gram143_checked : box12112_25_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram141_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram143_run (by decide +kernel)

def box12112_25_gram141 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b3729286b276b16576838163917286327132728353828652 2 3 (33465446947437) box12112_25_gram142 box12112_25_gram143
private theorem box12112_25_gram141_checked : box12112_25_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram131_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram141_run box12112_25_gram141_left_eq box12112_25_gram141_right_eq box12112_25_gram142_checked box12112_25_gram143_checked

def box12112_25_gram131 : Tree 12 := .split 2 0x65326132 2 8 (-150475240676888) box12112_25_gram132 box12112_25_gram141
private theorem box12112_25_gram131_checked : box12112_25_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram121_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram131_run box12112_25_gram131_left_eq box12112_25_gram131_right_eq box12112_25_gram132_checked box12112_25_gram141_checked

def box12112_25_gram121 : Tree 12 := .split 1 0x2130 3 6 (-39348759127148) box12112_25_gram122 box12112_25_gram131
private theorem box12112_25_gram121_checked : box12112_25_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram120_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram121_run box12112_25_gram121_left_eq box12112_25_gram121_right_eq box12112_25_gram122_checked box12112_25_gram131_checked

private def box12112_25_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram120_right.bind (run row12112Orientation.signs 13 0x9271918393627532713292717521728372638632813251322130))).map Grid.toRows)
private def box12112_25_gram144_run0 : Option (Grid 12) := box12112_25_gram144_run0Rows.map Grid.ofRows
private theorem box12112_25_gram144_run0_eq : (box12112_25_gram120_right.bind (run row12112Orientation.signs 13 0x9271918393627532713292717521728372638632813251322130)) = box12112_25_gram144_run0 := by decide +kernel

private theorem box12112_25_gram144_run : box12112_25_gram120_right.bind (run row12112Orientation.signs 13 0x9271918393627532713292717521728372638632813251322130) = box12112_25_gram144_run0 :=
  box12112_25_gram144_run0_eq

private def box12112_25_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram144_run0 0 0 3 6 (-39348759127148) false).map Grid.toRows)
private def box12112_25_gram144_left : Option (Grid 12) := box12112_25_gram144_leftRows.map Grid.ofRows
private theorem box12112_25_gram144_left_eq : splitChild? row12112Orientation.signs box12112_25_gram144_run0 0 0 3 6 (-39348759127148) false = box12112_25_gram144_left := by decide +kernel

private def box12112_25_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram144_run0 0 0 3 6 (-39348759127148) true).map Grid.toRows)
private def box12112_25_gram144_right : Option (Grid 12) := box12112_25_gram144_rightRows.map Grid.ofRows
private theorem box12112_25_gram144_right_eq : splitChild? row12112Orientation.signs box12112_25_gram144_run0 0 0 3 6 (-39348759127148) true = box12112_25_gram144_right := by decide +kernel

private def box12112_25_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram144_left.bind (run row12112Orientation.signs 5 0x82969286867392638632))).map Grid.toRows)
private def box12112_25_gram145_run0 : Option (Grid 12) := box12112_25_gram145_run0Rows.map Grid.ofRows
private theorem box12112_25_gram145_run0_eq : (box12112_25_gram144_left.bind (run row12112Orientation.signs 5 0x82969286867392638632)) = box12112_25_gram145_run0 := by decide +kernel

private theorem box12112_25_gram145_run : box12112_25_gram144_left.bind (run row12112Orientation.signs 5 0x82969286867392638632) = box12112_25_gram145_run0 :=
  box12112_25_gram145_run0_eq

def box12112_25_gram145 : Tree 12 := .close 5 0x82969286867392638632
private theorem box12112_25_gram145_checked : box12112_25_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram144_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram145_run (by decide +kernel)

private def box12112_25_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram144_right.bind (run row12112Orientation.signs 7 0x9362928686735063653261326032))).map Grid.toRows)
private def box12112_25_gram146_run0 : Option (Grid 12) := box12112_25_gram146_run0Rows.map Grid.ofRows
private theorem box12112_25_gram146_run0_eq : (box12112_25_gram144_right.bind (run row12112Orientation.signs 7 0x9362928686735063653261326032)) = box12112_25_gram146_run0 := by decide +kernel

private theorem box12112_25_gram146_run : box12112_25_gram144_right.bind (run row12112Orientation.signs 7 0x9362928686735063653261326032) = box12112_25_gram146_run0 :=
  box12112_25_gram146_run0_eq

private def box12112_25_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram146_run0 0 0 2 8 (-150475240676888) false).map Grid.toRows)
private def box12112_25_gram146_left : Option (Grid 12) := box12112_25_gram146_leftRows.map Grid.ofRows
private theorem box12112_25_gram146_left_eq : splitChild? row12112Orientation.signs box12112_25_gram146_run0 0 0 2 8 (-150475240676888) false = box12112_25_gram146_left := by decide +kernel

private def box12112_25_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram146_run0 0 0 2 8 (-150475240676888) true).map Grid.toRows)
private def box12112_25_gram146_right : Option (Grid 12) := box12112_25_gram146_rightRows.map Grid.ofRows
private theorem box12112_25_gram146_right_eq : splitChild? row12112Orientation.signs box12112_25_gram146_run0 0 0 2 8 (-150475240676888) true = box12112_25_gram146_right := by decide +kernel

private def box12112_25_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram146_left.bind (run row12112Orientation.signs 4 0x7196768391838632))).map Grid.toRows)
private def box12112_25_gram147_run0 : Option (Grid 12) := box12112_25_gram147_run0Rows.map Grid.ofRows
private theorem box12112_25_gram147_run0_eq : (box12112_25_gram146_left.bind (run row12112Orientation.signs 4 0x7196768391838632)) = box12112_25_gram147_run0 := by decide +kernel

private theorem box12112_25_gram147_run : box12112_25_gram146_left.bind (run row12112Orientation.signs 4 0x7196768391838632) = box12112_25_gram147_run0 :=
  box12112_25_gram147_run0_eq

def box12112_25_gram147 : Tree 12 := .close 4 0x7196768391838632
private theorem box12112_25_gram147_checked : box12112_25_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram146_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram147_run (by decide +kernel)

private def box12112_25_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram146_right.bind (run row12112Orientation.signs 32 0x61946481869064806198819690869065806386928491927190716198819692867285819391838692958293627532713270329271928672859065918350828132))).map Grid.toRows)
private def box12112_25_gram148_run0 : Option (Grid 12) := box12112_25_gram148_run0Rows.map Grid.ofRows
private theorem box12112_25_gram148_run0_eq : (box12112_25_gram146_right.bind (run row12112Orientation.signs 32 0x61946481869064806198819690869065806386928491927190716198819692867285819391838692958293627532713270329271928672859065918350828132)) = box12112_25_gram148_run0 := by decide +kernel

private theorem box12112_25_gram148_run : box12112_25_gram146_right.bind (run row12112Orientation.signs 32 0x61946481869064806198819690869065806386928491927190716198819692867285819391838692958293627532713270329271928672859065918350828132) = box12112_25_gram148_run0 :=
  box12112_25_gram148_run0_eq

def box12112_25_gram148 : Tree 12 := .close 32 0x61946481869064806198819690869065806386928491927190716198819692867285819391838692958293627532713270329271928672859065918350828132
private theorem box12112_25_gram148_checked : box12112_25_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram146_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram148_run (by decide +kernel)

def box12112_25_gram146 : Tree 12 := .split 7 0x9362928686735063653261326032 2 8 (-150475240676888) box12112_25_gram147 box12112_25_gram148
private theorem box12112_25_gram146_checked : box12112_25_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram144_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram146_run box12112_25_gram146_left_eq box12112_25_gram146_right_eq box12112_25_gram147_checked box12112_25_gram148_checked

def box12112_25_gram144 : Tree 12 := .split 13 0x9271918393627532713292717521728372638632813251322130 3 6 (-39348759127148) box12112_25_gram145 box12112_25_gram146
private theorem box12112_25_gram144_checked : box12112_25_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram120_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram144_run box12112_25_gram144_left_eq box12112_25_gram144_right_eq box12112_25_gram145_checked box12112_25_gram146_checked

def box12112_25_gram120 : Tree 12 := .split 0 0x0 2 3 (39795909543796) box12112_25_gram121 box12112_25_gram144
theorem box12112_25_gram120_checked : box12112_25_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram119_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram120_run box12112_25_gram120_left_eq box12112_25_gram120_right_eq box12112_25_gram121_checked box12112_25_gram144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
