module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds

/-! # Gram checks for row 8141 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram105_right.bind (run row8141Orientation.signs 10 0xb470b062b0716071637076b1b197607140717031))).map Grid.toRows)
private def box8141_14_gram123_run0 : Option (Grid 12) := box8141_14_gram123_run0Rows.map Grid.ofRows
private theorem box8141_14_gram123_run0_eq : (box8141_14_gram105_right.bind (run row8141Orientation.signs 10 0xb470b062b0716071637076b1b197607140717031)) = box8141_14_gram123_run0 := by decide +kernel

private theorem box8141_14_gram123_run : box8141_14_gram105_right.bind (run row8141Orientation.signs 10 0xb470b062b0716071637076b1b197607140717031) = box8141_14_gram123_run0 :=
  box8141_14_gram123_run0_eq

private def box8141_14_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram123_run0 0 0 1 9 (133991484587549) false).map Grid.toRows)
private def box8141_14_gram123_left : Option (Grid 12) := box8141_14_gram123_leftRows.map Grid.ofRows
private theorem box8141_14_gram123_left_eq : splitChild? row8141Orientation.signs box8141_14_gram123_run0 0 0 1 9 (133991484587549) false = box8141_14_gram123_left := by decide +kernel

private def box8141_14_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram123_run0 0 0 1 9 (133991484587549) true).map Grid.toRows)
private def box8141_14_gram123_right : Option (Grid 12) := box8141_14_gram123_rightRows.map Grid.ofRows
private theorem box8141_14_gram123_right_eq : splitChild? row8141Orientation.signs box8141_14_gram123_run0 0 0 1 9 (133991484587549) true = box8141_14_gram123_right := by decide +kernel

private def box8141_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram123_left.bind (run row8141Orientation.signs 8 0xb194b471b194b471b49696b776b1b194))).map Grid.toRows)
private def box8141_14_gram124_run0 : Option (Grid 12) := box8141_14_gram124_run0Rows.map Grid.ofRows
private theorem box8141_14_gram124_run0_eq : (box8141_14_gram123_left.bind (run row8141Orientation.signs 8 0xb194b471b194b471b49696b776b1b194)) = box8141_14_gram124_run0 := by decide +kernel

private theorem box8141_14_gram124_run : box8141_14_gram123_left.bind (run row8141Orientation.signs 8 0xb194b471b194b471b49696b776b1b194) = box8141_14_gram124_run0 :=
  box8141_14_gram124_run0_eq

private def box8141_14_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram124_run0 0 0 1 7 (69586349707408) false).map Grid.toRows)
private def box8141_14_gram124_left : Option (Grid 12) := box8141_14_gram124_leftRows.map Grid.ofRows
private theorem box8141_14_gram124_left_eq : splitChild? row8141Orientation.signs box8141_14_gram124_run0 0 0 1 7 (69586349707408) false = box8141_14_gram124_left := by decide +kernel

private def box8141_14_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram124_run0 0 0 1 7 (69586349707408) true).map Grid.toRows)
private def box8141_14_gram124_right : Option (Grid 12) := box8141_14_gram124_rightRows.map Grid.ofRows
private theorem box8141_14_gram124_right_eq : splitChild? row8141Orientation.signs box8141_14_gram124_run0 0 0 1 7 (69586349707408) true = box8141_14_gram124_right := by decide +kernel

private def box8141_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram124_left.bind (run row8141Orientation.signs 14 0x806282b68196b2769041b370724096b776b1b471b071607140717031))).map Grid.toRows)
private def box8141_14_gram125_run0 : Option (Grid 12) := box8141_14_gram125_run0Rows.map Grid.ofRows
private theorem box8141_14_gram125_run0_eq : (box8141_14_gram124_left.bind (run row8141Orientation.signs 14 0x806282b68196b2769041b370724096b776b1b471b071607140717031)) = box8141_14_gram125_run0 := by decide +kernel

private theorem box8141_14_gram125_run : box8141_14_gram124_left.bind (run row8141Orientation.signs 14 0x806282b68196b2769041b370724096b776b1b471b071607140717031) = box8141_14_gram125_run0 :=
  box8141_14_gram125_run0_eq

private def box8141_14_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram125_run0 0 0 1 9 (129149301596739) false).map Grid.toRows)
private def box8141_14_gram125_left : Option (Grid 12) := box8141_14_gram125_leftRows.map Grid.ofRows
private theorem box8141_14_gram125_left_eq : splitChild? row8141Orientation.signs box8141_14_gram125_run0 0 0 1 9 (129149301596739) false = box8141_14_gram125_left := by decide +kernel

private def box8141_14_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram125_run0 0 0 1 9 (129149301596739) true).map Grid.toRows)
private def box8141_14_gram125_right : Option (Grid 12) := box8141_14_gram125_rightRows.map Grid.ofRows
private theorem box8141_14_gram125_right_eq : splitChild? row8141Orientation.signs box8141_14_gram125_run0 0 0 1 9 (129149301596739) true = box8141_14_gram125_right := by decide +kernel

private def box8141_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram125_left.bind (run row8141Orientation.signs 32 0xa076a684a062a671a470a170a486a684a05276b1a671a271a071a1702170509872b6a486b2a561949864a0735062a052a2b1a671a37180712170a1b8509896b772b6b276a1b5b2a5a285a18460748164806276b1607187b9519882b6619498645062724096b790b7b276607476b1b0714071724051b9b1976194967474918091))).map Grid.toRows)
private def box8141_14_gram126_run0 : Option (Grid 12) := box8141_14_gram126_run0Rows.map Grid.ofRows
private theorem box8141_14_gram126_run0_eq : (box8141_14_gram125_left.bind (run row8141Orientation.signs 32 0xa076a684a062a671a470a170a486a684a05276b1a671a271a071a1702170509872b6a486b2a561949864a0735062a052a2b1a671a37180712170a1b8509896b772b6b276a1b5b2a5a285a18460748164806276b1607187b9519882b6619498645062724096b790b7b276607476b1b0714071724051b9b1976194967474918091)) = box8141_14_gram126_run0 := by decide +kernel

private def box8141_14_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram126_run0.bind (run row8141Orientation.signs 32 0xa076a684a062a671a470a170a486a684a05276b1a671a271a071a1702170509872b6a486b2a561949864a0735062a052a2b1a671a37180712170a1b8509896b7))).map Grid.toRows)
private def box8141_14_gram126_run32 : Option (Grid 12) := box8141_14_gram126_run32Rows.map Grid.ofRows
private theorem box8141_14_gram126_run32_eq : (box8141_14_gram126_run0.bind (run row8141Orientation.signs 32 0xa076a684a062a671a470a170a486a684a05276b1a671a271a071a1702170509872b6a486b2a561949864a0735062a052a2b1a671a37180712170a1b8509896b7)) = box8141_14_gram126_run32 := by decide +kernel

private theorem box8141_14_gram126_run : box8141_14_gram125_left.bind (run row8141Orientation.signs 64 0xa076a684a062a671a470a170a486a684a05276b1a671a271a071a1702170509872b6a486b2a561949864a0735062a052a2b1a671a37180712170a1b8509896b772b6b276a1b5b2a5a285a18460748164806276b1607187b9519882b6619498645062724096b790b7b276607476b1b0714071724051b9b1976194967474918091) = box8141_14_gram126_run32 :=
  run_from_eq row8141Orientation.signs 32 32 0xa076a684a062a671a470a170a486a684a05276b1a671a271a071a1702170509872b6a486b2a561949864a0735062a052a2b1a671a37180712170a1b8509896b772b6b276a1b5b2a5a285a18460748164806276b1607187b9519882b6619498645062724096b790b7b276607476b1b0714071724051b9b1976194967474918091 box8141_14_gram126_run0_eq (box8141_14_gram126_run32_eq)

def box8141_14_gram126 : Tree 12 := .close 64 0xa076a684a062a671a470a170a486a684a05276b1a671a271a071a1702170509872b6a486b2a561949864a0735062a052a2b1a671a37180712170a1b8509896b772b6b276a1b5b2a5a285a18460748164806276b1607187b9519882b6619498645062724096b790b7b276607476b1b0714071724051b9b1976194967474918091
private theorem box8141_14_gram126_checked : box8141_14_gram126.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram125_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram126_run (by decide +kernel)

private def box8141_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram125_right.bind (run row8141Orientation.signs 26 0x549151905062607176b1619496b776b16194324053b950b896b793b776b1b3714371b071407151b8b197b1947491809193719071))).map Grid.toRows)
private def box8141_14_gram127_run0 : Option (Grid 12) := box8141_14_gram127_run0Rows.map Grid.ofRows
private theorem box8141_14_gram127_run0_eq : (box8141_14_gram125_right.bind (run row8141Orientation.signs 26 0x549151905062607176b1619496b776b16194324053b950b896b793b776b1b3714371b071407151b8b197b1947491809193719071)) = box8141_14_gram127_run0 := by decide +kernel

private theorem box8141_14_gram127_run : box8141_14_gram125_right.bind (run row8141Orientation.signs 26 0x549151905062607176b1619496b776b16194324053b950b896b793b776b1b3714371b071407151b8b197b1947491809193719071) = box8141_14_gram127_run0 :=
  box8141_14_gram127_run0_eq

private def box8141_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram127_run0 0 0 1 7 (66671493461072) false).map Grid.toRows)
private def box8141_14_gram127_left : Option (Grid 12) := box8141_14_gram127_leftRows.map Grid.ofRows
private theorem box8141_14_gram127_left_eq : splitChild? row8141Orientation.signs box8141_14_gram127_run0 0 0 1 7 (66671493461072) false = box8141_14_gram127_left := by decide +kernel

private def box8141_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram127_run0 0 0 1 7 (66671493461072) true).map Grid.toRows)
private def box8141_14_gram127_right : Option (Grid 12) := box8141_14_gram127_rightRows.map Grid.ofRows
private theorem box8141_14_gram127_right_eq : splitChild? row8141Orientation.signs box8141_14_gram127_run0 0 0 1 7 (66671493461072) true = box8141_14_gram127_right := by decide +kernel

private def box8141_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram127_left.bind (run row8141Orientation.signs 32 0x219551b2b2619241217072b6b2a5a271a1b551b2b261217072b6b2a5a271217072a5a27121707540a1b572a55493a2715190217075405340a1b572a5a28554935062607151907540534082b6b2765493506276b160715340724050b8619454935362506276b15491809163714371b071607140719041324051b896b7b19776b17491937143719071407170316520))).map Grid.toRows)
private def box8141_14_gram128_run0 : Option (Grid 12) := box8141_14_gram128_run0Rows.map Grid.ofRows
private theorem box8141_14_gram128_run0_eq : (box8141_14_gram127_left.bind (run row8141Orientation.signs 32 0x219551b2b2619241217072b6b2a5a271a1b551b2b261217072b6b2a5a271217072a5a27121707540a1b572a55493a2715190217075405340a1b572a5a28554935062607151907540534082b6b2765493506276b160715340724050b8619454935362506276b15491809163714371b071607140719041324051b896b7b19776b17491937143719071407170316520)) = box8141_14_gram128_run0 := by decide +kernel

private def box8141_14_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram128_run0.bind (run row8141Orientation.signs 32 0x219551b2b2619241217072b6b2a5a271a1b551b2b261217072b6b2a5a271217072a5a27121707540a1b572a55493a2715190217075405340a1b572a5a28554935062607151907540534082b6b276))).map Grid.toRows)
private def box8141_14_gram128_run32 : Option (Grid 12) := box8141_14_gram128_run32Rows.map Grid.ofRows
private theorem box8141_14_gram128_run32_eq : (box8141_14_gram128_run0.bind (run row8141Orientation.signs 32 0x219551b2b2619241217072b6b2a5a271a1b551b2b261217072b6b2a5a271217072a5a27121707540a1b572a55493a2715190217075405340a1b572a5a28554935062607151907540534082b6b276)) = box8141_14_gram128_run32 := by decide +kernel

private def box8141_14_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram128_run32.bind (run row8141Orientation.signs 7 0x219551b2b2619241217072b6b2a5))).map Grid.toRows)
private def box8141_14_gram128_run64 : Option (Grid 12) := box8141_14_gram128_run64Rows.map Grid.ofRows
private theorem box8141_14_gram128_run64_eq : (box8141_14_gram128_run32.bind (run row8141Orientation.signs 7 0x219551b2b2619241217072b6b2a5)) = box8141_14_gram128_run64 := by decide +kernel

private theorem box8141_14_gram128_run : box8141_14_gram127_left.bind (run row8141Orientation.signs 71 0x219551b2b2619241217072b6b2a5a271a1b551b2b261217072b6b2a5a271217072a5a27121707540a1b572a55493a2715190217075405340a1b572a5a28554935062607151907540534082b6b2765493506276b160715340724050b8619454935362506276b15491809163714371b071607140719041324051b896b7b19776b17491937143719071407170316520) = box8141_14_gram128_run64 :=
  run_from_eq row8141Orientation.signs 32 39 0x219551b2b2619241217072b6b2a5a271a1b551b2b261217072b6b2a5a271217072a5a27121707540a1b572a55493a2715190217075405340a1b572a5a28554935062607151907540534082b6b2765493506276b160715340724050b8619454935362506276b15491809163714371b071607140719041324051b896b7b19776b17491937143719071407170316520 box8141_14_gram128_run0_eq (run_from_eq row8141Orientation.signs 32 7 0x219551b2b2619241217072b6b2a5a271a1b551b2b261217072b6b2a5a271217072a5a27121707540a1b572a55493a2715190217075405340a1b572a5a28554935062607151907540534082b6b276 box8141_14_gram128_run32_eq (box8141_14_gram128_run64_eq))

def box8141_14_gram128 : Tree 12 := .close 71 0x219551b2b2619241217072b6b2a5a271a1b551b2b261217072b6b2a5a271217072a5a27121707540a1b572a55493a2715190217075405340a1b572a5a28554935062607151907540534082b6b2765493506276b160715340724050b8619454935362506276b15491809163714371b071607140719041324051b896b7b19776b17491937143719071407170316520
private theorem box8141_14_gram128_checked : box8141_14_gram128.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram127_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram128_run (by decide +kernel)

private def box8141_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram127_right.bind (run row8141Orientation.signs 32 0x712072b6b2a5219551b2a271b261217072b6b2a5a27121707240a1b5729592434371407151907540324051b850b893b790b7b19754935362506274918091b371937163714371b07190716071407170316520))).map Grid.toRows)
private def box8141_14_gram129_run0 : Option (Grid 12) := box8141_14_gram129_run0Rows.map Grid.ofRows
private theorem box8141_14_gram129_run0_eq : (box8141_14_gram127_right.bind (run row8141Orientation.signs 32 0x712072b6b2a5219551b2a271b261217072b6b2a5a27121707240a1b5729592434371407151907540324051b850b893b790b7b19754935362506274918091b371937163714371b07190716071407170316520)) = box8141_14_gram129_run0 := by decide +kernel

private def box8141_14_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram129_run0.bind (run row8141Orientation.signs 9 0x712072b6b2a5219551b2a271b261217072b6))).map Grid.toRows)
private def box8141_14_gram129_run32 : Option (Grid 12) := box8141_14_gram129_run32Rows.map Grid.ofRows
private theorem box8141_14_gram129_run32_eq : (box8141_14_gram129_run0.bind (run row8141Orientation.signs 9 0x712072b6b2a5219551b2a271b261217072b6)) = box8141_14_gram129_run32 := by decide +kernel

private theorem box8141_14_gram129_run : box8141_14_gram127_right.bind (run row8141Orientation.signs 41 0x712072b6b2a5219551b2a271b261217072b6b2a5a27121707240a1b5729592434371407151907540324051b850b893b790b7b19754935362506274918091b371937163714371b07190716071407170316520) = box8141_14_gram129_run32 :=
  run_from_eq row8141Orientation.signs 32 9 0x712072b6b2a5219551b2a271b261217072b6b2a5a27121707240a1b5729592434371407151907540324051b850b893b790b7b19754935362506274918091b371937163714371b07190716071407170316520 box8141_14_gram129_run0_eq (box8141_14_gram129_run32_eq)

def box8141_14_gram129 : Tree 12 := .close 41 0x712072b6b2a5219551b2a271b261217072b6b2a5a27121707240a1b5729592434371407151907540324051b850b893b790b7b19754935362506274918091b371937163714371b07190716071407170316520
private theorem box8141_14_gram129_checked : box8141_14_gram129.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram127_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram129_run (by decide +kernel)

def box8141_14_gram127 : Tree 12 := .split 26 0x549151905062607176b1619496b776b16194324053b950b896b793b776b1b3714371b071407151b8b197b1947491809193719071 1 7 (66671493461072) box8141_14_gram128 box8141_14_gram129
private theorem box8141_14_gram127_checked : box8141_14_gram127.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram125_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram127_run box8141_14_gram127_left_eq box8141_14_gram127_right_eq box8141_14_gram128_checked box8141_14_gram129_checked

def box8141_14_gram125 : Tree 12 := .split 14 0x806282b68196b2769041b370724096b776b1b471b071607140717031 1 9 (129149301596739) box8141_14_gram126 box8141_14_gram127
private theorem box8141_14_gram125_checked : box8141_14_gram125.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram124_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram125_run box8141_14_gram125_left_eq box8141_14_gram125_right_eq box8141_14_gram126_checked box8141_14_gram127_checked

private def box8141_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram124_right.bind (run row8141Orientation.signs 13 0x76b1806290b782b6b276b07160717240b1978196b194b4717031))).map Grid.toRows)
private def box8141_14_gram130_run0 : Option (Grid 12) := box8141_14_gram130_run0Rows.map Grid.ofRows
private theorem box8141_14_gram130_run0_eq : (box8141_14_gram124_right.bind (run row8141Orientation.signs 13 0x76b1806290b782b6b276b07160717240b1978196b194b4717031)) = box8141_14_gram130_run0 := by decide +kernel

private theorem box8141_14_gram130_run : box8141_14_gram124_right.bind (run row8141Orientation.signs 13 0x76b1806290b782b6b276b07160717240b1978196b194b4717031) = box8141_14_gram130_run0 :=
  box8141_14_gram130_run0_eq

private def box8141_14_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram130_run0 0 0 1 9 (129149301596739) false).map Grid.toRows)
private def box8141_14_gram130_left : Option (Grid 12) := box8141_14_gram130_leftRows.map Grid.ofRows
private theorem box8141_14_gram130_left_eq : splitChild? row8141Orientation.signs box8141_14_gram130_run0 0 0 1 9 (129149301596739) false = box8141_14_gram130_left := by decide +kernel

private def box8141_14_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram130_run0 0 0 1 9 (129149301596739) true).map Grid.toRows)
private def box8141_14_gram130_right : Option (Grid 12) := box8141_14_gram130_rightRows.map Grid.ofRows
private theorem box8141_14_gram130_right_eq : splitChild? row8141Orientation.signs box8141_14_gram130_run0 0 0 1 9 (129149301596739) true = box8141_14_gram130_right := by decide +kernel

private def box8141_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram130_left.bind (run row8141Orientation.signs 4 0x619496b7b194b491))).map Grid.toRows)
private def box8141_14_gram131_run0 : Option (Grid 12) := box8141_14_gram131_run0Rows.map Grid.ofRows
private theorem box8141_14_gram131_run0_eq : (box8141_14_gram130_left.bind (run row8141Orientation.signs 4 0x619496b7b194b491)) = box8141_14_gram131_run0 := by decide +kernel

private theorem box8141_14_gram131_run : box8141_14_gram130_left.bind (run row8141Orientation.signs 4 0x619496b7b194b491) = box8141_14_gram131_run0 :=
  box8141_14_gram131_run0_eq

private def box8141_14_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram131_run0 0 0 1 7 (72501205953744) false).map Grid.toRows)
private def box8141_14_gram131_left : Option (Grid 12) := box8141_14_gram131_leftRows.map Grid.ofRows
private theorem box8141_14_gram131_left_eq : splitChild? row8141Orientation.signs box8141_14_gram131_run0 0 0 1 7 (72501205953744) false = box8141_14_gram131_left := by decide +kernel

private def box8141_14_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram131_run0 0 0 1 7 (72501205953744) true).map Grid.toRows)
private def box8141_14_gram131_right : Option (Grid 12) := box8141_14_gram131_rightRows.map Grid.ofRows
private theorem box8141_14_gram131_right_eq : splitChild? row8141Orientation.signs box8141_14_gram131_run0 0 0 1 7 (72501205953744) true = box8141_14_gram131_right := by decide +kernel

private def box8141_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram131_left.bind (run row8141Orientation.signs 22 0x61948364536250625491637143716071904151903240652051b850b896b776b1749180914371907140717031))).map Grid.toRows)
private def box8141_14_gram132_run0 : Option (Grid 12) := box8141_14_gram132_run0Rows.map Grid.ofRows
private theorem box8141_14_gram132_run0_eq : (box8141_14_gram131_left.bind (run row8141Orientation.signs 22 0x61948364536250625491637143716071904151903240652051b850b896b776b1749180914371907140717031)) = box8141_14_gram132_run0 := by decide +kernel

private theorem box8141_14_gram132_run : box8141_14_gram131_left.bind (run row8141Orientation.signs 22 0x61948364536250625491637143716071904151903240652051b850b896b776b1749180914371907140717031) = box8141_14_gram132_run0 :=
  box8141_14_gram132_run0_eq

private def box8141_14_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram132_run0 0 0 1 9 (126728210101334) false).map Grid.toRows)
private def box8141_14_gram132_left : Option (Grid 12) := box8141_14_gram132_leftRows.map Grid.ofRows
private theorem box8141_14_gram132_left_eq : splitChild? row8141Orientation.signs box8141_14_gram132_run0 0 0 1 9 (126728210101334) false = box8141_14_gram132_left := by decide +kernel

private def box8141_14_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram132_run0 0 0 1 9 (126728210101334) true).map Grid.toRows)
private def box8141_14_gram132_right : Option (Grid 12) := box8141_14_gram132_rightRows.map Grid.ofRows
private theorem box8141_14_gram132_right_eq : splitChild? row8141Orientation.signs box8141_14_gram132_run0 0 0 1 9 (126728210101334) true = box8141_14_gram132_right := by decide +kernel

private def box8141_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram132_left.bind (run row8141Orientation.signs 18 0x219551b292b1b2612170724072b6b2a56174a24376b14371b197a487a387a37487647491))).map Grid.toRows)
private def box8141_14_gram133_run0 : Option (Grid 12) := box8141_14_gram133_run0Rows.map Grid.ofRows
private theorem box8141_14_gram133_run0_eq : (box8141_14_gram132_left.bind (run row8141Orientation.signs 18 0x219551b292b1b2612170724072b6b2a56174a24376b14371b197a487a387a37487647491)) = box8141_14_gram133_run0 := by decide +kernel

private theorem box8141_14_gram133_run : box8141_14_gram132_left.bind (run row8141Orientation.signs 18 0x219551b292b1b2612170724072b6b2a56174a24376b14371b197a487a387a37487647491) = box8141_14_gram133_run0 :=
  box8141_14_gram133_run0_eq

def box8141_14_gram133 : Tree 12 := .close 18 0x219551b292b1b2612170724072b6b2a56174a24376b14371b197a487a387a37487647491
private theorem box8141_14_gram133_checked : box8141_14_gram133.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram132_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram133_run (by decide +kernel)

private def box8141_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram132_right.bind (run row8141Orientation.signs 32 0x721072b6b2a5a2952195924351b2ba71a9714371a271b261519021703240a1b874a8b2a57295a1848764816492539243506276b14371a271607140712170754053407240324074a85398a1b5729561949864876483645493924396b176b150914371407151907540534051b850b8b197b097b19496745493749180914091937190715340))).map Grid.toRows)
private def box8141_14_gram134_run0 : Option (Grid 12) := box8141_14_gram134_run0Rows.map Grid.ofRows
private theorem box8141_14_gram134_run0_eq : (box8141_14_gram132_right.bind (run row8141Orientation.signs 32 0x721072b6b2a5a2952195924351b2ba71a9714371a271b261519021703240a1b874a8b2a57295a1848764816492539243506276b14371a271607140712170754053407240324074a85398a1b5729561949864876483645493924396b176b150914371407151907540534051b850b8b197b097b19496745493749180914091937190715340)) = box8141_14_gram134_run0 := by decide +kernel

private def box8141_14_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram134_run0.bind (run row8141Orientation.signs 32 0x721072b6b2a5a2952195924351b2ba71a9714371a271b261519021703240a1b874a8b2a57295a1848764816492539243506276b14371a271607140712170754053407240))).map Grid.toRows)
private def box8141_14_gram134_run32 : Option (Grid 12) := box8141_14_gram134_run32Rows.map Grid.ofRows
private theorem box8141_14_gram134_run32_eq : (box8141_14_gram134_run0.bind (run row8141Orientation.signs 32 0x721072b6b2a5a2952195924351b2ba71a9714371a271b261519021703240a1b874a8b2a57295a1848764816492539243506276b14371a271607140712170754053407240)) = box8141_14_gram134_run32 := by decide +kernel

private def box8141_14_gram134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram134_run32.bind (run row8141Orientation.signs 2 0x721072b6))).map Grid.toRows)
private def box8141_14_gram134_run64 : Option (Grid 12) := box8141_14_gram134_run64Rows.map Grid.ofRows
private theorem box8141_14_gram134_run64_eq : (box8141_14_gram134_run32.bind (run row8141Orientation.signs 2 0x721072b6)) = box8141_14_gram134_run64 := by decide +kernel

private theorem box8141_14_gram134_run : box8141_14_gram132_right.bind (run row8141Orientation.signs 66 0x721072b6b2a5a2952195924351b2ba71a9714371a271b261519021703240a1b874a8b2a57295a1848764816492539243506276b14371a271607140712170754053407240324074a85398a1b5729561949864876483645493924396b176b150914371407151907540534051b850b8b197b097b19496745493749180914091937190715340) = box8141_14_gram134_run64 :=
  run_from_eq row8141Orientation.signs 32 34 0x721072b6b2a5a2952195924351b2ba71a9714371a271b261519021703240a1b874a8b2a57295a1848764816492539243506276b14371a271607140712170754053407240324074a85398a1b5729561949864876483645493924396b176b150914371407151907540534051b850b8b197b097b19496745493749180914091937190715340 box8141_14_gram134_run0_eq (run_from_eq row8141Orientation.signs 32 2 0x721072b6b2a5a2952195924351b2ba71a9714371a271b261519021703240a1b874a8b2a57295a1848764816492539243506276b14371a271607140712170754053407240 box8141_14_gram134_run32_eq (box8141_14_gram134_run64_eq))

def box8141_14_gram134 : Tree 12 := .close 66 0x721072b6b2a5a2952195924351b2ba71a9714371a271b261519021703240a1b874a8b2a57295a1848764816492539243506276b14371a271607140712170754053407240324074a85398a1b5729561949864876483645493924396b176b150914371407151907540534051b850b8b197b097b19496745493749180914091937190715340
private theorem box8141_14_gram134_checked : box8141_14_gram134.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram132_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram134_run (by decide +kernel)

def box8141_14_gram132 : Tree 12 := .split 22 0x61948364536250625491637143716071904151903240652051b850b896b776b1749180914371907140717031 1 9 (126728210101334) box8141_14_gram133 box8141_14_gram134
private theorem box8141_14_gram132_checked : box8141_14_gram132.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram131_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram132_run box8141_14_gram132_left_eq box8141_14_gram132_right_eq box8141_14_gram133_checked box8141_14_gram134_checked

private def box8141_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram131_right.bind (run row8141Orientation.signs 32 0x219551b292b1b261217072b6b2a5a271a1702170a08772a5a243a07180717540a387a486a6848764836481645493a07376b1a67163715340724032405398a487a387a1b561948764836496b176b1549180915091637143714071519051b850b890b7b197a374749180919371b07190717031))).map Grid.toRows)
private def box8141_14_gram135_run0 : Option (Grid 12) := box8141_14_gram135_run0Rows.map Grid.ofRows
private theorem box8141_14_gram135_run0_eq : (box8141_14_gram131_right.bind (run row8141Orientation.signs 32 0x219551b292b1b261217072b6b2a5a271a1702170a08772a5a243a07180717540a387a486a6848764836481645493a07376b1a67163715340724032405398a487a387a1b561948764836496b176b1549180915091637143714071519051b850b890b7b197a374749180919371b07190717031)) = box8141_14_gram135_run0 := by decide +kernel

private def box8141_14_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram135_run0.bind (run row8141Orientation.signs 25 0x219551b292b1b261217072b6b2a5a271a1702170a08772a5a243a07180717540a387a486a6848764836481645493a07376b1))).map Grid.toRows)
private def box8141_14_gram135_run32 : Option (Grid 12) := box8141_14_gram135_run32Rows.map Grid.ofRows
private theorem box8141_14_gram135_run32_eq : (box8141_14_gram135_run0.bind (run row8141Orientation.signs 25 0x219551b292b1b261217072b6b2a5a271a1702170a08772a5a243a07180717540a387a486a6848764836481645493a07376b1)) = box8141_14_gram135_run32 := by decide +kernel

private theorem box8141_14_gram135_run : box8141_14_gram131_right.bind (run row8141Orientation.signs 57 0x219551b292b1b261217072b6b2a5a271a1702170a08772a5a243a07180717540a387a486a6848764836481645493a07376b1a67163715340724032405398a487a387a1b561948764836496b176b1549180915091637143714071519051b850b890b7b197a374749180919371b07190717031) = box8141_14_gram135_run32 :=
  run_from_eq row8141Orientation.signs 32 25 0x219551b292b1b261217072b6b2a5a271a1702170a08772a5a243a07180717540a387a486a6848764836481645493a07376b1a67163715340724032405398a487a387a1b561948764836496b176b1549180915091637143714071519051b850b890b7b197a374749180919371b07190717031 box8141_14_gram135_run0_eq (box8141_14_gram135_run32_eq)

def box8141_14_gram135 : Tree 12 := .close 57 0x219551b292b1b261217072b6b2a5a271a1702170a08772a5a243a07180717540a387a486a6848764836481645493a07376b1a67163715340724032405398a487a387a1b561948764836496b176b1549180915091637143714071519051b850b890b7b197a374749180919371b07190717031
private theorem box8141_14_gram135_checked : box8141_14_gram135.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram131_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram135_run (by decide +kernel)

def box8141_14_gram131 : Tree 12 := .split 4 0x619496b7b194b491 1 7 (72501205953744) box8141_14_gram132 box8141_14_gram135
private theorem box8141_14_gram131_checked : box8141_14_gram131.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram130_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram131_run box8141_14_gram131_left_eq box8141_14_gram131_right_eq box8141_14_gram132_checked box8141_14_gram135_checked

private def box8141_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram130_right.bind (run row8141Orientation.signs 23 0x605265b1509160715190652051baa1b8a1b5506276b165b15091519081b951b850b8b197b097b194809190716071))).map Grid.toRows)
private def box8141_14_gram136_run0 : Option (Grid 12) := box8141_14_gram136_run0Rows.map Grid.ofRows
private theorem box8141_14_gram136_run0_eq : (box8141_14_gram130_right.bind (run row8141Orientation.signs 23 0x605265b1509160715190652051baa1b8a1b5506276b165b15091519081b951b850b8b197b097b194809190716071)) = box8141_14_gram136_run0 := by decide +kernel

private theorem box8141_14_gram136_run : box8141_14_gram130_right.bind (run row8141Orientation.signs 23 0x605265b1509160715190652051baa1b8a1b5506276b165b15091519081b951b850b8b197b097b194809190716071) = box8141_14_gram136_run0 :=
  box8141_14_gram136_run0_eq

def box8141_14_gram136 : Tree 12 := .close 23 0x605265b1509160715190652051baa1b8a1b5506276b165b15091519081b951b850b8b197b097b194809190716071
private theorem box8141_14_gram136_checked : box8141_14_gram136.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram130_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram136_run (by decide +kernel)

def box8141_14_gram130 : Tree 12 := .split 13 0x76b1806290b782b6b276b07160717240b1978196b194b4717031 1 9 (129149301596739) box8141_14_gram131 box8141_14_gram136
private theorem box8141_14_gram130_checked : box8141_14_gram130.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram124_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram130_run box8141_14_gram130_left_eq box8141_14_gram130_right_eq box8141_14_gram131_checked box8141_14_gram136_checked

def box8141_14_gram124 : Tree 12 := .split 8 0xb194b471b194b471b49696b776b1b194 1 7 (69586349707408) box8141_14_gram125 box8141_14_gram130
private theorem box8141_14_gram124_checked : box8141_14_gram124.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram123_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram124_run box8141_14_gram124_left_eq box8141_14_gram124_right_eq box8141_14_gram125_checked box8141_14_gram130_checked

private def box8141_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram123_right.bind (run row8141Orientation.signs 15 0x619496b776b1619496b1b394b1944371b47051b8b197b097749193719071))).map Grid.toRows)
private def box8141_14_gram137_run0 : Option (Grid 12) := box8141_14_gram137_run0Rows.map Grid.ofRows
private theorem box8141_14_gram137_run0_eq : (box8141_14_gram123_right.bind (run row8141Orientation.signs 15 0x619496b776b1619496b1b394b1944371b47051b8b197b097749193719071)) = box8141_14_gram137_run0 := by decide +kernel

private theorem box8141_14_gram137_run : box8141_14_gram123_right.bind (run row8141Orientation.signs 15 0x619496b776b1619496b1b394b1944371b47051b8b197b097749193719071) = box8141_14_gram137_run0 :=
  box8141_14_gram137_run0_eq

private def box8141_14_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram137_run0 0 0 1 7 (69586349707408) false).map Grid.toRows)
private def box8141_14_gram137_left : Option (Grid 12) := box8141_14_gram137_leftRows.map Grid.ofRows
private theorem box8141_14_gram137_left_eq : splitChild? row8141Orientation.signs box8141_14_gram137_run0 0 0 1 7 (69586349707408) false = box8141_14_gram137_left := by decide +kernel

private def box8141_14_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram137_run0 0 0 1 7 (69586349707408) true).map Grid.toRows)
private def box8141_14_gram137_right : Option (Grid 12) := box8141_14_gram137_rightRows.map Grid.ofRows
private theorem box8141_14_gram137_right_eq : splitChild? row8141Orientation.signs box8141_14_gram137_run0 0 0 1 7 (69586349707408) true = box8141_14_gram137_right := by decide +kernel

private def box8141_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram137_left.bind (run row8141Orientation.signs 32 0xb2a5a2959243ba52ba71a9714371a271b26121703240a1b874a872b6a1b5b2a5876451b2a2714071b2612170724074a8a1b572958764925392434071519075405340324081b974a8539893b78397986487648364506296b176b154915091b3716371437160714071519053b951b890b7b1979674506276b174915091b3719371b071907160717031))).map Grid.toRows)
private def box8141_14_gram138_run0 : Option (Grid 12) := box8141_14_gram138_run0Rows.map Grid.ofRows
private theorem box8141_14_gram138_run0_eq : (box8141_14_gram137_left.bind (run row8141Orientation.signs 32 0xb2a5a2959243ba52ba71a9714371a271b26121703240a1b874a872b6a1b5b2a5876451b2a2714071b2612170724074a8a1b572958764925392434071519075405340324081b974a8539893b78397986487648364506296b176b154915091b3716371437160714071519053b951b890b7b1979674506276b174915091b3719371b071907160717031)) = box8141_14_gram138_run0 := by decide +kernel

private def box8141_14_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram138_run0.bind (run row8141Orientation.signs 32 0xb2a5a2959243ba52ba71a9714371a271b26121703240a1b874a872b6a1b5b2a5876451b2a2714071b2612170724074a8a1b572958764925392434071519075405340324081b974a8))).map Grid.toRows)
private def box8141_14_gram138_run32 : Option (Grid 12) := box8141_14_gram138_run32Rows.map Grid.ofRows
private theorem box8141_14_gram138_run32_eq : (box8141_14_gram138_run0.bind (run row8141Orientation.signs 32 0xb2a5a2959243ba52ba71a9714371a271b26121703240a1b874a872b6a1b5b2a5876451b2a2714071b2612170724074a8a1b572958764925392434071519075405340324081b974a8)) = box8141_14_gram138_run32 := by decide +kernel

private def box8141_14_gram138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram138_run32.bind (run row8141Orientation.signs 4 0xb2a5a2959243ba52))).map Grid.toRows)
private def box8141_14_gram138_run64 : Option (Grid 12) := box8141_14_gram138_run64Rows.map Grid.ofRows
private theorem box8141_14_gram138_run64_eq : (box8141_14_gram138_run32.bind (run row8141Orientation.signs 4 0xb2a5a2959243ba52)) = box8141_14_gram138_run64 := by decide +kernel

private theorem box8141_14_gram138_run : box8141_14_gram137_left.bind (run row8141Orientation.signs 68 0xb2a5a2959243ba52ba71a9714371a271b26121703240a1b874a872b6a1b5b2a5876451b2a2714071b2612170724074a8a1b572958764925392434071519075405340324081b974a8539893b78397986487648364506296b176b154915091b3716371437160714071519053b951b890b7b1979674506276b174915091b3719371b071907160717031) = box8141_14_gram138_run64 :=
  run_from_eq row8141Orientation.signs 32 36 0xb2a5a2959243ba52ba71a9714371a271b26121703240a1b874a872b6a1b5b2a5876451b2a2714071b2612170724074a8a1b572958764925392434071519075405340324081b974a8539893b78397986487648364506296b176b154915091b3716371437160714071519053b951b890b7b1979674506276b174915091b3719371b071907160717031 box8141_14_gram138_run0_eq (run_from_eq row8141Orientation.signs 32 4 0xb2a5a2959243ba52ba71a9714371a271b26121703240a1b874a872b6a1b5b2a5876451b2a2714071b2612170724074a8a1b572958764925392434071519075405340324081b974a8 box8141_14_gram138_run32_eq (box8141_14_gram138_run64_eq))

def box8141_14_gram138 : Tree 12 := .close 68 0xb2a5a2959243ba52ba71a9714371a271b26121703240a1b874a872b6a1b5b2a5876451b2a2714071b2612170724074a8a1b572958764925392434071519075405340324081b974a8539893b78397986487648364506296b176b154915091b3716371437160714071519053b951b890b7b1979674506276b174915091b3719371b071907160717031
private theorem box8141_14_gram138_checked : box8141_14_gram138.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram137_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram138_run (by decide +kernel)

private def box8141_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram137_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_14_gram139_run0 : Option (Grid 12) := box8141_14_gram139_run0Rows.map Grid.ofRows
private theorem box8141_14_gram139_run0_eq : (box8141_14_gram137_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_14_gram139_run0 := by decide +kernel

private theorem box8141_14_gram139_run : box8141_14_gram137_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_14_gram139_run0 :=
  box8141_14_gram139_run0_eq

def box8141_14_gram139 : Tree 12 := .close 1 0x9071
private theorem box8141_14_gram139_checked : box8141_14_gram139.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram137_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram139_run (by decide +kernel)

def box8141_14_gram137 : Tree 12 := .split 15 0x619496b776b1619496b1b394b1944371b47051b8b197b097749193719071 1 7 (69586349707408) box8141_14_gram138 box8141_14_gram139
private theorem box8141_14_gram137_checked : box8141_14_gram137.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram123_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram137_run box8141_14_gram137_left_eq box8141_14_gram137_right_eq box8141_14_gram138_checked box8141_14_gram139_checked

def box8141_14_gram123 : Tree 12 := .split 10 0xb470b062b0716071637076b1b197607140717031 1 9 (133991484587549) box8141_14_gram124 box8141_14_gram137
theorem box8141_14_gram123_checked : box8141_14_gram123.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram105_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram123_run box8141_14_gram123_left_eq box8141_14_gram123_right_eq box8141_14_gram124_checked box8141_14_gram137_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
