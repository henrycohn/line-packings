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
private def box8141_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram73_left.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
private def box8141_14_gram74_run0 : Option (Grid 12) := box8141_14_gram74_run0Rows.map Grid.ofRows
private theorem box8141_14_gram74_run0_eq : (box8141_14_gram73_left.bind (run row8141Orientation.signs 1 0xb194)) = box8141_14_gram74_run0 := by decide +kernel

private theorem box8141_14_gram74_run : box8141_14_gram73_left.bind (run row8141Orientation.signs 1 0xb194) = box8141_14_gram74_run0 :=
  box8141_14_gram74_run0_eq

private def box8141_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram74_run0 0 0 1 7 (40437787244052) false).map Grid.toRows)
private def box8141_14_gram74_left : Option (Grid 12) := box8141_14_gram74_leftRows.map Grid.ofRows
private theorem box8141_14_gram74_left_eq : splitChild? row8141Orientation.signs box8141_14_gram74_run0 0 0 1 7 (40437787244052) false = box8141_14_gram74_left := by decide +kernel

private def box8141_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram74_run0 0 0 1 7 (40437787244052) true).map Grid.toRows)
private def box8141_14_gram74_right : Option (Grid 12) := box8141_14_gram74_rightRows.map Grid.ofRows
private theorem box8141_14_gram74_right_eq : splitChild? row8141Orientation.signs box8141_14_gram74_run0 0 0 1 7 (40437787244052) true = box8141_14_gram74_right := by decide +kernel

private def box8141_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram74_left.bind (run row8141Orientation.signs 32 0xa684a671a47176b974a896b76197a1878196a4866194a184876481647691a67187b9a1b874a896b7b1968196619498648164967187b976b996b761949864967176b996b76194967176b996b796b176b1b197a173))).map Grid.toRows)
private def box8141_14_gram75_run0 : Option (Grid 12) := box8141_14_gram75_run0Rows.map Grid.ofRows
private theorem box8141_14_gram75_run0_eq : (box8141_14_gram74_left.bind (run row8141Orientation.signs 32 0xa684a671a47176b974a896b76197a1878196a4866194a184876481647691a67187b9a1b874a896b7b1968196619498648164967187b976b996b761949864967176b996b76194967176b996b796b176b1b197a173)) = box8141_14_gram75_run0 := by decide +kernel

private def box8141_14_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram75_run0.bind (run row8141Orientation.signs 10 0xa684a671a47176b974a896b76197a1878196a486))).map Grid.toRows)
private def box8141_14_gram75_run32 : Option (Grid 12) := box8141_14_gram75_run32Rows.map Grid.ofRows
private theorem box8141_14_gram75_run32_eq : (box8141_14_gram75_run0.bind (run row8141Orientation.signs 10 0xa684a671a47176b974a896b76197a1878196a486)) = box8141_14_gram75_run32 := by decide +kernel

private theorem box8141_14_gram75_run : box8141_14_gram74_left.bind (run row8141Orientation.signs 42 0xa684a671a47176b974a896b76197a1878196a4866194a184876481647691a67187b9a1b874a896b7b1968196619498648164967187b976b996b761949864967176b996b76194967176b996b796b176b1b197a173) = box8141_14_gram75_run32 :=
  run_from_eq row8141Orientation.signs 32 10 0xa684a671a47176b974a896b76197a1878196a4866194a184876481647691a67187b9a1b874a896b7b1968196619498648164967187b976b996b761949864967176b996b76194967176b996b796b176b1b197a173 box8141_14_gram75_run0_eq (box8141_14_gram75_run32_eq)

def box8141_14_gram75 : Tree 12 := .close 42 0xa684a671a47176b974a896b76197a1878196a4866194a184876481647691a67187b9a1b874a896b7b1968196619498648164967187b976b996b761949864967176b996b76194967176b996b796b176b1b197a173
private theorem box8141_14_gram75_checked : box8141_14_gram75.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram74_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram75_run (by decide +kernel)

private def box8141_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram74_right.bind (run row8141Orientation.signs 8 0x6370b062607196b776b1b19781747031))).map Grid.toRows)
private def box8141_14_gram76_run0 : Option (Grid 12) := box8141_14_gram76_run0Rows.map Grid.ofRows
private theorem box8141_14_gram76_run0_eq : (box8141_14_gram74_right.bind (run row8141Orientation.signs 8 0x6370b062607196b776b1b19781747031)) = box8141_14_gram76_run0 := by decide +kernel

private theorem box8141_14_gram76_run : box8141_14_gram74_right.bind (run row8141Orientation.signs 8 0x6370b062607196b776b1b19781747031) = box8141_14_gram76_run0 :=
  box8141_14_gram76_run0_eq

private def box8141_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram76_run0 0 0 1 9 (133991484587549) false).map Grid.toRows)
private def box8141_14_gram76_left : Option (Grid 12) := box8141_14_gram76_leftRows.map Grid.ofRows
private theorem box8141_14_gram76_left_eq : splitChild? row8141Orientation.signs box8141_14_gram76_run0 0 0 1 9 (133991484587549) false = box8141_14_gram76_left := by decide +kernel

private def box8141_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram76_run0 0 0 1 9 (133991484587549) true).map Grid.toRows)
private def box8141_14_gram76_right : Option (Grid 12) := box8141_14_gram76_rightRows.map Grid.ofRows
private theorem box8141_14_gram76_right_eq : splitChild? row8141Orientation.signs box8141_14_gram76_run0 0 0 1 9 (133991484587549) true = box8141_14_gram76_right := by decide +kernel

private def box8141_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram76_left.bind (run row8141Orientation.signs 32 0x42a7a297a486a2957295a6849263a6716371724076b9a9b8a1b874a8a49896b7a1956194a184986487648164967176b9a9b8519896b781946194986481649671324076b996b76194637476b196714371407176b951b9b19796747491))).map Grid.toRows)
private def box8141_14_gram77_run0 : Option (Grid 12) := box8141_14_gram77_run0Rows.map Grid.ofRows
private theorem box8141_14_gram77_run0_eq : (box8141_14_gram76_left.bind (run row8141Orientation.signs 32 0x42a7a297a486a2957295a6849263a6716371724076b9a9b8a1b874a8a49896b7a1956194a184986487648164967176b9a9b8519896b781946194986481649671324076b996b76194637476b196714371407176b951b9b19796747491)) = box8141_14_gram77_run0 := by decide +kernel

private def box8141_14_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram77_run0.bind (run row8141Orientation.signs 14 0x42a7a297a486a2957295a6849263a6716371724076b9a9b8a1b874a8))).map Grid.toRows)
private def box8141_14_gram77_run32 : Option (Grid 12) := box8141_14_gram77_run32Rows.map Grid.ofRows
private theorem box8141_14_gram77_run32_eq : (box8141_14_gram77_run0.bind (run row8141Orientation.signs 14 0x42a7a297a486a2957295a6849263a6716371724076b9a9b8a1b874a8)) = box8141_14_gram77_run32 := by decide +kernel

private theorem box8141_14_gram77_run : box8141_14_gram76_left.bind (run row8141Orientation.signs 46 0x42a7a297a486a2957295a6849263a6716371724076b9a9b8a1b874a8a49896b7a1956194a184986487648164967176b9a9b8519896b781946194986481649671324076b996b76194637476b196714371407176b951b9b19796747491) = box8141_14_gram77_run32 :=
  run_from_eq row8141Orientation.signs 32 14 0x42a7a297a486a2957295a6849263a6716371724076b9a9b8a1b874a8a49896b7a1956194a184986487648164967176b9a9b8519896b781946194986481649671324076b996b76194637476b196714371407176b951b9b19796747491 box8141_14_gram77_run0_eq (box8141_14_gram77_run32_eq)

def box8141_14_gram77 : Tree 12 := .close 46 0x42a7a297a486a2957295a6849263a6716371724076b9a9b8a1b874a8a49896b7a1956194a184986487648164967176b9a9b8519896b781946194986481649671324076b996b76194637476b196714371407176b951b9b19796747491
private theorem box8141_14_gram77_checked : box8141_14_gram77.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram76_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram77_run (by decide +kernel)

private def box8141_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram76_right.bind (run row8141Orientation.signs 1 0xb198))).map Grid.toRows)
private def box8141_14_gram78_run0 : Option (Grid 12) := box8141_14_gram78_run0Rows.map Grid.ofRows
private theorem box8141_14_gram78_run0_eq : (box8141_14_gram76_right.bind (run row8141Orientation.signs 1 0xb198)) = box8141_14_gram78_run0 := by decide +kernel

private theorem box8141_14_gram78_run : box8141_14_gram76_right.bind (run row8141Orientation.signs 1 0xb198) = box8141_14_gram78_run0 :=
  box8141_14_gram78_run0_eq

private def box8141_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram78_run0 0 0 1 7 (46267499736723) false).map Grid.toRows)
private def box8141_14_gram78_left : Option (Grid 12) := box8141_14_gram78_leftRows.map Grid.ofRows
private theorem box8141_14_gram78_left_eq : splitChild? row8141Orientation.signs box8141_14_gram78_run0 0 0 1 7 (46267499736723) false = box8141_14_gram78_left := by decide +kernel

private def box8141_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram78_run0 0 0 1 7 (46267499736723) true).map Grid.toRows)
private def box8141_14_gram78_right : Option (Grid 12) := box8141_14_gram78_rightRows.map Grid.ofRows
private theorem box8141_14_gram78_right_eq : splitChild? row8141Orientation.signs box8141_14_gram78_run0 0 0 1 7 (46267499736723) true = box8141_14_gram78_right := by decide +kernel

private def box8141_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram78_left.bind (run row8141Orientation.signs 32 0x72b6b2a5a2959263ba716371a2712170724076b9a9b8a1b874a896b772956194a1849864816492639671637187b976b9a1b9a9b896b7819661946174986476b19671324096b76374617476b175b143714071b197617476b1749193717031))).map Grid.toRows)
private def box8141_14_gram79_run0 : Option (Grid 12) := box8141_14_gram79_run0Rows.map Grid.ofRows
private theorem box8141_14_gram79_run0_eq : (box8141_14_gram78_left.bind (run row8141Orientation.signs 32 0x72b6b2a5a2959263ba716371a2712170724076b9a9b8a1b874a896b772956194a1849864816492639671637187b976b9a1b9a9b896b7819661946174986476b19671324096b76374617476b175b143714071b197617476b1749193717031)) = box8141_14_gram79_run0 := by decide +kernel

private def box8141_14_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram79_run0.bind (run row8141Orientation.signs 15 0x72b6b2a5a2959263ba716371a2712170724076b9a9b8a1b874a896b77295))).map Grid.toRows)
private def box8141_14_gram79_run32 : Option (Grid 12) := box8141_14_gram79_run32Rows.map Grid.ofRows
private theorem box8141_14_gram79_run32_eq : (box8141_14_gram79_run0.bind (run row8141Orientation.signs 15 0x72b6b2a5a2959263ba716371a2712170724076b9a9b8a1b874a896b77295)) = box8141_14_gram79_run32 := by decide +kernel

private theorem box8141_14_gram79_run : box8141_14_gram78_left.bind (run row8141Orientation.signs 47 0x72b6b2a5a2959263ba716371a2712170724076b9a9b8a1b874a896b772956194a1849864816492639671637187b976b9a1b9a9b896b7819661946174986476b19671324096b76374617476b175b143714071b197617476b1749193717031) = box8141_14_gram79_run32 :=
  run_from_eq row8141Orientation.signs 32 15 0x72b6b2a5a2959263ba716371a2712170724076b9a9b8a1b874a896b772956194a1849864816492639671637187b976b9a1b9a9b896b7819661946174986476b19671324096b76374617476b175b143714071b197617476b1749193717031 box8141_14_gram79_run0_eq (box8141_14_gram79_run32_eq)

def box8141_14_gram79 : Tree 12 := .close 47 0x72b6b2a5a2959263ba716371a2712170724076b9a9b8a1b874a896b772956194a1849864816492639671637187b976b9a1b9a9b896b7819661946174986476b19671324096b76374617476b175b143714071b197617476b1749193717031
private theorem box8141_14_gram79_checked : box8141_14_gram79.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram78_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram79_run (by decide +kernel)

private def box8141_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram78_right.bind (run row8141Orientation.signs 19 0x53b9819661946174b371b370637096b776b1b07151b9b197b194b470b0977491907140717031))).map Grid.toRows)
private def box8141_14_gram80_run0 : Option (Grid 12) := box8141_14_gram80_run0Rows.map Grid.ofRows
private theorem box8141_14_gram80_run0_eq : (box8141_14_gram78_right.bind (run row8141Orientation.signs 19 0x53b9819661946174b371b370637096b776b1b07151b9b197b194b470b0977491907140717031)) = box8141_14_gram80_run0 := by decide +kernel

private theorem box8141_14_gram80_run : box8141_14_gram78_right.bind (run row8141Orientation.signs 19 0x53b9819661946174b371b370637096b776b1b07151b9b197b194b470b0977491907140717031) = box8141_14_gram80_run0 :=
  box8141_14_gram80_run0_eq

private def box8141_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram80_run0 0 0 1 9 (138833667578358) false).map Grid.toRows)
private def box8141_14_gram80_left : Option (Grid 12) := box8141_14_gram80_leftRows.map Grid.ofRows
private theorem box8141_14_gram80_left_eq : splitChild? row8141Orientation.signs box8141_14_gram80_run0 0 0 1 9 (138833667578358) false = box8141_14_gram80_left := by decide +kernel

private def box8141_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram80_run0 0 0 1 9 (138833667578358) true).map Grid.toRows)
private def box8141_14_gram80_right : Option (Grid 12) := box8141_14_gram80_rightRows.map Grid.ofRows
private theorem box8141_14_gram80_right_eq : splitChild? row8141Orientation.signs box8141_14_gram80_run0 0 0 1 9 (138833667578358) true = box8141_14_gram80_right := by decide +kernel

private def box8141_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram80_left.bind (run row8141Orientation.signs 32 0x72959263925353626591937163715190756072403240652076b974a853985198509896b793b763b78076617498648764836481649263506276b19671b3716371437180716071407176b996b7b1976194617476b17491967190719041))).map Grid.toRows)
private def box8141_14_gram81_run0 : Option (Grid 12) := box8141_14_gram81_run0Rows.map Grid.ofRows
private theorem box8141_14_gram81_run0_eq : (box8141_14_gram80_left.bind (run row8141Orientation.signs 32 0x72959263925353626591937163715190756072403240652076b974a853985198509896b793b763b78076617498648764836481649263506276b19671b3716371437180716071407176b996b7b1976194617476b17491967190719041)) = box8141_14_gram81_run0 := by decide +kernel

private def box8141_14_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram81_run0.bind (run row8141Orientation.signs 14 0x72959263925353626591937163715190756072403240652076b974a8))).map Grid.toRows)
private def box8141_14_gram81_run32 : Option (Grid 12) := box8141_14_gram81_run32Rows.map Grid.ofRows
private theorem box8141_14_gram81_run32_eq : (box8141_14_gram81_run0.bind (run row8141Orientation.signs 14 0x72959263925353626591937163715190756072403240652076b974a8)) = box8141_14_gram81_run32 := by decide +kernel

private theorem box8141_14_gram81_run : box8141_14_gram80_left.bind (run row8141Orientation.signs 46 0x72959263925353626591937163715190756072403240652076b974a853985198509896b793b763b78076617498648764836481649263506276b19671b3716371437180716071407176b996b7b1976194617476b17491967190719041) = box8141_14_gram81_run32 :=
  run_from_eq row8141Orientation.signs 32 14 0x72959263925353626591937163715190756072403240652076b974a853985198509896b793b763b78076617498648764836481649263506276b19671b3716371437180716071407176b996b7b1976194617476b17491967190719041 box8141_14_gram81_run0_eq (box8141_14_gram81_run32_eq)

def box8141_14_gram81 : Tree 12 := .close 46 0x72959263925353626591937163715190756072403240652076b974a853985198509896b793b763b78076617498648764836481649263506276b19671b3716371437180716071407176b996b7b1976194617476b17491967190719041
private theorem box8141_14_gram81_checked : box8141_14_gram81.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram81_run (by decide +kernel)

private def box8141_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram80_right.bind (run row8141Orientation.signs 16 0x64a8a671a1b8a1b5a1846174816476b15198b19761749864816496b176b17491))).map Grid.toRows)
private def box8141_14_gram82_run0 : Option (Grid 12) := box8141_14_gram82_run0Rows.map Grid.ofRows
private theorem box8141_14_gram82_run0_eq : (box8141_14_gram80_right.bind (run row8141Orientation.signs 16 0x64a8a671a1b8a1b5a1846174816476b15198b19761749864816496b176b17491)) = box8141_14_gram82_run0 := by decide +kernel

private theorem box8141_14_gram82_run : box8141_14_gram80_right.bind (run row8141Orientation.signs 16 0x64a8a671a1b8a1b5a1846174816476b15198b19761749864816496b176b17491) = box8141_14_gram82_run0 :=
  box8141_14_gram82_run0_eq

def box8141_14_gram82 : Tree 12 := .close 16 0x64a8a671a1b8a1b5a1846174816476b15198b19761749864816496b176b17491
private theorem box8141_14_gram82_checked : box8141_14_gram82.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram80_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram82_run (by decide +kernel)

def box8141_14_gram80 : Tree 12 := .split 19 0x53b9819661946174b371b370637096b776b1b07151b9b197b194b470b0977491907140717031 1 9 (138833667578358) box8141_14_gram81 box8141_14_gram82
private theorem box8141_14_gram80_checked : box8141_14_gram80.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram78_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram80_run box8141_14_gram80_left_eq box8141_14_gram80_right_eq box8141_14_gram81_checked box8141_14_gram82_checked

def box8141_14_gram78 : Tree 12 := .split 1 0xb198 1 7 (46267499736723) box8141_14_gram79 box8141_14_gram80
private theorem box8141_14_gram78_checked : box8141_14_gram78.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram76_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram78_run box8141_14_gram78_left_eq box8141_14_gram78_right_eq box8141_14_gram79_checked box8141_14_gram80_checked

def box8141_14_gram76 : Tree 12 := .split 8 0x6370b062607196b776b1b19781747031 1 9 (133991484587549) box8141_14_gram77 box8141_14_gram78
private theorem box8141_14_gram76_checked : box8141_14_gram76.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram74_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram76_run box8141_14_gram76_left_eq box8141_14_gram76_right_eq box8141_14_gram77_checked box8141_14_gram78_checked

def box8141_14_gram74 : Tree 12 := .split 1 0xb194 1 7 (40437787244052) box8141_14_gram75 box8141_14_gram76
theorem box8141_14_gram74_checked : box8141_14_gram74.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram73_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram74_run box8141_14_gram74_left_eq box8141_14_gram74_right_eq box8141_14_gram75_checked box8141_14_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
