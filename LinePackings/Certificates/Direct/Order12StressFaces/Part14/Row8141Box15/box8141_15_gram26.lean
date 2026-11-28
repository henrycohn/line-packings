module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

/-! # Gram checks for row 8141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram16_right.bind (run row8141Orientation.signs 9 0x6370b098b0628062607176b1b198b1978091))).map Grid.toRows)
private def box8141_15_gram26_run0 : Option (Grid 12) := box8141_15_gram26_run0Rows.map Grid.ofRows
private theorem box8141_15_gram26_run0_eq : (box8141_15_gram16_right.bind (run row8141Orientation.signs 9 0x6370b098b0628062607176b1b198b1978091)) = box8141_15_gram26_run0 := by decide +kernel

private theorem box8141_15_gram26_run : box8141_15_gram16_right.bind (run row8141Orientation.signs 9 0x6370b098b0628062607176b1b198b1978091) = box8141_15_gram26_run0 :=
  box8141_15_gram26_run0_eq

private def box8141_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram26_run0 0 0 1 7 (76309329737020) false).map Grid.toRows)
private def box8141_15_gram26_left : Option (Grid 12) := box8141_15_gram26_leftRows.map Grid.ofRows
private theorem box8141_15_gram26_left_eq : splitChild? row8141Orientation.signs box8141_15_gram26_run0 0 0 1 7 (76309329737020) false = box8141_15_gram26_left := by decide +kernel

private def box8141_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram26_run0 0 0 1 7 (76309329737020) true).map Grid.toRows)
private def box8141_15_gram26_right : Option (Grid 12) := box8141_15_gram26_rightRows.map Grid.ofRows
private theorem box8141_15_gram26_right_eq : splitChild? row8141Orientation.signs box8141_15_gram26_run0 0 0 1 7 (76309329737020) true = box8141_15_gram26_right := by decide +kernel

private def box8141_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram26_left.bind (run row8141Orientation.signs 15 0xb173b37081b996b7b19476b1b471b071b194b473b173b3704371b0717031))).map Grid.toRows)
private def box8141_15_gram27_run0 : Option (Grid 12) := box8141_15_gram27_run0Rows.map Grid.ofRows
private theorem box8141_15_gram27_run0_eq : (box8141_15_gram26_left.bind (run row8141Orientation.signs 15 0xb173b37081b996b7b19476b1b471b071b194b473b173b3704371b0717031)) = box8141_15_gram27_run0 := by decide +kernel

private theorem box8141_15_gram27_run : box8141_15_gram26_left.bind (run row8141Orientation.signs 15 0xb173b37081b996b7b19476b1b471b071b194b473b173b3704371b0717031) = box8141_15_gram27_run0 :=
  box8141_15_gram27_run0_eq

private def box8141_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram27_run0 0 0 1 9 (120363432251267) false).map Grid.toRows)
private def box8141_15_gram27_left : Option (Grid 12) := box8141_15_gram27_leftRows.map Grid.ofRows
private theorem box8141_15_gram27_left_eq : splitChild? row8141Orientation.signs box8141_15_gram27_run0 0 0 1 9 (120363432251267) false = box8141_15_gram27_left := by decide +kernel

private def box8141_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram27_run0 0 0 1 9 (120363432251267) true).map Grid.toRows)
private def box8141_15_gram27_right : Option (Grid 12) := box8141_15_gram27_rightRows.map Grid.ofRows
private theorem box8141_15_gram27_right_eq : splitChild? row8141Orientation.signs box8141_15_gram27_run0 0 0 1 9 (120363432251267) true = box8141_15_gram27_right := by decide +kernel

private def box8141_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram27_left.bind (run row8141Orientation.signs 32 0xa176a684a1848164a470a187a4866194a684a05276b1a2b1ba71a6712170a1b8a498509896b772b6b276b2a5a184617498648164a173a243506276b18091967172403240a487a3876194617460748764836476b18371637143719071407174b9a9b896b790b7619461749864816476b1b49150b896b7b1976194967476b17491))).map Grid.toRows)
private def box8141_15_gram28_run0 : Option (Grid 12) := box8141_15_gram28_run0Rows.map Grid.ofRows
private theorem box8141_15_gram28_run0_eq : (box8141_15_gram27_left.bind (run row8141Orientation.signs 32 0xa176a684a1848164a470a187a4866194a684a05276b1a2b1ba71a6712170a1b8a498509896b772b6b276b2a5a184617498648164a173a243506276b18091967172403240a487a3876194617460748764836476b18371637143719071407174b9a9b896b790b7619461749864816476b1b49150b896b7b1976194967476b17491)) = box8141_15_gram28_run0 := by decide +kernel

private def box8141_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram28_run0.bind (run row8141Orientation.signs 32 0xa176a684a1848164a470a187a4866194a684a05276b1a2b1ba71a6712170a1b8a498509896b772b6b276b2a5a184617498648164a173a243506276b180919671))).map Grid.toRows)
private def box8141_15_gram28_run32 : Option (Grid 12) := box8141_15_gram28_run32Rows.map Grid.ofRows
private theorem box8141_15_gram28_run32_eq : (box8141_15_gram28_run0.bind (run row8141Orientation.signs 32 0xa176a684a1848164a470a187a4866194a684a05276b1a2b1ba71a6712170a1b8a498509896b772b6b276b2a5a184617498648164a173a243506276b180919671)) = box8141_15_gram28_run32 := by decide +kernel

private theorem box8141_15_gram28_run : box8141_15_gram27_left.bind (run row8141Orientation.signs 64 0xa176a684a1848164a470a187a4866194a684a05276b1a2b1ba71a6712170a1b8a498509896b772b6b276b2a5a184617498648164a173a243506276b18091967172403240a487a3876194617460748764836476b18371637143719071407174b9a9b896b790b7619461749864816476b1b49150b896b7b1976194967476b17491) = box8141_15_gram28_run32 :=
  run_from_eq row8141Orientation.signs 32 32 0xa176a684a1848164a470a187a4866194a684a05276b1a2b1ba71a6712170a1b8a498509896b772b6b276b2a5a184617498648164a173a243506276b18091967172403240a487a3876194617460748764836476b18371637143719071407174b9a9b896b790b7619461749864816476b1b49150b896b7b1976194967476b17491 box8141_15_gram28_run0_eq (box8141_15_gram28_run32_eq)

def box8141_15_gram28 : Tree 12 := .close 64 0xa176a684a1848164a470a187a4866194a684a05276b1a2b1ba71a6712170a1b8a498509896b772b6b276b2a5a184617498648164a173a243506276b18091967172403240a487a3876194617460748764836476b18371637143719071407174b9a9b896b790b7619461749864816476b1b49150b896b7b1976194967476b17491
private theorem box8141_15_gram28_checked : box8141_15_gram28.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram28_run (by decide +kernel)

private def box8141_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram27_right.bind (run row8141Orientation.signs 7 0x8164619496b776b1b197b194b491))).map Grid.toRows)
private def box8141_15_gram29_run0 : Option (Grid 12) := box8141_15_gram29_run0Rows.map Grid.ofRows
private theorem box8141_15_gram29_run0_eq : (box8141_15_gram27_right.bind (run row8141Orientation.signs 7 0x8164619496b776b1b197b194b491)) = box8141_15_gram29_run0 := by decide +kernel

private theorem box8141_15_gram29_run : box8141_15_gram27_right.bind (run row8141Orientation.signs 7 0x8164619496b776b1b197b194b491) = box8141_15_gram29_run0 :=
  box8141_15_gram29_run0_eq

private def box8141_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram29_run0 0 0 1 7 (72992689895347) false).map Grid.toRows)
private def box8141_15_gram29_left : Option (Grid 12) := box8141_15_gram29_leftRows.map Grid.ofRows
private theorem box8141_15_gram29_left_eq : splitChild? row8141Orientation.signs box8141_15_gram29_run0 0 0 1 7 (72992689895347) false = box8141_15_gram29_left := by decide +kernel

private def box8141_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram29_run0 0 0 1 7 (72992689895347) true).map Grid.toRows)
private def box8141_15_gram29_right : Option (Grid 12) := box8141_15_gram29_rightRows.map Grid.ofRows
private theorem box8141_15_gram29_right_eq : splitChild? row8141Orientation.signs box8141_15_gram29_run0 0 0 1 7 (72992689895347) true = box8141_15_gram29_right := by decide +kernel

private def box8141_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram29_left.bind (run row8141Orientation.signs 32 0xa684a671a480a470a17080a7a187a052a271a0712170a1b8509872b6b2a5a1848164a173a243a0435062809190717240324090b7a487a3876194607487648364a07376b1837163714371b071407150b896b7b19776b174917031))).map Grid.toRows)
private def box8141_15_gram30_run0 : Option (Grid 12) := box8141_15_gram30_run0Rows.map Grid.ofRows
private theorem box8141_15_gram30_run0_eq : (box8141_15_gram29_left.bind (run row8141Orientation.signs 32 0xa684a671a480a470a17080a7a187a052a271a0712170a1b8509872b6b2a5a1848164a173a243a0435062809190717240324090b7a487a3876194607487648364a07376b1837163714371b071407150b896b7b19776b174917031)) = box8141_15_gram30_run0 := by decide +kernel

private def box8141_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram30_run0.bind (run row8141Orientation.signs 13 0xa684a671a480a470a17080a7a187a052a271a0712170a1b85098))).map Grid.toRows)
private def box8141_15_gram30_run32 : Option (Grid 12) := box8141_15_gram30_run32Rows.map Grid.ofRows
private theorem box8141_15_gram30_run32_eq : (box8141_15_gram30_run0.bind (run row8141Orientation.signs 13 0xa684a671a480a470a17080a7a187a052a271a0712170a1b85098)) = box8141_15_gram30_run32 := by decide +kernel

private theorem box8141_15_gram30_run : box8141_15_gram29_left.bind (run row8141Orientation.signs 45 0xa684a671a480a470a17080a7a187a052a271a0712170a1b8509872b6b2a5a1848164a173a243a0435062809190717240324090b7a487a3876194607487648364a07376b1837163714371b071407150b896b7b19776b174917031) = box8141_15_gram30_run32 :=
  run_from_eq row8141Orientation.signs 32 13 0xa684a671a480a470a17080a7a187a052a271a0712170a1b8509872b6b2a5a1848164a173a243a0435062809190717240324090b7a487a3876194607487648364a07376b1837163714371b071407150b896b7b19776b174917031 box8141_15_gram30_run0_eq (box8141_15_gram30_run32_eq)

def box8141_15_gram30 : Tree 12 := .close 45 0xa684a671a480a470a17080a7a187a052a271a0712170a1b8509872b6b2a5a1848164a173a243a0435062809190717240324090b7a487a3876194607487648364a07376b1837163714371b071407150b896b7b19776b174917031
private theorem box8141_15_gram30_checked : box8141_15_gram30.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram30_run (by decide +kernel)

private def box8141_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram29_right.bind (run row8141Orientation.signs 12 0x836476b16371619496b776b143719041b197749140717031))).map Grid.toRows)
private def box8141_15_gram31_run0 : Option (Grid 12) := box8141_15_gram31_run0Rows.map Grid.ofRows
private theorem box8141_15_gram31_run0_eq : (box8141_15_gram29_right.bind (run row8141Orientation.signs 12 0x836476b16371619496b776b143719041b197749140717031)) = box8141_15_gram31_run0 := by decide +kernel

private theorem box8141_15_gram31_run : box8141_15_gram29_right.bind (run row8141Orientation.signs 12 0x836476b16371619496b776b143719041b197749140717031) = box8141_15_gram31_run0 :=
  box8141_15_gram31_run0_eq

private def box8141_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram31_run0 0 0 1 9 (122729563985628) false).map Grid.toRows)
private def box8141_15_gram31_left : Option (Grid 12) := box8141_15_gram31_leftRows.map Grid.ofRows
private theorem box8141_15_gram31_left_eq : splitChild? row8141Orientation.signs box8141_15_gram31_run0 0 0 1 9 (122729563985628) false = box8141_15_gram31_left := by decide +kernel

private def box8141_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram31_run0 0 0 1 9 (122729563985628) true).map Grid.toRows)
private def box8141_15_gram31_right : Option (Grid 12) := box8141_15_gram31_rightRows.map Grid.ofRows
private theorem box8141_15_gram31_right_eq : splitChild? row8141Orientation.signs box8141_15_gram31_run0 0 0 1 9 (122729563985628) true = box8141_15_gram31_right := by decide +kernel

private def box8141_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram31_left.bind (run row8141Orientation.signs 32 0x506265915091519051ba509896b780a7a187a08780956194967461746074986487645062a05276b18091ba71a2719071407172402140a1b874a8509896b790b7a18461746074986487648164a17376b1b07180714071b197a387b19461949674876474918371))).map Grid.toRows)
private def box8141_15_gram32_run0 : Option (Grid 12) := box8141_15_gram32_run0Rows.map Grid.ofRows
private theorem box8141_15_gram32_run0_eq : (box8141_15_gram31_left.bind (run row8141Orientation.signs 32 0x506265915091519051ba509896b780a7a187a08780956194967461746074986487645062a05276b18091ba71a2719071407172402140a1b874a8509896b790b7a18461746074986487648164a17376b1b07180714071b197a387b19461949674876474918371)) = box8141_15_gram32_run0 := by decide +kernel

private def box8141_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram32_run0.bind (run row8141Orientation.signs 19 0x506265915091519051ba509896b780a7a187a08780956194967461746074986487645062a052))).map Grid.toRows)
private def box8141_15_gram32_run32 : Option (Grid 12) := box8141_15_gram32_run32Rows.map Grid.ofRows
private theorem box8141_15_gram32_run32_eq : (box8141_15_gram32_run0.bind (run row8141Orientation.signs 19 0x506265915091519051ba509896b780a7a187a08780956194967461746074986487645062a052)) = box8141_15_gram32_run32 := by decide +kernel

private theorem box8141_15_gram32_run : box8141_15_gram31_left.bind (run row8141Orientation.signs 51 0x506265915091519051ba509896b780a7a187a08780956194967461746074986487645062a05276b18091ba71a2719071407172402140a1b874a8509896b790b7a18461746074986487648164a17376b1b07180714071b197a387b19461949674876474918371) = box8141_15_gram32_run32 :=
  run_from_eq row8141Orientation.signs 32 19 0x506265915091519051ba509896b780a7a187a08780956194967461746074986487645062a05276b18091ba71a2719071407172402140a1b874a8509896b790b7a18461746074986487648164a17376b1b07180714071b197a387b19461949674876474918371 box8141_15_gram32_run0_eq (box8141_15_gram32_run32_eq)

def box8141_15_gram32 : Tree 12 := .close 51 0x506265915091519051ba509896b780a7a187a08780956194967461746074986487645062a05276b18091ba71a2719071407172402140a1b874a8509896b790b7a18461746074986487648164a17376b1b07180714071b197a387b19461949674876474918371
private theorem box8141_15_gram32_checked : box8141_15_gram32.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram32_run (by decide +kernel)

private def box8141_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram31_right.bind (run row8141Orientation.signs 19 0xa073a387a1b5a18487648364816476b16371619496b14371519051b850b8b197b19474919071))).map Grid.toRows)
private def box8141_15_gram33_run0 : Option (Grid 12) := box8141_15_gram33_run0Rows.map Grid.ofRows
private theorem box8141_15_gram33_run0_eq : (box8141_15_gram31_right.bind (run row8141Orientation.signs 19 0xa073a387a1b5a18487648364816476b16371619496b14371519051b850b8b197b19474919071)) = box8141_15_gram33_run0 := by decide +kernel

private theorem box8141_15_gram33_run : box8141_15_gram31_right.bind (run row8141Orientation.signs 19 0xa073a387a1b5a18487648364816476b16371619496b14371519051b850b8b197b19474919071) = box8141_15_gram33_run0 :=
  box8141_15_gram33_run0_eq

private def box8141_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram33_run0 0 0 1 7 (74651009816183) false).map Grid.toRows)
private def box8141_15_gram33_left : Option (Grid 12) := box8141_15_gram33_leftRows.map Grid.ofRows
private theorem box8141_15_gram33_left_eq : splitChild? row8141Orientation.signs box8141_15_gram33_run0 0 0 1 7 (74651009816183) false = box8141_15_gram33_left := by decide +kernel

private def box8141_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram33_run0 0 0 1 7 (74651009816183) true).map Grid.toRows)
private def box8141_15_gram33_right : Option (Grid 12) := box8141_15_gram33_rightRows.map Grid.ofRows
private theorem box8141_15_gram33_right_eq : splitChild? row8141Orientation.signs box8141_15_gram33_run0 0 0 1 7 (74651009816183) true = box8141_15_gram33_right := by decide +kernel

private def box8141_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram33_left.bind (run row8141Orientation.signs 23 0x219551b292b1b2612170724072b642b6b2a5a27121707240a1b8b491a170b197a087876476b1a071807140717031))).map Grid.toRows)
private def box8141_15_gram34_run0 : Option (Grid 12) := box8141_15_gram34_run0Rows.map Grid.ofRows
private theorem box8141_15_gram34_run0_eq : (box8141_15_gram33_left.bind (run row8141Orientation.signs 23 0x219551b292b1b2612170724072b642b6b2a5a27121707240a1b8b491a170b197a087876476b1a071807140717031)) = box8141_15_gram34_run0 := by decide +kernel

private theorem box8141_15_gram34_run : box8141_15_gram33_left.bind (run row8141Orientation.signs 23 0x219551b292b1b2612170724072b642b6b2a5a27121707240a1b8b491a170b197a087876476b1a071807140717031) = box8141_15_gram34_run0 :=
  box8141_15_gram34_run0_eq

def box8141_15_gram34 : Tree 12 := .close 23 0x219551b292b1b2612170724072b642b6b2a5a27121707240a1b8b491a170b197a087876476b1a071807140717031
private theorem box8141_15_gram34_checked : box8141_15_gram34.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram34_run (by decide +kernel)

private def box8141_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram33_right.bind (run row8141Orientation.signs 32 0x21b992a5a295219551b292b1a971a271b2615190a9702170a1b872b6b2a5a052a271a17072402140b197a087876476b17491809150914091a971a07190718071407172617031))).map Grid.toRows)
private def box8141_15_gram35_run0 : Option (Grid 12) := box8141_15_gram35_run0Rows.map Grid.ofRows
private theorem box8141_15_gram35_run0_eq : (box8141_15_gram33_right.bind (run row8141Orientation.signs 32 0x21b992a5a295219551b292b1a971a271b2615190a9702170a1b872b6b2a5a052a271a17072402140b197a087876476b17491809150914091a971a07190718071407172617031)) = box8141_15_gram35_run0 := by decide +kernel

private def box8141_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram35_run0.bind (run row8141Orientation.signs 3 0x21b992a5a295))).map Grid.toRows)
private def box8141_15_gram35_run32 : Option (Grid 12) := box8141_15_gram35_run32Rows.map Grid.ofRows
private theorem box8141_15_gram35_run32_eq : (box8141_15_gram35_run0.bind (run row8141Orientation.signs 3 0x21b992a5a295)) = box8141_15_gram35_run32 := by decide +kernel

private theorem box8141_15_gram35_run : box8141_15_gram33_right.bind (run row8141Orientation.signs 35 0x21b992a5a295219551b292b1a971a271b2615190a9702170a1b872b6b2a5a052a271a17072402140b197a087876476b17491809150914091a971a07190718071407172617031) = box8141_15_gram35_run32 :=
  run_from_eq row8141Orientation.signs 32 3 0x21b992a5a295219551b292b1a971a271b2615190a9702170a1b872b6b2a5a052a271a17072402140b197a087876476b17491809150914091a971a07190718071407172617031 box8141_15_gram35_run0_eq (box8141_15_gram35_run32_eq)

def box8141_15_gram35 : Tree 12 := .close 35 0x21b992a5a295219551b292b1a971a271b2615190a9702170a1b872b6b2a5a052a271a17072402140b197a087876476b17491809150914091a971a07190718071407172617031
private theorem box8141_15_gram35_checked : box8141_15_gram35.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram35_run (by decide +kernel)

def box8141_15_gram33 : Tree 12 := .split 19 0xa073a387a1b5a18487648364816476b16371619496b14371519051b850b8b197b19474919071 1 7 (74651009816183) box8141_15_gram34 box8141_15_gram35
private theorem box8141_15_gram33_checked : box8141_15_gram33.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram33_run box8141_15_gram33_left_eq box8141_15_gram33_right_eq box8141_15_gram34_checked box8141_15_gram35_checked

def box8141_15_gram31 : Tree 12 := .split 12 0x836476b16371619496b776b143719041b197749140717031 1 9 (122729563985628) box8141_15_gram32 box8141_15_gram33
private theorem box8141_15_gram31_checked : box8141_15_gram31.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram31_run box8141_15_gram31_left_eq box8141_15_gram31_right_eq box8141_15_gram32_checked box8141_15_gram33_checked

def box8141_15_gram29 : Tree 12 := .split 7 0x8164619496b776b1b197b194b491 1 7 (72992689895347) box8141_15_gram30 box8141_15_gram31
private theorem box8141_15_gram29_checked : box8141_15_gram29.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram29_run box8141_15_gram29_left_eq box8141_15_gram29_right_eq box8141_15_gram30_checked box8141_15_gram31_checked

def box8141_15_gram27 : Tree 12 := .split 15 0xb173b37081b996b7b19476b1b471b071b194b473b173b3704371b0717031 1 9 (120363432251267) box8141_15_gram28 box8141_15_gram29
private theorem box8141_15_gram27_checked : box8141_15_gram27.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram27_run box8141_15_gram27_left_eq box8141_15_gram27_right_eq box8141_15_gram28_checked box8141_15_gram29_checked

private def box8141_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram26_right.bind (run row8141Orientation.signs 11 0xb470b194b071b47081b951b8b197b097907140717031))).map Grid.toRows)
private def box8141_15_gram36_run0 : Option (Grid 12) := box8141_15_gram36_run0Rows.map Grid.ofRows
private theorem box8141_15_gram36_run0_eq : (box8141_15_gram26_right.bind (run row8141Orientation.signs 11 0xb470b194b071b47081b951b8b197b097907140717031)) = box8141_15_gram36_run0 := by decide +kernel

private theorem box8141_15_gram36_run : box8141_15_gram26_right.bind (run row8141Orientation.signs 11 0xb470b194b071b47081b951b8b197b097907140717031) = box8141_15_gram36_run0 :=
  box8141_15_gram36_run0_eq

private def box8141_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram36_run0 0 0 1 9 (120363432251267) false).map Grid.toRows)
private def box8141_15_gram36_left : Option (Grid 12) := box8141_15_gram36_leftRows.map Grid.ofRows
private theorem box8141_15_gram36_left_eq : splitChild? row8141Orientation.signs box8141_15_gram36_run0 0 0 1 9 (120363432251267) false = box8141_15_gram36_left := by decide +kernel

private def box8141_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram36_run0 0 0 1 9 (120363432251267) true).map Grid.toRows)
private def box8141_15_gram36_right : Option (Grid 12) := box8141_15_gram36_rightRows.map Grid.ofRows
private theorem box8141_15_gram36_right_eq : splitChild? row8141Orientation.signs box8141_15_gram36_run0 0 0 1 9 (120363432251267) true = box8141_15_gram36_right := by decide +kernel

private def box8141_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram36_left.bind (run row8141Orientation.signs 2 0xb194b491))).map Grid.toRows)
private def box8141_15_gram37_run0 : Option (Grid 12) := box8141_15_gram37_run0Rows.map Grid.ofRows
private theorem box8141_15_gram37_run0_eq : (box8141_15_gram36_left.bind (run row8141Orientation.signs 2 0xb194b491)) = box8141_15_gram37_run0 := by decide +kernel

private theorem box8141_15_gram37_run : box8141_15_gram36_left.bind (run row8141Orientation.signs 2 0xb194b491) = box8141_15_gram37_run0 :=
  box8141_15_gram37_run0_eq

private def box8141_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram37_run0 0 0 1 7 (79625969578693) false).map Grid.toRows)
private def box8141_15_gram37_left : Option (Grid 12) := box8141_15_gram37_leftRows.map Grid.ofRows
private theorem box8141_15_gram37_left_eq : splitChild? row8141Orientation.signs box8141_15_gram37_run0 0 0 1 7 (79625969578693) false = box8141_15_gram37_left := by decide +kernel

private def box8141_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram37_run0 0 0 1 7 (79625969578693) true).map Grid.toRows)
private def box8141_15_gram37_right : Option (Grid 12) := box8141_15_gram37_rightRows.map Grid.ofRows
private theorem box8141_15_gram37_right_eq : splitChild? row8141Orientation.signs box8141_15_gram37_run0 0 0 1 7 (79625969578693) true = box8141_15_gram37_right := by decide +kernel

private def box8141_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram37_left.bind (run row8141Orientation.signs 12 0x8364816496b776b163716194437196b7b19776b174917031))).map Grid.toRows)
private def box8141_15_gram38_run0 : Option (Grid 12) := box8141_15_gram38_run0Rows.map Grid.ofRows
private theorem box8141_15_gram38_run0_eq : (box8141_15_gram37_left.bind (run row8141Orientation.signs 12 0x8364816496b776b163716194437196b7b19776b174917031)) = box8141_15_gram38_run0 := by decide +kernel

private theorem box8141_15_gram38_run : box8141_15_gram37_left.bind (run row8141Orientation.signs 12 0x8364816496b776b163716194437196b7b19776b174917031) = box8141_15_gram38_run0 :=
  box8141_15_gram38_run0_eq

private def box8141_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram38_run0 0 0 1 9 (117997300516906) false).map Grid.toRows)
private def box8141_15_gram38_left : Option (Grid 12) := box8141_15_gram38_leftRows.map Grid.ofRows
private theorem box8141_15_gram38_left_eq : splitChild? row8141Orientation.signs box8141_15_gram38_run0 0 0 1 9 (117997300516906) false = box8141_15_gram38_left := by decide +kernel

private def box8141_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram38_run0 0 0 1 9 (117997300516906) true).map Grid.toRows)
private def box8141_15_gram38_right : Option (Grid 12) := box8141_15_gram38_rightRows.map Grid.ofRows
private theorem box8141_15_gram38_right_eq : splitChild? row8141Orientation.signs box8141_15_gram38_run0 0 0 1 9 (117997300516906) true = box8141_15_gram38_right := by decide +kernel

private def box8141_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram38_left.bind (run row8141Orientation.signs 28 0x712021a7a18772b6b2a58764816476b1ba71a27172402140a1b874a8a184617487648164a17376b14071b197a38761946174876474918371))).map Grid.toRows)
private def box8141_15_gram39_run0 : Option (Grid 12) := box8141_15_gram39_run0Rows.map Grid.ofRows
private theorem box8141_15_gram39_run0_eq : (box8141_15_gram38_left.bind (run row8141Orientation.signs 28 0x712021a7a18772b6b2a58764816476b1ba71a27172402140a1b874a8a184617487648164a17376b14071b197a38761946174876474918371)) = box8141_15_gram39_run0 := by decide +kernel

private theorem box8141_15_gram39_run : box8141_15_gram38_left.bind (run row8141Orientation.signs 28 0x712021a7a18772b6b2a58764816476b1ba71a27172402140a1b874a8a184617487648164a17376b14071b197a38761946174876474918371) = box8141_15_gram39_run0 :=
  box8141_15_gram39_run0_eq

def box8141_15_gram39 : Tree 12 := .close 28 0x712021a7a18772b6b2a58764816476b1ba71a27172402140a1b874a8a184617487648164a17376b14071b197a38761946174876474918371
private theorem box8141_15_gram39_checked : box8141_15_gram39.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram39_run (by decide +kernel)

private def box8141_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram38_right.bind (run row8141Orientation.signs 14 0x619451989864816496b776b150915198b197b1946194986490719641))).map Grid.toRows)
private def box8141_15_gram40_run0 : Option (Grid 12) := box8141_15_gram40_run0Rows.map Grid.ofRows
private theorem box8141_15_gram40_run0_eq : (box8141_15_gram38_right.bind (run row8141Orientation.signs 14 0x619451989864816496b776b150915198b197b1946194986490719641)) = box8141_15_gram40_run0 := by decide +kernel

private theorem box8141_15_gram40_run : box8141_15_gram38_right.bind (run row8141Orientation.signs 14 0x619451989864816496b776b150915198b197b1946194986490719641) = box8141_15_gram40_run0 :=
  box8141_15_gram40_run0_eq

private def box8141_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram40_run0 0 0 1 7 (77967649657856) false).map Grid.toRows)
private def box8141_15_gram40_left : Option (Grid 12) := box8141_15_gram40_leftRows.map Grid.ofRows
private theorem box8141_15_gram40_left_eq : splitChild? row8141Orientation.signs box8141_15_gram40_run0 0 0 1 7 (77967649657856) false = box8141_15_gram40_left := by decide +kernel

private def box8141_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram40_run0 0 0 1 7 (77967649657856) true).map Grid.toRows)
private def box8141_15_gram40_right : Option (Grid 12) := box8141_15_gram40_rightRows.map Grid.ofRows
private theorem box8141_15_gram40_right_eq : splitChild? row8141Orientation.signs box8141_15_gram40_run0 0 0 1 7 (77967649657856) true = box8141_15_gram40_right := by decide +kernel

private def box8141_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram40_left.bind (run row8141Orientation.signs 24 0xa27172412170724074a8a18772b642b6b2a5876476b1a2b1b491ba712140a1b8b197a1b5a18481647491407170315190))).map Grid.toRows)
private def box8141_15_gram41_run0 : Option (Grid 12) := box8141_15_gram41_run0Rows.map Grid.ofRows
private theorem box8141_15_gram41_run0_eq : (box8141_15_gram40_left.bind (run row8141Orientation.signs 24 0xa27172412170724074a8a18772b642b6b2a5876476b1a2b1b491ba712140a1b8b197a1b5a18481647491407170315190)) = box8141_15_gram41_run0 := by decide +kernel

private theorem box8141_15_gram41_run : box8141_15_gram40_left.bind (run row8141Orientation.signs 24 0xa27172412170724074a8a18772b642b6b2a5876476b1a2b1b491ba712140a1b8b197a1b5a18481647491407170315190) = box8141_15_gram41_run0 :=
  box8141_15_gram41_run0_eq

def box8141_15_gram41 : Tree 12 := .close 24 0xa27172412170724074a8a18772b642b6b2a5876476b1a2b1b491ba712140a1b8b197a1b5a18481647491407170315190
private theorem box8141_15_gram41_checked : box8141_15_gram41.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram41_run (by decide +kernel)

private def box8141_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram40_right.bind (run row8141Orientation.signs 32 0x219551b292b1b2615190b1702170721090b7219551b250b2b06292b1b26151902170724072b642b6b2a5a2435091a471a371a1b8a1b5a184816460715190324051986194986496b176b1b491407196419041b1977491907140717031))).map Grid.toRows)
private def box8141_15_gram42_run0 : Option (Grid 12) := box8141_15_gram42_run0Rows.map Grid.ofRows
private theorem box8141_15_gram42_run0_eq : (box8141_15_gram40_right.bind (run row8141Orientation.signs 32 0x219551b292b1b2615190b1702170721090b7219551b250b2b06292b1b26151902170724072b642b6b2a5a2435091a471a371a1b8a1b5a184816460715190324051986194986496b176b1b491407196419041b1977491907140717031)) = box8141_15_gram42_run0 := by decide +kernel

private def box8141_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram42_run0.bind (run row8141Orientation.signs 14 0x219551b292b1b2615190b1702170721090b7219551b250b2b06292b1))).map Grid.toRows)
private def box8141_15_gram42_run32 : Option (Grid 12) := box8141_15_gram42_run32Rows.map Grid.ofRows
private theorem box8141_15_gram42_run32_eq : (box8141_15_gram42_run0.bind (run row8141Orientation.signs 14 0x219551b292b1b2615190b1702170721090b7219551b250b2b06292b1)) = box8141_15_gram42_run32 := by decide +kernel

private theorem box8141_15_gram42_run : box8141_15_gram40_right.bind (run row8141Orientation.signs 46 0x219551b292b1b2615190b1702170721090b7219551b250b2b06292b1b26151902170724072b642b6b2a5a2435091a471a371a1b8a1b5a184816460715190324051986194986496b176b1b491407196419041b1977491907140717031) = box8141_15_gram42_run32 :=
  run_from_eq row8141Orientation.signs 32 14 0x219551b292b1b2615190b1702170721090b7219551b250b2b06292b1b26151902170724072b642b6b2a5a2435091a471a371a1b8a1b5a184816460715190324051986194986496b176b1b491407196419041b1977491907140717031 box8141_15_gram42_run0_eq (box8141_15_gram42_run32_eq)

def box8141_15_gram42 : Tree 12 := .close 46 0x219551b292b1b2615190b1702170721090b7219551b250b2b06292b1b26151902170724072b642b6b2a5a2435091a471a371a1b8a1b5a184816460715190324051986194986496b176b1b491407196419041b1977491907140717031
private theorem box8141_15_gram42_checked : box8141_15_gram42.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram42_run (by decide +kernel)

def box8141_15_gram40 : Tree 12 := .split 14 0x619451989864816496b776b150915198b197b1946194986490719641 1 7 (77967649657856) box8141_15_gram41 box8141_15_gram42
private theorem box8141_15_gram40_checked : box8141_15_gram40.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram40_run box8141_15_gram40_left_eq box8141_15_gram40_right_eq box8141_15_gram41_checked box8141_15_gram42_checked

def box8141_15_gram38 : Tree 12 := .split 12 0x8364816496b776b163716194437196b7b19776b174917031 1 9 (117997300516906) box8141_15_gram39 box8141_15_gram40
private theorem box8141_15_gram38_checked : box8141_15_gram38.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram38_run box8141_15_gram38_left_eq box8141_15_gram38_right_eq box8141_15_gram39_checked box8141_15_gram40_checked

private def box8141_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram37_right.bind (run row8141Orientation.signs 5 0x619496b1b19790717031))).map Grid.toRows)
private def box8141_15_gram43_run0 : Option (Grid 12) := box8141_15_gram43_run0Rows.map Grid.ofRows
private theorem box8141_15_gram43_run0_eq : (box8141_15_gram37_right.bind (run row8141Orientation.signs 5 0x619496b1b19790717031)) = box8141_15_gram43_run0 := by decide +kernel

private theorem box8141_15_gram43_run : box8141_15_gram37_right.bind (run row8141Orientation.signs 5 0x619496b1b19790717031) = box8141_15_gram43_run0 :=
  box8141_15_gram43_run0_eq

private def box8141_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram43_run0 0 0 1 9 (117997300516906) false).map Grid.toRows)
private def box8141_15_gram43_left : Option (Grid 12) := box8141_15_gram43_leftRows.map Grid.ofRows
private theorem box8141_15_gram43_left_eq : splitChild? row8141Orientation.signs box8141_15_gram43_run0 0 0 1 9 (117997300516906) false = box8141_15_gram43_left := by decide +kernel

private def box8141_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram43_run0 0 0 1 9 (117997300516906) true).map Grid.toRows)
private def box8141_15_gram43_right : Option (Grid 12) := box8141_15_gram43_rightRows.map Grid.ofRows
private theorem box8141_15_gram43_right_eq : splitChild? row8141Orientation.signs box8141_15_gram43_run0 0 0 1 9 (117997300516906) true = box8141_15_gram43_right := by decide +kernel

private def box8141_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram43_left.bind (run row8141Orientation.signs 32 0x219551b2b16292b1b261217051a772a472b14291b26121707520a48692a572a4a684a486a2b5a6844291a671b261a970a170217090b7a48692a5a684b062a062a671a2717261a970a170217090b772b6a486b2a5a684b062a052a671a2717261a170217072b6a486b2a5a684a052a971a671a471a271a071a1b8a170a087a07180716071a1b5a1848164a073519021705198a387619498648364816496b176b15091837163714371726196415190724087b95198b194619498648764816496b176b17491409196419041))).map Grid.toRows)
private def box8141_15_gram44_run0 : Option (Grid 12) := box8141_15_gram44_run0Rows.map Grid.ofRows
private theorem box8141_15_gram44_run0_eq : (box8141_15_gram43_left.bind (run row8141Orientation.signs 32 0x219551b2b16292b1b261217051a772a472b14291b26121707520a48692a572a4a684a486a2b5a6844291a671b261a970a170217090b7a48692a5a684b062a062a671a2717261a970a170217090b772b6a486b2a5a684b062a052a671a2717261a170217072b6a486b2a5a684a052a971a671a471a271a071a1b8a170a087a07180716071a1b5a1848164a073519021705198a387619498648364816496b176b15091837163714371726196415190724087b95198b194619498648764816496b176b17491409196419041)) = box8141_15_gram44_run0 := by decide +kernel

private def box8141_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram44_run0.bind (run row8141Orientation.signs 32 0x219551b2b16292b1b261217051a772a472b14291b26121707520a48692a572a4a684a486a2b5a6844291a671b261a970a170217090b7a48692a5a684b062a062a671a2717261a970a170217090b772b6a486b2a5a684b062a052a671a2717261a170217072b6a486b2a5a684a052a971a671a471a271a071a1b8a170a087a07180716071a1b5a1848164))).map Grid.toRows)
private def box8141_15_gram44_run32 : Option (Grid 12) := box8141_15_gram44_run32Rows.map Grid.ofRows
private theorem box8141_15_gram44_run32_eq : (box8141_15_gram44_run0.bind (run row8141Orientation.signs 32 0x219551b2b16292b1b261217051a772a472b14291b26121707520a48692a572a4a684a486a2b5a6844291a671b261a970a170217090b7a48692a5a684b062a062a671a2717261a970a170217090b772b6a486b2a5a684b062a052a671a2717261a170217072b6a486b2a5a684a052a971a671a471a271a071a1b8a170a087a07180716071a1b5a1848164)) = box8141_15_gram44_run32 := by decide +kernel

private def box8141_15_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram44_run32.bind (run row8141Orientation.signs 32 0x219551b2b16292b1b261217051a772a472b14291b26121707520a48692a572a4a684a486a2b5a6844291a671b261a970a170217090b7a48692a5a684b062a062a671a2717261a970a170))).map Grid.toRows)
private def box8141_15_gram44_run64 : Option (Grid 12) := box8141_15_gram44_run64Rows.map Grid.ofRows
private theorem box8141_15_gram44_run64_eq : (box8141_15_gram44_run32.bind (run row8141Orientation.signs 32 0x219551b2b16292b1b261217051a772a472b14291b26121707520a48692a572a4a684a486a2b5a6844291a671b261a970a170217090b7a48692a5a684b062a062a671a2717261a970a170)) = box8141_15_gram44_run64 := by decide +kernel

private def box8141_15_gram44_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram44_run64.bind (run row8141Orientation.signs 5 0x219551b2b16292b1b261))).map Grid.toRows)
private def box8141_15_gram44_run96 : Option (Grid 12) := box8141_15_gram44_run96Rows.map Grid.ofRows
private theorem box8141_15_gram44_run96_eq : (box8141_15_gram44_run64.bind (run row8141Orientation.signs 5 0x219551b2b16292b1b261)) = box8141_15_gram44_run96 := by decide +kernel

private theorem box8141_15_gram44_run : box8141_15_gram43_left.bind (run row8141Orientation.signs 101 0x219551b2b16292b1b261217051a772a472b14291b26121707520a48692a572a4a684a486a2b5a6844291a671b261a970a170217090b7a48692a5a684b062a062a671a2717261a970a170217090b772b6a486b2a5a684b062a052a671a2717261a170217072b6a486b2a5a684a052a971a671a471a271a071a1b8a170a087a07180716071a1b5a1848164a073519021705198a387619498648364816496b176b15091837163714371726196415190724087b95198b194619498648764816496b176b17491409196419041) = box8141_15_gram44_run96 :=
  run_from_eq row8141Orientation.signs 32 69 0x219551b2b16292b1b261217051a772a472b14291b26121707520a48692a572a4a684a486a2b5a6844291a671b261a970a170217090b7a48692a5a684b062a062a671a2717261a970a170217090b772b6a486b2a5a684b062a052a671a2717261a170217072b6a486b2a5a684a052a971a671a471a271a071a1b8a170a087a07180716071a1b5a1848164a073519021705198a387619498648364816496b176b15091837163714371726196415190724087b95198b194619498648764816496b176b17491409196419041 box8141_15_gram44_run0_eq (run_from_eq row8141Orientation.signs 32 37 0x219551b2b16292b1b261217051a772a472b14291b26121707520a48692a572a4a684a486a2b5a6844291a671b261a970a170217090b7a48692a5a684b062a062a671a2717261a970a170217090b772b6a486b2a5a684b062a052a671a2717261a170217072b6a486b2a5a684a052a971a671a471a271a071a1b8a170a087a07180716071a1b5a1848164 box8141_15_gram44_run32_eq (run_from_eq row8141Orientation.signs 32 5 0x219551b2b16292b1b261217051a772a472b14291b26121707520a48692a572a4a684a486a2b5a6844291a671b261a970a170217090b7a48692a5a684b062a062a671a2717261a970a170 box8141_15_gram44_run64_eq (box8141_15_gram44_run96_eq)))

def box8141_15_gram44 : Tree 12 := .close 101 0x219551b2b16292b1b261217051a772a472b14291b26121707520a48692a572a4a684a486a2b5a6844291a671b261a970a170217090b7a48692a5a684b062a062a671a2717261a970a170217090b772b6a486b2a5a684b062a052a671a2717261a170217072b6a486b2a5a684a052a971a671a471a271a071a1b8a170a087a07180716071a1b5a1848164a073519021705198a387619498648364816496b176b15091837163714371726196415190724087b95198b194619498648764816496b176b17491409196419041
private theorem box8141_15_gram44_checked : box8141_15_gram44.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram44_run (by decide +kernel)

private def box8141_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram43_right.bind (run row8141Orientation.signs 29 0x219551b292b1b26151902170726072b6b2a55091a2716071519021707260a1b8a1b5a184816476b16071726151986194986496b176b1b1979641))).map Grid.toRows)
private def box8141_15_gram45_run0 : Option (Grid 12) := box8141_15_gram45_run0Rows.map Grid.ofRows
private theorem box8141_15_gram45_run0_eq : (box8141_15_gram43_right.bind (run row8141Orientation.signs 29 0x219551b292b1b26151902170726072b6b2a55091a2716071519021707260a1b8a1b5a184816476b16071726151986194986496b176b1b1979641)) = box8141_15_gram45_run0 := by decide +kernel

private theorem box8141_15_gram45_run : box8141_15_gram43_right.bind (run row8141Orientation.signs 29 0x219551b292b1b26151902170726072b6b2a55091a2716071519021707260a1b8a1b5a184816476b16071726151986194986496b176b1b1979641) = box8141_15_gram45_run0 :=
  box8141_15_gram45_run0_eq

def box8141_15_gram45 : Tree 12 := .close 29 0x219551b292b1b26151902170726072b6b2a55091a2716071519021707260a1b8a1b5a184816476b16071726151986194986496b176b1b1979641
private theorem box8141_15_gram45_checked : box8141_15_gram45.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram45_run (by decide +kernel)

def box8141_15_gram43 : Tree 12 := .split 5 0x619496b1b19790717031 1 9 (117997300516906) box8141_15_gram44 box8141_15_gram45
private theorem box8141_15_gram43_checked : box8141_15_gram43.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram43_run box8141_15_gram43_left_eq box8141_15_gram43_right_eq box8141_15_gram44_checked box8141_15_gram45_checked

def box8141_15_gram37 : Tree 12 := .split 2 0xb194b491 1 7 (79625969578693) box8141_15_gram38 box8141_15_gram43
private theorem box8141_15_gram37_checked : box8141_15_gram37.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram37_run box8141_15_gram37_left_eq box8141_15_gram37_right_eq box8141_15_gram38_checked box8141_15_gram43_checked

private def box8141_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram36_right.bind (run row8141Orientation.signs 2 0xb194b491))).map Grid.toRows)
private def box8141_15_gram46_run0 : Option (Grid 12) := box8141_15_gram46_run0Rows.map Grid.ofRows
private theorem box8141_15_gram46_run0_eq : (box8141_15_gram36_right.bind (run row8141Orientation.signs 2 0xb194b491)) = box8141_15_gram46_run0 := by decide +kernel

private theorem box8141_15_gram46_run : box8141_15_gram36_right.bind (run row8141Orientation.signs 2 0xb194b491) = box8141_15_gram46_run0 :=
  box8141_15_gram46_run0_eq

private def box8141_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram46_run0 0 0 1 7 (79625969578693) false).map Grid.toRows)
private def box8141_15_gram46_left : Option (Grid 12) := box8141_15_gram46_leftRows.map Grid.ofRows
private theorem box8141_15_gram46_left_eq : splitChild? row8141Orientation.signs box8141_15_gram46_run0 0 0 1 7 (79625969578693) false = box8141_15_gram46_left := by decide +kernel

private def box8141_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram46_run0 0 0 1 7 (79625969578693) true).map Grid.toRows)
private def box8141_15_gram46_right : Option (Grid 12) := box8141_15_gram46_rightRows.map Grid.ofRows
private theorem box8141_15_gram46_right_eq : splitChild? row8141Orientation.signs box8141_15_gram46_run0 0 0 1 7 (79625969578693) true = box8141_15_gram46_right := by decide +kernel

private def box8141_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram46_left.bind (run row8141Orientation.signs 12 0x60715190619496b176b1509151b890b7b197b07190717031))).map Grid.toRows)
private def box8141_15_gram47_run0 : Option (Grid 12) := box8141_15_gram47_run0Rows.map Grid.ofRows
private theorem box8141_15_gram47_run0_eq : (box8141_15_gram46_left.bind (run row8141Orientation.signs 12 0x60715190619496b176b1509151b890b7b197b07190717031)) = box8141_15_gram47_run0 := by decide +kernel

private theorem box8141_15_gram47_run : box8141_15_gram46_left.bind (run row8141Orientation.signs 12 0x60715190619496b176b1509151b890b7b197b07190717031) = box8141_15_gram47_run0 :=
  box8141_15_gram47_run0_eq

private def box8141_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram47_run0 0 0 1 9 (122729563985628) false).map Grid.toRows)
private def box8141_15_gram47_left : Option (Grid 12) := box8141_15_gram47_leftRows.map Grid.ofRows
private theorem box8141_15_gram47_left_eq : splitChild? row8141Orientation.signs box8141_15_gram47_run0 0 0 1 9 (122729563985628) false = box8141_15_gram47_left := by decide +kernel

private def box8141_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram47_run0 0 0 1 9 (122729563985628) true).map Grid.toRows)
private def box8141_15_gram47_right : Option (Grid 12) := box8141_15_gram47_rightRows.map Grid.ofRows
private theorem box8141_15_gram47_right_eq : splitChild? row8141Orientation.signs box8141_15_gram47_run0 0 0 1 9 (122729563985628) true = box8141_15_gram47_right := by decide +kernel

private def box8141_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram47_left.bind (run row8141Orientation.signs 30 0x721072b6b2a5a295219551b292b1b2612170724072b642b6b2a5a971a27121707240a1b8a1b5a1848164407172615198b1946194986496b1b4919641))).map Grid.toRows)
private def box8141_15_gram48_run0 : Option (Grid 12) := box8141_15_gram48_run0Rows.map Grid.ofRows
private theorem box8141_15_gram48_run0_eq : (box8141_15_gram47_left.bind (run row8141Orientation.signs 30 0x721072b6b2a5a295219551b292b1b2612170724072b642b6b2a5a971a27121707240a1b8a1b5a1848164407172615198b1946194986496b1b4919641)) = box8141_15_gram48_run0 := by decide +kernel

private theorem box8141_15_gram48_run : box8141_15_gram47_left.bind (run row8141Orientation.signs 30 0x721072b6b2a5a295219551b292b1b2612170724072b642b6b2a5a971a27121707240a1b8a1b5a1848164407172615198b1946194986496b1b4919641) = box8141_15_gram48_run0 :=
  box8141_15_gram48_run0_eq

def box8141_15_gram48 : Tree 12 := .close 30 0x721072b6b2a5a295219551b292b1b2612170724072b642b6b2a5a971a27121707240a1b8a1b5a1848164407172615198b1946194986496b1b4919641
private theorem box8141_15_gram48_checked : box8141_15_gram48.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram48_run (by decide +kernel)

private def box8141_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram47_right.bind (run row8141Orientation.signs 23 0x80a7a0b58764506276b165b180915091b071a0718071519081b951b8b197b194a174986487647491509190719641))).map Grid.toRows)
private def box8141_15_gram49_run0 : Option (Grid 12) := box8141_15_gram49_run0Rows.map Grid.ofRows
private theorem box8141_15_gram49_run0_eq : (box8141_15_gram47_right.bind (run row8141Orientation.signs 23 0x80a7a0b58764506276b165b180915091b071a0718071519081b951b8b197b194a174986487647491509190719641)) = box8141_15_gram49_run0 := by decide +kernel

private theorem box8141_15_gram49_run : box8141_15_gram47_right.bind (run row8141Orientation.signs 23 0x80a7a0b58764506276b165b180915091b071a0718071519081b951b8b197b194a174986487647491509190719641) = box8141_15_gram49_run0 :=
  box8141_15_gram49_run0_eq

def box8141_15_gram49 : Tree 12 := .close 23 0x80a7a0b58764506276b165b180915091b071a0718071519081b951b8b197b194a174986487647491509190719641
private theorem box8141_15_gram49_checked : box8141_15_gram49.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram49_run (by decide +kernel)

def box8141_15_gram47 : Tree 12 := .split 12 0x60715190619496b176b1509151b890b7b197b07190717031 1 9 (122729563985628) box8141_15_gram48 box8141_15_gram49
private theorem box8141_15_gram47_checked : box8141_15_gram47.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram47_run box8141_15_gram47_left_eq box8141_15_gram47_right_eq box8141_15_gram48_checked box8141_15_gram49_checked

private def box8141_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram46_right.bind (run row8141Orientation.signs 18 0x908598649643506296b165b18091509163716071519081b9b19776b15091937190717031))).map Grid.toRows)
private def box8141_15_gram50_run0 : Option (Grid 12) := box8141_15_gram50_run0Rows.map Grid.ofRows
private theorem box8141_15_gram50_run0_eq : (box8141_15_gram46_right.bind (run row8141Orientation.signs 18 0x908598649643506296b165b18091509163716071519081b9b19776b15091937190717031)) = box8141_15_gram50_run0 := by decide +kernel

private theorem box8141_15_gram50_run : box8141_15_gram46_right.bind (run row8141Orientation.signs 18 0x908598649643506296b165b18091509163716071519081b9b19776b15091937190717031) = box8141_15_gram50_run0 :=
  box8141_15_gram50_run0_eq

def box8141_15_gram50 : Tree 12 := .close 18 0x908598649643506296b165b18091509163716071519081b9b19776b15091937190717031
private theorem box8141_15_gram50_checked : box8141_15_gram50.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram50_run (by decide +kernel)

def box8141_15_gram46 : Tree 12 := .split 2 0xb194b491 1 7 (79625969578693) box8141_15_gram47 box8141_15_gram50
private theorem box8141_15_gram46_checked : box8141_15_gram46.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram46_run box8141_15_gram46_left_eq box8141_15_gram46_right_eq box8141_15_gram47_checked box8141_15_gram50_checked

def box8141_15_gram36 : Tree 12 := .split 11 0xb470b194b071b47081b951b8b197b097907140717031 1 9 (120363432251267) box8141_15_gram37 box8141_15_gram46
private theorem box8141_15_gram36_checked : box8141_15_gram36.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram36_run box8141_15_gram36_left_eq box8141_15_gram36_right_eq box8141_15_gram37_checked box8141_15_gram46_checked

def box8141_15_gram26 : Tree 12 := .split 9 0x6370b098b0628062607176b1b198b1978091 1 7 (76309329737020) box8141_15_gram27 box8141_15_gram36
theorem box8141_15_gram26_checked : box8141_15_gram26.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram26_run box8141_15_gram26_left_eq box8141_15_gram26_right_eq box8141_15_gram27_checked box8141_15_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
