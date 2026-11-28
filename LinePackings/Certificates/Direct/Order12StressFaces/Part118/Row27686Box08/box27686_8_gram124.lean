module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram123_left.bind (run row27686Orientation.signs 2 0x95414375))).map Grid.toRows)
private def box27686_8_gram124_run0 : Option (Grid 12) := box27686_8_gram124_run0Rows.map Grid.ofRows
private theorem box27686_8_gram124_run0_eq : (box27686_8_gram123_left.bind (run row27686Orientation.signs 2 0x95414375)) = box27686_8_gram124_run0 := by decide +kernel

private theorem box27686_8_gram124_run : box27686_8_gram123_left.bind (run row27686Orientation.signs 2 0x95414375) = box27686_8_gram124_run0 :=
  box27686_8_gram124_run0_eq

private def box27686_8_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram124_run0 0 0 1 7 (-135120817922786) false).map Grid.toRows)
private def box27686_8_gram124_left : Option (Grid 12) := box27686_8_gram124_leftRows.map Grid.ofRows
private theorem box27686_8_gram124_left_eq : splitChild? row27686Orientation.signs box27686_8_gram124_run0 0 0 1 7 (-135120817922786) false = box27686_8_gram124_left := by decide +kernel

private def box27686_8_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram124_run0 0 0 1 7 (-135120817922786) true).map Grid.toRows)
private def box27686_8_gram124_right : Option (Grid 12) := box27686_8_gram124_rightRows.map Grid.ofRows
private theorem box27686_8_gram124_right_eq : splitChild? row27686Orientation.signs box27686_8_gram124_run0 0 0 1 7 (-135120817922786) true = box27686_8_gram124_right := by decide +kernel

private def box27686_8_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram124_left.bind (run row27686Orientation.signs 13 0x8793849380919831917397409073a94140319740437197417031))).map Grid.toRows)
private def box27686_8_gram125_run0 : Option (Grid 12) := box27686_8_gram125_run0Rows.map Grid.ofRows
private theorem box27686_8_gram125_run0_eq : (box27686_8_gram124_left.bind (run row27686Orientation.signs 13 0x8793849380919831917397409073a94140319740437197417031)) = box27686_8_gram125_run0 := by decide +kernel

private theorem box27686_8_gram125_run : box27686_8_gram124_left.bind (run row27686Orientation.signs 13 0x8793849380919831917397409073a94140319740437197417031) = box27686_8_gram125_run0 :=
  box27686_8_gram125_run0_eq

private def box27686_8_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram125_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram125_left : Option (Grid 12) := box27686_8_gram125_leftRows.map Grid.ofRows
private theorem box27686_8_gram125_left_eq : splitChild? row27686Orientation.signs box27686_8_gram125_run0 0 0 1 10 (135120817922785) false = box27686_8_gram125_left := by decide +kernel

private def box27686_8_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram125_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram125_right : Option (Grid 12) := box27686_8_gram125_rightRows.map Grid.ofRows
private theorem box27686_8_gram125_right_eq : splitChild? row27686Orientation.signs box27686_8_gram125_run0 0 0 1 10 (135120817922785) true = box27686_8_gram125_right := by decide +kernel

private def box27686_8_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram125_left.bind (run row27686Orientation.signs 19 0xa094a983a341a490984084a787a380a3a983a341a490a940a983a051a341a041507375a1a471))).map Grid.toRows)
private def box27686_8_gram126_run0 : Option (Grid 12) := box27686_8_gram126_run0Rows.map Grid.ofRows
private theorem box27686_8_gram126_run0_eq : (box27686_8_gram125_left.bind (run row27686Orientation.signs 19 0xa094a983a341a490984084a787a380a3a983a341a490a940a983a051a341a041507375a1a471)) = box27686_8_gram126_run0 := by decide +kernel

private theorem box27686_8_gram126_run : box27686_8_gram125_left.bind (run row27686Orientation.signs 19 0xa094a983a341a490984084a787a380a3a983a341a490a940a983a051a341a041507375a1a471) = box27686_8_gram126_run0 :=
  box27686_8_gram126_run0_eq

def box27686_8_gram126 : Tree 12 := .close 19 0xa094a983a341a490984084a787a380a3a983a341a490a940a983a051a341a041507375a1a471
private theorem box27686_8_gram126_checked : box27686_8_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram125_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram126_run (by decide +kernel)

private def box27686_8_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram125_right.bind (run row27686Orientation.signs 14 0x84a78793984084a787938493987087a380a3a051a341a04175a1a471))).map Grid.toRows)
private def box27686_8_gram127_run0 : Option (Grid 12) := box27686_8_gram127_run0Rows.map Grid.ofRows
private theorem box27686_8_gram127_run0_eq : (box27686_8_gram125_right.bind (run row27686Orientation.signs 14 0x84a78793984084a787938493987087a380a3a051a341a04175a1a471)) = box27686_8_gram127_run0 := by decide +kernel

private theorem box27686_8_gram127_run : box27686_8_gram125_right.bind (run row27686Orientation.signs 14 0x84a78793984084a787938493987087a380a3a051a341a04175a1a471) = box27686_8_gram127_run0 :=
  box27686_8_gram127_run0_eq

private def box27686_8_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram127_run0 0 0 3 7 (-23484769309228) false).map Grid.toRows)
private def box27686_8_gram127_left : Option (Grid 12) := box27686_8_gram127_leftRows.map Grid.ofRows
private theorem box27686_8_gram127_left_eq : splitChild? row27686Orientation.signs box27686_8_gram127_run0 0 0 3 7 (-23484769309228) false = box27686_8_gram127_left := by decide +kernel

private def box27686_8_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram127_run0 0 0 3 7 (-23484769309228) true).map Grid.toRows)
private def box27686_8_gram127_right : Option (Grid 12) := box27686_8_gram127_rightRows.map Grid.ofRows
private theorem box27686_8_gram127_right_eq : splitChild? row27686Orientation.signs box27686_8_gram127_run0 0 0 3 7 (-23484769309228) true = box27686_8_gram127_right := by decide +kernel

private def box27686_8_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram127_left.bind (run row27686Orientation.signs 32 0xb873b753b3a9a9b8b7a8b37575a3ba83b783a9739873b573b3a9b7a8b398a38787a375a3a983a97398739870a38787a3b783a38787a38793a94098409740a38787a3879384938471a34140319870974087a380a387939073a371437170319840))).map Grid.toRows)
private def box27686_8_gram128_run0 : Option (Grid 12) := box27686_8_gram128_run0Rows.map Grid.ofRows
private theorem box27686_8_gram128_run0_eq : (box27686_8_gram127_left.bind (run row27686Orientation.signs 32 0xb873b753b3a9a9b8b7a8b37575a3ba83b783a9739873b573b3a9b7a8b398a38787a375a3a983a97398739870a38787a3b783a38787a38793a94098409740a38787a3879384938471a34140319870974087a380a387939073a371437170319840)) = box27686_8_gram128_run0 := by decide +kernel

private def box27686_8_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram128_run0.bind (run row27686Orientation.signs 16 0xb873b753b3a9a9b8b7a8b37575a3ba83b783a9739873b573b3a9b7a8b398a387))).map Grid.toRows)
private def box27686_8_gram128_run32 : Option (Grid 12) := box27686_8_gram128_run32Rows.map Grid.ofRows
private theorem box27686_8_gram128_run32_eq : (box27686_8_gram128_run0.bind (run row27686Orientation.signs 16 0xb873b753b3a9a9b8b7a8b37575a3ba83b783a9739873b573b3a9b7a8b398a387)) = box27686_8_gram128_run32 := by decide +kernel

private theorem box27686_8_gram128_run : box27686_8_gram127_left.bind (run row27686Orientation.signs 48 0xb873b753b3a9a9b8b7a8b37575a3ba83b783a9739873b573b3a9b7a8b398a38787a375a3a983a97398739870a38787a3b783a38787a38793a94098409740a38787a3879384938471a34140319870974087a380a387939073a371437170319840) = box27686_8_gram128_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb873b753b3a9a9b8b7a8b37575a3ba83b783a9739873b573b3a9b7a8b398a38787a375a3a983a97398739870a38787a3b783a38787a38793a94098409740a38787a3879384938471a34140319870974087a380a387939073a371437170319840 box27686_8_gram128_run0_eq (box27686_8_gram128_run32_eq)

def box27686_8_gram128 : Tree 12 := .close 48 0xb873b753b3a9a9b8b7a8b37575a3ba83b783a9739873b573b3a9b7a8b398a38787a375a3a983a97398739870a38787a3b783a38787a38793a94098409740a38787a3879384938471a34140319870974087a380a387939073a371437170319840
private theorem box27686_8_gram128_checked : box27686_8_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram127_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram128_run (by decide +kernel)

private def box27686_8_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram127_right.bind (run row27686Orientation.signs 32 0x73b5b79575b3b7a375a3b793ba73b5739573b78195b8b7a8b398b19885a7a387b37587a375a3b193ba83b7839873b57385738173b7a8b398a38787a375a39873a38787a387939870a38787a380a387939870a38787a380a387939840a38787a387938493b78380919840a3878793849391739073809184719870974084a787a387939173907370319840))).map Grid.toRows)
private def box27686_8_gram129_run0 : Option (Grid 12) := box27686_8_gram129_run0Rows.map Grid.ofRows
private theorem box27686_8_gram129_run0_eq : (box27686_8_gram127_right.bind (run row27686Orientation.signs 32 0x73b5b79575b3b7a375a3b793ba73b5739573b78195b8b7a8b398b19885a7a387b37587a375a3b193ba83b7839873b57385738173b7a8b398a38787a375a39873a38787a387939870a38787a380a387939870a38787a380a387939840a38787a387938493b78380919840a3878793849391739073809184719870974084a787a387939173907370319840)) = box27686_8_gram129_run0 := by decide +kernel

private def box27686_8_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram129_run0.bind (run row27686Orientation.signs 32 0x73b5b79575b3b7a375a3b793ba73b5739573b78195b8b7a8b398b19885a7a387b37587a375a3b193ba83b7839873b57385738173b7a8b398a38787a375a39873a38787a387939870a387))).map Grid.toRows)
private def box27686_8_gram129_run32 : Option (Grid 12) := box27686_8_gram129_run32Rows.map Grid.ofRows
private theorem box27686_8_gram129_run32_eq : (box27686_8_gram129_run0.bind (run row27686Orientation.signs 32 0x73b5b79575b3b7a375a3b793ba73b5739573b78195b8b7a8b398b19885a7a387b37587a375a3b193ba83b7839873b57385738173b7a8b398a38787a375a39873a38787a387939870a387)) = box27686_8_gram129_run32 := by decide +kernel

private def box27686_8_gram129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram129_run32.bind (run row27686Orientation.signs 5 0x73b5b79575b3b7a375a3))).map Grid.toRows)
private def box27686_8_gram129_run64 : Option (Grid 12) := box27686_8_gram129_run64Rows.map Grid.ofRows
private theorem box27686_8_gram129_run64_eq : (box27686_8_gram129_run32.bind (run row27686Orientation.signs 5 0x73b5b79575b3b7a375a3)) = box27686_8_gram129_run64 := by decide +kernel

private theorem box27686_8_gram129_run : box27686_8_gram127_right.bind (run row27686Orientation.signs 69 0x73b5b79575b3b7a375a3b793ba73b5739573b78195b8b7a8b398b19885a7a387b37587a375a3b193ba83b7839873b57385738173b7a8b398a38787a375a39873a38787a387939870a38787a380a387939870a38787a380a387939840a38787a387938493b78380919840a3878793849391739073809184719870974084a787a387939173907370319840) = box27686_8_gram129_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x73b5b79575b3b7a375a3b793ba73b5739573b78195b8b7a8b398b19885a7a387b37587a375a3b193ba83b7839873b57385738173b7a8b398a38787a375a39873a38787a387939870a38787a380a387939870a38787a380a387939840a38787a387938493b78380919840a3878793849391739073809184719870974084a787a387939173907370319840 box27686_8_gram129_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x73b5b79575b3b7a375a3b793ba73b5739573b78195b8b7a8b398b19885a7a387b37587a375a3b193ba83b7839873b57385738173b7a8b398a38787a375a39873a38787a387939870a387 box27686_8_gram129_run32_eq (box27686_8_gram129_run64_eq))

def box27686_8_gram129 : Tree 12 := .close 69 0x73b5b79575b3b7a375a3b793ba73b5739573b78195b8b7a8b398b19885a7a387b37587a375a3b193ba83b7839873b57385738173b7a8b398a38787a375a39873a38787a387939870a38787a380a387939870a38787a380a387939840a38787a387938493b78380919840a3878793849391739073809184719870974084a787a387939173907370319840
private theorem box27686_8_gram129_checked : box27686_8_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram127_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram129_run (by decide +kernel)

def box27686_8_gram127 : Tree 12 := .split 14 0x84a78793984084a787938493987087a380a3a051a341a04175a1a471 3 7 (-23484769309228) box27686_8_gram128 box27686_8_gram129
private theorem box27686_8_gram127_checked : box27686_8_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram125_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram127_run box27686_8_gram127_left_eq box27686_8_gram127_right_eq box27686_8_gram128_checked box27686_8_gram129_checked

def box27686_8_gram125 : Tree 12 := .split 13 0x8793849380919831917397409073a94140319740437197417031 1 10 (135120817922785) box27686_8_gram126 box27686_8_gram127
private theorem box27686_8_gram125_checked : box27686_8_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram124_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram125_run box27686_8_gram125_left_eq box27686_8_gram125_right_eq box27686_8_gram126_checked box27686_8_gram127_checked

private def box27686_8_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram124_right.bind (run row27686Orientation.signs 10 0x87938091983191739740a9414031437197417031))).map Grid.toRows)
private def box27686_8_gram130_run0 : Option (Grid 12) := box27686_8_gram130_run0Rows.map Grid.ofRows
private theorem box27686_8_gram130_run0_eq : (box27686_8_gram124_right.bind (run row27686Orientation.signs 10 0x87938091983191739740a9414031437197417031)) = box27686_8_gram130_run0 := by decide +kernel

private theorem box27686_8_gram130_run : box27686_8_gram124_right.bind (run row27686Orientation.signs 10 0x87938091983191739740a9414031437197417031) = box27686_8_gram130_run0 :=
  box27686_8_gram130_run0_eq

private def box27686_8_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram130_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram130_left : Option (Grid 12) := box27686_8_gram130_leftRows.map Grid.ofRows
private theorem box27686_8_gram130_left_eq : splitChild? row27686Orientation.signs box27686_8_gram130_run0 0 0 1 10 (135120817922785) false = box27686_8_gram130_left := by decide +kernel

private def box27686_8_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram130_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram130_right : Option (Grid 12) := box27686_8_gram130_rightRows.map Grid.ofRows
private theorem box27686_8_gram130_right_eq : splitChild? row27686Orientation.signs box27686_8_gram130_run0 0 0 1 10 (135120817922785) true = box27686_8_gram130_right := by decide +kernel

private def box27686_8_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram130_left.bind (run row27686Orientation.signs 31 0x73a88793a341a490984073a887938493a983a341a490984080a38493a9838471a341a49084a787a3a983a341a490a940a983a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_8_gram131_run0 : Option (Grid 12) := box27686_8_gram131_run0Rows.map Grid.ofRows
private theorem box27686_8_gram131_run0_eq : (box27686_8_gram130_left.bind (run row27686Orientation.signs 31 0x73a88793a341a490984073a887938493a983a341a490984080a38493a9838471a341a49084a787a3a983a341a490a940a983a051a341a041504154a1a471)) = box27686_8_gram131_run0 := by decide +kernel

private theorem box27686_8_gram131_run : box27686_8_gram130_left.bind (run row27686Orientation.signs 31 0x73a88793a341a490984073a887938493a983a341a490984080a38493a9838471a341a49084a787a3a983a341a490a940a983a051a341a041504154a1a471) = box27686_8_gram131_run0 :=
  box27686_8_gram131_run0_eq

def box27686_8_gram131 : Tree 12 := .close 31 0x73a88793a341a490984073a887938493a983a341a490984080a38493a9838471a341a49084a787a3a983a341a490a940a983a051a341a041504154a1a471
private theorem box27686_8_gram131_checked : box27686_8_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram130_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram131_run (by decide +kernel)

private def box27686_8_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram130_right.bind (run row27686Orientation.signs 4 0xa051a04175a1a471))).map Grid.toRows)
private def box27686_8_gram132_run0 : Option (Grid 12) := box27686_8_gram132_run0Rows.map Grid.ofRows
private theorem box27686_8_gram132_run0_eq : (box27686_8_gram130_right.bind (run row27686Orientation.signs 4 0xa051a04175a1a471)) = box27686_8_gram132_run0 := by decide +kernel

private theorem box27686_8_gram132_run : box27686_8_gram130_right.bind (run row27686Orientation.signs 4 0xa051a04175a1a471) = box27686_8_gram132_run0 :=
  box27686_8_gram132_run0_eq

private def box27686_8_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram132_run0 0 0 3 7 (-23484769309228) false).map Grid.toRows)
private def box27686_8_gram132_left : Option (Grid 12) := box27686_8_gram132_leftRows.map Grid.ofRows
private theorem box27686_8_gram132_left_eq : splitChild? row27686Orientation.signs box27686_8_gram132_run0 0 0 3 7 (-23484769309228) false = box27686_8_gram132_left := by decide +kernel

private def box27686_8_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram132_run0 0 0 3 7 (-23484769309228) true).map Grid.toRows)
private def box27686_8_gram132_right : Option (Grid 12) := box27686_8_gram132_rightRows.map Grid.ofRows
private theorem box27686_8_gram132_right_eq : splitChild? row27686Orientation.signs box27686_8_gram132_run0 0 0 3 7 (-23484769309228) true = box27686_8_gram132_right := by decide +kernel

private def box27686_8_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram132_left.bind (run row27686Orientation.signs 32 0x803181b991b8b1a580a3b573a341a490b397a9b8b7a8ba81b78197319140b198b1939083b3988793987391739840974080a3849380918471a0414031984084a787a375a380a3879384939173a37143717031))).map Grid.toRows)
private def box27686_8_gram133_run0 : Option (Grid 12) := box27686_8_gram133_run0Rows.map Grid.ofRows
private theorem box27686_8_gram133_run0_eq : (box27686_8_gram132_left.bind (run row27686Orientation.signs 32 0x803181b991b8b1a580a3b573a341a490b397a9b8b7a8ba81b78197319140b198b1939083b3988793987391739840974080a3849380918471a0414031984084a787a375a380a3879384939173a37143717031)) = box27686_8_gram133_run0 := by decide +kernel

private def box27686_8_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram133_run0.bind (run row27686Orientation.signs 9 0x803181b991b8b1a580a3b573a341a490b397))).map Grid.toRows)
private def box27686_8_gram133_run32 : Option (Grid 12) := box27686_8_gram133_run32Rows.map Grid.ofRows
private theorem box27686_8_gram133_run32_eq : (box27686_8_gram133_run0.bind (run row27686Orientation.signs 9 0x803181b991b8b1a580a3b573a341a490b397)) = box27686_8_gram133_run32 := by decide +kernel

private theorem box27686_8_gram133_run : box27686_8_gram132_left.bind (run row27686Orientation.signs 41 0x803181b991b8b1a580a3b573a341a490b397a9b8b7a8ba81b78197319140b198b1939083b3988793987391739840974080a3849380918471a0414031984084a787a375a380a3879384939173a37143717031) = box27686_8_gram133_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x803181b991b8b1a580a3b573a341a490b397a9b8b7a8ba81b78197319140b198b1939083b3988793987391739840974080a3849380918471a0414031984084a787a375a380a3879384939173a37143717031 box27686_8_gram133_run0_eq (box27686_8_gram133_run32_eq)

def box27686_8_gram133 : Tree 12 := .close 41 0x803181b991b8b1a580a3b573a341a490b397a9b8b7a8ba81b78197319140b198b1939083b3988793987391739840974080a3849380918471a0414031984084a787a375a380a3879384939173a37143717031
private theorem box27686_8_gram133_checked : box27686_8_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram132_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram133_run (by decide +kernel)

private def box27686_8_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram132_right.bind (run row27686Orientation.signs 3 0x87a38793a371))).map Grid.toRows)
private def box27686_8_gram134_run0 : Option (Grid 12) := box27686_8_gram134_run0Rows.map Grid.ofRows
private theorem box27686_8_gram134_run0_eq : (box27686_8_gram132_right.bind (run row27686Orientation.signs 3 0x87a38793a371)) = box27686_8_gram134_run0 := by decide +kernel

private theorem box27686_8_gram134_run : box27686_8_gram132_right.bind (run row27686Orientation.signs 3 0x87a38793a371) = box27686_8_gram134_run0 :=
  box27686_8_gram134_run0_eq

private def box27686_8_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram134_run0 0 0 1 7 (-123399230123299) false).map Grid.toRows)
private def box27686_8_gram134_left : Option (Grid 12) := box27686_8_gram134_leftRows.map Grid.ofRows
private theorem box27686_8_gram134_left_eq : splitChild? row27686Orientation.signs box27686_8_gram134_run0 0 0 1 7 (-123399230123299) false = box27686_8_gram134_left := by decide +kernel

private def box27686_8_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram134_run0 0 0 1 7 (-123399230123299) true).map Grid.toRows)
private def box27686_8_gram134_right : Option (Grid 12) := box27686_8_gram134_rightRows.map Grid.ofRows
private theorem box27686_8_gram134_right_eq : splitChild? row27686Orientation.signs box27686_8_gram134_run0 0 0 1 7 (-123399230123299) true = box27686_8_gram134_right := by decide +kernel

private def box27686_8_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram134_left.bind (run row27686Orientation.signs 32 0x85738753758185b995b873a8b59887a387939873b573957385738173a371974095b8b7a873a8b398a38785a48793849398738573547140319840974084a787a375a384939073807375a18571a471a371537143717031))).map Grid.toRows)
private def box27686_8_gram135_run0 : Option (Grid 12) := box27686_8_gram135_run0Rows.map Grid.ofRows
private theorem box27686_8_gram135_run0_eq : (box27686_8_gram134_left.bind (run row27686Orientation.signs 32 0x85738753758185b995b873a8b59887a387939873b573957385738173a371974095b8b7a873a8b398a38785a48793849398738573547140319840974084a787a375a384939073807375a18571a471a371537143717031)) = box27686_8_gram135_run0 := by decide +kernel

private def box27686_8_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram135_run0.bind (run row27686Orientation.signs 11 0x85738753758185b995b873a8b59887a387939873b573))).map Grid.toRows)
private def box27686_8_gram135_run32 : Option (Grid 12) := box27686_8_gram135_run32Rows.map Grid.ofRows
private theorem box27686_8_gram135_run32_eq : (box27686_8_gram135_run0.bind (run row27686Orientation.signs 11 0x85738753758185b995b873a8b59887a387939873b573)) = box27686_8_gram135_run32 := by decide +kernel

private theorem box27686_8_gram135_run : box27686_8_gram134_left.bind (run row27686Orientation.signs 43 0x85738753758185b995b873a8b59887a387939873b573957385738173a371974095b8b7a873a8b398a38785a48793849398738573547140319840974084a787a375a384939073807375a18571a471a371537143717031) = box27686_8_gram135_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x85738753758185b995b873a8b59887a387939873b573957385738173a371974095b8b7a873a8b398a38785a48793849398738573547140319840974084a787a375a384939073807375a18571a471a371537143717031 box27686_8_gram135_run0_eq (box27686_8_gram135_run32_eq)

def box27686_8_gram135 : Tree 12 := .close 43 0x85738753758185b995b873a8b59887a387939873b573957385738173a371974095b8b7a873a8b398a38785a48793849398738573547140319840974084a787a375a384939073807375a18571a471a371537143717031
private theorem box27686_8_gram135_checked : box27686_8_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram134_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram135_run (by decide +kernel)

private def box27686_8_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram134_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b3a9a9b8b7a852b6b375b2a3b573ba81b781a940b7a8b398b1988793b1939083987352739173817380919740b39875a387939873a27391738073a0414031327098409740914084a787a380a38493a471a37143717031))).map Grid.toRows)
private def box27686_8_gram136_run0 : Option (Grid 12) := box27686_8_gram136_run0Rows.map Grid.ofRows
private theorem box27686_8_gram136_run0_eq : (box27686_8_gram134_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b3a9a9b8b7a852b6b375b2a3b573ba81b781a940b7a8b398b1988793b1939083987352739173817380919740b39875a387939873a27391738073a0414031327098409740914084a787a380a38493a471a37143717031)) = box27686_8_gram136_run0 := by decide +kernel

private def box27686_8_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram136_run0.bind (run row27686Orientation.signs 15 0xb265b573b273b753b3a9a9b8b7a852b6b375b2a3b573ba81b781a940b7a8))).map Grid.toRows)
private def box27686_8_gram136_run32 : Option (Grid 12) := box27686_8_gram136_run32Rows.map Grid.ofRows
private theorem box27686_8_gram136_run32_eq : (box27686_8_gram136_run0.bind (run row27686Orientation.signs 15 0xb265b573b273b753b3a9a9b8b7a852b6b375b2a3b573ba81b781a940b7a8)) = box27686_8_gram136_run32 := by decide +kernel

private theorem box27686_8_gram136_run : box27686_8_gram134_right.bind (run row27686Orientation.signs 47 0xb265b573b273b753b3a9a9b8b7a852b6b375b2a3b573ba81b781a940b7a8b398b1988793b1939083987352739173817380919740b39875a387939873a27391738073a0414031327098409740914084a787a380a38493a471a37143717031) = box27686_8_gram136_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb265b573b273b753b3a9a9b8b7a852b6b375b2a3b573ba81b781a940b7a8b398b1988793b1939083987352739173817380919740b39875a387939873a27391738073a0414031327098409740914084a787a380a38493a471a37143717031 box27686_8_gram136_run0_eq (box27686_8_gram136_run32_eq)

def box27686_8_gram136 : Tree 12 := .close 47 0xb265b573b273b753b3a9a9b8b7a852b6b375b2a3b573ba81b781a940b7a8b398b1988793b1939083987352739173817380919740b39875a387939873a27391738073a0414031327098409740914084a787a380a38493a471a37143717031
private theorem box27686_8_gram136_checked : box27686_8_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram134_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram136_run (by decide +kernel)

def box27686_8_gram134 : Tree 12 := .split 3 0x87a38793a371 1 7 (-123399230123299) box27686_8_gram135 box27686_8_gram136
private theorem box27686_8_gram134_checked : box27686_8_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram132_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram134_run box27686_8_gram134_left_eq box27686_8_gram134_right_eq box27686_8_gram135_checked box27686_8_gram136_checked

def box27686_8_gram132 : Tree 12 := .split 4 0xa051a04175a1a471 3 7 (-23484769309228) box27686_8_gram133 box27686_8_gram134
private theorem box27686_8_gram132_checked : box27686_8_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram130_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram132_run box27686_8_gram132_left_eq box27686_8_gram132_right_eq box27686_8_gram133_checked box27686_8_gram134_checked

def box27686_8_gram130 : Tree 12 := .split 10 0x87938091983191739740a9414031437197417031 1 10 (135120817922785) box27686_8_gram131 box27686_8_gram132
private theorem box27686_8_gram130_checked : box27686_8_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram124_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram130_run box27686_8_gram130_left_eq box27686_8_gram130_right_eq box27686_8_gram131_checked box27686_8_gram132_checked

def box27686_8_gram124 : Tree 12 := .split 2 0x95414375 1 7 (-135120817922786) box27686_8_gram125 box27686_8_gram130
theorem box27686_8_gram124_checked : box27686_8_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram123_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram124_run box27686_8_gram124_left_eq box27686_8_gram124_right_eq box27686_8_gram125_checked box27686_8_gram130_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
