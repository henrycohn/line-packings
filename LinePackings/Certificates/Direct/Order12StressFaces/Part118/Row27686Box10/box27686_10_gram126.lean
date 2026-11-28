module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram125_left.bind (run row27686Orientation.signs 1 0x9541))).map Grid.toRows)
private def box27686_10_gram126_run0 : Option (Grid 12) := box27686_10_gram126_run0Rows.map Grid.ofRows
private theorem box27686_10_gram126_run0_eq : (box27686_10_gram125_left.bind (run row27686Orientation.signs 1 0x9541)) = box27686_10_gram126_run0 := by decide +kernel

private theorem box27686_10_gram126_run : box27686_10_gram125_left.bind (run row27686Orientation.signs 1 0x9541) = box27686_10_gram126_run0 :=
  box27686_10_gram126_run0_eq

private def box27686_10_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram126_run0 0 0 1 7 (-135756195730785) false).map Grid.toRows)
private def box27686_10_gram126_left : Option (Grid 12) := box27686_10_gram126_leftRows.map Grid.ofRows
private theorem box27686_10_gram126_left_eq : splitChild? row27686Orientation.signs box27686_10_gram126_run0 0 0 1 7 (-135756195730785) false = box27686_10_gram126_left := by decide +kernel

private def box27686_10_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram126_run0 0 0 1 7 (-135756195730785) true).map Grid.toRows)
private def box27686_10_gram126_right : Option (Grid 12) := box27686_10_gram126_rightRows.map Grid.ofRows
private theorem box27686_10_gram126_right_eq : splitChild? row27686Orientation.signs box27686_10_gram126_run0 0 0 1 7 (-135756195730785) true = box27686_10_gram126_right := by decide +kernel

private def box27686_10_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram126_left.bind (run row27686Orientation.signs 12 0x80919831917390739740907340319740a974437197417031))).map Grid.toRows)
private def box27686_10_gram127_run0 : Option (Grid 12) := box27686_10_gram127_run0Rows.map Grid.ofRows
private theorem box27686_10_gram127_run0_eq : (box27686_10_gram126_left.bind (run row27686Orientation.signs 12 0x80919831917390739740907340319740a974437197417031)) = box27686_10_gram127_run0 := by decide +kernel

private theorem box27686_10_gram127_run : box27686_10_gram126_left.bind (run row27686Orientation.signs 12 0x80919831917390739740907340319740a974437197417031) = box27686_10_gram127_run0 :=
  box27686_10_gram127_run0_eq

private def box27686_10_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram127_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram127_left : Option (Grid 12) := box27686_10_gram127_leftRows.map Grid.ofRows
private theorem box27686_10_gram127_left_eq : splitChild? row27686Orientation.signs box27686_10_gram127_run0 0 0 1 10 (135756195730783) false = box27686_10_gram127_left := by decide +kernel

private def box27686_10_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram127_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram127_right : Option (Grid 12) := box27686_10_gram127_rightRows.map Grid.ofRows
private theorem box27686_10_gram127_right_eq : splitChild? row27686Orientation.signs box27686_10_gram127_run0 0 0 1 10 (135756195730783) true = box27686_10_gram127_right := by decide +kernel

private def box27686_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram127_left.bind (run row27686Orientation.signs 26 0xa09790a4a094a983a341a490984084a787a380a387938493a983a341a490a983a341a490a940a983a051a341a041507375a1a471))).map Grid.toRows)
private def box27686_10_gram128_run0 : Option (Grid 12) := box27686_10_gram128_run0Rows.map Grid.ofRows
private theorem box27686_10_gram128_run0_eq : (box27686_10_gram127_left.bind (run row27686Orientation.signs 26 0xa09790a4a094a983a341a490984084a787a380a387938493a983a341a490a983a341a490a940a983a051a341a041507375a1a471)) = box27686_10_gram128_run0 := by decide +kernel

private theorem box27686_10_gram128_run : box27686_10_gram127_left.bind (run row27686Orientation.signs 26 0xa09790a4a094a983a341a490984084a787a380a387938493a983a341a490a983a341a490a940a983a051a341a041507375a1a471) = box27686_10_gram128_run0 :=
  box27686_10_gram128_run0_eq

def box27686_10_gram128 : Tree 12 := .close 26 0xa09790a4a094a983a341a490984084a787a380a387938493a983a341a490a983a341a490a940a983a051a341a041507375a1a471
private theorem box27686_10_gram128_checked : box27686_10_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram127_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram128_run (by decide +kernel)

private def box27686_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram127_right.bind (run row27686Orientation.signs 11 0x9870879398708793987087a380a3a341a04175a1a471))).map Grid.toRows)
private def box27686_10_gram129_run0 : Option (Grid 12) := box27686_10_gram129_run0Rows.map Grid.ofRows
private theorem box27686_10_gram129_run0_eq : (box27686_10_gram127_right.bind (run row27686Orientation.signs 11 0x9870879398708793987087a380a3a341a04175a1a471)) = box27686_10_gram129_run0 := by decide +kernel

private theorem box27686_10_gram129_run : box27686_10_gram127_right.bind (run row27686Orientation.signs 11 0x9870879398708793987087a380a3a341a04175a1a471) = box27686_10_gram129_run0 :=
  box27686_10_gram129_run0_eq

private def box27686_10_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram129_run0 0 0 3 7 (-22592081055775) false).map Grid.toRows)
private def box27686_10_gram129_left : Option (Grid 12) := box27686_10_gram129_leftRows.map Grid.ofRows
private theorem box27686_10_gram129_left_eq : splitChild? row27686Orientation.signs box27686_10_gram129_run0 0 0 3 7 (-22592081055775) false = box27686_10_gram129_left := by decide +kernel

private def box27686_10_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram129_run0 0 0 3 7 (-22592081055775) true).map Grid.toRows)
private def box27686_10_gram129_right : Option (Grid 12) := box27686_10_gram129_rightRows.map Grid.ofRows
private theorem box27686_10_gram129_right_eq : splitChild? row27686Orientation.signs box27686_10_gram129_run0 0 0 3 7 (-22592081055775) true = box27686_10_gram129_right := by decide +kernel

private def box27686_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram129_left.bind (run row27686Orientation.signs 32 0xb397b375b7a375a3b7939783ba73b573b781b7a8b398b198a387b37587a375a3b193ba83b7839873b5738173b7a8b398a38787a398739870a38787a3b783a38787a38793917398409740a38787a3879384938471a34140319870974084a787a380a387939073a37143717031))).map Grid.toRows)
private def box27686_10_gram130_run0 : Option (Grid 12) := box27686_10_gram130_run0Rows.map Grid.ofRows
private theorem box27686_10_gram130_run0_eq : (box27686_10_gram129_left.bind (run row27686Orientation.signs 32 0xb397b375b7a375a3b7939783ba73b573b781b7a8b398b198a387b37587a375a3b193ba83b7839873b5738173b7a8b398a38787a398739870a38787a3b783a38787a38793917398409740a38787a3879384938471a34140319870974084a787a380a387939073a37143717031)) = box27686_10_gram130_run0 := by decide +kernel

private def box27686_10_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram130_run0.bind (run row27686Orientation.signs 22 0xb397b375b7a375a3b7939783ba73b573b781b7a8b398b198a387b37587a375a3b193ba83b7839873b5738173))).map Grid.toRows)
private def box27686_10_gram130_run32 : Option (Grid 12) := box27686_10_gram130_run32Rows.map Grid.ofRows
private theorem box27686_10_gram130_run32_eq : (box27686_10_gram130_run0.bind (run row27686Orientation.signs 22 0xb397b375b7a375a3b7939783ba73b573b781b7a8b398b198a387b37587a375a3b193ba83b7839873b5738173)) = box27686_10_gram130_run32 := by decide +kernel

private theorem box27686_10_gram130_run : box27686_10_gram129_left.bind (run row27686Orientation.signs 54 0xb397b375b7a375a3b7939783ba73b573b781b7a8b398b198a387b37587a375a3b193ba83b7839873b5738173b7a8b398a38787a398739870a38787a3b783a38787a38793917398409740a38787a3879384938471a34140319870974084a787a380a387939073a37143717031) = box27686_10_gram130_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xb397b375b7a375a3b7939783ba73b573b781b7a8b398b198a387b37587a375a3b193ba83b7839873b5738173b7a8b398a38787a398739870a38787a3b783a38787a38793917398409740a38787a3879384938471a34140319870974084a787a380a387939073a37143717031 box27686_10_gram130_run0_eq (box27686_10_gram130_run32_eq)

def box27686_10_gram130 : Tree 12 := .close 54 0xb397b375b7a375a3b7939783ba73b573b781b7a8b398b198a387b37587a375a3b193ba83b7839873b5738173b7a8b398a38787a398739870a38787a3b783a38787a38793917398409740a38787a3879384938471a34140319870974084a787a380a387939073a37143717031
private theorem box27686_10_gram130_checked : box27686_10_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram129_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram130_run (by decide +kernel)

private def box27686_10_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram129_right.bind (run row27686Orientation.signs 32 0xa38787a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939840a38787a3a38787a3879384939840a3878793849398408493809184719870914087939173907380919870974084a787a39173907350737031))).map Grid.toRows)
private def box27686_10_gram131_run0 : Option (Grid 12) := box27686_10_gram131_run0Rows.map Grid.ofRows
private theorem box27686_10_gram131_run0_eq : (box27686_10_gram129_right.bind (run row27686Orientation.signs 32 0xa38787a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939840a38787a3a38787a3879384939840a3878793849398408493809184719870914087939173907380919870974084a787a39173907350737031)) = box27686_10_gram131_run0 := by decide +kernel

private def box27686_10_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram131_run0.bind (run row27686Orientation.signs 25 0xa38787a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939870a387))).map Grid.toRows)
private def box27686_10_gram131_run32 : Option (Grid 12) := box27686_10_gram131_run32Rows.map Grid.ofRows
private theorem box27686_10_gram131_run32_eq : (box27686_10_gram131_run0.bind (run row27686Orientation.signs 25 0xa38787a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939870a387)) = box27686_10_gram131_run32 := by decide +kernel

private theorem box27686_10_gram131_run : box27686_10_gram129_right.bind (run row27686Orientation.signs 57 0xa38787a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939840a38787a3a38787a3879384939840a3878793849398408493809184719870914087939173907380919870974084a787a39173907350737031) = box27686_10_gram131_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xa38787a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939840a38787a3a38787a3879384939840a3878793849398408493809184719870914087939173907380919870974084a787a39173907350737031 box27686_10_gram131_run0_eq (box27686_10_gram131_run32_eq)

private def box27686_10_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram131_run32 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram131_left : Option (Grid 12) := box27686_10_gram131_leftRows.map Grid.ofRows
private theorem box27686_10_gram131_left_eq : splitChild? row27686Orientation.signs box27686_10_gram131_run32 0 0 1 10 (147433459880093) false = box27686_10_gram131_left := by decide +kernel

private def box27686_10_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram131_run32 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram131_right : Option (Grid 12) := box27686_10_gram131_rightRows.map Grid.ofRows
private theorem box27686_10_gram131_right_eq : splitChild? row27686Orientation.signs box27686_10_gram131_run32 0 0 1 10 (147433459880093) true = box27686_10_gram131_right := by decide +kernel

private def box27686_10_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram131_left.bind (run row27686Orientation.signs 16 0xa09790a4a09497a3a983a341a041a490a940a38787a38793a983a471a0519870))).map Grid.toRows)
private def box27686_10_gram132_run0 : Option (Grid 12) := box27686_10_gram132_run0Rows.map Grid.ofRows
private theorem box27686_10_gram132_run0_eq : (box27686_10_gram131_left.bind (run row27686Orientation.signs 16 0xa09790a4a09497a3a983a341a041a490a940a38787a38793a983a471a0519870)) = box27686_10_gram132_run0 := by decide +kernel

private theorem box27686_10_gram132_run : box27686_10_gram131_left.bind (run row27686Orientation.signs 16 0xa09790a4a09497a3a983a341a041a490a940a38787a38793a983a471a0519870) = box27686_10_gram132_run0 :=
  box27686_10_gram132_run0_eq

def box27686_10_gram132 : Tree 12 := .close 16 0xa09790a4a09497a3a983a341a041a490a940a38787a38793a983a471a0519870
private theorem box27686_10_gram132_checked : box27686_10_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram131_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram132_run (by decide +kernel)

private def box27686_10_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram131_right.bind (run row27686Orientation.signs 22 0x95b8857385b995b885a487a39873b57395738573b7a8b39885a7a38787a38493b783987375a154a1a4719870))).map Grid.toRows)
private def box27686_10_gram133_run0 : Option (Grid 12) := box27686_10_gram133_run0Rows.map Grid.ofRows
private theorem box27686_10_gram133_run0_eq : (box27686_10_gram131_right.bind (run row27686Orientation.signs 22 0x95b8857385b995b885a487a39873b57395738573b7a8b39885a7a38787a38493b783987375a154a1a4719870)) = box27686_10_gram133_run0 := by decide +kernel

private theorem box27686_10_gram133_run : box27686_10_gram131_right.bind (run row27686Orientation.signs 22 0x95b8857385b995b885a487a39873b57395738573b7a8b39885a7a38787a38493b783987375a154a1a4719870) = box27686_10_gram133_run0 :=
  box27686_10_gram133_run0_eq

def box27686_10_gram133 : Tree 12 := .close 22 0x95b8857385b995b885a487a39873b57395738573b7a8b39885a7a38787a38493b783987375a154a1a4719870
private theorem box27686_10_gram133_checked : box27686_10_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram131_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram133_run (by decide +kernel)

def box27686_10_gram131 : Tree 12 := .split 57 0xa38787a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939870a38787a380a387939840a38787a3a38787a3879384939840a3878793849398408493809184719870914087939173907380919870974084a787a39173907350737031 1 10 (147433459880093) box27686_10_gram132 box27686_10_gram133
private theorem box27686_10_gram131_checked : box27686_10_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram129_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram131_run box27686_10_gram131_left_eq box27686_10_gram131_right_eq box27686_10_gram132_checked box27686_10_gram133_checked

def box27686_10_gram129 : Tree 12 := .split 11 0x9870879398708793987087a380a3a341a04175a1a471 3 7 (-22592081055775) box27686_10_gram130 box27686_10_gram131
private theorem box27686_10_gram129_checked : box27686_10_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram127_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram129_run box27686_10_gram129_left_eq box27686_10_gram129_right_eq box27686_10_gram130_checked box27686_10_gram131_checked

def box27686_10_gram127 : Tree 12 := .split 12 0x80919831917390739740907340319740a974437197417031 1 10 (135756195730783) box27686_10_gram128 box27686_10_gram129
private theorem box27686_10_gram127_checked : box27686_10_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram126_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram127_run box27686_10_gram127_left_eq box27686_10_gram127_right_eq box27686_10_gram128_checked box27686_10_gram129_checked

private def box27686_10_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram126_right.bind (run row27686Orientation.signs 12 0x87938493809198319173974091404031a471437197417031))).map Grid.toRows)
private def box27686_10_gram134_run0 : Option (Grid 12) := box27686_10_gram134_run0Rows.map Grid.ofRows
private theorem box27686_10_gram134_run0_eq : (box27686_10_gram126_right.bind (run row27686Orientation.signs 12 0x87938493809198319173974091404031a471437197417031)) = box27686_10_gram134_run0 := by decide +kernel

private theorem box27686_10_gram134_run : box27686_10_gram126_right.bind (run row27686Orientation.signs 12 0x87938493809198319173974091404031a471437197417031) = box27686_10_gram134_run0 :=
  box27686_10_gram134_run0_eq

private def box27686_10_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram134_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram134_left : Option (Grid 12) := box27686_10_gram134_leftRows.map Grid.ofRows
private theorem box27686_10_gram134_left_eq : splitChild? row27686Orientation.signs box27686_10_gram134_run0 0 0 1 10 (135756195730783) false = box27686_10_gram134_left := by decide +kernel

private def box27686_10_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram134_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram134_right : Option (Grid 12) := box27686_10_gram134_rightRows.map Grid.ofRows
private theorem box27686_10_gram134_right_eq : splitChild? row27686Orientation.signs box27686_10_gram134_run0 0 0 1 10 (135756195730783) true = box27686_10_gram134_right := by decide +kernel

private def box27686_10_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram134_left.bind (run row27686Orientation.signs 3 0xa341a041a471))).map Grid.toRows)
private def box27686_10_gram135_run0 : Option (Grid 12) := box27686_10_gram135_run0Rows.map Grid.ofRows
private theorem box27686_10_gram135_run0_eq : (box27686_10_gram134_left.bind (run row27686Orientation.signs 3 0xa341a041a471)) = box27686_10_gram135_run0 := by decide +kernel

private theorem box27686_10_gram135_run : box27686_10_gram134_left.bind (run row27686Orientation.signs 3 0xa341a041a471) = box27686_10_gram135_run0 :=
  box27686_10_gram135_run0_eq

private def box27686_10_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram135_run0 0 0 3 7 (-22592081055775) false).map Grid.toRows)
private def box27686_10_gram135_left : Option (Grid 12) := box27686_10_gram135_leftRows.map Grid.ofRows
private theorem box27686_10_gram135_left_eq : splitChild? row27686Orientation.signs box27686_10_gram135_run0 0 0 3 7 (-22592081055775) false = box27686_10_gram135_left := by decide +kernel

private def box27686_10_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram135_run0 0 0 3 7 (-22592081055775) true).map Grid.toRows)
private def box27686_10_gram135_right : Option (Grid 12) := box27686_10_gram135_rightRows.map Grid.ofRows
private theorem box27686_10_gram135_right_eq : splitChild? row27686Orientation.signs box27686_10_gram135_run0 0 0 3 7 (-22592081055775) true = box27686_10_gram135_right := by decide +kernel

private def box27686_10_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram135_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a39173a3717031))).map Grid.toRows)
private def box27686_10_gram136_run0 : Option (Grid 12) := box27686_10_gram136_run0Rows.map Grid.ofRows
private theorem box27686_10_gram136_run0_eq : (box27686_10_gram135_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a39173a3717031)) = box27686_10_gram136_run0 := by decide +kernel

private theorem box27686_10_gram136_run : box27686_10_gram135_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a39173a3717031) = box27686_10_gram136_run0 :=
  box27686_10_gram136_run0_eq

def box27686_10_gram136 : Tree 12 := .close 8 0x73a887939871974087a39173a3717031
private theorem box27686_10_gram136_checked : box27686_10_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram135_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram136_run (by decide +kernel)

private def box27686_10_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram135_right.bind (run row27686Orientation.signs 25 0x73a88793a3719840974073a88793849380919840849391739073809198409740847184a787a380a3879391739073a3717031))).map Grid.toRows)
private def box27686_10_gram137_run0 : Option (Grid 12) := box27686_10_gram137_run0Rows.map Grid.ofRows
private theorem box27686_10_gram137_run0_eq : (box27686_10_gram135_right.bind (run row27686Orientation.signs 25 0x73a88793a3719840974073a88793849380919840849391739073809198409740847184a787a380a3879391739073a3717031)) = box27686_10_gram137_run0 := by decide +kernel

private theorem box27686_10_gram137_run : box27686_10_gram135_right.bind (run row27686Orientation.signs 25 0x73a88793a3719840974073a88793849380919840849391739073809198409740847184a787a380a3879391739073a3717031) = box27686_10_gram137_run0 :=
  box27686_10_gram137_run0_eq

def box27686_10_gram137 : Tree 12 := .close 25 0x73a88793a3719840974073a88793849380919840849391739073809198409740847184a787a380a3879391739073a3717031
private theorem box27686_10_gram137_checked : box27686_10_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram135_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram137_run (by decide +kernel)

def box27686_10_gram135 : Tree 12 := .split 3 0xa341a041a471 3 7 (-22592081055775) box27686_10_gram136 box27686_10_gram137
private theorem box27686_10_gram135_checked : box27686_10_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram134_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram135_run box27686_10_gram135_left_eq box27686_10_gram135_right_eq box27686_10_gram136_checked box27686_10_gram137_checked

private def box27686_10_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram134_right.bind (run row27686Orientation.signs 17 0x8471984084a787a38793a051a341a041984084a787a380a3507375a1a471a371a041))).map Grid.toRows)
private def box27686_10_gram138_run0 : Option (Grid 12) := box27686_10_gram138_run0Rows.map Grid.ofRows
private theorem box27686_10_gram138_run0_eq : (box27686_10_gram134_right.bind (run row27686Orientation.signs 17 0x8471984084a787a38793a051a341a041984084a787a380a3507375a1a471a371a041)) = box27686_10_gram138_run0 := by decide +kernel

private theorem box27686_10_gram138_run : box27686_10_gram134_right.bind (run row27686Orientation.signs 17 0x8471984084a787a38793a051a341a041984084a787a380a3507375a1a471a371a041) = box27686_10_gram138_run0 :=
  box27686_10_gram138_run0_eq

private def box27686_10_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram138_run0 0 0 3 7 (-22592081055775) false).map Grid.toRows)
private def box27686_10_gram138_left : Option (Grid 12) := box27686_10_gram138_leftRows.map Grid.ofRows
private theorem box27686_10_gram138_left_eq : splitChild? row27686Orientation.signs box27686_10_gram138_run0 0 0 3 7 (-22592081055775) false = box27686_10_gram138_left := by decide +kernel

private def box27686_10_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram138_run0 0 0 3 7 (-22592081055775) true).map Grid.toRows)
private def box27686_10_gram138_right : Option (Grid 12) := box27686_10_gram138_rightRows.map Grid.ofRows
private theorem box27686_10_gram138_right_eq : splitChild? row27686Orientation.signs box27686_10_gram138_run0 0 0 3 7 (-22592081055775) true = box27686_10_gram138_right := by decide +kernel

private def box27686_10_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram138_left.bind (run row27686Orientation.signs 32 0x8174849398b1b198b1a59873b573b39797a387a3a341a490a940a9b8b7a8ba81b781b1988793b193b3989083987391739840974080a3849380918471a0414031984087a380a384939173a37143717031))).map Grid.toRows)
private def box27686_10_gram139_run0 : Option (Grid 12) := box27686_10_gram139_run0Rows.map Grid.ofRows
private theorem box27686_10_gram139_run0_eq : (box27686_10_gram138_left.bind (run row27686Orientation.signs 32 0x8174849398b1b198b1a59873b573b39797a387a3a341a490a940a9b8b7a8ba81b781b1988793b193b3989083987391739840974080a3849380918471a0414031984087a380a384939173a37143717031)) = box27686_10_gram139_run0 := by decide +kernel

private def box27686_10_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram139_run0.bind (run row27686Orientation.signs 8 0x8174849398b1b198b1a59873b573b397))).map Grid.toRows)
private def box27686_10_gram139_run32 : Option (Grid 12) := box27686_10_gram139_run32Rows.map Grid.ofRows
private theorem box27686_10_gram139_run32_eq : (box27686_10_gram139_run0.bind (run row27686Orientation.signs 8 0x8174849398b1b198b1a59873b573b397)) = box27686_10_gram139_run32 := by decide +kernel

private theorem box27686_10_gram139_run : box27686_10_gram138_left.bind (run row27686Orientation.signs 40 0x8174849398b1b198b1a59873b573b39797a387a3a341a490a940a9b8b7a8ba81b781b1988793b193b3989083987391739840974080a3849380918471a0414031984087a380a384939173a37143717031) = box27686_10_gram139_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x8174849398b1b198b1a59873b573b39797a387a3a341a490a940a9b8b7a8ba81b781b1988793b193b3989083987391739840974080a3849380918471a0414031984087a380a384939173a37143717031 box27686_10_gram139_run0_eq (box27686_10_gram139_run32_eq)

def box27686_10_gram139 : Tree 12 := .close 40 0x8174849398b1b198b1a59873b573b39797a387a3a341a490a940a9b8b7a8ba81b781b1988793b193b3989083987391739840974080a3849380918471a0414031984087a380a384939173a37143717031
private theorem box27686_10_gram139_checked : box27686_10_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram138_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram139_run (by decide +kernel)

private def box27686_10_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram138_right.bind (run row27686Orientation.signs 3 0x984084939840))).map Grid.toRows)
private def box27686_10_gram140_run0 : Option (Grid 12) := box27686_10_gram140_run0Rows.map Grid.ofRows
private theorem box27686_10_gram140_run0_eq : (box27686_10_gram138_right.bind (run row27686Orientation.signs 3 0x984084939840)) = box27686_10_gram140_run0 := by decide +kernel

private theorem box27686_10_gram140_run : box27686_10_gram138_right.bind (run row27686Orientation.signs 3 0x984084939840) = box27686_10_gram140_run0 :=
  box27686_10_gram140_run0_eq

private def box27686_10_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram140_run0 0 0 1 7 (-124078931581475) false).map Grid.toRows)
private def box27686_10_gram140_left : Option (Grid 12) := box27686_10_gram140_leftRows.map Grid.ofRows
private theorem box27686_10_gram140_left_eq : splitChild? row27686Orientation.signs box27686_10_gram140_run0 0 0 1 7 (-124078931581475) false = box27686_10_gram140_left := by decide +kernel

private def box27686_10_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram140_run0 0 0 1 7 (-124078931581475) true).map Grid.toRows)
private def box27686_10_gram140_right : Option (Grid 12) := box27686_10_gram140_rightRows.map Grid.ofRows
private theorem box27686_10_gram140_right_eq : splitChild? row27686Orientation.signs box27686_10_gram140_run0 0 0 1 7 (-124078931581475) true = box27686_10_gram140_right := by decide +kernel

private def box27686_10_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram140_left.bind (run row27686Orientation.signs 30 0xb783b753b3a9a9b8b7a8a38787a3ba81a940b198a3878793b193a983b398987391739073a04140319840974087a39073807375a1a471a37143717031))).map Grid.toRows)
private def box27686_10_gram141_run0 : Option (Grid 12) := box27686_10_gram141_run0Rows.map Grid.ofRows
private theorem box27686_10_gram141_run0_eq : (box27686_10_gram140_left.bind (run row27686Orientation.signs 30 0xb783b753b3a9a9b8b7a8a38787a3ba81a940b198a3878793b193a983b398987391739073a04140319840974087a39073807375a1a471a37143717031)) = box27686_10_gram141_run0 := by decide +kernel

private theorem box27686_10_gram141_run : box27686_10_gram140_left.bind (run row27686Orientation.signs 30 0xb783b753b3a9a9b8b7a8a38787a3ba81a940b198a3878793b193a983b398987391739073a04140319840974087a39073807375a1a471a37143717031) = box27686_10_gram141_run0 :=
  box27686_10_gram141_run0_eq

def box27686_10_gram141 : Tree 12 := .close 30 0xb783b753b3a9a9b8b7a8a38787a3ba81a940b198a3878793b193a983b398987391739073a04140319840974087a39073807375a1a471a37143717031
private theorem box27686_10_gram141_checked : box27686_10_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram140_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram141_run (by decide +kernel)

private def box27686_10_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram140_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8b398b1988793b1939083987352739173817380919740b39875a387939873917380735371a041403132709840974087a3a983907375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_10_gram142_run0 : Option (Grid 12) := box27686_10_gram142_run0Rows.map Grid.ofRows
private theorem box27686_10_gram142_run0_eq : (box27686_10_gram140_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8b398b1988793b1939083987352739173817380919740b39875a387939873917380735371a041403132709840974087a3a983907375a1a4718471a37143717031)) = box27686_10_gram142_run0 := by decide +kernel

private def box27686_10_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram142_run0.bind (run row27686Orientation.signs 15 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8))).map Grid.toRows)
private def box27686_10_gram142_run32 : Option (Grid 12) := box27686_10_gram142_run32Rows.map Grid.ofRows
private theorem box27686_10_gram142_run32_eq : (box27686_10_gram142_run0.bind (run row27686Orientation.signs 15 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8)) = box27686_10_gram142_run32 := by decide +kernel

private theorem box27686_10_gram142_run : box27686_10_gram140_right.bind (run row27686Orientation.signs 47 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8b398b1988793b1939083987352739173817380919740b39875a387939873917380735371a041403132709840974087a3a983907375a1a4718471a37143717031) = box27686_10_gram142_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8b398b1988793b1939083987352739173817380919740b39875a387939873917380735371a041403132709840974087a3a983907375a1a4718471a37143717031 box27686_10_gram142_run0_eq (box27686_10_gram142_run32_eq)

def box27686_10_gram142 : Tree 12 := .close 47 0xb265b573b273b753b732b3a9a9b8b7a8b375b265b573ba81b781a940b7a8b398b1988793b1939083987352739173817380919740b39875a387939873917380735371a041403132709840974087a3a983907375a1a4718471a37143717031
private theorem box27686_10_gram142_checked : box27686_10_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram140_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram142_run (by decide +kernel)

def box27686_10_gram140 : Tree 12 := .split 3 0x984084939840 1 7 (-124078931581475) box27686_10_gram141 box27686_10_gram142
private theorem box27686_10_gram140_checked : box27686_10_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram138_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram140_run box27686_10_gram140_left_eq box27686_10_gram140_right_eq box27686_10_gram141_checked box27686_10_gram142_checked

def box27686_10_gram138 : Tree 12 := .split 17 0x8471984084a787a38793a051a341a041984084a787a380a3507375a1a471a371a041 3 7 (-22592081055775) box27686_10_gram139 box27686_10_gram140
private theorem box27686_10_gram138_checked : box27686_10_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram134_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram138_run box27686_10_gram138_left_eq box27686_10_gram138_right_eq box27686_10_gram139_checked box27686_10_gram140_checked

def box27686_10_gram134 : Tree 12 := .split 12 0x87938493809198319173974091404031a471437197417031 1 10 (135756195730783) box27686_10_gram135 box27686_10_gram138
private theorem box27686_10_gram134_checked : box27686_10_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram126_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram134_run box27686_10_gram134_left_eq box27686_10_gram134_right_eq box27686_10_gram135_checked box27686_10_gram138_checked

def box27686_10_gram126 : Tree 12 := .split 1 0x9541 1 7 (-135756195730785) box27686_10_gram127 box27686_10_gram134
theorem box27686_10_gram126_checked : box27686_10_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram125_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram126_run box27686_10_gram126_left_eq box27686_10_gram126_right_eq box27686_10_gram127_checked box27686_10_gram134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
