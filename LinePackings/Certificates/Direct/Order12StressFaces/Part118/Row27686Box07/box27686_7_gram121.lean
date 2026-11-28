module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram111_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_7_gram121_run0 : Option (Grid 12) := box27686_7_gram121_run0Rows.map Grid.ofRows
private theorem box27686_7_gram121_run0_eq : (box27686_7_gram111_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_7_gram121_run0 := by decide +kernel

private theorem box27686_7_gram121_run : box27686_7_gram111_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_7_gram121_run0 :=
  box27686_7_gram121_run0_eq

private def box27686_7_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram121_run0 0 0 3 7 (-11866337580396) false).map Grid.toRows)
private def box27686_7_gram121_left : Option (Grid 12) := box27686_7_gram121_leftRows.map Grid.ofRows
private theorem box27686_7_gram121_left_eq : splitChild? row27686Orientation.signs box27686_7_gram121_run0 0 0 3 7 (-11866337580396) false = box27686_7_gram121_left := by decide +kernel

private def box27686_7_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram121_run0 0 0 3 7 (-11866337580396) true).map Grid.toRows)
private def box27686_7_gram121_right : Option (Grid 12) := box27686_7_gram121_rightRows.map Grid.ofRows
private theorem box27686_7_gram121_right_eq : splitChild? row27686Orientation.signs box27686_7_gram121_run0 0 0 3 7 (-11866337580396) true = box27686_7_gram121_right := by decide +kernel

private def box27686_7_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram121_left.bind (run row27686Orientation.signs 2 0xa9419541))).map Grid.toRows)
private def box27686_7_gram122_run0 : Option (Grid 12) := box27686_7_gram122_run0Rows.map Grid.ofRows
private theorem box27686_7_gram122_run0_eq : (box27686_7_gram121_left.bind (run row27686Orientation.signs 2 0xa9419541)) = box27686_7_gram122_run0 := by decide +kernel

private theorem box27686_7_gram122_run : box27686_7_gram121_left.bind (run row27686Orientation.signs 2 0xa9419541) = box27686_7_gram122_run0 :=
  box27686_7_gram122_run0_eq

private def box27686_7_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram122_run0 0 0 1 7 (-134803401766389) false).map Grid.toRows)
private def box27686_7_gram122_left : Option (Grid 12) := box27686_7_gram122_leftRows.map Grid.ofRows
private theorem box27686_7_gram122_left_eq : splitChild? row27686Orientation.signs box27686_7_gram122_run0 0 0 1 7 (-134803401766389) false = box27686_7_gram122_left := by decide +kernel

private def box27686_7_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram122_run0 0 0 1 7 (-134803401766389) true).map Grid.toRows)
private def box27686_7_gram122_right : Option (Grid 12) := box27686_7_gram122_rightRows.map Grid.ofRows
private theorem box27686_7_gram122_right_eq : splitChild? row27686Orientation.signs box27686_7_gram122_run0 0 0 1 7 (-134803401766389) true = box27686_7_gram122_right := by decide +kernel

private def box27686_7_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram122_left.bind (run row27686Orientation.signs 9 0x879384938091983191739740403143717031))).map Grid.toRows)
private def box27686_7_gram123_run0 : Option (Grid 12) := box27686_7_gram123_run0Rows.map Grid.ofRows
private theorem box27686_7_gram123_run0_eq : (box27686_7_gram122_left.bind (run row27686Orientation.signs 9 0x879384938091983191739740403143717031)) = box27686_7_gram123_run0 := by decide +kernel

private theorem box27686_7_gram123_run : box27686_7_gram122_left.bind (run row27686Orientation.signs 9 0x879384938091983191739740403143717031) = box27686_7_gram123_run0 :=
  box27686_7_gram123_run0_eq

private def box27686_7_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram123_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram123_left : Option (Grid 12) := box27686_7_gram123_leftRows.map Grid.ofRows
private theorem box27686_7_gram123_left_eq : splitChild? row27686Orientation.signs box27686_7_gram123_run0 0 0 1 10 (134803401766387) false = box27686_7_gram123_left := by decide +kernel

private def box27686_7_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram123_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram123_right : Option (Grid 12) := box27686_7_gram123_rightRows.map Grid.ofRows
private theorem box27686_7_gram123_right_eq : splitChild? row27686Orientation.signs box27686_7_gram123_run0 0 0 1 10 (134803401766387) true = box27686_7_gram123_right := by decide +kernel

private def box27686_7_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram123_left.bind (run row27686Orientation.signs 19 0xa094a983a341a490a940984084a787a380a3a983a341a490a983a051a341a041507375a1a471))).map Grid.toRows)
private def box27686_7_gram124_run0 : Option (Grid 12) := box27686_7_gram124_run0Rows.map Grid.ofRows
private theorem box27686_7_gram124_run0_eq : (box27686_7_gram123_left.bind (run row27686Orientation.signs 19 0xa094a983a341a490a940984084a787a380a3a983a341a490a983a051a341a041507375a1a471)) = box27686_7_gram124_run0 := by decide +kernel

private theorem box27686_7_gram124_run : box27686_7_gram123_left.bind (run row27686Orientation.signs 19 0xa094a983a341a490a940984084a787a380a3a983a341a490a983a051a341a041507375a1a471) = box27686_7_gram124_run0 :=
  box27686_7_gram124_run0_eq

def box27686_7_gram124 : Tree 12 := .close 19 0xa094a983a341a490a940984084a787a380a3a983a341a490a983a051a341a041507375a1a471
private theorem box27686_7_gram124_checked : box27686_7_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram123_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram124_run (by decide +kernel)

private def box27686_7_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram123_right.bind (run row27686Orientation.signs 15 0x84a78793984084a787938493981087a380a3a051a341a041507375a1a471))).map Grid.toRows)
private def box27686_7_gram125_run0 : Option (Grid 12) := box27686_7_gram125_run0Rows.map Grid.ofRows
private theorem box27686_7_gram125_run0_eq : (box27686_7_gram123_right.bind (run row27686Orientation.signs 15 0x84a78793984084a787938493981087a380a3a051a341a041507375a1a471)) = box27686_7_gram125_run0 := by decide +kernel

private theorem box27686_7_gram125_run : box27686_7_gram123_right.bind (run row27686Orientation.signs 15 0x84a78793984084a787938493981087a380a3a051a341a041507375a1a471) = box27686_7_gram125_run0 :=
  box27686_7_gram125_run0_eq

private def box27686_7_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram125_run0 0 0 3 7 (-23929224488543) false).map Grid.toRows)
private def box27686_7_gram125_left : Option (Grid 12) := box27686_7_gram125_leftRows.map Grid.ofRows
private theorem box27686_7_gram125_left_eq : splitChild? row27686Orientation.signs box27686_7_gram125_run0 0 0 3 7 (-23929224488543) false = box27686_7_gram125_left := by decide +kernel

private def box27686_7_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram125_run0 0 0 3 7 (-23929224488543) true).map Grid.toRows)
private def box27686_7_gram125_right : Option (Grid 12) := box27686_7_gram125_rightRows.map Grid.ofRows
private theorem box27686_7_gram125_right_eq : splitChild? row27686Orientation.signs box27686_7_gram125_run0 0 0 3 7 (-23929224488543) true = box27686_7_gram125_right := by decide +kernel

private def box27686_7_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram125_left.bind (run row27686Orientation.signs 32 0x75b995b8b7a885a487a375a38493ba83b78397839873b5739573857354a1a490b3a9b7a8b39885a7a38787a375a3a983a97398739870a38787a3a38787a3879398409740a38787a3879384938471a34140319870a940974087a387939073a37143717031))).map Grid.toRows)
private def box27686_7_gram126_run0 : Option (Grid 12) := box27686_7_gram126_run0Rows.map Grid.ofRows
private theorem box27686_7_gram126_run0_eq : (box27686_7_gram125_left.bind (run row27686Orientation.signs 32 0x75b995b8b7a885a487a375a38493ba83b78397839873b5739573857354a1a490b3a9b7a8b39885a7a38787a375a3a983a97398739870a38787a3a38787a3879398409740a38787a3879384938471a34140319870a940974087a387939073a37143717031)) = box27686_7_gram126_run0 := by decide +kernel

private def box27686_7_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram126_run0.bind (run row27686Orientation.signs 18 0x75b995b8b7a885a487a375a38493ba83b78397839873b5739573857354a1a490b3a9b7a8))).map Grid.toRows)
private def box27686_7_gram126_run32 : Option (Grid 12) := box27686_7_gram126_run32Rows.map Grid.ofRows
private theorem box27686_7_gram126_run32_eq : (box27686_7_gram126_run0.bind (run row27686Orientation.signs 18 0x75b995b8b7a885a487a375a38493ba83b78397839873b5739573857354a1a490b3a9b7a8)) = box27686_7_gram126_run32 := by decide +kernel

private theorem box27686_7_gram126_run : box27686_7_gram125_left.bind (run row27686Orientation.signs 50 0x75b995b8b7a885a487a375a38493ba83b78397839873b5739573857354a1a490b3a9b7a8b39885a7a38787a375a3a983a97398739870a38787a3a38787a3879398409740a38787a3879384938471a34140319870a940974087a387939073a37143717031) = box27686_7_gram126_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x75b995b8b7a885a487a375a38493ba83b78397839873b5739573857354a1a490b3a9b7a8b39885a7a38787a375a3a983a97398739870a38787a3a38787a3879398409740a38787a3879384938471a34140319870a940974087a387939073a37143717031 box27686_7_gram126_run0_eq (box27686_7_gram126_run32_eq)

def box27686_7_gram126 : Tree 12 := .close 50 0x75b995b8b7a885a487a375a38493ba83b78397839873b5739573857354a1a490b3a9b7a8b39885a7a38787a375a3a983a97398739870a38787a3a38787a3879398409740a38787a3879384938471a34140319870a940974087a387939073a37143717031
private theorem box27686_7_gram126_checked : box27686_7_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram125_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram126_run (by decide +kernel)

private def box27686_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram125_right.bind (run row27686Orientation.signs 32 0x73b5b79575b3b7a375a3b793ba73b5739573b78195b8b7a8b398b19885a7a387b37587a375a3b193ba83b7839873b5738173b3a9b7a8b398a38787a38793a983b783987385739870a38787a387939870a38787a380a387939840a38787a380a3879384938091a9409840a38787938493917390738091847198709740914084a787a387939173907370319840))).map Grid.toRows)
private def box27686_7_gram127_run0 : Option (Grid 12) := box27686_7_gram127_run0Rows.map Grid.ofRows
private theorem box27686_7_gram127_run0_eq : (box27686_7_gram125_right.bind (run row27686Orientation.signs 32 0x73b5b79575b3b7a375a3b793ba73b5739573b78195b8b7a8b398b19885a7a387b37587a375a3b193ba83b7839873b5738173b3a9b7a8b398a38787a38793a983b783987385739870a38787a387939870a38787a380a387939840a38787a380a3879384938091a9409840a38787938493917390738091847198709740914084a787a387939173907370319840)) = box27686_7_gram127_run0 := by decide +kernel

private def box27686_7_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram127_run0.bind (run row27686Orientation.signs 32 0x73b5b79575b3b7a375a3b793ba73b5739573b78195b8b7a8b398b19885a7a387b37587a375a3b193ba83b7839873b5738173b3a9b7a8b398a38787a38793a983b783987385739870a38787a3))).map Grid.toRows)
private def box27686_7_gram127_run32 : Option (Grid 12) := box27686_7_gram127_run32Rows.map Grid.ofRows
private theorem box27686_7_gram127_run32_eq : (box27686_7_gram127_run0.bind (run row27686Orientation.signs 32 0x73b5b79575b3b7a375a3b793ba73b5739573b78195b8b7a8b398b19885a7a387b37587a375a3b193ba83b7839873b5738173b3a9b7a8b398a38787a38793a983b783987385739870a38787a3)) = box27686_7_gram127_run32 := by decide +kernel

private def box27686_7_gram127_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram127_run32.bind (run row27686Orientation.signs 6 0x73b5b79575b3b7a375a3b793))).map Grid.toRows)
private def box27686_7_gram127_run64 : Option (Grid 12) := box27686_7_gram127_run64Rows.map Grid.ofRows
private theorem box27686_7_gram127_run64_eq : (box27686_7_gram127_run32.bind (run row27686Orientation.signs 6 0x73b5b79575b3b7a375a3b793)) = box27686_7_gram127_run64 := by decide +kernel

private theorem box27686_7_gram127_run : box27686_7_gram125_right.bind (run row27686Orientation.signs 70 0x73b5b79575b3b7a375a3b793ba73b5739573b78195b8b7a8b398b19885a7a387b37587a375a3b193ba83b7839873b5738173b3a9b7a8b398a38787a38793a983b783987385739870a38787a387939870a38787a380a387939840a38787a380a3879384938091a9409840a38787938493917390738091847198709740914084a787a387939173907370319840) = box27686_7_gram127_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x73b5b79575b3b7a375a3b793ba73b5739573b78195b8b7a8b398b19885a7a387b37587a375a3b193ba83b7839873b5738173b3a9b7a8b398a38787a38793a983b783987385739870a38787a387939870a38787a380a387939840a38787a380a3879384938091a9409840a38787938493917390738091847198709740914084a787a387939173907370319840 box27686_7_gram127_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x73b5b79575b3b7a375a3b793ba73b5739573b78195b8b7a8b398b19885a7a387b37587a375a3b193ba83b7839873b5738173b3a9b7a8b398a38787a38793a983b783987385739870a38787a3 box27686_7_gram127_run32_eq (box27686_7_gram127_run64_eq))

def box27686_7_gram127 : Tree 12 := .close 70 0x73b5b79575b3b7a375a3b793ba73b5739573b78195b8b7a8b398b19885a7a387b37587a375a3b193ba83b7839873b5738173b3a9b7a8b398a38787a38793a983b783987385739870a38787a387939870a38787a380a387939840a38787a380a3879384938091a9409840a38787938493917390738091847198709740914084a787a387939173907370319840
private theorem box27686_7_gram127_checked : box27686_7_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram125_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram127_run (by decide +kernel)

def box27686_7_gram125 : Tree 12 := .split 15 0x84a78793984084a787938493981087a380a3a051a341a041507375a1a471 3 7 (-23929224488543) box27686_7_gram126 box27686_7_gram127
private theorem box27686_7_gram125_checked : box27686_7_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram123_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram125_run box27686_7_gram125_left_eq box27686_7_gram125_right_eq box27686_7_gram126_checked box27686_7_gram127_checked

def box27686_7_gram123 : Tree 12 := .split 9 0x879384938091983191739740403143717031 1 10 (134803401766387) box27686_7_gram124 box27686_7_gram125
private theorem box27686_7_gram123_checked : box27686_7_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram122_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram123_run box27686_7_gram123_left_eq box27686_7_gram123_right_eq box27686_7_gram124_checked box27686_7_gram125_checked

private def box27686_7_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram122_right.bind (run row27686Orientation.signs 9 0x879380919831917397404031437197417031))).map Grid.toRows)
private def box27686_7_gram128_run0 : Option (Grid 12) := box27686_7_gram128_run0Rows.map Grid.ofRows
private theorem box27686_7_gram128_run0_eq : (box27686_7_gram122_right.bind (run row27686Orientation.signs 9 0x879380919831917397404031437197417031)) = box27686_7_gram128_run0 := by decide +kernel

private theorem box27686_7_gram128_run : box27686_7_gram122_right.bind (run row27686Orientation.signs 9 0x879380919831917397404031437197417031) = box27686_7_gram128_run0 :=
  box27686_7_gram128_run0_eq

private def box27686_7_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram128_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram128_left : Option (Grid 12) := box27686_7_gram128_leftRows.map Grid.ofRows
private theorem box27686_7_gram128_left_eq : splitChild? row27686Orientation.signs box27686_7_gram128_run0 0 0 1 10 (134803401766387) false = box27686_7_gram128_left := by decide +kernel

private def box27686_7_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram128_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram128_right : Option (Grid 12) := box27686_7_gram128_rightRows.map Grid.ofRows
private theorem box27686_7_gram128_right_eq : splitChild? row27686Orientation.signs box27686_7_gram128_run0 0 0 1 10 (134803401766387) true = box27686_7_gram128_right := by decide +kernel

private def box27686_7_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram128_left.bind (run row27686Orientation.signs 25 0x73a88793a341a490984080a38493a9838471a341a49087a3a983a341a490a94084a787a3a983a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_7_gram129_run0 : Option (Grid 12) := box27686_7_gram129_run0Rows.map Grid.ofRows
private theorem box27686_7_gram129_run0_eq : (box27686_7_gram128_left.bind (run row27686Orientation.signs 25 0x73a88793a341a490984080a38493a9838471a341a49087a3a983a341a490a94084a787a3a983a051a341a041504154a1a471)) = box27686_7_gram129_run0 := by decide +kernel

private theorem box27686_7_gram129_run : box27686_7_gram128_left.bind (run row27686Orientation.signs 25 0x73a88793a341a490984080a38493a9838471a341a49087a3a983a341a490a94084a787a3a983a051a341a041504154a1a471) = box27686_7_gram129_run0 :=
  box27686_7_gram129_run0_eq

def box27686_7_gram129 : Tree 12 := .close 25 0x73a88793a341a490984080a38493a9838471a341a49087a3a983a341a490a94084a787a3a983a051a341a041504154a1a471
private theorem box27686_7_gram129_checked : box27686_7_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram128_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram129_run (by decide +kernel)

private def box27686_7_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram128_right.bind (run row27686Orientation.signs 12 0x847187a3a051a341a041504184a787a375a154a1a471a371))).map Grid.toRows)
private def box27686_7_gram130_run0 : Option (Grid 12) := box27686_7_gram130_run0Rows.map Grid.ofRows
private theorem box27686_7_gram130_run0_eq : (box27686_7_gram128_right.bind (run row27686Orientation.signs 12 0x847187a3a051a341a041504184a787a375a154a1a471a371)) = box27686_7_gram130_run0 := by decide +kernel

private theorem box27686_7_gram130_run : box27686_7_gram128_right.bind (run row27686Orientation.signs 12 0x847187a3a051a341a041504184a787a375a154a1a471a371) = box27686_7_gram130_run0 :=
  box27686_7_gram130_run0_eq

private def box27686_7_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram130_run0 0 0 3 7 (-23929224488543) false).map Grid.toRows)
private def box27686_7_gram130_left : Option (Grid 12) := box27686_7_gram130_leftRows.map Grid.ofRows
private theorem box27686_7_gram130_left_eq : splitChild? row27686Orientation.signs box27686_7_gram130_run0 0 0 3 7 (-23929224488543) false = box27686_7_gram130_left := by decide +kernel

private def box27686_7_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram130_run0 0 0 3 7 (-23929224488543) true).map Grid.toRows)
private def box27686_7_gram130_right : Option (Grid 12) := box27686_7_gram130_rightRows.map Grid.ofRows
private theorem box27686_7_gram130_right_eq : splitChild? row27686Orientation.signs box27686_7_gram130_run0 0 0 3 7 (-23929224488543) true = box27686_7_gram130_right := by decide +kernel

private def box27686_7_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram130_left.bind (run row27686Orientation.signs 32 0x52b6b265b273b753b7a8b39787a3b57397a1a341a490a9409140a9b8b7a8ba81b781b198b193b3989083987397319840914080a38793527380918471a04140313270984087a375a380a3849391739743a3714371))).map Grid.toRows)
private def box27686_7_gram131_run0 : Option (Grid 12) := box27686_7_gram131_run0Rows.map Grid.ofRows
private theorem box27686_7_gram131_run0_eq : (box27686_7_gram130_left.bind (run row27686Orientation.signs 32 0x52b6b265b273b753b7a8b39787a3b57397a1a341a490a9409140a9b8b7a8ba81b781b198b193b3989083987397319840914080a38793527380918471a04140313270984087a375a380a3849391739743a3714371)) = box27686_7_gram131_run0 := by decide +kernel

private def box27686_7_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram131_run0.bind (run row27686Orientation.signs 10 0x52b6b265b273b753b7a8b39787a3b57397a1a341))).map Grid.toRows)
private def box27686_7_gram131_run32 : Option (Grid 12) := box27686_7_gram131_run32Rows.map Grid.ofRows
private theorem box27686_7_gram131_run32_eq : (box27686_7_gram131_run0.bind (run row27686Orientation.signs 10 0x52b6b265b273b753b7a8b39787a3b57397a1a341)) = box27686_7_gram131_run32 := by decide +kernel

private theorem box27686_7_gram131_run : box27686_7_gram130_left.bind (run row27686Orientation.signs 42 0x52b6b265b273b753b7a8b39787a3b57397a1a341a490a9409140a9b8b7a8ba81b781b198b193b3989083987397319840914080a38793527380918471a04140313270984087a375a380a3849391739743a3714371) = box27686_7_gram131_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b265b273b753b7a8b39787a3b57397a1a341a490a9409140a9b8b7a8ba81b781b198b193b3989083987397319840914080a38793527380918471a04140313270984087a375a380a3849391739743a3714371 box27686_7_gram131_run0_eq (box27686_7_gram131_run32_eq)

def box27686_7_gram131 : Tree 12 := .close 42 0x52b6b265b273b753b7a8b39787a3b57397a1a341a490a9409140a9b8b7a8ba81b781b198b193b3989083987397319840914080a38793527380918471a04140313270984087a375a380a3849391739743a3714371
private theorem box27686_7_gram131_checked : box27686_7_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram130_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram131_run (by decide +kernel)

private def box27686_7_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram130_right.bind (run row27686Orientation.signs 7 0xb783879398409740849380a37031))).map Grid.toRows)
private def box27686_7_gram132_run0 : Option (Grid 12) := box27686_7_gram132_run0Rows.map Grid.ofRows
private theorem box27686_7_gram132_run0_eq : (box27686_7_gram130_right.bind (run row27686Orientation.signs 7 0xb783879398409740849380a37031)) = box27686_7_gram132_run0 := by decide +kernel

private theorem box27686_7_gram132_run : box27686_7_gram130_right.bind (run row27686Orientation.signs 7 0xb783879398409740849380a37031) = box27686_7_gram132_run0 :=
  box27686_7_gram132_run0_eq

private def box27686_7_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram132_run0 0 0 1 7 (-123059697599746) false).map Grid.toRows)
private def box27686_7_gram132_left : Option (Grid 12) := box27686_7_gram132_leftRows.map Grid.ofRows
private theorem box27686_7_gram132_left_eq : splitChild? row27686Orientation.signs box27686_7_gram132_run0 0 0 1 7 (-123059697599746) false = box27686_7_gram132_left := by decide +kernel

private def box27686_7_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram132_run0 0 0 1 7 (-123059697599746) true).map Grid.toRows)
private def box27686_7_gram132_right : Option (Grid 12) := box27686_7_gram132_rightRows.map Grid.ofRows
private theorem box27686_7_gram132_right_eq : splitChild? row27686Orientation.signs box27686_7_gram132_run0 0 0 1 7 (-123059697599746) true = box27686_7_gram132_right := by decide +kernel

private def box27686_7_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram132_left.bind (run row27686Orientation.signs 27 0x52b6b2a3ba83b573a2735273a37153713270b3a9b7a873a8b398a38787939873a9409840974087a3a983907375a1a4718471a3717031))).map Grid.toRows)
private def box27686_7_gram133_run0 : Option (Grid 12) := box27686_7_gram133_run0Rows.map Grid.ofRows
private theorem box27686_7_gram133_run0_eq : (box27686_7_gram132_left.bind (run row27686Orientation.signs 27 0x52b6b2a3ba83b573a2735273a37153713270b3a9b7a873a8b398a38787939873a9409840974087a3a983907375a1a4718471a3717031)) = box27686_7_gram133_run0 := by decide +kernel

private theorem box27686_7_gram133_run : box27686_7_gram132_left.bind (run row27686Orientation.signs 27 0x52b6b2a3ba83b573a2735273a37153713270b3a9b7a873a8b398a38787939873a9409840974087a3a983907375a1a4718471a3717031) = box27686_7_gram133_run0 :=
  box27686_7_gram133_run0_eq

def box27686_7_gram133 : Tree 12 := .close 27 0x52b6b2a3ba83b573a2735273a37153713270b3a9b7a873a8b398a38787939873a9409840974087a3a983907375a1a4718471a3717031
private theorem box27686_7_gram133_checked : box27686_7_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram132_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram133_run (by decide +kernel)

private def box27686_7_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram132_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b3a9a9b8b7a852b6b2a3b573ba81b781a940b7a8b198b193b39875a387939873a273a041403132709840974087a3a4718471a37143717031))).map Grid.toRows)
private def box27686_7_gram134_run0 : Option (Grid 12) := box27686_7_gram134_run0Rows.map Grid.ofRows
private theorem box27686_7_gram134_run0_eq : (box27686_7_gram132_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b3a9a9b8b7a852b6b2a3b573ba81b781a940b7a8b198b193b39875a387939873a273a041403132709840974087a3a4718471a37143717031)) = box27686_7_gram134_run0 := by decide +kernel

private def box27686_7_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram134_run0.bind (run row27686Orientation.signs 1 0xb265))).map Grid.toRows)
private def box27686_7_gram134_run32 : Option (Grid 12) := box27686_7_gram134_run32Rows.map Grid.ofRows
private theorem box27686_7_gram134_run32_eq : (box27686_7_gram134_run0.bind (run row27686Orientation.signs 1 0xb265)) = box27686_7_gram134_run32 := by decide +kernel

private theorem box27686_7_gram134_run : box27686_7_gram132_right.bind (run row27686Orientation.signs 33 0xb265b573b2735273b753b3a9a9b8b7a852b6b2a3b573ba81b781a940b7a8b198b193b39875a387939873a273a041403132709840974087a3a4718471a37143717031) = box27686_7_gram134_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb265b573b2735273b753b3a9a9b8b7a852b6b2a3b573ba81b781a940b7a8b198b193b39875a387939873a273a041403132709840974087a3a4718471a37143717031 box27686_7_gram134_run0_eq (box27686_7_gram134_run32_eq)

def box27686_7_gram134 : Tree 12 := .close 33 0xb265b573b2735273b753b3a9a9b8b7a852b6b2a3b573ba81b781a940b7a8b198b193b39875a387939873a273a041403132709840974087a3a4718471a37143717031
private theorem box27686_7_gram134_checked : box27686_7_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram132_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram134_run (by decide +kernel)

def box27686_7_gram132 : Tree 12 := .split 7 0xb783879398409740849380a37031 1 7 (-123059697599746) box27686_7_gram133 box27686_7_gram134
private theorem box27686_7_gram132_checked : box27686_7_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram130_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram132_run box27686_7_gram132_left_eq box27686_7_gram132_right_eq box27686_7_gram133_checked box27686_7_gram134_checked

def box27686_7_gram130 : Tree 12 := .split 12 0x847187a3a051a341a041504184a787a375a154a1a471a371 3 7 (-23929224488543) box27686_7_gram131 box27686_7_gram132
private theorem box27686_7_gram130_checked : box27686_7_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram128_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram130_run box27686_7_gram130_left_eq box27686_7_gram130_right_eq box27686_7_gram131_checked box27686_7_gram132_checked

def box27686_7_gram128 : Tree 12 := .split 9 0x879380919831917397404031437197417031 1 10 (134803401766387) box27686_7_gram129 box27686_7_gram130
private theorem box27686_7_gram128_checked : box27686_7_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram122_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram128_run box27686_7_gram128_left_eq box27686_7_gram128_right_eq box27686_7_gram129_checked box27686_7_gram130_checked

def box27686_7_gram122 : Tree 12 := .split 2 0xa9419541 1 7 (-134803401766389) box27686_7_gram123 box27686_7_gram128
private theorem box27686_7_gram122_checked : box27686_7_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram121_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram122_run box27686_7_gram122_left_eq box27686_7_gram122_right_eq box27686_7_gram123_checked box27686_7_gram128_checked

private theorem box27686_7_gram135_run : box27686_7_gram121_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram121_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram121_right

private def box27686_7_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram121_right 0 0 1 7 (-134803401766389) false).map Grid.toRows)
private def box27686_7_gram135_left : Option (Grid 12) := box27686_7_gram135_leftRows.map Grid.ofRows
private theorem box27686_7_gram135_left_eq : splitChild? row27686Orientation.signs box27686_7_gram121_right 0 0 1 7 (-134803401766389) false = box27686_7_gram135_left := by decide +kernel

private def box27686_7_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram121_right 0 0 1 7 (-134803401766389) true).map Grid.toRows)
private def box27686_7_gram135_right : Option (Grid 12) := box27686_7_gram135_rightRows.map Grid.ofRows
private theorem box27686_7_gram135_right_eq : splitChild? row27686Orientation.signs box27686_7_gram121_right 0 0 1 7 (-134803401766389) true = box27686_7_gram135_right := by decide +kernel

private def box27686_7_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram135_left.bind (run row27686Orientation.signs 9 0x437197404375a97495745073974175317031))).map Grid.toRows)
private def box27686_7_gram136_run0 : Option (Grid 12) := box27686_7_gram136_run0Rows.map Grid.ofRows
private theorem box27686_7_gram136_run0_eq : (box27686_7_gram135_left.bind (run row27686Orientation.signs 9 0x437197404375a97495745073974175317031)) = box27686_7_gram136_run0 := by decide +kernel

private theorem box27686_7_gram136_run : box27686_7_gram135_left.bind (run row27686Orientation.signs 9 0x437197404375a97495745073974175317031) = box27686_7_gram136_run0 :=
  box27686_7_gram136_run0_eq

private def box27686_7_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram136_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram136_left : Option (Grid 12) := box27686_7_gram136_leftRows.map Grid.ofRows
private theorem box27686_7_gram136_left_eq : splitChild? row27686Orientation.signs box27686_7_gram136_run0 0 0 1 10 (134803401766387) false = box27686_7_gram136_left := by decide +kernel

private def box27686_7_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram136_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram136_right : Option (Grid 12) := box27686_7_gram136_rightRows.map Grid.ofRows
private theorem box27686_7_gram136_right_eq : splitChild? row27686Orientation.signs box27686_7_gram136_run0 0 0 1 10 (134803401766387) true = box27686_7_gram136_right := by decide +kernel

private def box27686_7_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram136_left.bind (run row27686Orientation.signs 8 0x87a39853a341a041957375a1a471a051))).map Grid.toRows)
private def box27686_7_gram137_run0 : Option (Grid 12) := box27686_7_gram137_run0Rows.map Grid.ofRows
private theorem box27686_7_gram137_run0_eq : (box27686_7_gram136_left.bind (run row27686Orientation.signs 8 0x87a39853a341a041957375a1a471a051)) = box27686_7_gram137_run0 := by decide +kernel

private theorem box27686_7_gram137_run : box27686_7_gram136_left.bind (run row27686Orientation.signs 8 0x87a39853a341a041957375a1a471a051) = box27686_7_gram137_run0 :=
  box27686_7_gram137_run0_eq

private def box27686_7_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram137_run0 0 0 3 7 (196549327751) false).map Grid.toRows)
private def box27686_7_gram137_left : Option (Grid 12) := box27686_7_gram137_leftRows.map Grid.ofRows
private theorem box27686_7_gram137_left_eq : splitChild? row27686Orientation.signs box27686_7_gram137_run0 0 0 3 7 (196549327751) false = box27686_7_gram137_left := by decide +kernel

private def box27686_7_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram137_run0 0 0 3 7 (196549327751) true).map Grid.toRows)
private def box27686_7_gram137_right : Option (Grid 12) := box27686_7_gram137_rightRows.map Grid.ofRows
private theorem box27686_7_gram137_right_eq : splitChild? row27686Orientation.signs box27686_7_gram137_run0 0 0 3 7 (196549327751) true = box27686_7_gram137_right := by decide +kernel

private def box27686_7_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram137_left.bind (run row27686Orientation.signs 24 0xa097a094a983a341a4909870a983907380738091a3414031a4909870a940974087a380a3a98391739073a37143717031))).map Grid.toRows)
private def box27686_7_gram138_run0 : Option (Grid 12) := box27686_7_gram138_run0Rows.map Grid.ofRows
private theorem box27686_7_gram138_run0_eq : (box27686_7_gram137_left.bind (run row27686Orientation.signs 24 0xa097a094a983a341a4909870a983907380738091a3414031a4909870a940974087a380a3a98391739073a37143717031)) = box27686_7_gram138_run0 := by decide +kernel

private theorem box27686_7_gram138_run : box27686_7_gram137_left.bind (run row27686Orientation.signs 24 0xa097a094a983a341a4909870a983907380738091a3414031a4909870a940974087a380a3a98391739073a37143717031) = box27686_7_gram138_run0 :=
  box27686_7_gram138_run0_eq

def box27686_7_gram138 : Tree 12 := .close 24 0xa097a094a983a341a4909870a983907380738091a3414031a4909870a940974087a380a3a98391739073a37143717031
private theorem box27686_7_gram138_checked : box27686_7_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram137_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram138_run (by decide +kernel)

private def box27686_7_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram137_right.bind (run row27686Orientation.signs 15 0x73a88793a341a4909870a9408793a98380739870974087a3907380737031))).map Grid.toRows)
private def box27686_7_gram139_run0 : Option (Grid 12) := box27686_7_gram139_run0Rows.map Grid.ofRows
private theorem box27686_7_gram139_run0_eq : (box27686_7_gram137_right.bind (run row27686Orientation.signs 15 0x73a88793a341a4909870a9408793a98380739870974087a3907380737031)) = box27686_7_gram139_run0 := by decide +kernel

private theorem box27686_7_gram139_run : box27686_7_gram137_right.bind (run row27686Orientation.signs 15 0x73a88793a341a4909870a9408793a98380739870974087a3907380737031) = box27686_7_gram139_run0 :=
  box27686_7_gram139_run0_eq

def box27686_7_gram139 : Tree 12 := .close 15 0x73a88793a341a4909870a9408793a98380739870974087a3907380737031
private theorem box27686_7_gram139_checked : box27686_7_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram137_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram139_run (by decide +kernel)

def box27686_7_gram137 : Tree 12 := .split 8 0x87a39853a341a041957375a1a471a051 3 7 (196549327751) box27686_7_gram138 box27686_7_gram139
private theorem box27686_7_gram137_checked : box27686_7_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram136_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram137_run box27686_7_gram137_left_eq box27686_7_gram137_right_eq box27686_7_gram138_checked box27686_7_gram139_checked

private def box27686_7_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram136_right.bind (run row27686Orientation.signs 4 0x87a375a1a471a351))).map Grid.toRows)
private def box27686_7_gram140_run0 : Option (Grid 12) := box27686_7_gram140_run0Rows.map Grid.ofRows
private theorem box27686_7_gram140_run0_eq : (box27686_7_gram136_right.bind (run row27686Orientation.signs 4 0x87a375a1a471a351)) = box27686_7_gram140_run0 := by decide +kernel

private theorem box27686_7_gram140_run : box27686_7_gram136_right.bind (run row27686Orientation.signs 4 0x87a375a1a471a351) = box27686_7_gram140_run0 :=
  box27686_7_gram140_run0_eq

private def box27686_7_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram140_run0 0 0 3 7 (196549327751) false).map Grid.toRows)
private def box27686_7_gram140_left : Option (Grid 12) := box27686_7_gram140_leftRows.map Grid.ofRows
private theorem box27686_7_gram140_left_eq : splitChild? row27686Orientation.signs box27686_7_gram140_run0 0 0 3 7 (196549327751) false = box27686_7_gram140_left := by decide +kernel

private def box27686_7_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram140_run0 0 0 3 7 (196549327751) true).map Grid.toRows)
private def box27686_7_gram140_right : Option (Grid 12) := box27686_7_gram140_rightRows.map Grid.ofRows
private theorem box27686_7_gram140_right_eq : splitChild? row27686Orientation.signs box27686_7_gram140_run0 0 0 3 7 (196549327751) true = box27686_7_gram140_right := by decide +kernel

private def box27686_7_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram140_left.bind (run row27686Orientation.signs 15 0xb783879384939870907380738091a0414031974087a39173907343717031))).map Grid.toRows)
private def box27686_7_gram141_run0 : Option (Grid 12) := box27686_7_gram141_run0Rows.map Grid.ofRows
private theorem box27686_7_gram141_run0_eq : (box27686_7_gram140_left.bind (run row27686Orientation.signs 15 0xb783879384939870907380738091a0414031974087a39173907343717031)) = box27686_7_gram141_run0 := by decide +kernel

private theorem box27686_7_gram141_run : box27686_7_gram140_left.bind (run row27686Orientation.signs 15 0xb783879384939870907380738091a0414031974087a39173907343717031) = box27686_7_gram141_run0 :=
  box27686_7_gram141_run0_eq

private def box27686_7_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram141_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram141_left : Option (Grid 12) := box27686_7_gram141_leftRows.map Grid.ofRows
private theorem box27686_7_gram141_left_eq : splitChild? row27686Orientation.signs box27686_7_gram141_run0 0 0 1 10 (146547105933030) false = box27686_7_gram141_left := by decide +kernel

private def box27686_7_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram141_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram141_right : Option (Grid 12) := box27686_7_gram141_rightRows.map Grid.ofRows
private theorem box27686_7_gram141_right_eq : splitChild? row27686Orientation.signs box27686_7_gram141_run0 0 0 1 10 (146547105933030) true = box27686_7_gram141_right := by decide +kernel

private def box27686_7_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram141_left.bind (run row27686Orientation.signs 14 0xa094a983a341a041a490a940984084a780a787a3a983a471a051a341))).map Grid.toRows)
private def box27686_7_gram142_run0 : Option (Grid 12) := box27686_7_gram142_run0Rows.map Grid.ofRows
private theorem box27686_7_gram142_run0_eq : (box27686_7_gram141_left.bind (run row27686Orientation.signs 14 0xa094a983a341a041a490a940984084a780a787a3a983a471a051a341)) = box27686_7_gram142_run0 := by decide +kernel

private theorem box27686_7_gram142_run : box27686_7_gram141_left.bind (run row27686Orientation.signs 14 0xa094a983a341a041a490a940984084a780a787a3a983a471a051a341) = box27686_7_gram142_run0 :=
  box27686_7_gram142_run0_eq

def box27686_7_gram142 : Tree 12 := .close 14 0xa094a983a341a041a490a940984084a780a787a3a983a471a051a341
private theorem box27686_7_gram142_checked : box27686_7_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram141_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram142_run (by decide +kernel)

private def box27686_7_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram141_right.bind (run row27686Orientation.signs 29 0x758385b995b885a487a384939873b573957385739740b7a8b39884a7a387437587a387939873a341984085a784a787a375a154a1a471a451a351))).map Grid.toRows)
private def box27686_7_gram143_run0 : Option (Grid 12) := box27686_7_gram143_run0Rows.map Grid.ofRows
private theorem box27686_7_gram143_run0_eq : (box27686_7_gram141_right.bind (run row27686Orientation.signs 29 0x758385b995b885a487a384939873b573957385739740b7a8b39884a7a387437587a387939873a341984085a784a787a375a154a1a471a451a351)) = box27686_7_gram143_run0 := by decide +kernel

private theorem box27686_7_gram143_run : box27686_7_gram141_right.bind (run row27686Orientation.signs 29 0x758385b995b885a487a384939873b573957385739740b7a8b39884a7a387437587a387939873a341984085a784a787a375a154a1a471a451a351) = box27686_7_gram143_run0 :=
  box27686_7_gram143_run0_eq

def box27686_7_gram143 : Tree 12 := .close 29 0x758385b995b885a487a384939873b573957385739740b7a8b39884a7a387437587a387939873a341984085a784a787a375a154a1a471a451a351
private theorem box27686_7_gram143_checked : box27686_7_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram141_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram143_run (by decide +kernel)

def box27686_7_gram141 : Tree 12 := .split 15 0xb783879384939870907380738091a0414031974087a39173907343717031 1 10 (146547105933030) box27686_7_gram142 box27686_7_gram143
private theorem box27686_7_gram141_checked : box27686_7_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram140_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram141_run box27686_7_gram141_left_eq box27686_7_gram141_right_eq box27686_7_gram142_checked box27686_7_gram143_checked

private def box27686_7_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram140_right.bind (run row27686Orientation.signs 23 0x73a8a37575a3a38787a3a38787939873987087a3879390738073a35198709740a37587a390738073537175317031))).map Grid.toRows)
private def box27686_7_gram144_run0 : Option (Grid 12) := box27686_7_gram144_run0Rows.map Grid.ofRows
private theorem box27686_7_gram144_run0_eq : (box27686_7_gram140_right.bind (run row27686Orientation.signs 23 0x73a8a37575a3a38787a3a38787939873987087a3879390738073a35198709740a37587a390738073537175317031)) = box27686_7_gram144_run0 := by decide +kernel

private theorem box27686_7_gram144_run : box27686_7_gram140_right.bind (run row27686Orientation.signs 23 0x73a8a37575a3a38787a3a38787939873987087a3879390738073a35198709740a37587a390738073537175317031) = box27686_7_gram144_run0 :=
  box27686_7_gram144_run0_eq

def box27686_7_gram144 : Tree 12 := .close 23 0x73a8a37575a3a38787a3a38787939873987087a3879390738073a35198709740a37587a390738073537175317031
private theorem box27686_7_gram144_checked : box27686_7_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram140_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram144_run (by decide +kernel)

def box27686_7_gram140 : Tree 12 := .split 4 0x87a375a1a471a351 3 7 (196549327751) box27686_7_gram141 box27686_7_gram144
private theorem box27686_7_gram140_checked : box27686_7_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram136_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram140_run box27686_7_gram140_left_eq box27686_7_gram140_right_eq box27686_7_gram141_checked box27686_7_gram144_checked

def box27686_7_gram136 : Tree 12 := .split 9 0x437197404375a97495745073974175317031 1 10 (134803401766387) box27686_7_gram137 box27686_7_gram140
private theorem box27686_7_gram136_checked : box27686_7_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram135_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram136_run box27686_7_gram136_left_eq box27686_7_gram136_right_eq box27686_7_gram137_checked box27686_7_gram140_checked

private def box27686_7_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram135_right.bind (run row27686Orientation.signs 6 0xa94140319143437197417031))).map Grid.toRows)
private def box27686_7_gram145_run0 : Option (Grid 12) := box27686_7_gram145_run0Rows.map Grid.ofRows
private theorem box27686_7_gram145_run0_eq : (box27686_7_gram135_right.bind (run row27686Orientation.signs 6 0xa94140319143437197417031)) = box27686_7_gram145_run0 := by decide +kernel

private theorem box27686_7_gram145_run : box27686_7_gram135_right.bind (run row27686Orientation.signs 6 0xa94140319143437197417031) = box27686_7_gram145_run0 :=
  box27686_7_gram145_run0_eq

private def box27686_7_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram145_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram145_left : Option (Grid 12) := box27686_7_gram145_leftRows.map Grid.ofRows
private theorem box27686_7_gram145_left_eq : splitChild? row27686Orientation.signs box27686_7_gram145_run0 0 0 1 10 (134803401766387) false = box27686_7_gram145_left := by decide +kernel

private def box27686_7_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram145_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram145_right : Option (Grid 12) := box27686_7_gram145_rightRows.map Grid.ofRows
private theorem box27686_7_gram145_right_eq : splitChild? row27686Orientation.signs box27686_7_gram145_run0 0 0 1 10 (134803401766387) true = box27686_7_gram145_right := by decide +kernel

private def box27686_7_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram145_left.bind (run row27686Orientation.signs 6 0xa051a341a041504154a1a471))).map Grid.toRows)
private def box27686_7_gram146_run0 : Option (Grid 12) := box27686_7_gram146_run0Rows.map Grid.ofRows
private theorem box27686_7_gram146_run0_eq : (box27686_7_gram145_left.bind (run row27686Orientation.signs 6 0xa051a341a041504154a1a471)) = box27686_7_gram146_run0 := by decide +kernel

private theorem box27686_7_gram146_run : box27686_7_gram145_left.bind (run row27686Orientation.signs 6 0xa051a341a041504154a1a471) = box27686_7_gram146_run0 :=
  box27686_7_gram146_run0_eq

private def box27686_7_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram146_run0 0 0 3 7 (196549327751) false).map Grid.toRows)
private def box27686_7_gram146_left : Option (Grid 12) := box27686_7_gram146_leftRows.map Grid.ofRows
private theorem box27686_7_gram146_left_eq : splitChild? row27686Orientation.signs box27686_7_gram146_run0 0 0 3 7 (196549327751) false = box27686_7_gram146_left := by decide +kernel

private def box27686_7_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram146_run0 0 0 3 7 (196549327751) true).map Grid.toRows)
private def box27686_7_gram146_right : Option (Grid 12) := box27686_7_gram146_rightRows.map Grid.ofRows
private theorem box27686_7_gram146_right_eq : splitChild? row27686Orientation.signs box27686_7_gram146_run0 0 0 3 7 (196549327751) true = box27686_7_gram146_right := by decide +kernel

private def box27686_7_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram146_left.bind (run row27686Orientation.signs 28 0x73a88793a341a490a94098408493a9839073807380918471984084a787a387938493917380739871a3419740914087a39143a37143717031))).map Grid.toRows)
private def box27686_7_gram147_run0 : Option (Grid 12) := box27686_7_gram147_run0Rows.map Grid.ofRows
private theorem box27686_7_gram147_run0_eq : (box27686_7_gram146_left.bind (run row27686Orientation.signs 28 0x73a88793a341a490a94098408493a9839073807380918471984084a787a387938493917380739871a3419740914087a39143a37143717031)) = box27686_7_gram147_run0 := by decide +kernel

private theorem box27686_7_gram147_run : box27686_7_gram146_left.bind (run row27686Orientation.signs 28 0x73a88793a341a490a94098408493a9839073807380918471984084a787a387938493917380739871a3419740914087a39143a37143717031) = box27686_7_gram147_run0 :=
  box27686_7_gram147_run0_eq

def box27686_7_gram147 : Tree 12 := .close 28 0x73a88793a341a490a94098408493a9839073807380918471984084a787a387938493917380739871a3419740914087a39143a37143717031
private theorem box27686_7_gram147_checked : box27686_7_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram146_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram147_run (by decide +kernel)

private def box27686_7_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram146_right.bind (run row27686Orientation.signs 32 0x73a88793a341a4909840974084a787a387938493a98390738091a341a490a940984084a787938493a98391739840974084a787938493907380739871974087a39173a3717031))).map Grid.toRows)
private def box27686_7_gram148_run0 : Option (Grid 12) := box27686_7_gram148_run0Rows.map Grid.ofRows
private theorem box27686_7_gram148_run0_eq : (box27686_7_gram146_right.bind (run row27686Orientation.signs 32 0x73a88793a341a4909840974084a787a387938493a98390738091a341a490a940984084a787938493a98391739840974084a787938493907380739871974087a39173a3717031)) = box27686_7_gram148_run0 := by decide +kernel

private def box27686_7_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram148_run0.bind (run row27686Orientation.signs 3 0x73a88793a341))).map Grid.toRows)
private def box27686_7_gram148_run32 : Option (Grid 12) := box27686_7_gram148_run32Rows.map Grid.ofRows
private theorem box27686_7_gram148_run32_eq : (box27686_7_gram148_run0.bind (run row27686Orientation.signs 3 0x73a88793a341)) = box27686_7_gram148_run32 := by decide +kernel

private theorem box27686_7_gram148_run : box27686_7_gram146_right.bind (run row27686Orientation.signs 35 0x73a88793a341a4909840974084a787a387938493a98390738091a341a490a940984084a787938493a98391739840974084a787938493907380739871974087a39173a3717031) = box27686_7_gram148_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x73a88793a341a4909840974084a787a387938493a98390738091a341a490a940984084a787938493a98391739840974084a787938493907380739871974087a39173a3717031 box27686_7_gram148_run0_eq (box27686_7_gram148_run32_eq)

def box27686_7_gram148 : Tree 12 := .close 35 0x73a88793a341a4909840974084a787a387938493a98390738091a341a490a940984084a787938493a98391739840974084a787938493907380739871974087a39173a3717031
private theorem box27686_7_gram148_checked : box27686_7_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram146_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram148_run (by decide +kernel)

def box27686_7_gram146 : Tree 12 := .split 6 0xa051a341a041504154a1a471 3 7 (196549327751) box27686_7_gram147 box27686_7_gram148
private theorem box27686_7_gram146_checked : box27686_7_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram145_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram146_run box27686_7_gram146_left_eq box27686_7_gram146_right_eq box27686_7_gram147_checked box27686_7_gram148_checked

private def box27686_7_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram145_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_7_gram149_run0 : Option (Grid 12) := box27686_7_gram149_run0Rows.map Grid.ofRows
private theorem box27686_7_gram149_run0_eq : (box27686_7_gram145_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_7_gram149_run0 := by decide +kernel

private theorem box27686_7_gram149_run : box27686_7_gram145_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_7_gram149_run0 :=
  box27686_7_gram149_run0_eq

private def box27686_7_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram149_run0 0 0 3 7 (196549327751) false).map Grid.toRows)
private def box27686_7_gram149_left : Option (Grid 12) := box27686_7_gram149_leftRows.map Grid.ofRows
private theorem box27686_7_gram149_left_eq : splitChild? row27686Orientation.signs box27686_7_gram149_run0 0 0 3 7 (196549327751) false = box27686_7_gram149_left := by decide +kernel

private def box27686_7_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram149_run0 0 0 3 7 (196549327751) true).map Grid.toRows)
private def box27686_7_gram149_right : Option (Grid 12) := box27686_7_gram149_rightRows.map Grid.ofRows
private theorem box27686_7_gram149_right_eq : splitChild? row27686Orientation.signs box27686_7_gram149_run0 0 0 3 7 (196549327751) true = box27686_7_gram149_right := by decide +kernel

private def box27686_7_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram149_left.bind (run row27686Orientation.signs 24 0x849390738073809184719840974084a787a38793849391739073807380919871a34140319740914087a3914343717031))).map Grid.toRows)
private def box27686_7_gram150_run0 : Option (Grid 12) := box27686_7_gram150_run0Rows.map Grid.ofRows
private theorem box27686_7_gram150_run0_eq : (box27686_7_gram149_left.bind (run row27686Orientation.signs 24 0x849390738073809184719840974084a787a38793849391739073807380919871a34140319740914087a3914343717031)) = box27686_7_gram150_run0 := by decide +kernel

private theorem box27686_7_gram150_run : box27686_7_gram149_left.bind (run row27686Orientation.signs 24 0x849390738073809184719840974084a787a38793849391739073807380919871a34140319740914087a3914343717031) = box27686_7_gram150_run0 :=
  box27686_7_gram150_run0_eq

private def box27686_7_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram150_run0 0 0 1 7 (-123059697599746) false).map Grid.toRows)
private def box27686_7_gram150_left : Option (Grid 12) := box27686_7_gram150_leftRows.map Grid.ofRows
private theorem box27686_7_gram150_left_eq : splitChild? row27686Orientation.signs box27686_7_gram150_run0 0 0 1 7 (-123059697599746) false = box27686_7_gram150_left := by decide +kernel

private def box27686_7_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram150_run0 0 0 1 7 (-123059697599746) true).map Grid.toRows)
private def box27686_7_gram150_right : Option (Grid 12) := box27686_7_gram150_rightRows.map Grid.ofRows
private theorem box27686_7_gram150_right_eq : splitChild? row27686Orientation.signs box27686_7_gram150_run0 0 0 1 7 (-123059697599746) true = box27686_7_gram150_right := by decide +kernel

private def box27686_7_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram150_left.bind (run row27686Orientation.signs 29 0x52b6b2a3ba83b573a2735273a37153713270b3a9b7a873a8b398a3878793a983b7839873a940974087a38793a073907375a1a471a37170319840))).map Grid.toRows)
private def box27686_7_gram151_run0 : Option (Grid 12) := box27686_7_gram151_run0Rows.map Grid.ofRows
private theorem box27686_7_gram151_run0_eq : (box27686_7_gram150_left.bind (run row27686Orientation.signs 29 0x52b6b2a3ba83b573a2735273a37153713270b3a9b7a873a8b398a3878793a983b7839873a940974087a38793a073907375a1a471a37170319840)) = box27686_7_gram151_run0 := by decide +kernel

private theorem box27686_7_gram151_run : box27686_7_gram150_left.bind (run row27686Orientation.signs 29 0x52b6b2a3ba83b573a2735273a37153713270b3a9b7a873a8b398a3878793a983b7839873a940974087a38793a073907375a1a471a37170319840) = box27686_7_gram151_run0 :=
  box27686_7_gram151_run0_eq

def box27686_7_gram151 : Tree 12 := .close 29 0x52b6b2a3ba83b573a2735273a37153713270b3a9b7a873a8b398a3878793a983b7839873a940974087a38793a073907375a1a471a37170319840
private theorem box27686_7_gram151_checked : box27686_7_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram150_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram151_run (by decide +kernel)

private def box27686_7_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram150_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a852b6b265b2a3b573ba81b781b3a9b7a8b398b1988793b193987352739173a9409740b39875a3a9839873a273a04140313270984087a375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_7_gram152_run0 : Option (Grid 12) := box27686_7_gram152_run0Rows.map Grid.ofRows
private theorem box27686_7_gram152_run0_eq : (box27686_7_gram150_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a852b6b265b2a3b573ba81b781b3a9b7a8b398b1988793b193987352739173a9409740b39875a3a9839873a273a04140313270984087a375a1a4718471a37143717031)) = box27686_7_gram152_run0 := by decide +kernel

private def box27686_7_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram152_run0.bind (run row27686Orientation.signs 7 0xb753b562b732b3a9a9b8b7a852b6))).map Grid.toRows)
private def box27686_7_gram152_run32 : Option (Grid 12) := box27686_7_gram152_run32Rows.map Grid.ofRows
private theorem box27686_7_gram152_run32_eq : (box27686_7_gram152_run0.bind (run row27686Orientation.signs 7 0xb753b562b732b3a9a9b8b7a852b6)) = box27686_7_gram152_run32 := by decide +kernel

private theorem box27686_7_gram152_run : box27686_7_gram150_right.bind (run row27686Orientation.signs 39 0xb753b562b732b3a9a9b8b7a852b6b265b2a3b573ba81b781b3a9b7a8b398b1988793b193987352739173a9409740b39875a3a9839873a273a04140313270984087a375a1a4718471a37143717031) = box27686_7_gram152_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb753b562b732b3a9a9b8b7a852b6b265b2a3b573ba81b781b3a9b7a8b398b1988793b193987352739173a9409740b39875a3a9839873a273a04140313270984087a375a1a4718471a37143717031 box27686_7_gram152_run0_eq (box27686_7_gram152_run32_eq)

def box27686_7_gram152 : Tree 12 := .close 39 0xb753b562b732b3a9a9b8b7a852b6b265b2a3b573ba81b781b3a9b7a8b398b1988793b193987352739173a9409740b39875a3a9839873a273a04140313270984087a375a1a4718471a37143717031
private theorem box27686_7_gram152_checked : box27686_7_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram150_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram152_run (by decide +kernel)

def box27686_7_gram150 : Tree 12 := .split 24 0x849390738073809184719840974084a787a38793849391739073807380919871a34140319740914087a3914343717031 1 7 (-123059697599746) box27686_7_gram151 box27686_7_gram152
private theorem box27686_7_gram150_checked : box27686_7_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram149_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram150_run box27686_7_gram150_left_eq box27686_7_gram150_right_eq box27686_7_gram151_checked box27686_7_gram152_checked

private def box27686_7_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram149_right.bind (run row27686Orientation.signs 28 0x84a7879384938073984084a7879384938073984084a787938493984084a787938493984084a7879384939740907380739871974087a37031))).map Grid.toRows)
private def box27686_7_gram153_run0 : Option (Grid 12) := box27686_7_gram153_run0Rows.map Grid.ofRows
private theorem box27686_7_gram153_run0_eq : (box27686_7_gram149_right.bind (run row27686Orientation.signs 28 0x84a7879384938073984084a7879384938073984084a787938493984084a787938493984084a7879384939740907380739871974087a37031)) = box27686_7_gram153_run0 := by decide +kernel

private theorem box27686_7_gram153_run : box27686_7_gram149_right.bind (run row27686Orientation.signs 28 0x84a7879384938073984084a7879384938073984084a787938493984084a787938493984084a7879384939740907380739871974087a37031) = box27686_7_gram153_run0 :=
  box27686_7_gram153_run0_eq

private def box27686_7_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram153_run0 0 0 1 7 (-123059697599746) false).map Grid.toRows)
private def box27686_7_gram153_left : Option (Grid 12) := box27686_7_gram153_leftRows.map Grid.ofRows
private theorem box27686_7_gram153_left_eq : splitChild? row27686Orientation.signs box27686_7_gram153_run0 0 0 1 7 (-123059697599746) false = box27686_7_gram153_left := by decide +kernel

private def box27686_7_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram153_run0 0 0 1 7 (-123059697599746) true).map Grid.toRows)
private def box27686_7_gram153_right : Option (Grid 12) := box27686_7_gram153_rightRows.map Grid.ofRows
private theorem box27686_7_gram153_right_eq : splitChild? row27686Orientation.signs box27686_7_gram153_run0 0 0 1 7 (-123059697599746) true = box27686_7_gram153_right := by decide +kernel

private def box27686_7_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram153_left.bind (run row27686Orientation.signs 32 0xb753b562b732753253713270b3a9b7a873a8a38752b6b375b26587a3b2a38793ba83a983b783b573a273a9409740b3a9b7a8b398a38787a38793a983b78398735273a0739073a3414031a4903270a94097408793a983a073907375a1a471a37153714371753170319840))).map Grid.toRows)
private def box27686_7_gram154_run0 : Option (Grid 12) := box27686_7_gram154_run0Rows.map Grid.ofRows
private theorem box27686_7_gram154_run0_eq : (box27686_7_gram153_left.bind (run row27686Orientation.signs 32 0xb753b562b732753253713270b3a9b7a873a8a38752b6b375b26587a3b2a38793ba83a983b783b573a273a9409740b3a9b7a8b398a38787a38793a983b78398735273a0739073a3414031a4903270a94097408793a983a073907375a1a471a37153714371753170319840)) = box27686_7_gram154_run0 := by decide +kernel

private def box27686_7_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram154_run0.bind (run row27686Orientation.signs 21 0xb753b562b732753253713270b3a9b7a873a8a38752b6b375b26587a3b2a38793ba83a983b783b573a273))).map Grid.toRows)
private def box27686_7_gram154_run32 : Option (Grid 12) := box27686_7_gram154_run32Rows.map Grid.ofRows
private theorem box27686_7_gram154_run32_eq : (box27686_7_gram154_run0.bind (run row27686Orientation.signs 21 0xb753b562b732753253713270b3a9b7a873a8a38752b6b375b26587a3b2a38793ba83a983b783b573a273)) = box27686_7_gram154_run32 := by decide +kernel

private theorem box27686_7_gram154_run : box27686_7_gram153_left.bind (run row27686Orientation.signs 53 0xb753b562b732753253713270b3a9b7a873a8a38752b6b375b26587a3b2a38793ba83a983b783b573a273a9409740b3a9b7a8b398a38787a38793a983b78398735273a0739073a3414031a4903270a94097408793a983a073907375a1a471a37153714371753170319840) = box27686_7_gram154_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb753b562b732753253713270b3a9b7a873a8a38752b6b375b26587a3b2a38793ba83a983b783b573a273a9409740b3a9b7a8b398a38787a38793a983b78398735273a0739073a3414031a4903270a94097408793a983a073907375a1a471a37153714371753170319840 box27686_7_gram154_run0_eq (box27686_7_gram154_run32_eq)

def box27686_7_gram154 : Tree 12 := .close 53 0xb753b562b732753253713270b3a9b7a873a8a38752b6b375b26587a3b2a38793ba83a983b783b573a273a9409740b3a9b7a8b398a38787a38793a983b78398735273a0739073a3414031a4903270a94097408793a983a073907375a1a471a37153714371753170319840
private theorem box27686_7_gram154_checked : box27686_7_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram153_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram154_run (by decide +kernel)

private def box27686_7_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram153_right.bind (run row27686Orientation.signs 30 0xb265b573b253b762b56252b6b265b2a3b573b3a9b783a940b7a8b3988793a9839873a2735273907340313270974087a3a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_7_gram155_run0 : Option (Grid 12) := box27686_7_gram155_run0Rows.map Grid.ofRows
private theorem box27686_7_gram155_run0_eq : (box27686_7_gram153_right.bind (run row27686Orientation.signs 30 0xb265b573b253b762b56252b6b265b2a3b573b3a9b783a940b7a8b3988793a9839873a2735273907340313270974087a3a07375a1a471a37143717031)) = box27686_7_gram155_run0 := by decide +kernel

private theorem box27686_7_gram155_run : box27686_7_gram153_right.bind (run row27686Orientation.signs 30 0xb265b573b253b762b56252b6b265b2a3b573b3a9b783a940b7a8b3988793a9839873a2735273907340313270974087a3a07375a1a471a37143717031) = box27686_7_gram155_run0 :=
  box27686_7_gram155_run0_eq

def box27686_7_gram155 : Tree 12 := .close 30 0xb265b573b253b762b56252b6b265b2a3b573b3a9b783a940b7a8b3988793a9839873a2735273907340313270974087a3a07375a1a471a37143717031
private theorem box27686_7_gram155_checked : box27686_7_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram153_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram155_run (by decide +kernel)

def box27686_7_gram153 : Tree 12 := .split 28 0x84a7879384938073984084a7879384938073984084a787938493984084a787938493984084a7879384939740907380739871974087a37031 1 7 (-123059697599746) box27686_7_gram154 box27686_7_gram155
private theorem box27686_7_gram153_checked : box27686_7_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram149_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram153_run box27686_7_gram153_left_eq box27686_7_gram153_right_eq box27686_7_gram154_checked box27686_7_gram155_checked

def box27686_7_gram149 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (196549327751) box27686_7_gram150 box27686_7_gram153
private theorem box27686_7_gram149_checked : box27686_7_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram145_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram149_run box27686_7_gram149_left_eq box27686_7_gram149_right_eq box27686_7_gram150_checked box27686_7_gram153_checked

def box27686_7_gram145 : Tree 12 := .split 6 0xa94140319143437197417031 1 10 (134803401766387) box27686_7_gram146 box27686_7_gram149
private theorem box27686_7_gram145_checked : box27686_7_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram135_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram145_run box27686_7_gram145_left_eq box27686_7_gram145_right_eq box27686_7_gram146_checked box27686_7_gram149_checked

def box27686_7_gram135 : Tree 12 := .split 0 0x0 1 7 (-134803401766389) box27686_7_gram136 box27686_7_gram145
private theorem box27686_7_gram135_checked : box27686_7_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram121_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram135_run box27686_7_gram135_left_eq box27686_7_gram135_right_eq box27686_7_gram136_checked box27686_7_gram145_checked

def box27686_7_gram121 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (-11866337580396) box27686_7_gram122 box27686_7_gram135
theorem box27686_7_gram121_checked : box27686_7_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram111_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram121_run box27686_7_gram121_left_eq box27686_7_gram121_right_eq box27686_7_gram122_checked box27686_7_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
