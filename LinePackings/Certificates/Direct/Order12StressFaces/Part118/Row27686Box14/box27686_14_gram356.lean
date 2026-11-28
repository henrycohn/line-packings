module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram346_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_14_gram356_run0 : Option (Grid 12) := box27686_14_gram356_run0Rows.map Grid.ofRows
private theorem box27686_14_gram356_run0_eq : (box27686_14_gram346_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_14_gram356_run0 := by decide +kernel

private theorem box27686_14_gram356_run : box27686_14_gram346_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_14_gram356_run0 :=
  box27686_14_gram356_run0_eq

private def box27686_14_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram356_run0 0 0 3 7 (3140040204500) false).map Grid.toRows)
private def box27686_14_gram356_left : Option (Grid 12) := box27686_14_gram356_leftRows.map Grid.ofRows
private theorem box27686_14_gram356_left_eq : splitChild? row27686Orientation.signs box27686_14_gram356_run0 0 0 3 7 (3140040204500) false = box27686_14_gram356_left := by decide +kernel

private def box27686_14_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram356_run0 0 0 3 7 (3140040204500) true).map Grid.toRows)
private def box27686_14_gram356_right : Option (Grid 12) := box27686_14_gram356_rightRows.map Grid.ofRows
private theorem box27686_14_gram356_right_eq : splitChild? row27686Orientation.signs box27686_14_gram356_run0 0 0 3 7 (3140040204500) true = box27686_14_gram356_right := by decide +kernel

private def box27686_14_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram356_left.bind (run row27686Orientation.signs 6 0x857387a375a3a34191434371))).map Grid.toRows)
private def box27686_14_gram357_run0 : Option (Grid 12) := box27686_14_gram357_run0Rows.map Grid.ofRows
private theorem box27686_14_gram357_run0_eq : (box27686_14_gram356_left.bind (run row27686Orientation.signs 6 0x857387a375a3a34191434371)) = box27686_14_gram357_run0 := by decide +kernel

private theorem box27686_14_gram357_run : box27686_14_gram356_left.bind (run row27686Orientation.signs 6 0x857387a375a3a34191434371) = box27686_14_gram357_run0 :=
  box27686_14_gram357_run0_eq

private def box27686_14_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram357_run0 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram357_left : Option (Grid 12) := box27686_14_gram357_leftRows.map Grid.ofRows
private theorem box27686_14_gram357_left_eq : splitChild? row27686Orientation.signs box27686_14_gram357_run0 0 0 1 7 (-102264373771162) false = box27686_14_gram357_left := by decide +kernel

private def box27686_14_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram357_run0 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram357_right : Option (Grid 12) := box27686_14_gram357_rightRows.map Grid.ofRows
private theorem box27686_14_gram357_right_eq : splitChild? row27686Orientation.signs box27686_14_gram357_run0 0 0 1 7 (-102264373771162) true = box27686_14_gram357_right := by decide +kernel

private def box27686_14_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram357_left.bind (run row27686Orientation.signs 16 0xa940984084a78793849380739871a051a041403132709740a471437197417031))).map Grid.toRows)
private def box27686_14_gram358_run0 : Option (Grid 12) := box27686_14_gram358_run0Rows.map Grid.ofRows
private theorem box27686_14_gram358_run0_eq : (box27686_14_gram357_left.bind (run row27686Orientation.signs 16 0xa940984084a78793849380739871a051a041403132709740a471437197417031)) = box27686_14_gram358_run0 := by decide +kernel

private theorem box27686_14_gram358_run : box27686_14_gram357_left.bind (run row27686Orientation.signs 16 0xa940984084a78793849380739871a051a041403132709740a471437197417031) = box27686_14_gram358_run0 :=
  box27686_14_gram358_run0_eq

private def box27686_14_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram358_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram358_left : Option (Grid 12) := box27686_14_gram358_leftRows.map Grid.ofRows
private theorem box27686_14_gram358_left_eq : splitChild? row27686Orientation.signs box27686_14_gram358_run0 0 0 1 10 (148617386513093) false = box27686_14_gram358_left := by decide +kernel

private def box27686_14_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram358_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram358_right : Option (Grid 12) := box27686_14_gram358_rightRows.map Grid.ofRows
private theorem box27686_14_gram358_right_eq : splitChild? row27686Orientation.signs box27686_14_gram358_run0 0 0 1 10 (148617386513093) true = box27686_14_gram358_right := by decide +kernel

private def box27686_14_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram358_left.bind (run row27686Orientation.signs 25 0x52b6b2a3b573b3a9b398b7839873a9409740b398b79487a3a9839873a27352739073a341a04197a387a3a98375a1a471a371))).map Grid.toRows)
private def box27686_14_gram359_run0 : Option (Grid 12) := box27686_14_gram359_run0Rows.map Grid.ofRows
private theorem box27686_14_gram359_run0_eq : (box27686_14_gram358_left.bind (run row27686Orientation.signs 25 0x52b6b2a3b573b3a9b398b7839873a9409740b398b79487a3a9839873a27352739073a341a04197a387a3a98375a1a471a371)) = box27686_14_gram359_run0 := by decide +kernel

private theorem box27686_14_gram359_run : box27686_14_gram358_left.bind (run row27686Orientation.signs 25 0x52b6b2a3b573b3a9b398b7839873a9409740b398b79487a3a9839873a27352739073a341a04197a387a3a98375a1a471a371) = box27686_14_gram359_run0 :=
  box27686_14_gram359_run0_eq

def box27686_14_gram359 : Tree 12 := .close 25 0x52b6b2a3b573b3a9b398b7839873a9409740b398b79487a3a9839873a27352739073a341a04197a387a3a98375a1a471a371
private theorem box27686_14_gram359_checked : box27686_14_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram358_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram359_run (by decide +kernel)

private def box27686_14_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram358_right.bind (run row27686Orientation.signs 6 0x8793974087a375a1a471a371))).map Grid.toRows)
private def box27686_14_gram360_run0 : Option (Grid 12) := box27686_14_gram360_run0Rows.map Grid.ofRows
private theorem box27686_14_gram360_run0_eq : (box27686_14_gram358_right.bind (run row27686Orientation.signs 6 0x8793974087a375a1a471a371)) = box27686_14_gram360_run0 := by decide +kernel

private theorem box27686_14_gram360_run : box27686_14_gram358_right.bind (run row27686Orientation.signs 6 0x8793974087a375a1a471a371) = box27686_14_gram360_run0 :=
  box27686_14_gram360_run0_eq

private def box27686_14_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram360_run0 0 0 3 7 (-2842860155383) false).map Grid.toRows)
private def box27686_14_gram360_left : Option (Grid 12) := box27686_14_gram360_leftRows.map Grid.ofRows
private theorem box27686_14_gram360_left_eq : splitChild? row27686Orientation.signs box27686_14_gram360_run0 0 0 3 7 (-2842860155383) false = box27686_14_gram360_left := by decide +kernel

private def box27686_14_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram360_run0 0 0 3 7 (-2842860155383) true).map Grid.toRows)
private def box27686_14_gram360_right : Option (Grid 12) := box27686_14_gram360_rightRows.map Grid.ofRows
private theorem box27686_14_gram360_right_eq : splitChild? row27686Orientation.signs box27686_14_gram360_run0 0 0 3 7 (-2842860155383) true = box27686_14_gram360_right := by decide +kernel

private def box27686_14_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram360_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b573b398b794b78397839873a273527353713270974087a375a387939073a37153717031))).map Grid.toRows)
private def box27686_14_gram361_run0 : Option (Grid 12) := box27686_14_gram361_run0Rows.map Grid.ofRows
private theorem box27686_14_gram361_run0_eq : (box27686_14_gram360_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b573b398b794b78397839873a273527353713270974087a375a387939073a37153717031)) = box27686_14_gram361_run0 := by decide +kernel

private theorem box27686_14_gram361_run : box27686_14_gram360_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b573b398b794b78397839873a273527353713270974087a375a387939073a37153717031) = box27686_14_gram361_run0 :=
  box27686_14_gram361_run0_eq

def box27686_14_gram361 : Tree 12 := .close 20 0x52b6b2a3b573b398b794b78397839873a273527353713270974087a375a387939073a37153717031
private theorem box27686_14_gram361_checked : box27686_14_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram360_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram361_run (by decide +kernel)

private def box27686_14_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram360_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b398b198b265b7948793b19397839873b573a273527391738173a34132709740b398b79487a375a38793b78397839873907353717031))).map Grid.toRows)
private def box27686_14_gram362_run0 : Option (Grid 12) := box27686_14_gram362_run0Rows.map Grid.ofRows
private theorem box27686_14_gram362_run0_eq : (box27686_14_gram360_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b398b198b265b7948793b19397839873b573a273527391738173a34132709740b398b79487a375a38793b78397839873907353717031)) = box27686_14_gram362_run0 := by decide +kernel

private def box27686_14_gram362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram362_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_14_gram362_run32 : Option (Grid 12) := box27686_14_gram362_run32Rows.map Grid.ofRows
private theorem box27686_14_gram362_run32_eq : (box27686_14_gram362_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_14_gram362_run32 := by decide +kernel

private theorem box27686_14_gram362_run : box27686_14_gram360_right.bind (run row27686Orientation.signs 33 0x52b6b2a3b573ba32b732b781b398b198b265b7948793b19397839873b573a273527391738173a34132709740b398b79487a375a38793b78397839873907353717031) = box27686_14_gram362_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b2a3b573ba32b732b781b398b198b265b7948793b19397839873b573a273527391738173a34132709740b398b79487a375a38793b78397839873907353717031 box27686_14_gram362_run0_eq (box27686_14_gram362_run32_eq)

def box27686_14_gram362 : Tree 12 := .close 33 0x52b6b2a3b573ba32b732b781b398b198b265b7948793b19397839873b573a273527391738173a34132709740b398b79487a375a38793b78397839873907353717031
private theorem box27686_14_gram362_checked : box27686_14_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram360_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram362_run (by decide +kernel)

def box27686_14_gram360 : Tree 12 := .split 6 0x8793974087a375a1a471a371 3 7 (-2842860155383) box27686_14_gram361 box27686_14_gram362
private theorem box27686_14_gram360_checked : box27686_14_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram358_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram360_run box27686_14_gram360_left_eq box27686_14_gram360_right_eq box27686_14_gram361_checked box27686_14_gram362_checked

def box27686_14_gram358 : Tree 12 := .split 16 0xa940984084a78793849380739871a051a041403132709740a471437197417031 1 10 (148617386513093) box27686_14_gram359 box27686_14_gram360
private theorem box27686_14_gram358_checked : box27686_14_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram357_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram358_run box27686_14_gram358_left_eq box27686_14_gram358_right_eq box27686_14_gram359_checked box27686_14_gram360_checked

private def box27686_14_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram357_right.bind (run row27686Orientation.signs 32 0x5031a94098408493217380735073809184715371a05140313270984087a3849384738073507398539543914387a175a195715471a37163715371437197417031))).map Grid.toRows)
private def box27686_14_gram363_run0 : Option (Grid 12) := box27686_14_gram363_run0Rows.map Grid.ofRows
private theorem box27686_14_gram363_run0_eq : (box27686_14_gram357_right.bind (run row27686Orientation.signs 32 0x5031a94098408493217380735073809184715371a05140313270984087a3849384738073507398539543914387a175a195715471a37163715371437197417031)) = box27686_14_gram363_run0 := by decide +kernel

private theorem box27686_14_gram363_run : box27686_14_gram357_right.bind (run row27686Orientation.signs 32 0x5031a94098408493217380735073809184715371a05140313270984087a3849384738073507398539543914387a175a195715471a37163715371437197417031) = box27686_14_gram363_run0 :=
  box27686_14_gram363_run0_eq

private def box27686_14_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram363_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram363_left : Option (Grid 12) := box27686_14_gram363_leftRows.map Grid.ofRows
private theorem box27686_14_gram363_left_eq : splitChild? row27686Orientation.signs box27686_14_gram363_run0 0 0 1 10 (148617386513093) false = box27686_14_gram363_left := by decide +kernel

private def box27686_14_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram363_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram363_right : Option (Grid 12) := box27686_14_gram363_rightRows.map Grid.ofRows
private theorem box27686_14_gram363_right_eq : splitChild? row27686Orientation.signs box27686_14_gram363_run0 0 0 1 10 (148617386513093) true = box27686_14_gram363_right := by decide +kernel

private def box27686_14_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram363_left.bind (run row27686Orientation.signs 32 0x61a57653a621632161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a621914061a590a3a6536352a0515031632097a387a38793a983a2735273917360525371a341a940974090a3a983527375a1a471a371a051))).map Grid.toRows)
private def box27686_14_gram364_run0 : Option (Grid 12) := box27686_14_gram364_run0Rows.map Grid.ofRows
private theorem box27686_14_gram364_run0_eq : (box27686_14_gram363_left.bind (run row27686Orientation.signs 32 0x61a57653a621632161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a621914061a590a3a6536352a0515031632097a387a38793a983a2735273917360525371a341a940974090a3a983527375a1a471a371a051)) = box27686_14_gram364_run0 := by decide +kernel

private def box27686_14_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram364_run0.bind (run row27686Orientation.signs 15 0x61a57653a621632161a5a62161a5a62161a5a62161a5a62161a5a62161a5))).map Grid.toRows)
private def box27686_14_gram364_run32 : Option (Grid 12) := box27686_14_gram364_run32Rows.map Grid.ofRows
private theorem box27686_14_gram364_run32_eq : (box27686_14_gram364_run0.bind (run row27686Orientation.signs 15 0x61a57653a621632161a5a62161a5a62161a5a62161a5a62161a5a62161a5)) = box27686_14_gram364_run32 := by decide +kernel

private theorem box27686_14_gram364_run : box27686_14_gram363_left.bind (run row27686Orientation.signs 47 0x61a57653a621632161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a621914061a590a3a6536352a0515031632097a387a38793a983a2735273917360525371a341a940974090a3a983527375a1a471a371a051) = box27686_14_gram364_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x61a57653a621632161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a621914061a590a3a6536352a0515031632097a387a38793a983a2735273917360525371a341a940974090a3a983527375a1a471a371a051 box27686_14_gram364_run0_eq (box27686_14_gram364_run32_eq)

private def box27686_14_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram364_run32 0 0 3 7 (-2842860155383) false).map Grid.toRows)
private def box27686_14_gram364_left : Option (Grid 12) := box27686_14_gram364_leftRows.map Grid.ofRows
private theorem box27686_14_gram364_left_eq : splitChild? row27686Orientation.signs box27686_14_gram364_run32 0 0 3 7 (-2842860155383) false = box27686_14_gram364_left := by decide +kernel

private def box27686_14_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram364_run32 0 0 3 7 (-2842860155383) true).map Grid.toRows)
private def box27686_14_gram364_right : Option (Grid 12) := box27686_14_gram364_rightRows.map Grid.ofRows
private theorem box27686_14_gram364_right_eq : splitChild? row27686Orientation.signs box27686_14_gram364_run32 0 0 3 7 (-2842860155383) true = box27686_14_gram364_right := by decide +kernel

private def box27686_14_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram364_left.bind (run row27686Orientation.signs 32 0x769396737692637297627691967192a063b996b8b39861a592a39873a27391737692a051a621862192a03270a940974086b997a387a392a3a9839873a2738273217350739671a3717031))).map Grid.toRows)
private def box27686_14_gram365_run0 : Option (Grid 12) := box27686_14_gram365_run0Rows.map Grid.ofRows
private theorem box27686_14_gram365_run0_eq : (box27686_14_gram364_left.bind (run row27686Orientation.signs 32 0x769396737692637297627691967192a063b996b8b39861a592a39873a27391737692a051a621862192a03270a940974086b997a387a392a3a9839873a2738273217350739671a3717031)) = box27686_14_gram365_run0 := by decide +kernel

private def box27686_14_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram365_run0.bind (run row27686Orientation.signs 5 0x76939673769263729762))).map Grid.toRows)
private def box27686_14_gram365_run32 : Option (Grid 12) := box27686_14_gram365_run32Rows.map Grid.ofRows
private theorem box27686_14_gram365_run32_eq : (box27686_14_gram365_run0.bind (run row27686Orientation.signs 5 0x76939673769263729762)) = box27686_14_gram365_run32 := by decide +kernel

private theorem box27686_14_gram365_run : box27686_14_gram364_left.bind (run row27686Orientation.signs 37 0x769396737692637297627691967192a063b996b8b39861a592a39873a27391737692a051a621862192a03270a940974086b997a387a392a3a9839873a2738273217350739671a3717031) = box27686_14_gram365_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x769396737692637297627691967192a063b996b8b39861a592a39873a27391737692a051a621862192a03270a940974086b997a387a392a3a9839873a2738273217350739671a3717031 box27686_14_gram365_run0_eq (box27686_14_gram365_run32_eq)

def box27686_14_gram365 : Tree 12 := .close 37 0x769396737692637297627691967192a063b996b8b39861a592a39873a27391737692a051a621862192a03270a940974086b997a387a392a3a9839873a2738273217350739671a3717031
private theorem box27686_14_gram365_checked : box27686_14_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram364_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram365_run (by decide +kernel)

private def box27686_14_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram364_right.bind (run row27686Orientation.signs 32 0x862186b996b898b696a561a5a9839873957382738173217396715371a341a62186213270a940974086b961a5917497a387a375a390a38793a9839873a273827381732173a07376539671a371537143717031a6213270))).map Grid.toRows)
private def box27686_14_gram366_run0 : Option (Grid 12) := box27686_14_gram366_run0Rows.map Grid.ofRows
private theorem box27686_14_gram366_run0_eq : (box27686_14_gram364_right.bind (run row27686Orientation.signs 32 0x862186b996b898b696a561a5a9839873957382738173217396715371a341a62186213270a940974086b961a5917497a387a375a390a38793a9839873a273827381732173a07376539671a371537143717031a6213270)) = box27686_14_gram366_run0 := by decide +kernel

private def box27686_14_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram366_run0.bind (run row27686Orientation.signs 11 0x862186b996b898b696a561a5a9839873957382738173))).map Grid.toRows)
private def box27686_14_gram366_run32 : Option (Grid 12) := box27686_14_gram366_run32Rows.map Grid.ofRows
private theorem box27686_14_gram366_run32_eq : (box27686_14_gram366_run0.bind (run row27686Orientation.signs 11 0x862186b996b898b696a561a5a9839873957382738173)) = box27686_14_gram366_run32 := by decide +kernel

private theorem box27686_14_gram366_run : box27686_14_gram364_right.bind (run row27686Orientation.signs 43 0x862186b996b898b696a561a5a9839873957382738173217396715371a341a62186213270a940974086b961a5917497a387a375a390a38793a9839873a273827381732173a07376539671a371537143717031a6213270) = box27686_14_gram366_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x862186b996b898b696a561a5a9839873957382738173217396715371a341a62186213270a940974086b961a5917497a387a375a390a38793a9839873a273827381732173a07376539671a371537143717031a6213270 box27686_14_gram366_run0_eq (box27686_14_gram366_run32_eq)

def box27686_14_gram366 : Tree 12 := .close 43 0x862186b996b898b696a561a5a9839873957382738173217396715371a341a62186213270a940974086b961a5917497a387a375a390a38793a9839873a273827381732173a07376539671a371537143717031a6213270
private theorem box27686_14_gram366_checked : box27686_14_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram364_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram366_run (by decide +kernel)

def box27686_14_gram364 : Tree 12 := .split 47 0x61a57653a621632161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a621914061a590a3a6536352a0515031632097a387a38793a983a2735273917360525371a341a940974090a3a983527375a1a471a371a051 3 7 (-2842860155383) box27686_14_gram365 box27686_14_gram366
private theorem box27686_14_gram364_checked : box27686_14_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram363_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram364_run box27686_14_gram364_left_eq box27686_14_gram364_right_eq box27686_14_gram365_checked box27686_14_gram366_checked

private def box27686_14_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram363_right.bind (run row27686Orientation.signs 32 0xa960961060a996b8a695a6756072956276919681862186b996b861a59681a651a621862186b996b861a59671a651a621862186b996b861a576a29671a651a621862192a0a940914061a590a39873957382735273917376a2a0515031a62161a5a621974061a590a3879397839873a65363525371a051503197406320a67587a375a392a3a983a273527360525371a34175a3527375a1a471a371))).map Grid.toRows)
private def box27686_14_gram367_run0 : Option (Grid 12) := box27686_14_gram367_run0Rows.map Grid.ofRows
private theorem box27686_14_gram367_run0_eq : (box27686_14_gram363_right.bind (run row27686Orientation.signs 32 0xa960961060a996b8a695a6756072956276919681862186b996b861a59681a651a621862186b996b861a59671a651a621862186b996b861a576a29671a651a621862192a0a940914061a590a39873957382735273917376a2a0515031a62161a5a621974061a590a3879397839873a65363525371a051503197406320a67587a375a392a3a983a273527360525371a34175a3527375a1a471a371)) = box27686_14_gram367_run0 := by decide +kernel

private def box27686_14_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram367_run0.bind (run row27686Orientation.signs 32 0xa960961060a996b8a695a6756072956276919681862186b996b861a59681a651a621862186b996b861a59671a651a621862186b996b861a576a29671a651a621862192a0a940914061a590a39873957382735273917376a2a051))).map Grid.toRows)
private def box27686_14_gram367_run32 : Option (Grid 12) := box27686_14_gram367_run32Rows.map Grid.ofRows
private theorem box27686_14_gram367_run32_eq : (box27686_14_gram367_run0.bind (run row27686Orientation.signs 32 0xa960961060a996b8a695a6756072956276919681862186b996b861a59681a651a621862186b996b861a59671a651a621862186b996b861a576a29671a651a621862192a0a940914061a590a39873957382735273917376a2a051)) = box27686_14_gram367_run32 := by decide +kernel

private def box27686_14_gram367_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram367_run32.bind (run row27686Orientation.signs 13 0xa960961060a996b8a695a6756072956276919681862186b996b8))).map Grid.toRows)
private def box27686_14_gram367_run64 : Option (Grid 12) := box27686_14_gram367_run64Rows.map Grid.ofRows
private theorem box27686_14_gram367_run64_eq : (box27686_14_gram367_run32.bind (run row27686Orientation.signs 13 0xa960961060a996b8a695a6756072956276919681862186b996b8)) = box27686_14_gram367_run64 := by decide +kernel

private theorem box27686_14_gram367_run : box27686_14_gram363_right.bind (run row27686Orientation.signs 77 0xa960961060a996b8a695a6756072956276919681862186b996b861a59681a651a621862186b996b861a59671a651a621862186b996b861a576a29671a651a621862192a0a940914061a590a39873957382735273917376a2a0515031a62161a5a621974061a590a3879397839873a65363525371a051503197406320a67587a375a392a3a983a273527360525371a34175a3527375a1a471a371) = box27686_14_gram367_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0xa960961060a996b8a695a6756072956276919681862186b996b861a59681a651a621862186b996b861a59671a651a621862186b996b861a576a29671a651a621862192a0a940914061a590a39873957382735273917376a2a0515031a62161a5a621974061a590a3879397839873a65363525371a051503197406320a67587a375a392a3a983a273527360525371a34175a3527375a1a471a371 box27686_14_gram367_run0_eq (run_from_eq row27686Orientation.signs 32 13 0xa960961060a996b8a695a6756072956276919681862186b996b861a59681a651a621862186b996b861a59671a651a621862186b996b861a576a29671a651a621862192a0a940914061a590a39873957382735273917376a2a051 box27686_14_gram367_run32_eq (box27686_14_gram367_run64_eq))

def box27686_14_gram367 : Tree 12 := .close 77 0xa960961060a996b8a695a6756072956276919681862186b996b861a59681a651a621862186b996b861a59671a651a621862186b996b861a576a29671a651a621862192a0a940914061a590a39873957382735273917376a2a0515031a62161a5a621974061a590a3879397839873a65363525371a051503197406320a67587a375a392a3a983a273527360525371a34175a3527375a1a471a371
private theorem box27686_14_gram367_checked : box27686_14_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram363_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram367_run (by decide +kernel)

def box27686_14_gram363 : Tree 12 := .split 32 0x5031a94098408493217380735073809184715371a05140313270984087a3849384738073507398539543914387a175a195715471a37163715371437197417031 1 10 (148617386513093) box27686_14_gram364 box27686_14_gram367
private theorem box27686_14_gram363_checked : box27686_14_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram357_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram363_run box27686_14_gram363_left_eq box27686_14_gram363_right_eq box27686_14_gram364_checked box27686_14_gram367_checked

def box27686_14_gram357 : Tree 12 := .split 6 0x857387a375a3a34191434371 1 7 (-102264373771162) box27686_14_gram358 box27686_14_gram363
private theorem box27686_14_gram357_checked : box27686_14_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram356_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram357_run box27686_14_gram357_left_eq box27686_14_gram357_right_eq box27686_14_gram358_checked box27686_14_gram363_checked

private theorem box27686_14_gram368_run : box27686_14_gram356_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram356_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram356_right

private def box27686_14_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram356_right 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram368_left : Option (Grid 12) := box27686_14_gram368_leftRows.map Grid.ofRows
private theorem box27686_14_gram368_left_eq : splitChild? row27686Orientation.signs box27686_14_gram356_right 0 0 1 7 (-102264373771162) false = box27686_14_gram368_left := by decide +kernel

private def box27686_14_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram356_right 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram368_right : Option (Grid 12) := box27686_14_gram368_rightRows.map Grid.ofRows
private theorem box27686_14_gram368_right_eq : splitChild? row27686Orientation.signs box27686_14_gram356_right 0 0 1 7 (-102264373771162) true = box27686_14_gram368_right := by decide +kernel

private def box27686_14_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram368_left.bind (run row27686Orientation.signs 17 0x984084a78793849380735073987140313270974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_14_gram369_run0 : Option (Grid 12) := box27686_14_gram369_run0Rows.map Grid.ofRows
private theorem box27686_14_gram369_run0_eq : (box27686_14_gram368_left.bind (run row27686Orientation.signs 17 0x984084a78793849380735073987140313270974087a39143a471a371437197417031)) = box27686_14_gram369_run0 := by decide +kernel

private theorem box27686_14_gram369_run : box27686_14_gram368_left.bind (run row27686Orientation.signs 17 0x984084a78793849380735073987140313270974087a39143a471a371437197417031) = box27686_14_gram369_run0 :=
  box27686_14_gram369_run0_eq

private def box27686_14_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram369_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram369_left : Option (Grid 12) := box27686_14_gram369_leftRows.map Grid.ofRows
private theorem box27686_14_gram369_left_eq : splitChild? row27686Orientation.signs box27686_14_gram369_run0 0 0 1 10 (148617386513093) false = box27686_14_gram369_left := by decide +kernel

private def box27686_14_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram369_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram369_right : Option (Grid 12) := box27686_14_gram369_rightRows.map Grid.ofRows
private theorem box27686_14_gram369_right_eq : splitChild? row27686Orientation.signs box27686_14_gram369_run0 0 0 1 10 (148617386513093) true = box27686_14_gram369_right := by decide +kernel

private def box27686_14_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram369_left.bind (run row27686Orientation.signs 23 0x52b6b2a3b573b792b3a9b398b79497a392a3a9839873a2735273a34192a0a940974087a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_14_gram370_run0 : Option (Grid 12) := box27686_14_gram370_run0Rows.map Grid.ofRows
private theorem box27686_14_gram370_run0_eq : (box27686_14_gram369_left.bind (run row27686Orientation.signs 23 0x52b6b2a3b573b792b3a9b398b79497a392a3a9839873a2735273a34192a0a940974087a3a07375a1a471a051a341)) = box27686_14_gram370_run0 := by decide +kernel

private theorem box27686_14_gram370_run : box27686_14_gram369_left.bind (run row27686Orientation.signs 23 0x52b6b2a3b573b792b3a9b398b79497a392a3a9839873a2735273a34192a0a940974087a3a07375a1a471a051a341) = box27686_14_gram370_run0 :=
  box27686_14_gram370_run0_eq

def box27686_14_gram370 : Tree 12 := .close 23 0x52b6b2a3b573b792b3a9b398b79497a392a3a9839873a2735273a34192a0a940974087a3a07375a1a471a051a341
private theorem box27686_14_gram370_checked : box27686_14_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram369_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram370_run (by decide +kernel)

private def box27686_14_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram369_right.bind (run row27686Orientation.signs 10 0x9740b398879398739073974087a3a34175a1a471))).map Grid.toRows)
private def box27686_14_gram371_run0 : Option (Grid 12) := box27686_14_gram371_run0Rows.map Grid.ofRows
private theorem box27686_14_gram371_run0_eq : (box27686_14_gram369_right.bind (run row27686Orientation.signs 10 0x9740b398879398739073974087a3a34175a1a471)) = box27686_14_gram371_run0 := by decide +kernel

private theorem box27686_14_gram371_run : box27686_14_gram369_right.bind (run row27686Orientation.signs 10 0x9740b398879398739073974087a3a34175a1a471) = box27686_14_gram371_run0 :=
  box27686_14_gram371_run0_eq

private def box27686_14_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram371_run0 0 0 3 7 (9122940564383) false).map Grid.toRows)
private def box27686_14_gram371_left : Option (Grid 12) := box27686_14_gram371_leftRows.map Grid.ofRows
private theorem box27686_14_gram371_left_eq : splitChild? row27686Orientation.signs box27686_14_gram371_run0 0 0 3 7 (9122940564383) false = box27686_14_gram371_left := by decide +kernel

private def box27686_14_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram371_run0 0 0 3 7 (9122940564383) true).map Grid.toRows)
private def box27686_14_gram371_right : Option (Grid 12) := box27686_14_gram371_rightRows.map Grid.ofRows
private theorem box27686_14_gram371_right_eq : splitChild? row27686Orientation.signs box27686_14_gram371_run0 0 0 3 7 (9122940564383) true = box27686_14_gram371_right := by decide +kernel

private def box27686_14_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram371_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b5735273ba81b781b398b198b794b1939783987332709740b39887a39873a27391737031))).map Grid.toRows)
private def box27686_14_gram372_run0 : Option (Grid 12) := box27686_14_gram372_run0Rows.map Grid.ofRows
private theorem box27686_14_gram372_run0_eq : (box27686_14_gram371_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b5735273ba81b781b398b198b794b1939783987332709740b39887a39873a27391737031)) = box27686_14_gram372_run0 := by decide +kernel

private theorem box27686_14_gram372_run : box27686_14_gram371_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b5735273ba81b781b398b198b794b1939783987332709740b39887a39873a27391737031) = box27686_14_gram372_run0 :=
  box27686_14_gram372_run0_eq

def box27686_14_gram372 : Tree 12 := .close 20 0x52b6b2a3b5735273ba81b781b398b198b794b1939783987332709740b39887a39873a27391737031
private theorem box27686_14_gram372_checked : box27686_14_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram371_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram372_run (by decide +kernel)

private def box27686_14_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram371_right.bind (run row27686Orientation.signs 32 0x705252b6b2a3b573ba32b732b781b398b198b2658793b1939873b573a273527391738173a341503132709740b398b79487a38793b783978398739073537143717031))).map Grid.toRows)
private def box27686_14_gram373_run0 : Option (Grid 12) := box27686_14_gram373_run0Rows.map Grid.ofRows
private theorem box27686_14_gram373_run0_eq : (box27686_14_gram371_right.bind (run row27686Orientation.signs 32 0x705252b6b2a3b573ba32b732b781b398b198b2658793b1939873b573a273527391738173a341503132709740b398b79487a38793b783978398739073537143717031)) = box27686_14_gram373_run0 := by decide +kernel

private def box27686_14_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram373_run0.bind (run row27686Orientation.signs 1 0x7052))).map Grid.toRows)
private def box27686_14_gram373_run32 : Option (Grid 12) := box27686_14_gram373_run32Rows.map Grid.ofRows
private theorem box27686_14_gram373_run32_eq : (box27686_14_gram373_run0.bind (run row27686Orientation.signs 1 0x7052)) = box27686_14_gram373_run32 := by decide +kernel

private theorem box27686_14_gram373_run : box27686_14_gram371_right.bind (run row27686Orientation.signs 33 0x705252b6b2a3b573ba32b732b781b398b198b2658793b1939873b573a273527391738173a341503132709740b398b79487a38793b783978398739073537143717031) = box27686_14_gram373_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x705252b6b2a3b573ba32b732b781b398b198b2658793b1939873b573a273527391738173a341503132709740b398b79487a38793b783978398739073537143717031 box27686_14_gram373_run0_eq (box27686_14_gram373_run32_eq)

def box27686_14_gram373 : Tree 12 := .close 33 0x705252b6b2a3b573ba32b732b781b398b198b2658793b1939873b573a273527391738173a341503132709740b398b79487a38793b783978398739073537143717031
private theorem box27686_14_gram373_checked : box27686_14_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram371_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram373_run (by decide +kernel)

def box27686_14_gram371 : Tree 12 := .split 10 0x9740b398879398739073974087a3a34175a1a471 3 7 (9122940564383) box27686_14_gram372 box27686_14_gram373
private theorem box27686_14_gram371_checked : box27686_14_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram369_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram371_run box27686_14_gram371_left_eq box27686_14_gram371_right_eq box27686_14_gram372_checked box27686_14_gram373_checked

def box27686_14_gram369 : Tree 12 := .split 17 0x984084a78793849380735073987140313270974087a39143a471a371437197417031 1 10 (148617386513093) box27686_14_gram370 box27686_14_gram371
private theorem box27686_14_gram369_checked : box27686_14_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram368_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram369_run box27686_14_gram369_left_eq box27686_14_gram369_right_eq box27686_14_gram370_checked box27686_14_gram371_checked

private def box27686_14_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram368_right.bind (run row27686Orientation.signs 17 0x984084a7879384938073809198719740914087a3a341973140319143a47143717031))).map Grid.toRows)
private def box27686_14_gram374_run0 : Option (Grid 12) := box27686_14_gram374_run0Rows.map Grid.ofRows
private theorem box27686_14_gram374_run0_eq : (box27686_14_gram368_right.bind (run row27686Orientation.signs 17 0x984084a7879384938073809198719740914087a3a341973140319143a47143717031)) = box27686_14_gram374_run0 := by decide +kernel

private theorem box27686_14_gram374_run : box27686_14_gram368_right.bind (run row27686Orientation.signs 17 0x984084a7879384938073809198719740914087a3a341973140319143a47143717031) = box27686_14_gram374_run0 :=
  box27686_14_gram374_run0_eq

private def box27686_14_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram374_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram374_left : Option (Grid 12) := box27686_14_gram374_leftRows.map Grid.ofRows
private theorem box27686_14_gram374_left_eq : splitChild? row27686Orientation.signs box27686_14_gram374_run0 0 0 1 10 (148617386513093) false = box27686_14_gram374_left := by decide +kernel

private def box27686_14_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram374_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram374_right : Option (Grid 12) := box27686_14_gram374_rightRows.map Grid.ofRows
private theorem box27686_14_gram374_right_eq : splitChild? row27686Orientation.signs box27686_14_gram374_run0 0 0 1 10 (148617386513093) true = box27686_14_gram374_right := by decide +kernel

private def box27686_14_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram374_left.bind (run row27686Orientation.signs 15 0xa940974090a3a0515031a94087a3a983a07350735371a34175a1a471a371))).map Grid.toRows)
private def box27686_14_gram375_run0 : Option (Grid 12) := box27686_14_gram375_run0Rows.map Grid.ofRows
private theorem box27686_14_gram375_run0_eq : (box27686_14_gram374_left.bind (run row27686Orientation.signs 15 0xa940974090a3a0515031a94087a3a983a07350735371a34175a1a471a371)) = box27686_14_gram375_run0 := by decide +kernel

private theorem box27686_14_gram375_run : box27686_14_gram374_left.bind (run row27686Orientation.signs 15 0xa940974090a3a0515031a94087a3a983a07350735371a34175a1a471a371) = box27686_14_gram375_run0 :=
  box27686_14_gram375_run0_eq

private def box27686_14_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram375_run0 0 0 3 7 (9122940564383) false).map Grid.toRows)
private def box27686_14_gram375_left : Option (Grid 12) := box27686_14_gram375_leftRows.map Grid.ofRows
private theorem box27686_14_gram375_left_eq : splitChild? row27686Orientation.signs box27686_14_gram375_run0 0 0 3 7 (9122940564383) false = box27686_14_gram375_left := by decide +kernel

private def box27686_14_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram375_run0 0 0 3 7 (9122940564383) true).map Grid.toRows)
private def box27686_14_gram375_right : Option (Grid 12) := box27686_14_gram375_rightRows.map Grid.ofRows
private theorem box27686_14_gram375_right_eq : splitChild? row27686Orientation.signs box27686_14_gram375_run0 0 0 3 7 (9122940564383) true = box27686_14_gram375_right := by decide +kernel

private def box27686_14_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram375_left.bind (run row27686Orientation.signs 14 0x52b6b2a3b573b3a9b398b794a983b7839873a273527387a3a3713270))).map Grid.toRows)
private def box27686_14_gram376_run0 : Option (Grid 12) := box27686_14_gram376_run0Rows.map Grid.ofRows
private theorem box27686_14_gram376_run0_eq : (box27686_14_gram375_left.bind (run row27686Orientation.signs 14 0x52b6b2a3b573b3a9b398b794a983b7839873a273527387a3a3713270)) = box27686_14_gram376_run0 := by decide +kernel

private theorem box27686_14_gram376_run : box27686_14_gram375_left.bind (run row27686Orientation.signs 14 0x52b6b2a3b573b3a9b398b794a983b7839873a273527387a3a3713270) = box27686_14_gram376_run0 :=
  box27686_14_gram376_run0_eq

def box27686_14_gram376 : Tree 12 := .close 14 0x52b6b2a3b573b3a9b398b794a983b7839873a273527387a3a3713270
private theorem box27686_14_gram376_checked : box27686_14_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram375_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram376_run (by decide +kernel)

private def box27686_14_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram375_right.bind (run row27686Orientation.signs 32 0x218686b582b561a5b265b2a3b573857382738173b732b2a1ba81b78185718741a6218621b3a9b398b19884a761a5b265b794b184917487a38793b193a98397839873b573a27382735273917381732173a653b7926352a34192a0a4903270a9409740b398b794917497a387a392a390a387938493a9839873a2735273a0736372a3715371437170313270))).map Grid.toRows)
private def box27686_14_gram377_run0 : Option (Grid 12) := box27686_14_gram377_run0Rows.map Grid.ofRows
private theorem box27686_14_gram377_run0_eq : (box27686_14_gram375_right.bind (run row27686Orientation.signs 32 0x218686b582b561a5b265b2a3b573857382738173b732b2a1ba81b78185718741a6218621b3a9b398b19884a761a5b265b794b184917487a38793b193a98397839873b573a27382735273917381732173a653b7926352a34192a0a4903270a9409740b398b794917497a387a392a390a387938493a9839873a2735273a0736372a3715371437170313270)) = box27686_14_gram377_run0 := by decide +kernel

private def box27686_14_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram377_run0.bind (run row27686Orientation.signs 32 0x218686b582b561a5b265b2a3b573857382738173b732b2a1ba81b78185718741a6218621b3a9b398b19884a761a5b265b794b184917487a38793b193a98397839873b573a27382735273))).map Grid.toRows)
private def box27686_14_gram377_run32 : Option (Grid 12) := box27686_14_gram377_run32Rows.map Grid.ofRows
private theorem box27686_14_gram377_run32_eq : (box27686_14_gram377_run0.bind (run row27686Orientation.signs 32 0x218686b582b561a5b265b2a3b573857382738173b732b2a1ba81b78185718741a6218621b3a9b398b19884a761a5b265b794b184917487a38793b193a98397839873b573a27382735273)) = box27686_14_gram377_run32 := by decide +kernel

private def box27686_14_gram377_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram377_run32.bind (run row27686Orientation.signs 5 0x218686b582b561a5b265))).map Grid.toRows)
private def box27686_14_gram377_run64 : Option (Grid 12) := box27686_14_gram377_run64Rows.map Grid.ofRows
private theorem box27686_14_gram377_run64_eq : (box27686_14_gram377_run32.bind (run row27686Orientation.signs 5 0x218686b582b561a5b265)) = box27686_14_gram377_run64 := by decide +kernel

private theorem box27686_14_gram377_run : box27686_14_gram375_right.bind (run row27686Orientation.signs 69 0x218686b582b561a5b265b2a3b573857382738173b732b2a1ba81b78185718741a6218621b3a9b398b19884a761a5b265b794b184917487a38793b193a98397839873b573a27382735273917381732173a653b7926352a34192a0a4903270a9409740b398b794917497a387a392a390a387938493a9839873a2735273a0736372a3715371437170313270) = box27686_14_gram377_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x218686b582b561a5b265b2a3b573857382738173b732b2a1ba81b78185718741a6218621b3a9b398b19884a761a5b265b794b184917487a38793b193a98397839873b573a27382735273917381732173a653b7926352a34192a0a4903270a9409740b398b794917497a387a392a390a387938493a9839873a2735273a0736372a3715371437170313270 box27686_14_gram377_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x218686b582b561a5b265b2a3b573857382738173b732b2a1ba81b78185718741a6218621b3a9b398b19884a761a5b265b794b184917487a38793b193a98397839873b573a27382735273 box27686_14_gram377_run32_eq (box27686_14_gram377_run64_eq))

def box27686_14_gram377 : Tree 12 := .close 69 0x218686b582b561a5b265b2a3b573857382738173b732b2a1ba81b78185718741a6218621b3a9b398b19884a761a5b265b794b184917487a38793b193a98397839873b573a27382735273917381732173a653b7926352a34192a0a4903270a9409740b398b794917497a387a392a390a387938493a9839873a2735273a0736372a3715371437170313270
private theorem box27686_14_gram377_checked : box27686_14_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram375_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram377_run (by decide +kernel)

def box27686_14_gram375 : Tree 12 := .split 15 0xa940974090a3a0515031a94087a3a983a07350735371a34175a1a471a371 3 7 (9122940564383) box27686_14_gram376 box27686_14_gram377
private theorem box27686_14_gram375_checked : box27686_14_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram374_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram375_run box27686_14_gram375_left_eq box27686_14_gram375_right_eq box27686_14_gram376_checked box27686_14_gram377_checked

private def box27686_14_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram374_right.bind (run row27686Orientation.signs 5 0x879387a3a34175a1a471))).map Grid.toRows)
private def box27686_14_gram378_run0 : Option (Grid 12) := box27686_14_gram378_run0Rows.map Grid.ofRows
private theorem box27686_14_gram378_run0_eq : (box27686_14_gram374_right.bind (run row27686Orientation.signs 5 0x879387a3a34175a1a471)) = box27686_14_gram378_run0 := by decide +kernel

private theorem box27686_14_gram378_run : box27686_14_gram374_right.bind (run row27686Orientation.signs 5 0x879387a3a34175a1a471) = box27686_14_gram378_run0 :=
  box27686_14_gram378_run0_eq

private def box27686_14_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram378_run0 0 0 3 7 (9122940564383) false).map Grid.toRows)
private def box27686_14_gram378_left : Option (Grid 12) := box27686_14_gram378_leftRows.map Grid.ofRows
private theorem box27686_14_gram378_left_eq : splitChild? row27686Orientation.signs box27686_14_gram378_run0 0 0 3 7 (9122940564383) false = box27686_14_gram378_left := by decide +kernel

private def box27686_14_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram378_run0 0 0 3 7 (9122940564383) true).map Grid.toRows)
private def box27686_14_gram378_right : Option (Grid 12) := box27686_14_gram378_rightRows.map Grid.ofRows
private theorem box27686_14_gram378_right_eq : splitChild? row27686Orientation.signs box27686_14_gram378_run0 0 0 3 7 (9122940564383) true = box27686_14_gram378_right := by decide +kernel

private def box27686_14_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram378_left.bind (run row27686Orientation.signs 32 0x7693967363729762769196717621632196b861a592a397839873917376a2a621862192a0a9409740914061a590a3a273827381732173a073a3414031a6213270a94061a5a67587a375a387939873a2732173a0735371437170313270))).map Grid.toRows)
private def box27686_14_gram379_run0 : Option (Grid 12) := box27686_14_gram379_run0Rows.map Grid.ofRows
private theorem box27686_14_gram379_run0_eq : (box27686_14_gram378_left.bind (run row27686Orientation.signs 32 0x7693967363729762769196717621632196b861a592a397839873917376a2a621862192a0a9409740914061a590a3a273827381732173a073a3414031a6213270a94061a5a67587a375a387939873a2732173a0735371437170313270)) = box27686_14_gram379_run0 := by decide +kernel

private def box27686_14_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram379_run0.bind (run row27686Orientation.signs 14 0x7693967363729762769196717621632196b861a592a3978398739173))).map Grid.toRows)
private def box27686_14_gram379_run32 : Option (Grid 12) := box27686_14_gram379_run32Rows.map Grid.ofRows
private theorem box27686_14_gram379_run32_eq : (box27686_14_gram379_run0.bind (run row27686Orientation.signs 14 0x7693967363729762769196717621632196b861a592a3978398739173)) = box27686_14_gram379_run32 := by decide +kernel

private theorem box27686_14_gram379_run : box27686_14_gram378_left.bind (run row27686Orientation.signs 46 0x7693967363729762769196717621632196b861a592a397839873917376a2a621862192a0a9409740914061a590a3a273827381732173a073a3414031a6213270a94061a5a67587a375a387939873a2732173a0735371437170313270) = box27686_14_gram379_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x7693967363729762769196717621632196b861a592a397839873917376a2a621862192a0a9409740914061a590a3a273827381732173a073a3414031a6213270a94061a5a67587a375a387939873a2732173a0735371437170313270 box27686_14_gram379_run0_eq (box27686_14_gram379_run32_eq)

def box27686_14_gram379 : Tree 12 := .close 46 0x7693967363729762769196717621632196b861a592a397839873917376a2a621862192a0a9409740914061a590a3a273827381732173a073a3414031a6213270a94061a5a67587a375a387939873a2732173a0735371437170313270
private theorem box27686_14_gram379_checked : box27686_14_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram378_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram379_run (by decide +kernel)

private def box27686_14_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram378_right.bind (run row27686Orientation.signs 32 0x70627691609197617621914096b861a5978398739173907376a2a6218621974061a5a67587a3a2738273817321739073a65363525371a3414031327087a375a3879397839873527363725371437170313270))).map Grid.toRows)
private def box27686_14_gram380_run0 : Option (Grid 12) := box27686_14_gram380_run0Rows.map Grid.ofRows
private theorem box27686_14_gram380_run0_eq : (box27686_14_gram378_right.bind (run row27686Orientation.signs 32 0x70627691609197617621914096b861a5978398739173907376a2a6218621974061a5a67587a3a2738273817321739073a65363525371a3414031327087a375a3879397839873527363725371437170313270)) = box27686_14_gram380_run0 := by decide +kernel

private def box27686_14_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram380_run0.bind (run row27686Orientation.signs 9 0x70627691609197617621914096b861a59783))).map Grid.toRows)
private def box27686_14_gram380_run32 : Option (Grid 12) := box27686_14_gram380_run32Rows.map Grid.ofRows
private theorem box27686_14_gram380_run32_eq : (box27686_14_gram380_run0.bind (run row27686Orientation.signs 9 0x70627691609197617621914096b861a59783)) = box27686_14_gram380_run32 := by decide +kernel

private theorem box27686_14_gram380_run : box27686_14_gram378_right.bind (run row27686Orientation.signs 41 0x70627691609197617621914096b861a5978398739173907376a2a6218621974061a5a67587a3a2738273817321739073a65363525371a3414031327087a375a3879397839873527363725371437170313270) = box27686_14_gram380_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x70627691609197617621914096b861a5978398739173907376a2a6218621974061a5a67587a3a2738273817321739073a65363525371a3414031327087a375a3879397839873527363725371437170313270 box27686_14_gram380_run0_eq (box27686_14_gram380_run32_eq)

def box27686_14_gram380 : Tree 12 := .close 41 0x70627691609197617621914096b861a5978398739173907376a2a6218621974061a5a67587a3a2738273817321739073a65363525371a3414031327087a375a3879397839873527363725371437170313270
private theorem box27686_14_gram380_checked : box27686_14_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram378_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram380_run (by decide +kernel)

def box27686_14_gram378 : Tree 12 := .split 5 0x879387a3a34175a1a471 3 7 (9122940564383) box27686_14_gram379 box27686_14_gram380
private theorem box27686_14_gram378_checked : box27686_14_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram374_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram378_run box27686_14_gram378_left_eq box27686_14_gram378_right_eq box27686_14_gram379_checked box27686_14_gram380_checked

def box27686_14_gram374 : Tree 12 := .split 17 0x984084a7879384938073809198719740914087a3a341973140319143a47143717031 1 10 (148617386513093) box27686_14_gram375 box27686_14_gram378
private theorem box27686_14_gram374_checked : box27686_14_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram368_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram374_run box27686_14_gram374_left_eq box27686_14_gram374_right_eq box27686_14_gram375_checked box27686_14_gram378_checked

def box27686_14_gram368 : Tree 12 := .split 0 0x0 1 7 (-102264373771162) box27686_14_gram369 box27686_14_gram374
private theorem box27686_14_gram368_checked : box27686_14_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram356_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram368_run box27686_14_gram368_left_eq box27686_14_gram368_right_eq box27686_14_gram369_checked box27686_14_gram374_checked

def box27686_14_gram356 : Tree 12 := .split 1 0xa471 3 7 (3140040204500) box27686_14_gram357 box27686_14_gram368
theorem box27686_14_gram356_checked : box27686_14_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram346_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram356_run box27686_14_gram356_left_eq box27686_14_gram356_right_eq box27686_14_gram357_checked box27686_14_gram368_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
