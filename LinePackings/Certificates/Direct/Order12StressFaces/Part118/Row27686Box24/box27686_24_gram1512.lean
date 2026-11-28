module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1511_left.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
private def box27686_24_gram1512_run0 : Option (Grid 12) := box27686_24_gram1512_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1512_run0_eq : (box27686_24_gram1511_left.bind (run row27686Orientation.signs 1 0xa941)) = box27686_24_gram1512_run0 := by decide +kernel

private theorem box27686_24_gram1512_run : box27686_24_gram1511_left.bind (run row27686Orientation.signs 1 0xa941) = box27686_24_gram1512_run0 :=
  box27686_24_gram1512_run0_eq

private def box27686_24_gram1512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1512_run0 0 0 3 7 (31084252076401) false).map Grid.toRows)
private def box27686_24_gram1512_left : Option (Grid 12) := box27686_24_gram1512_leftRows.map Grid.ofRows
private theorem box27686_24_gram1512_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1512_run0 0 0 3 7 (31084252076401) false = box27686_24_gram1512_left := by decide +kernel

private def box27686_24_gram1512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1512_run0 0 0 3 7 (31084252076401) true).map Grid.toRows)
private def box27686_24_gram1512_right : Option (Grid 12) := box27686_24_gram1512_rightRows.map Grid.ofRows
private theorem box27686_24_gram1512_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1512_run0 0 0 3 7 (31084252076401) true = box27686_24_gram1512_right := by decide +kernel

private theorem box27686_24_gram1513_run : box27686_24_gram1512_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1512_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1512_left

private def box27686_24_gram1513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1512_left 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram1513_left : Option (Grid 12) := box27686_24_gram1513_leftRows.map Grid.ofRows
private theorem box27686_24_gram1513_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1512_left 0 0 1 7 (-83406183512807) false = box27686_24_gram1513_left := by decide +kernel

private def box27686_24_gram1513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1512_left 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram1513_right : Option (Grid 12) := box27686_24_gram1513_rightRows.map Grid.ofRows
private theorem box27686_24_gram1513_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1512_left 0 0 1 7 (-83406183512807) true = box27686_24_gram1513_right := by decide +kernel

private def box27686_24_gram1514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1513_left.bind (run row27686Orientation.signs 10 0x98719740914087a3973140319143a47143717031))).map Grid.toRows)
private def box27686_24_gram1514_run0 : Option (Grid 12) := box27686_24_gram1514_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1514_run0_eq : (box27686_24_gram1513_left.bind (run row27686Orientation.signs 10 0x98719740914087a3973140319143a47143717031)) = box27686_24_gram1514_run0 := by decide +kernel

private theorem box27686_24_gram1514_run : box27686_24_gram1513_left.bind (run row27686Orientation.signs 10 0x98719740914087a3973140319143a47143717031) = box27686_24_gram1514_run0 :=
  box27686_24_gram1514_run0_eq

private def box27686_24_gram1514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1514_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram1514_left : Option (Grid 12) := box27686_24_gram1514_leftRows.map Grid.ofRows
private theorem box27686_24_gram1514_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1514_run0 0 0 1 10 (128860601135484) false = box27686_24_gram1514_left := by decide +kernel

private def box27686_24_gram1514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1514_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram1514_right : Option (Grid 12) := box27686_24_gram1514_rightRows.map Grid.ofRows
private theorem box27686_24_gram1514_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1514_run0 0 0 1 10 (128860601135484) true = box27686_24_gram1514_right := by decide +kernel

private def box27686_24_gram1515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1514_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b78187413270b398b198b79498a3b19381939173a940b398917498a390a38493a983978398735371a341a940981087a380a3a07375a1a471a371a341))).map Grid.toRows)
private def box27686_24_gram1515_run0 : Option (Grid 12) := box27686_24_gram1515_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1515_run0_eq : (box27686_24_gram1514_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b78187413270b398b198b79498a3b19381939173a940b398917498a390a38493a983978398735371a341a940981087a380a3a07375a1a471a371a341)) = box27686_24_gram1515_run0 := by decide +kernel

private def box27686_24_gram1515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1515_run0.bind (run row27686Orientation.signs 5 0x52b6b265b2a3b573a273))).map Grid.toRows)
private def box27686_24_gram1515_run32 : Option (Grid 12) := box27686_24_gram1515_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1515_run32_eq : (box27686_24_gram1515_run0.bind (run row27686Orientation.signs 5 0x52b6b265b2a3b573a273)) = box27686_24_gram1515_run32 := by decide +kernel

private theorem box27686_24_gram1515_run : box27686_24_gram1514_left.bind (run row27686Orientation.signs 37 0x52b6b265b2a3b573a2735273ba81b78187413270b398b198b79498a3b19381939173a940b398917498a390a38493a983978398735371a341a940981087a380a3a07375a1a471a371a341) = box27686_24_gram1515_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b265b2a3b573a2735273ba81b78187413270b398b198b79498a3b19381939173a940b398917498a390a38493a983978398735371a341a940981087a380a3a07375a1a471a371a341 box27686_24_gram1515_run0_eq (box27686_24_gram1515_run32_eq)

def box27686_24_gram1515 : Tree 12 := .close 37 0x52b6b265b2a3b573a2735273ba81b78187413270b398b198b79498a3b19381939173a940b398917498a390a38493a983978398735371a341a940981087a380a3a07375a1a471a371a341
private theorem box27686_24_gram1515_checked : box27686_24_gram1515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1514_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1515_run (by decide +kernel)

private def box27686_24_gram1516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1514_right.bind (run row27686Orientation.signs 18 0xa940974097a387a390a3a983a341a940984084a787a380a38493a073807375a1a471a341))).map Grid.toRows)
private def box27686_24_gram1516_run0 : Option (Grid 12) := box27686_24_gram1516_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1516_run0_eq : (box27686_24_gram1514_right.bind (run row27686Orientation.signs 18 0xa940974097a387a390a3a983a341a940984084a787a380a38493a073807375a1a471a341)) = box27686_24_gram1516_run0 := by decide +kernel

private theorem box27686_24_gram1516_run : box27686_24_gram1514_right.bind (run row27686Orientation.signs 18 0xa940974097a387a390a3a983a341a940984084a787a380a38493a073807375a1a471a341) = box27686_24_gram1516_run0 :=
  box27686_24_gram1516_run0_eq

private def box27686_24_gram1516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1516_run0 0 0 3 7 (25173532746442) false).map Grid.toRows)
private def box27686_24_gram1516_left : Option (Grid 12) := box27686_24_gram1516_leftRows.map Grid.ofRows
private theorem box27686_24_gram1516_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1516_run0 0 0 3 7 (25173532746442) false = box27686_24_gram1516_left := by decide +kernel

private def box27686_24_gram1516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1516_run0 0 0 3 7 (25173532746442) true).map Grid.toRows)
private def box27686_24_gram1516_right : Option (Grid 12) := box27686_24_gram1516_rightRows.map Grid.ofRows
private theorem box27686_24_gram1516_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1516_run0 0 0 3 7 (25173532746442) true = box27686_24_gram1516_right := by decide +kernel

private def box27686_24_gram1517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1516_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba81b7818741b398b198b794917498a3b19397839873a2735273817384718741a3413270a9409140b39887a390a38493a98398738173a0739143a371537143717031))).map Grid.toRows)
private def box27686_24_gram1517_run0 : Option (Grid 12) := box27686_24_gram1517_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1517_run0_eq : (box27686_24_gram1516_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba81b7818741b398b198b794917498a3b19397839873a2735273817384718741a3413270a9409140b39887a390a38493a98398738173a0739143a371537143717031)) = box27686_24_gram1517_run0 := by decide +kernel

private def box27686_24_gram1517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1517_run0.bind (run row27686Orientation.signs 4 0x52b6b2a3b573ba81))).map Grid.toRows)
private def box27686_24_gram1517_run32 : Option (Grid 12) := box27686_24_gram1517_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1517_run32_eq : (box27686_24_gram1517_run0.bind (run row27686Orientation.signs 4 0x52b6b2a3b573ba81)) = box27686_24_gram1517_run32 := by decide +kernel

private theorem box27686_24_gram1517_run : box27686_24_gram1516_left.bind (run row27686Orientation.signs 36 0x52b6b2a3b573ba81b7818741b398b198b794917498a3b19397839873a2735273817384718741a3413270a9409140b39887a390a38493a98398738173a0739143a371537143717031) = box27686_24_gram1517_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b2a3b573ba81b7818741b398b198b794917498a3b19397839873a2735273817384718741a3413270a9409140b39887a390a38493a98398738173a0739143a371537143717031 box27686_24_gram1517_run0_eq (box27686_24_gram1517_run32_eq)

def box27686_24_gram1517 : Tree 12 := .close 36 0x52b6b2a3b573ba81b7818741b398b198b794917498a3b19397839873a2735273817384718741a3413270a9409140b39887a390a38493a98398738173a0739143a371537143717031
private theorem box27686_24_gram1517_checked : box27686_24_gram1517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1516_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1517_run (by decide +kernel)

private def box27686_24_gram1518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1516_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273ba81b7818741b398b198b794917498a3b193978398735273917381733270a940b39897a387a390a38493a9839873a0739143a371537143717031))).map Grid.toRows)
private def box27686_24_gram1518_run0 : Option (Grid 12) := box27686_24_gram1518_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1518_run0_eq : (box27686_24_gram1516_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273ba81b7818741b398b198b794917498a3b193978398735273917381733270a940b39897a387a390a38493a9839873a0739143a371537143717031)) = box27686_24_gram1518_run0 := by decide +kernel

private def box27686_24_gram1518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1518_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_24_gram1518_run32 : Option (Grid 12) := box27686_24_gram1518_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1518_run32_eq : (box27686_24_gram1518_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_24_gram1518_run32 := by decide +kernel

private theorem box27686_24_gram1518_run : box27686_24_gram1516_right.bind (run row27686Orientation.signs 33 0x52b6b2a3b573a273ba81b7818741b398b198b794917498a3b193978398735273917381733270a940b39897a387a390a38493a9839873a0739143a371537143717031) = box27686_24_gram1518_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b2a3b573a273ba81b7818741b398b198b794917498a3b193978398735273917381733270a940b39897a387a390a38493a9839873a0739143a371537143717031 box27686_24_gram1518_run0_eq (box27686_24_gram1518_run32_eq)

def box27686_24_gram1518 : Tree 12 := .close 33 0x52b6b2a3b573a273ba81b7818741b398b198b794917498a3b193978398735273917381733270a940b39897a387a390a38493a9839873a0739143a371537143717031
private theorem box27686_24_gram1518_checked : box27686_24_gram1518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1516_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1518_run (by decide +kernel)

def box27686_24_gram1516 : Tree 12 := .split 18 0xa940974097a387a390a3a983a341a940984084a787a380a38493a073807375a1a471a341 3 7 (25173532746442) box27686_24_gram1517 box27686_24_gram1518
private theorem box27686_24_gram1516_checked : box27686_24_gram1516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1514_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1516_run box27686_24_gram1516_left_eq box27686_24_gram1516_right_eq box27686_24_gram1517_checked box27686_24_gram1518_checked

def box27686_24_gram1514 : Tree 12 := .split 10 0x98719740914087a3973140319143a47143717031 1 10 (128860601135484) box27686_24_gram1515 box27686_24_gram1516
private theorem box27686_24_gram1514_checked : box27686_24_gram1514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1513_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1514_run box27686_24_gram1514_left_eq box27686_24_gram1514_right_eq box27686_24_gram1515_checked box27686_24_gram1516_checked

private def box27686_24_gram1519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1513_right.bind (run row27686Orientation.signs 20 0x8493984084939840843084938073503187a39853954354715371a341403175a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram1519_run0 : Option (Grid 12) := box27686_24_gram1519_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1519_run0_eq : (box27686_24_gram1513_right.bind (run row27686Orientation.signs 20 0x8493984084939840843084938073503187a39853954354715371a341403175a1a471a37143717031)) = box27686_24_gram1519_run0 := by decide +kernel

private theorem box27686_24_gram1519_run : box27686_24_gram1513_right.bind (run row27686Orientation.signs 20 0x8493984084939840843084938073503187a39853954354715371a341403175a1a471a37143717031) = box27686_24_gram1519_run0 :=
  box27686_24_gram1519_run0_eq

private def box27686_24_gram1519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1519_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram1519_left : Option (Grid 12) := box27686_24_gram1519_leftRows.map Grid.ofRows
private theorem box27686_24_gram1519_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1519_run0 0 0 1 10 (128860601135484) false = box27686_24_gram1519_left := by decide +kernel

private def box27686_24_gram1519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1519_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram1519_right : Option (Grid 12) := box27686_24_gram1519_rightRows.map Grid.ofRows
private theorem box27686_24_gram1519_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1519_run0 0 0 1 10 (128860601135484) true = box27686_24_gram1519_right := by decide +kernel

private def box27686_24_gram1520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1519_left.bind (run row27686Orientation.signs 32 0x98b69683862186b963b996b861a598a396a3a693827387418621a94063b996b8b39861a598a390a382738173a653635287418621a94061a590a38273527381732173a6536352a05187413270a94090a352738173a07350736372a0517051874150313270a94098408493a983817380735073847153717051a3415041984084a7a67587a380a3a07387a175a1a471a371a341))).map Grid.toRows)
private def box27686_24_gram1520_run0 : Option (Grid 12) := box27686_24_gram1520_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1520_run0_eq : (box27686_24_gram1519_left.bind (run row27686Orientation.signs 32 0x98b69683862186b963b996b861a598a396a3a693827387418621a94063b996b8b39861a598a390a382738173a653635287418621a94061a590a38273527381732173a6536352a05187413270a94090a352738173a07350736372a0517051874150313270a94098408493a983817380735073847153717051a3415041984084a7a67587a380a3a07387a175a1a471a371a341)) = box27686_24_gram1520_run0 := by decide +kernel

private def box27686_24_gram1520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1520_run0.bind (run row27686Orientation.signs 32 0x98b69683862186b963b996b861a598a396a3a693827387418621a94063b996b8b39861a598a390a382738173a653635287418621a94061a590a38273527381732173a6536352a05187413270a94090a35273))).map Grid.toRows)
private def box27686_24_gram1520_run32 : Option (Grid 12) := box27686_24_gram1520_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1520_run32_eq : (box27686_24_gram1520_run0.bind (run row27686Orientation.signs 32 0x98b69683862186b963b996b861a598a396a3a693827387418621a94063b996b8b39861a598a390a382738173a653635287418621a94061a590a38273527381732173a6536352a05187413270a94090a35273)) = box27686_24_gram1520_run32 := by decide +kernel

private def box27686_24_gram1520_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1520_run32.bind (run row27686Orientation.signs 9 0x98b69683862186b963b996b861a598a396a3))).map Grid.toRows)
private def box27686_24_gram1520_run64 : Option (Grid 12) := box27686_24_gram1520_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1520_run64_eq : (box27686_24_gram1520_run32.bind (run row27686Orientation.signs 9 0x98b69683862186b963b996b861a598a396a3)) = box27686_24_gram1520_run64 := by decide +kernel

private theorem box27686_24_gram1520_run : box27686_24_gram1519_left.bind (run row27686Orientation.signs 73 0x98b69683862186b963b996b861a598a396a3a693827387418621a94063b996b8b39861a598a390a382738173a653635287418621a94061a590a38273527381732173a6536352a05187413270a94090a352738173a07350736372a0517051874150313270a94098408493a983817380735073847153717051a3415041984084a7a67587a380a3a07387a175a1a471a371a341) = box27686_24_gram1520_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x98b69683862186b963b996b861a598a396a3a693827387418621a94063b996b8b39861a598a390a382738173a653635287418621a94061a590a38273527381732173a6536352a05187413270a94090a352738173a07350736372a0517051874150313270a94098408493a983817380735073847153717051a3415041984084a7a67587a380a3a07387a175a1a471a371a341 box27686_24_gram1520_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x98b69683862186b963b996b861a598a396a3a693827387418621a94063b996b8b39861a598a390a382738173a653635287418621a94061a590a38273527381732173a6536352a05187413270a94090a35273 box27686_24_gram1520_run32_eq (box27686_24_gram1520_run64_eq))

def box27686_24_gram1520 : Tree 12 := .close 73 0x98b69683862186b963b996b861a598a396a3a693827387418621a94063b996b8b39861a598a390a382738173a653635287418621a94061a590a38273527381732173a6536352a05187413270a94090a352738173a07350736372a0517051874150313270a94098408493a983817380735073847153717051a3415041984084a7a67587a380a3a07387a175a1a471a371a341
private theorem box27686_24_gram1520_checked : box27686_24_gram1520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1519_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1520_run (by decide +kernel)

private def box27686_24_gram1521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1519_right.bind (run row27686Orientation.signs 11 0xa940984080738471a05184a787a3507387a175a1a341))).map Grid.toRows)
private def box27686_24_gram1521_run0 : Option (Grid 12) := box27686_24_gram1521_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1521_run0_eq : (box27686_24_gram1519_right.bind (run row27686Orientation.signs 11 0xa940984080738471a05184a787a3507387a175a1a341)) = box27686_24_gram1521_run0 := by decide +kernel

private theorem box27686_24_gram1521_run : box27686_24_gram1519_right.bind (run row27686Orientation.signs 11 0xa940984080738471a05184a787a3507387a175a1a341) = box27686_24_gram1521_run0 :=
  box27686_24_gram1521_run0_eq

private def box27686_24_gram1521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1521_run0 0 0 3 7 (25173532746442) false).map Grid.toRows)
private def box27686_24_gram1521_left : Option (Grid 12) := box27686_24_gram1521_leftRows.map Grid.ofRows
private theorem box27686_24_gram1521_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1521_run0 0 0 3 7 (25173532746442) false = box27686_24_gram1521_left := by decide +kernel

private def box27686_24_gram1521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1521_run0 0 0 3 7 (25173532746442) true).map Grid.toRows)
private def box27686_24_gram1521_right : Option (Grid 12) := box27686_24_gram1521_rightRows.map Grid.ofRows
private theorem box27686_24_gram1521_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1521_run0 0 0 3 7 (25173532746442) true = box27686_24_gram1521_right := by decide +kernel

private def box27686_24_gram1522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1521_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671862176219740914096b861a590a39783987382738173769296718741a621862192a0974061a587a3a273827381732173a073a653765363528471a341327097a387a392a390a38493a983a273527391436372a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1522_run0 : Option (Grid 12) := box27686_24_gram1522_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1522_run0_eq : (box27686_24_gram1521_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671862176219740914096b861a590a39783987382738173769296718741a621862192a0974061a587a3a273827381732173a073a653765363528471a341327097a387a392a390a38493a983a273527391436372a3715371437170313270)) = box27686_24_gram1522_run0 := by decide +kernel

private def box27686_24_gram1522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1522_run0.bind (run row27686Orientation.signs 18 0x86b996b898b69671862176219740914096b861a590a39783987382738173769296718741))).map Grid.toRows)
private def box27686_24_gram1522_run32 : Option (Grid 12) := box27686_24_gram1522_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1522_run32_eq : (box27686_24_gram1522_run0.bind (run row27686Orientation.signs 18 0x86b996b898b69671862176219740914096b861a590a39783987382738173769296718741)) = box27686_24_gram1522_run32 := by decide +kernel

private theorem box27686_24_gram1522_run : box27686_24_gram1521_left.bind (run row27686Orientation.signs 50 0x86b996b898b69671862176219740914096b861a590a39783987382738173769296718741a621862192a0974061a587a3a273827381732173a073a653765363528471a341327097a387a392a390a38493a983a273527391436372a3715371437170313270) = box27686_24_gram1522_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x86b996b898b69671862176219740914096b861a590a39783987382738173769296718741a621862192a0974061a587a3a273827381732173a073a653765363528471a341327097a387a392a390a38493a983a273527391436372a3715371437170313270 box27686_24_gram1522_run0_eq (box27686_24_gram1522_run32_eq)

def box27686_24_gram1522 : Tree 12 := .close 50 0x86b996b898b69671862176219740914096b861a590a39783987382738173769296718741a621862192a0974061a587a3a273827381732173a073a653765363528471a341327097a387a392a390a38493a983a273527391436372a3715371437170313270
private theorem box27686_24_gram1522_checked : box27686_24_gram1522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1521_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1522_run (by decide +kernel)

private def box27686_24_gram1523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1521_right.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b996b861a590a398738273817396718741a62186219740914061a5a273827381732173a65376926352403192a03270974097a387a392a38493a983a2735273a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1523_run0 : Option (Grid 12) := box27686_24_gram1523_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1523_run0_eq : (box27686_24_gram1521_right.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b996b861a590a398738273817396718741a62186219740914061a5a273827381732173a65376926352403192a03270974097a387a392a38493a983a2735273a07391436372a3715371437170313270)) = box27686_24_gram1523_run0 := by decide +kernel

private def box27686_24_gram1523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1523_run0.bind (run row27686Orientation.signs 15 0x98b698739671862176219740914086b996b861a590a39873827381739671))).map Grid.toRows)
private def box27686_24_gram1523_run32 : Option (Grid 12) := box27686_24_gram1523_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1523_run32_eq : (box27686_24_gram1523_run0.bind (run row27686Orientation.signs 15 0x98b698739671862176219740914086b996b861a590a39873827381739671)) = box27686_24_gram1523_run32 := by decide +kernel

private theorem box27686_24_gram1523_run : box27686_24_gram1521_right.bind (run row27686Orientation.signs 47 0x98b698739671862176219740914086b996b861a590a398738273817396718741a62186219740914061a5a273827381732173a65376926352403192a03270974097a387a392a38493a983a2735273a07391436372a3715371437170313270) = box27686_24_gram1523_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b698739671862176219740914086b996b861a590a398738273817396718741a62186219740914061a5a273827381732173a65376926352403192a03270974097a387a392a38493a983a2735273a07391436372a3715371437170313270 box27686_24_gram1523_run0_eq (box27686_24_gram1523_run32_eq)

def box27686_24_gram1523 : Tree 12 := .close 47 0x98b698739671862176219740914086b996b861a590a398738273817396718741a62186219740914061a5a273827381732173a65376926352403192a03270974097a387a392a38493a983a2735273a07391436372a3715371437170313270
private theorem box27686_24_gram1523_checked : box27686_24_gram1523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1521_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1523_run (by decide +kernel)

def box27686_24_gram1521 : Tree 12 := .split 11 0xa940984080738471a05184a787a3507387a175a1a341 3 7 (25173532746442) box27686_24_gram1522 box27686_24_gram1523
private theorem box27686_24_gram1521_checked : box27686_24_gram1521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1519_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1521_run box27686_24_gram1521_left_eq box27686_24_gram1521_right_eq box27686_24_gram1522_checked box27686_24_gram1523_checked

def box27686_24_gram1519 : Tree 12 := .split 20 0x8493984084939840843084938073503187a39853954354715371a341403175a1a471a37143717031 1 10 (128860601135484) box27686_24_gram1520 box27686_24_gram1521
private theorem box27686_24_gram1519_checked : box27686_24_gram1519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1513_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1519_run box27686_24_gram1519_left_eq box27686_24_gram1519_right_eq box27686_24_gram1520_checked box27686_24_gram1521_checked

def box27686_24_gram1513 : Tree 12 := .split 0 0x0 1 7 (-83406183512807) box27686_24_gram1514 box27686_24_gram1519
private theorem box27686_24_gram1513_checked : box27686_24_gram1513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1512_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1513_run box27686_24_gram1513_left_eq box27686_24_gram1513_right_eq box27686_24_gram1514_checked box27686_24_gram1519_checked

private def box27686_24_gram1524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1512_right.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_24_gram1524_run0 : Option (Grid 12) := box27686_24_gram1524_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1524_run0_eq : (box27686_24_gram1512_right.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_24_gram1524_run0 := by decide +kernel

private theorem box27686_24_gram1524_run : box27686_24_gram1512_right.bind (run row27686Orientation.signs 2 0x91434371) = box27686_24_gram1524_run0 :=
  box27686_24_gram1524_run0_eq

private def box27686_24_gram1524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1524_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram1524_left : Option (Grid 12) := box27686_24_gram1524_leftRows.map Grid.ofRows
private theorem box27686_24_gram1524_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1524_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram1524_left := by decide +kernel

private def box27686_24_gram1524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1524_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram1524_right : Option (Grid 12) := box27686_24_gram1524_rightRows.map Grid.ofRows
private theorem box27686_24_gram1524_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1524_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram1524_right := by decide +kernel

private def box27686_24_gram1525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1524_left.bind (run row27686Orientation.signs 20 0x8493984084a78793849380739871974087a32173a3415041403132709143a471a371437197317031))).map Grid.toRows)
private def box27686_24_gram1525_run0 : Option (Grid 12) := box27686_24_gram1525_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1525_run0_eq : (box27686_24_gram1524_left.bind (run row27686Orientation.signs 20 0x8493984084a78793849380739871974087a32173a3415041403132709143a471a371437197317031)) = box27686_24_gram1525_run0 := by decide +kernel

private theorem box27686_24_gram1525_run : box27686_24_gram1524_left.bind (run row27686Orientation.signs 20 0x8493984084a78793849380739871974087a32173a3415041403132709143a471a371437197317031) = box27686_24_gram1525_run0 :=
  box27686_24_gram1525_run0_eq

private def box27686_24_gram1525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1525_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram1525_left : Option (Grid 12) := box27686_24_gram1525_leftRows.map Grid.ofRows
private theorem box27686_24_gram1525_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1525_run0 0 0 1 10 (128860601135484) false = box27686_24_gram1525_left := by decide +kernel

private def box27686_24_gram1525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1525_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram1525_right : Option (Grid 12) := box27686_24_gram1525_rightRows.map Grid.ofRows
private theorem box27686_24_gram1525_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1525_run0 0 0 1 10 (128860601135484) true = box27686_24_gram1525_right := by decide +kernel

private def box27686_24_gram1526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1525_left.bind (run row27686Orientation.signs 15 0x10a991a490a4a094a084a493a98380738471a341a94087a3a073a471a371))).map Grid.toRows)
private def box27686_24_gram1526_run0 : Option (Grid 12) := box27686_24_gram1526_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1526_run0_eq : (box27686_24_gram1525_left.bind (run row27686Orientation.signs 15 0x10a991a490a4a094a084a493a98380738471a341a94087a3a073a471a371)) = box27686_24_gram1526_run0 := by decide +kernel

private theorem box27686_24_gram1526_run : box27686_24_gram1525_left.bind (run row27686Orientation.signs 15 0x10a991a490a4a094a084a493a98380738471a341a94087a3a073a471a371) = box27686_24_gram1526_run0 :=
  box27686_24_gram1526_run0_eq

def box27686_24_gram1526 : Tree 12 := .close 15 0x10a991a490a4a094a084a493a98380738471a341a94087a3a073a471a371
private theorem box27686_24_gram1526_checked : box27686_24_gram1526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1525_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1526_run (by decide +kernel)

private def box27686_24_gram1527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1525_right.bind (run row27686Orientation.signs 32 0xb562b28182b952b6b175b265b184b2a38193b5738273b792ba329740b7a8b39852b6b26598a3b2a3b573ba81b781874192a0a940b398b198917498a390a3b793b193819397838471a9409140b398917498a397a387a392a390a3a9839873a273a341a94087a35273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_24_gram1527_run0 : Option (Grid 12) := box27686_24_gram1527_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1527_run0_eq : (box27686_24_gram1525_right.bind (run row27686Orientation.signs 32 0xb562b28182b952b6b175b265b184b2a38193b5738273b792ba329740b7a8b39852b6b26598a3b2a3b573ba81b781874192a0a940b398b198917498a390a3b793b193819397838471a9409140b398917498a397a387a392a390a3a9839873a273a341a94087a35273a07375a1a471a051a341)) = box27686_24_gram1527_run0 := by decide +kernel

private def box27686_24_gram1527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1527_run0.bind (run row27686Orientation.signs 25 0xb562b28182b952b6b175b265b184b2a38193b5738273b792ba329740b7a8b39852b6b26598a3b2a3b573ba81b781874192a0))).map Grid.toRows)
private def box27686_24_gram1527_run32 : Option (Grid 12) := box27686_24_gram1527_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1527_run32_eq : (box27686_24_gram1527_run0.bind (run row27686Orientation.signs 25 0xb562b28182b952b6b175b265b184b2a38193b5738273b792ba329740b7a8b39852b6b26598a3b2a3b573ba81b781874192a0)) = box27686_24_gram1527_run32 := by decide +kernel

private theorem box27686_24_gram1527_run : box27686_24_gram1525_right.bind (run row27686Orientation.signs 57 0xb562b28182b952b6b175b265b184b2a38193b5738273b792ba329740b7a8b39852b6b26598a3b2a3b573ba81b781874192a0a940b398b198917498a390a3b793b193819397838471a9409140b398917498a397a387a392a390a3a9839873a273a341a94087a35273a07375a1a471a051a341) = box27686_24_gram1527_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xb562b28182b952b6b175b265b184b2a38193b5738273b792ba329740b7a8b39852b6b26598a3b2a3b573ba81b781874192a0a940b398b198917498a390a3b793b193819397838471a9409140b398917498a397a387a392a390a3a9839873a273a341a94087a35273a07375a1a471a051a341 box27686_24_gram1527_run0_eq (box27686_24_gram1527_run32_eq)

def box27686_24_gram1527 : Tree 12 := .close 57 0xb562b28182b952b6b175b265b184b2a38193b5738273b792ba329740b7a8b39852b6b26598a3b2a3b573ba81b781874192a0a940b398b198917498a390a3b793b193819397838471a9409140b398917498a397a387a392a390a3a9839873a273a341a94087a35273a07375a1a471a051a341
private theorem box27686_24_gram1527_checked : box27686_24_gram1527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1525_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1527_run (by decide +kernel)

def box27686_24_gram1525 : Tree 12 := .split 20 0x8493984084a78793849380739871974087a32173a3415041403132709143a471a371437197317031 1 10 (128860601135484) box27686_24_gram1526 box27686_24_gram1527
private theorem box27686_24_gram1525_checked : box27686_24_gram1525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1524_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1525_run box27686_24_gram1525_left_eq box27686_24_gram1525_right_eq box27686_24_gram1526_checked box27686_24_gram1527_checked

private def box27686_24_gram1528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1524_right.bind (run row27686Orientation.signs 7 0x9740973140319143a37143717031))).map Grid.toRows)
private def box27686_24_gram1528_run0 : Option (Grid 12) := box27686_24_gram1528_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1528_run0_eq : (box27686_24_gram1524_right.bind (run row27686Orientation.signs 7 0x9740973140319143a37143717031)) = box27686_24_gram1528_run0 := by decide +kernel

private theorem box27686_24_gram1528_run : box27686_24_gram1524_right.bind (run row27686Orientation.signs 7 0x9740973140319143a37143717031) = box27686_24_gram1528_run0 :=
  box27686_24_gram1528_run0_eq

private def box27686_24_gram1528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1528_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram1528_left : Option (Grid 12) := box27686_24_gram1528_leftRows.map Grid.ofRows
private theorem box27686_24_gram1528_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1528_run0 0 0 1 10 (128860601135484) false = box27686_24_gram1528_left := by decide +kernel

private def box27686_24_gram1528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1528_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram1528_right : Option (Grid 12) := box27686_24_gram1528_rightRows.map Grid.ofRows
private theorem box27686_24_gram1528_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1528_run0 0 0 1 10 (128860601135484) true = box27686_24_gram1528_right := by decide +kernel

private def box27686_24_gram1529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1528_left.bind (run row27686Orientation.signs 32 0xb562b532b28182b9b3a8b2a8b19852b6b175b265b18491749783b5738273b792ba3287a1b7a8b2a8b2658193b5738273b792ba328741b26591749783b573b79287a1b26592a38193b573b78197409140b398b198b79498a390a3b193874192a0a940b398917498a390a39783a2735273217387a184713270a94090a38193a073a051705150415031a940914098a38493a9839873a073987154715371a341a94087a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram1529_run0 : Option (Grid 12) := box27686_24_gram1529_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1529_run0_eq : (box27686_24_gram1528_left.bind (run row27686Orientation.signs 32 0xb562b532b28182b9b3a8b2a8b19852b6b175b265b18491749783b5738273b792ba3287a1b7a8b2a8b2658193b5738273b792ba328741b26591749783b573b79287a1b26592a38193b573b78197409140b398b198b79498a390a3b193874192a0a940b398917498a390a39783a2735273217387a184713270a94090a38193a073a051705150415031a940914098a38493a9839873a073987154715371a341a94087a3a07387a175a1a471a371)) = box27686_24_gram1529_run0 := by decide +kernel

private def box27686_24_gram1529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1529_run0.bind (run row27686Orientation.signs 32 0xb562b532b28182b9b3a8b2a8b19852b6b175b265b18491749783b5738273b792ba3287a1b7a8b2a8b2658193b5738273b792ba328741b26591749783b573b79287a1b26592a38193b573b78197409140b398b198b79498a390a3b193874192a0a940b398917498a390a39783))).map Grid.toRows)
private def box27686_24_gram1529_run32 : Option (Grid 12) := box27686_24_gram1529_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1529_run32_eq : (box27686_24_gram1529_run0.bind (run row27686Orientation.signs 32 0xb562b532b28182b9b3a8b2a8b19852b6b175b265b18491749783b5738273b792ba3287a1b7a8b2a8b2658193b5738273b792ba328741b26591749783b573b79287a1b26592a38193b573b78197409140b398b198b79498a390a3b193874192a0a940b398917498a390a39783)) = box27686_24_gram1529_run32 := by decide +kernel

private def box27686_24_gram1529_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1529_run32.bind (run row27686Orientation.signs 22 0xb562b532b28182b9b3a8b2a8b19852b6b175b265b18491749783b5738273b792ba3287a1b7a8b2a8b2658193))).map Grid.toRows)
private def box27686_24_gram1529_run64 : Option (Grid 12) := box27686_24_gram1529_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1529_run64_eq : (box27686_24_gram1529_run32.bind (run row27686Orientation.signs 22 0xb562b532b28182b9b3a8b2a8b19852b6b175b265b18491749783b5738273b792ba3287a1b7a8b2a8b2658193)) = box27686_24_gram1529_run64 := by decide +kernel

private theorem box27686_24_gram1529_run : box27686_24_gram1528_left.bind (run row27686Orientation.signs 86 0xb562b532b28182b9b3a8b2a8b19852b6b175b265b18491749783b5738273b792ba3287a1b7a8b2a8b2658193b5738273b792ba328741b26591749783b573b79287a1b26592a38193b573b78197409140b398b198b79498a390a3b193874192a0a940b398917498a390a39783a2735273217387a184713270a94090a38193a073a051705150415031a940914098a38493a9839873a073987154715371a341a94087a3a07387a175a1a471a371) = box27686_24_gram1529_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0xb562b532b28182b9b3a8b2a8b19852b6b175b265b18491749783b5738273b792ba3287a1b7a8b2a8b2658193b5738273b792ba328741b26591749783b573b79287a1b26592a38193b573b78197409140b398b198b79498a390a3b193874192a0a940b398917498a390a39783a2735273217387a184713270a94090a38193a073a051705150415031a940914098a38493a9839873a073987154715371a341a94087a3a07387a175a1a471a371 box27686_24_gram1529_run0_eq (run_from_eq row27686Orientation.signs 32 22 0xb562b532b28182b9b3a8b2a8b19852b6b175b265b18491749783b5738273b792ba3287a1b7a8b2a8b2658193b5738273b792ba328741b26591749783b573b79287a1b26592a38193b573b78197409140b398b198b79498a390a3b193874192a0a940b398917498a390a39783 box27686_24_gram1529_run32_eq (box27686_24_gram1529_run64_eq))

def box27686_24_gram1529 : Tree 12 := .close 86 0xb562b532b28182b9b3a8b2a8b19852b6b175b265b18491749783b5738273b792ba3287a1b7a8b2a8b2658193b5738273b792ba328741b26591749783b573b79287a1b26592a38193b573b78197409140b398b198b79498a390a3b193874192a0a940b398917498a390a39783a2735273217387a184713270a94090a38193a073a051705150415031a940914098a38493a9839873a073987154715371a341a94087a3a07387a175a1a471a371
private theorem box27686_24_gram1529_checked : box27686_24_gram1529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1528_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1529_run (by decide +kernel)

private def box27686_24_gram1530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1528_right.bind (run row27686Orientation.signs 13 0xa9409840a07380738471a34184a7a67587a387a175a1a471a341))).map Grid.toRows)
private def box27686_24_gram1530_run0 : Option (Grid 12) := box27686_24_gram1530_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1530_run0_eq : (box27686_24_gram1528_right.bind (run row27686Orientation.signs 13 0xa9409840a07380738471a34184a7a67587a387a175a1a471a341)) = box27686_24_gram1530_run0 := by decide +kernel

private theorem box27686_24_gram1530_run : box27686_24_gram1528_right.bind (run row27686Orientation.signs 13 0xa9409840a07380738471a34184a7a67587a387a175a1a471a341) = box27686_24_gram1530_run0 :=
  box27686_24_gram1530_run0_eq

private def box27686_24_gram1530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1530_run0 0 0 3 7 (36994971406360) false).map Grid.toRows)
private def box27686_24_gram1530_left : Option (Grid 12) := box27686_24_gram1530_leftRows.map Grid.ofRows
private theorem box27686_24_gram1530_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1530_run0 0 0 3 7 (36994971406360) false = box27686_24_gram1530_left := by decide +kernel

private def box27686_24_gram1530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1530_run0 0 0 3 7 (36994971406360) true).map Grid.toRows)
private def box27686_24_gram1530_right : Option (Grid 12) := box27686_24_gram1530_rightRows.map Grid.ofRows
private theorem box27686_24_gram1530_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1530_run0 0 0 3 7 (36994971406360) true = box27686_24_gram1530_right := by decide +kernel

private def box27686_24_gram1531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1530_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a5819397839873827396718741a62186219740914061a587a381939873a27382732173a65376926352a341403192a03270a9409740914097a387a392a390a38493a9839873a2735273a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1531_run0 : Option (Grid 12) := box27686_24_gram1531_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1531_run0_eq : (box27686_24_gram1530_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a5819397839873827396718741a62186219740914061a587a381939873a27382732173a65376926352a341403192a03270a9409740914097a387a392a390a38493a9839873a2735273a07391436372a3715371437170313270)) = box27686_24_gram1531_run0 := by decide +kernel

private def box27686_24_gram1531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1531_run0.bind (run row27686Orientation.signs 19 0x98b696718621762186b996b861a5819397839873827396718741a62186219740914061a587a3))).map Grid.toRows)
private def box27686_24_gram1531_run32 : Option (Grid 12) := box27686_24_gram1531_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1531_run32_eq : (box27686_24_gram1531_run0.bind (run row27686Orientation.signs 19 0x98b696718621762186b996b861a5819397839873827396718741a62186219740914061a587a3)) = box27686_24_gram1531_run32 := by decide +kernel

private theorem box27686_24_gram1531_run : box27686_24_gram1530_left.bind (run row27686Orientation.signs 51 0x98b696718621762186b996b861a5819397839873827396718741a62186219740914061a587a381939873a27382732173a65376926352a341403192a03270a9409740914097a387a392a390a38493a9839873a2735273a07391436372a3715371437170313270) = box27686_24_gram1531_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b696718621762186b996b861a5819397839873827396718741a62186219740914061a587a381939873a27382732173a65376926352a341403192a03270a9409740914097a387a392a390a38493a9839873a2735273a07391436372a3715371437170313270 box27686_24_gram1531_run0_eq (box27686_24_gram1531_run32_eq)

def box27686_24_gram1531 : Tree 12 := .close 51 0x98b696718621762186b996b861a5819397839873827396718741a62186219740914061a587a381939873a27382732173a65376926352a341403192a03270a9409740914097a387a392a390a38493a9839873a2735273a07391436372a3715371437170313270
private theorem box27686_24_gram1531_checked : box27686_24_gram1531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1530_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1531_run (by decide +kernel)

private def box27686_24_gram1532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1530_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b896a561a596a38193987396719571a6218621a9409740914061a5a273827381732173a65376926352403192a0327097a387a392a390a3a983a2735273a07391436372a37163715371437170313270))).map Grid.toRows)
private def box27686_24_gram1532_run0 : Option (Grid 12) := box27686_24_gram1532_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1532_run0_eq : (box27686_24_gram1530_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b896a561a596a38193987396719571a6218621a9409740914061a5a273827381732173a65376926352403192a0327097a387a392a390a3a983a2735273a07391436372a37163715371437170313270)) = box27686_24_gram1532_run0 := by decide +kernel

private def box27686_24_gram1532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1532_run0.bind (run row27686Orientation.signs 13 0x98b696718621762186b996b896a561a596a38193987396719571))).map Grid.toRows)
private def box27686_24_gram1532_run32 : Option (Grid 12) := box27686_24_gram1532_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1532_run32_eq : (box27686_24_gram1532_run0.bind (run row27686Orientation.signs 13 0x98b696718621762186b996b896a561a596a38193987396719571)) = box27686_24_gram1532_run32 := by decide +kernel

private theorem box27686_24_gram1532_run : box27686_24_gram1530_right.bind (run row27686Orientation.signs 45 0x98b696718621762186b996b896a561a596a38193987396719571a6218621a9409740914061a5a273827381732173a65376926352403192a0327097a387a392a390a3a983a2735273a07391436372a37163715371437170313270) = box27686_24_gram1532_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b696718621762186b996b896a561a596a38193987396719571a6218621a9409740914061a5a273827381732173a65376926352403192a0327097a387a392a390a3a983a2735273a07391436372a37163715371437170313270 box27686_24_gram1532_run0_eq (box27686_24_gram1532_run32_eq)

def box27686_24_gram1532 : Tree 12 := .close 45 0x98b696718621762186b996b896a561a596a38193987396719571a6218621a9409740914061a5a273827381732173a65376926352403192a0327097a387a392a390a3a983a2735273a07391436372a37163715371437170313270
private theorem box27686_24_gram1532_checked : box27686_24_gram1532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1530_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1532_run (by decide +kernel)

def box27686_24_gram1530 : Tree 12 := .split 13 0xa9409840a07380738471a34184a7a67587a387a175a1a471a341 3 7 (36994971406360) box27686_24_gram1531 box27686_24_gram1532
private theorem box27686_24_gram1530_checked : box27686_24_gram1530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1528_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1530_run box27686_24_gram1530_left_eq box27686_24_gram1530_right_eq box27686_24_gram1531_checked box27686_24_gram1532_checked

def box27686_24_gram1528 : Tree 12 := .split 7 0x9740973140319143a37143717031 1 10 (128860601135484) box27686_24_gram1529 box27686_24_gram1530
private theorem box27686_24_gram1528_checked : box27686_24_gram1528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1524_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1528_run box27686_24_gram1528_left_eq box27686_24_gram1528_right_eq box27686_24_gram1529_checked box27686_24_gram1530_checked

def box27686_24_gram1524 : Tree 12 := .split 2 0x91434371 1 7 (-83406183512807) box27686_24_gram1525 box27686_24_gram1528
private theorem box27686_24_gram1524_checked : box27686_24_gram1524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1512_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1524_run box27686_24_gram1524_left_eq box27686_24_gram1524_right_eq box27686_24_gram1525_checked box27686_24_gram1528_checked

def box27686_24_gram1512 : Tree 12 := .split 1 0xa941 3 7 (31084252076401) box27686_24_gram1513 box27686_24_gram1524
theorem box27686_24_gram1512_checked : box27686_24_gram1512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1511_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1512_run box27686_24_gram1512_left_eq box27686_24_gram1512_right_eq box27686_24_gram1513_checked box27686_24_gram1524_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
