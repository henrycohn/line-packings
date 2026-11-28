module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram692_right.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_25_gram712_run0 : Option (Grid 12) := box27686_25_gram712_run0Rows.map Grid.ofRows
private theorem box27686_25_gram712_run0_eq : (box27686_25_gram692_right.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_25_gram712_run0 := by decide +kernel

private theorem box27686_25_gram712_run : box27686_25_gram692_right.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_25_gram712_run0 :=
  box27686_25_gram712_run0_eq

private def box27686_25_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram712_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram712_left : Option (Grid 12) := box27686_25_gram712_leftRows.map Grid.ofRows
private theorem box27686_25_gram712_left_eq : splitChild? row27686Orientation.signs box27686_25_gram712_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram712_left := by decide +kernel

private def box27686_25_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram712_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram712_right : Option (Grid 12) := box27686_25_gram712_rightRows.map Grid.ofRows
private theorem box27686_25_gram712_right_eq : splitChild? row27686Orientation.signs box27686_25_gram712_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram712_right := by decide +kernel

private def box27686_25_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram712_left.bind (run row27686Orientation.signs 19 0x879398408493907380739840974084a787a38493a3414031981080739143a471437197417031))).map Grid.toRows)
private def box27686_25_gram713_run0 : Option (Grid 12) := box27686_25_gram713_run0Rows.map Grid.ofRows
private theorem box27686_25_gram713_run0_eq : (box27686_25_gram712_left.bind (run row27686Orientation.signs 19 0x879398408493907380739840974084a787a38493a3414031981080739143a471437197417031)) = box27686_25_gram713_run0 := by decide +kernel

private theorem box27686_25_gram713_run : box27686_25_gram712_left.bind (run row27686Orientation.signs 19 0x879398408493907380739840974084a787a38493a3414031981080739143a471437197417031) = box27686_25_gram713_run0 :=
  box27686_25_gram713_run0_eq

private def box27686_25_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram713_run0 0 0 1 10 (151801487603032) false).map Grid.toRows)
private def box27686_25_gram713_left : Option (Grid 12) := box27686_25_gram713_leftRows.map Grid.ofRows
private theorem box27686_25_gram713_left_eq : splitChild? row27686Orientation.signs box27686_25_gram713_run0 0 0 1 10 (151801487603032) false = box27686_25_gram713_left := by decide +kernel

private def box27686_25_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram713_run0 0 0 1 10 (151801487603032) true).map Grid.toRows)
private def box27686_25_gram713_right : Option (Grid 12) := box27686_25_gram713_rightRows.map Grid.ofRows
private theorem box27686_25_gram713_right_eq : splitChild? row27686Orientation.signs box27686_25_gram713_run0 0 0 1 10 (151801487603032) true = box27686_25_gram713_right := by decide +kernel

private def box27686_25_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram713_left.bind (run row27686Orientation.signs 13 0xa051974097a387a3a98350735371a341a940a983a07375a1a471))).map Grid.toRows)
private def box27686_25_gram714_run0 : Option (Grid 12) := box27686_25_gram714_run0Rows.map Grid.ofRows
private theorem box27686_25_gram714_run0_eq : (box27686_25_gram713_left.bind (run row27686Orientation.signs 13 0xa051974097a387a3a98350735371a341a940a983a07375a1a471)) = box27686_25_gram714_run0 := by decide +kernel

private theorem box27686_25_gram714_run : box27686_25_gram713_left.bind (run row27686Orientation.signs 13 0xa051974097a387a3a98350735371a341a940a983a07375a1a471) = box27686_25_gram714_run0 :=
  box27686_25_gram714_run0_eq

private def box27686_25_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram714_run0 0 0 3 7 (13781092813378) false).map Grid.toRows)
private def box27686_25_gram714_left : Option (Grid 12) := box27686_25_gram714_leftRows.map Grid.ofRows
private theorem box27686_25_gram714_left_eq : splitChild? row27686Orientation.signs box27686_25_gram714_run0 0 0 3 7 (13781092813378) false = box27686_25_gram714_left := by decide +kernel

private def box27686_25_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram714_run0 0 0 3 7 (13781092813378) true).map Grid.toRows)
private def box27686_25_gram714_right : Option (Grid 12) := box27686_25_gram714_rightRows.map Grid.ofRows
private theorem box27686_25_gram714_right_eq : splitChild? row27686Orientation.signs box27686_25_gram714_run0 0 0 3 7 (13781092813378) true = box27686_25_gram714_right := by decide +kernel

private def box27686_25_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram714_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b5627532b3a9a9b8b7a852b6b265b2a38793b573ba81b781a940b3a9b398b198b79497a3b193a9839873a2735273917381739073a34140313270a94097409140b39887a387939873a073907343717031))).map Grid.toRows)
private def box27686_25_gram715_run0 : Option (Grid 12) := box27686_25_gram715_run0Rows.map Grid.ofRows
private theorem box27686_25_gram715_run0_eq : (box27686_25_gram714_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b5627532b3a9a9b8b7a852b6b265b2a38793b573ba81b781a940b3a9b398b198b79497a3b193a9839873a2735273917381739073a34140313270a94097409140b39887a387939873a073907343717031)) = box27686_25_gram715_run0 := by decide +kernel

private def box27686_25_gram715_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram715_run0.bind (run row27686Orientation.signs 12 0xb265b573b273b753b5627532b3a9a9b8b7a852b6b265b2a3))).map Grid.toRows)
private def box27686_25_gram715_run32 : Option (Grid 12) := box27686_25_gram715_run32Rows.map Grid.ofRows
private theorem box27686_25_gram715_run32_eq : (box27686_25_gram715_run0.bind (run row27686Orientation.signs 12 0xb265b573b273b753b5627532b3a9a9b8b7a852b6b265b2a3)) = box27686_25_gram715_run32 := by decide +kernel

private theorem box27686_25_gram715_run : box27686_25_gram714_left.bind (run row27686Orientation.signs 44 0xb265b573b273b753b5627532b3a9a9b8b7a852b6b265b2a38793b573ba81b781a940b3a9b398b198b79497a3b193a9839873a2735273917381739073a34140313270a94097409140b39887a387939873a073907343717031) = box27686_25_gram715_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb265b573b273b753b5627532b3a9a9b8b7a852b6b265b2a38793b573ba81b781a940b3a9b398b198b79497a3b193a9839873a2735273917381739073a34140313270a94097409140b39887a387939873a073907343717031 box27686_25_gram715_run0_eq (box27686_25_gram715_run32_eq)

def box27686_25_gram715 : Tree 12 := .close 44 0xb265b573b273b753b5627532b3a9a9b8b7a852b6b265b2a38793b573ba81b781a940b3a9b398b198b79497a3b193a9839873a2735273917381739073a34140313270a94097409140b39887a387939873a073907343717031
private theorem box27686_25_gram715_checked : box27686_25_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram714_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram715_run (by decide +kernel)

private def box27686_25_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram714_right.bind (run row27686Orientation.signs 23 0xa152a25152b6b2a3ba83b573a273b3a9b79497a3a983b7832173a3413270a940b39887939873a073907343717031))).map Grid.toRows)
private def box27686_25_gram716_run0 : Option (Grid 12) := box27686_25_gram716_run0Rows.map Grid.ofRows
private theorem box27686_25_gram716_run0_eq : (box27686_25_gram714_right.bind (run row27686Orientation.signs 23 0xa152a25152b6b2a3ba83b573a273b3a9b79497a3a983b7832173a3413270a940b39887939873a073907343717031)) = box27686_25_gram716_run0 := by decide +kernel

private theorem box27686_25_gram716_run : box27686_25_gram714_right.bind (run row27686Orientation.signs 23 0xa152a25152b6b2a3ba83b573a273b3a9b79497a3a983b7832173a3413270a940b39887939873a073907343717031) = box27686_25_gram716_run0 :=
  box27686_25_gram716_run0_eq

def box27686_25_gram716 : Tree 12 := .close 23 0xa152a25152b6b2a3ba83b573a273b3a9b79497a3a983b7832173a3413270a940b39887939873a073907343717031
private theorem box27686_25_gram716_checked : box27686_25_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram714_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram716_run (by decide +kernel)

def box27686_25_gram714 : Tree 12 := .split 13 0xa051974097a387a3a98350735371a341a940a983a07375a1a471 3 7 (13781092813378) box27686_25_gram715 box27686_25_gram716
private theorem box27686_25_gram714_checked : box27686_25_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram713_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram714_run box27686_25_gram714_left_eq box27686_25_gram714_right_eq box27686_25_gram715_checked box27686_25_gram716_checked

private def box27686_25_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram713_right.bind (run row27686Orientation.signs 6 0xa05187a3a341507375a1a471))).map Grid.toRows)
private def box27686_25_gram717_run0 : Option (Grid 12) := box27686_25_gram717_run0Rows.map Grid.ofRows
private theorem box27686_25_gram717_run0_eq : (box27686_25_gram713_right.bind (run row27686Orientation.signs 6 0xa05187a3a341507375a1a471)) = box27686_25_gram717_run0 := by decide +kernel

private theorem box27686_25_gram717_run : box27686_25_gram713_right.bind (run row27686Orientation.signs 6 0xa05187a3a341507375a1a471) = box27686_25_gram717_run0 :=
  box27686_25_gram717_run0_eq

private def box27686_25_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram717_run0 0 0 3 7 (13781092813378) false).map Grid.toRows)
private def box27686_25_gram717_left : Option (Grid 12) := box27686_25_gram717_leftRows.map Grid.ofRows
private theorem box27686_25_gram717_left_eq : splitChild? row27686Orientation.signs box27686_25_gram717_run0 0 0 3 7 (13781092813378) false = box27686_25_gram717_left := by decide +kernel

private def box27686_25_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram717_run0 0 0 3 7 (13781092813378) true).map Grid.toRows)
private def box27686_25_gram717_right : Option (Grid 12) := box27686_25_gram717_rightRows.map Grid.ofRows
private theorem box27686_25_gram717_right_eq : splitChild? row27686Orientation.signs box27686_25_gram717_run0 0 0 3 7 (13781092813378) true = box27686_25_gram717_right := by decide +kernel

private def box27686_25_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram717_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b57382735273ba81b781a940b7a8b398b1988793b193ba839873a27391738173a073327097409140b39887a38793987390737031))).map Grid.toRows)
private def box27686_25_gram718_run0 : Option (Grid 12) := box27686_25_gram718_run0Rows.map Grid.ofRows
private theorem box27686_25_gram718_run0_eq : (box27686_25_gram717_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b57382735273ba81b781a940b7a8b398b1988793b193ba839873a27391738173a073327097409140b39887a38793987390737031)) = box27686_25_gram718_run0 := by decide +kernel

private def box27686_25_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram718_run0.bind (run row27686Orientation.signs 7 0xb265b573b273b753b562b732b3a9))).map Grid.toRows)
private def box27686_25_gram718_run32 : Option (Grid 12) := box27686_25_gram718_run32Rows.map Grid.ofRows
private theorem box27686_25_gram718_run32_eq : (box27686_25_gram718_run0.bind (run row27686Orientation.signs 7 0xb265b573b273b753b562b732b3a9)) = box27686_25_gram718_run32 := by decide +kernel

private theorem box27686_25_gram718_run : box27686_25_gram717_left.bind (run row27686Orientation.signs 39 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b57382735273ba81b781a940b7a8b398b1988793b193ba839873a27391738173a073327097409140b39887a38793987390737031) = box27686_25_gram718_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b57382735273ba81b781a940b7a8b398b1988793b193ba839873a27391738173a073327097409140b39887a38793987390737031 box27686_25_gram718_run0_eq (box27686_25_gram718_run32_eq)

def box27686_25_gram718 : Tree 12 := .close 39 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b57382735273ba81b781a940b7a8b398b1988793b193ba839873a27391738173a073327097409140b39887a38793987390737031
private theorem box27686_25_gram718_checked : box27686_25_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram717_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram718_run (by decide +kernel)

private def box27686_25_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram717_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b1988793b1938193ba8398735273917332a097409140b39887a39873a2739073a341403132709740a073537143717031))).map Grid.toRows)
private def box27686_25_gram719_run0 : Option (Grid 12) := box27686_25_gram719_run0Rows.map Grid.ofRows
private theorem box27686_25_gram719_run0_eq : (box27686_25_gram717_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b1988793b1938193ba8398735273917332a097409140b39887a39873a2739073a341403132709740a073537143717031)) = box27686_25_gram719_run0 := by decide +kernel

private def box27686_25_gram719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram719_run0.bind (run row27686Orientation.signs 8 0xb753b562b732b3a9a9b8b2a852b6b265))).map Grid.toRows)
private def box27686_25_gram719_run32 : Option (Grid 12) := box27686_25_gram719_run32Rows.map Grid.ofRows
private theorem box27686_25_gram719_run32_eq : (box27686_25_gram719_run0.bind (run row27686Orientation.signs 8 0xb753b562b732b3a9a9b8b2a852b6b265)) = box27686_25_gram719_run32 := by decide +kernel

private theorem box27686_25_gram719_run : box27686_25_gram717_right.bind (run row27686Orientation.signs 40 0xb753b562b732b3a9a9b8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b1988793b1938193ba8398735273917332a097409140b39887a39873a2739073a341403132709740a073537143717031) = box27686_25_gram719_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb753b562b732b3a9a9b8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b1988793b1938193ba8398735273917332a097409140b39887a39873a2739073a341403132709740a073537143717031 box27686_25_gram719_run0_eq (box27686_25_gram719_run32_eq)

def box27686_25_gram719 : Tree 12 := .close 40 0xb753b562b732b3a9a9b8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b1988793b1938193ba8398735273917332a097409140b39887a39873a2739073a341403132709740a073537143717031
private theorem box27686_25_gram719_checked : box27686_25_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram717_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram719_run (by decide +kernel)

def box27686_25_gram717 : Tree 12 := .split 6 0xa05187a3a341507375a1a471 3 7 (13781092813378) box27686_25_gram718 box27686_25_gram719
private theorem box27686_25_gram717_checked : box27686_25_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram713_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram717_run box27686_25_gram717_left_eq box27686_25_gram717_right_eq box27686_25_gram718_checked box27686_25_gram719_checked

def box27686_25_gram713 : Tree 12 := .split 19 0x879398408493907380739840974084a787a38493a3414031981080739143a471437197417031 1 10 (151801487603032) box27686_25_gram714 box27686_25_gram717
private theorem box27686_25_gram713_checked : box27686_25_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram712_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram713_run box27686_25_gram713_left_eq box27686_25_gram713_right_eq box27686_25_gram714_checked box27686_25_gram717_checked

private def box27686_25_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram712_right.bind (run row27686Orientation.signs 14 0x984084938471981084a787a3a3419731403180739143a47143717031))).map Grid.toRows)
private def box27686_25_gram720_run0 : Option (Grid 12) := box27686_25_gram720_run0Rows.map Grid.ofRows
private theorem box27686_25_gram720_run0_eq : (box27686_25_gram712_right.bind (run row27686Orientation.signs 14 0x984084938471981084a787a3a3419731403180739143a47143717031)) = box27686_25_gram720_run0 := by decide +kernel

private theorem box27686_25_gram720_run : box27686_25_gram712_right.bind (run row27686Orientation.signs 14 0x984084938471981084a787a3a3419731403180739143a47143717031) = box27686_25_gram720_run0 :=
  box27686_25_gram720_run0_eq

private def box27686_25_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram720_run0 0 0 1 10 (151801487603032) false).map Grid.toRows)
private def box27686_25_gram720_left : Option (Grid 12) := box27686_25_gram720_leftRows.map Grid.ofRows
private theorem box27686_25_gram720_left_eq : splitChild? row27686Orientation.signs box27686_25_gram720_run0 0 0 1 10 (151801487603032) false = box27686_25_gram720_left := by decide +kernel

private def box27686_25_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram720_run0 0 0 1 10 (151801487603032) true).map Grid.toRows)
private def box27686_25_gram720_right : Option (Grid 12) := box27686_25_gram720_rightRows.map Grid.ofRows
private theorem box27686_25_gram720_right_eq : splitChild? row27686Orientation.signs box27686_25_gram720_run0 0 0 1 10 (151801487603032) true = box27686_25_gram720_right := by decide +kernel

private def box27686_25_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram720_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_25_gram721_run0 : Option (Grid 12) := box27686_25_gram721_run0Rows.map Grid.ofRows
private theorem box27686_25_gram721_run0_eq : (box27686_25_gram720_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_25_gram721_run0 := by decide +kernel

private theorem box27686_25_gram721_run : box27686_25_gram720_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_25_gram721_run0 :=
  box27686_25_gram721_run0_eq

private def box27686_25_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram721_run0 0 0 3 7 (13781092813378) false).map Grid.toRows)
private def box27686_25_gram721_left : Option (Grid 12) := box27686_25_gram721_leftRows.map Grid.ofRows
private theorem box27686_25_gram721_left_eq : splitChild? row27686Orientation.signs box27686_25_gram721_run0 0 0 3 7 (13781092813378) false = box27686_25_gram721_left := by decide +kernel

private def box27686_25_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram721_run0 0 0 3 7 (13781092813378) true).map Grid.toRows)
private def box27686_25_gram721_right : Option (Grid 12) := box27686_25_gram721_rightRows.map Grid.ofRows
private theorem box27686_25_gram721_right_eq : splitChild? row27686Orientation.signs box27686_25_gram721_run0 0 0 3 7 (13781092813378) true = box27686_25_gram721_right := by decide +kernel

private def box27686_25_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram721_left.bind (run row27686Orientation.signs 16 0xb783b3989873a940974087a38793a07390736372a34140313270974043717031))).map Grid.toRows)
private def box27686_25_gram722_run0 : Option (Grid 12) := box27686_25_gram722_run0Rows.map Grid.ofRows
private theorem box27686_25_gram722_run0_eq : (box27686_25_gram721_left.bind (run row27686Orientation.signs 16 0xb783b3989873a940974087a38793a07390736372a34140313270974043717031)) = box27686_25_gram722_run0 := by decide +kernel

private theorem box27686_25_gram722_run : box27686_25_gram721_left.bind (run row27686Orientation.signs 16 0xb783b3989873a940974087a38793a07390736372a34140313270974043717031) = box27686_25_gram722_run0 :=
  box27686_25_gram722_run0_eq

private def box27686_25_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram722_run0 0 0 1 7 (-100851307866963) false).map Grid.toRows)
private def box27686_25_gram722_left : Option (Grid 12) := box27686_25_gram722_leftRows.map Grid.ofRows
private theorem box27686_25_gram722_left_eq : splitChild? row27686Orientation.signs box27686_25_gram722_run0 0 0 1 7 (-100851307866963) false = box27686_25_gram722_left := by decide +kernel

private def box27686_25_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram722_run0 0 0 1 7 (-100851307866963) true).map Grid.toRows)
private def box27686_25_gram722_right : Option (Grid 12) := box27686_25_gram722_rightRows.map Grid.ofRows
private theorem box27686_25_gram722_right_eq : splitChild? row27686Orientation.signs box27686_25_gram722_run0 0 0 1 7 (-100851307866963) true = box27686_25_gram722_right := by decide +kernel

private def box27686_25_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram722_left.bind (run row27686Orientation.signs 32 0xb783b753b3a2ba32b732b532b261b3a9b398b19861a5b2659873b573a273527381732173a653635253718741a3413270a9409740b794b18497a387a390a38493b193a9835273a073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram723_run0 : Option (Grid 12) := box27686_25_gram723_run0Rows.map Grid.ofRows
private theorem box27686_25_gram723_run0_eq : (box27686_25_gram722_left.bind (run row27686Orientation.signs 32 0xb783b753b3a2ba32b732b532b261b3a9b398b19861a5b2659873b573a273527381732173a653635253718741a3413270a9409740b794b18497a387a390a38493b193a9835273a073914375a1a471a371537143717031)) = box27686_25_gram723_run0 := by decide +kernel

private def box27686_25_gram723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram723_run0.bind (run row27686Orientation.signs 11 0xb783b753b3a2ba32b732b532b261b3a9b398b19861a5))).map Grid.toRows)
private def box27686_25_gram723_run32 : Option (Grid 12) := box27686_25_gram723_run32Rows.map Grid.ofRows
private theorem box27686_25_gram723_run32_eq : (box27686_25_gram723_run0.bind (run row27686Orientation.signs 11 0xb783b753b3a2ba32b732b532b261b3a9b398b19861a5)) = box27686_25_gram723_run32 := by decide +kernel

private theorem box27686_25_gram723_run : box27686_25_gram722_left.bind (run row27686Orientation.signs 43 0xb783b753b3a2ba32b732b532b261b3a9b398b19861a5b2659873b573a273527381732173a653635253718741a3413270a9409740b794b18497a387a390a38493b193a9835273a073914375a1a471a371537143717031) = box27686_25_gram723_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb783b753b3a2ba32b732b532b261b3a9b398b19861a5b2659873b573a273527381732173a653635253718741a3413270a9409740b794b18497a387a390a38493b193a9835273a073914375a1a471a371537143717031 box27686_25_gram723_run0_eq (box27686_25_gram723_run32_eq)

def box27686_25_gram723 : Tree 12 := .close 43 0xb783b753b3a2ba32b732b532b261b3a9b398b19861a5b2659873b573a273527381732173a653635253718741a3413270a9409740b794b18497a387a390a38493b193a9835273a073914375a1a471a371537143717031
private theorem box27686_25_gram723_checked : box27686_25_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram722_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram723_run (by decide +kernel)

private def box27686_25_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram722_right.bind (run row27686Orientation.signs 30 0x529696a59571a621a9409740914061a592a390a3a983a27352732173a073a65363525371a341403192a032705273914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram724_run0 : Option (Grid 12) := box27686_25_gram724_run0Rows.map Grid.ofRows
private theorem box27686_25_gram724_run0_eq : (box27686_25_gram722_right.bind (run row27686Orientation.signs 30 0x529696a59571a621a9409740914061a592a390a3a983a27352732173a073a65363525371a341403192a032705273914375a1a471a371537143717031)) = box27686_25_gram724_run0 := by decide +kernel

private theorem box27686_25_gram724_run : box27686_25_gram722_right.bind (run row27686Orientation.signs 30 0x529696a59571a621a9409740914061a592a390a3a983a27352732173a073a65363525371a341403192a032705273914375a1a471a371537143717031) = box27686_25_gram724_run0 :=
  box27686_25_gram724_run0_eq

def box27686_25_gram724 : Tree 12 := .close 30 0x529696a59571a621a9409740914061a592a390a3a983a27352732173a073a65363525371a341403192a032705273914375a1a471a371537143717031
private theorem box27686_25_gram724_checked : box27686_25_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram722_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram724_run (by decide +kernel)

def box27686_25_gram722 : Tree 12 := .split 16 0xb783b3989873a940974087a38793a07390736372a34140313270974043717031 1 7 (-100851307866963) box27686_25_gram723 box27686_25_gram724
private theorem box27686_25_gram722_checked : box27686_25_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram721_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram722_run box27686_25_gram722_left_eq box27686_25_gram722_right_eq box27686_25_gram723_checked box27686_25_gram724_checked

private def box27686_25_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram721_right.bind (run row27686Orientation.signs 16 0xb783a940b3988793987387939740a07390736372a34140313270974043717031))).map Grid.toRows)
private def box27686_25_gram725_run0 : Option (Grid 12) := box27686_25_gram725_run0Rows.map Grid.ofRows
private theorem box27686_25_gram725_run0_eq : (box27686_25_gram721_right.bind (run row27686Orientation.signs 16 0xb783a940b3988793987387939740a07390736372a34140313270974043717031)) = box27686_25_gram725_run0 := by decide +kernel

private theorem box27686_25_gram725_run : box27686_25_gram721_right.bind (run row27686Orientation.signs 16 0xb783a940b3988793987387939740a07390736372a34140313270974043717031) = box27686_25_gram725_run0 :=
  box27686_25_gram725_run0_eq

private def box27686_25_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram725_run0 0 0 1 7 (-100851307866963) false).map Grid.toRows)
private def box27686_25_gram725_left : Option (Grid 12) := box27686_25_gram725_leftRows.map Grid.ofRows
private theorem box27686_25_gram725_left_eq : splitChild? row27686Orientation.signs box27686_25_gram725_run0 0 0 1 7 (-100851307866963) false = box27686_25_gram725_left := by decide +kernel

private def box27686_25_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram725_run0 0 0 1 7 (-100851307866963) true).map Grid.toRows)
private def box27686_25_gram725_right : Option (Grid 12) := box27686_25_gram725_rightRows.map Grid.ofRows
private theorem box27686_25_gram725_right_eq : splitChild? row27686Orientation.signs box27686_25_gram725_run0 0 0 1 7 (-100851307866963) true = box27686_25_gram725_right := by decide +kernel

private def box27686_25_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram725_left.bind (run row27686Orientation.signs 32 0xb873b753b3a2ba82b382a382ba32b732b532b2618261b74086b9b3a9b0a9b198b09861a5b265b18487a38793a983b08398739673b573a273827352738173217390738073a65376929672635253718741a3418041403192a032a03270a940974084a7b79497a387a392a390a38493b193a983a27352738173a0737653914375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram726_run0 : Option (Grid 12) := box27686_25_gram726_run0Rows.map Grid.ofRows
private theorem box27686_25_gram726_run0_eq : (box27686_25_gram725_left.bind (run row27686Orientation.signs 32 0xb873b753b3a2ba82b382a382ba32b732b532b2618261b74086b9b3a9b0a9b198b09861a5b265b18487a38793a983b08398739673b573a273827352738173217390738073a65376929672635253718741a3418041403192a032a03270a940974084a7b79497a387a392a390a38493b193a983a27352738173a0737653914375a1a471a3716371537143717031)) = box27686_25_gram726_run0 := by decide +kernel

private def box27686_25_gram726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram726_run0.bind (run row27686Orientation.signs 32 0xb873b753b3a2ba82b382a382ba32b732b532b2618261b74086b9b3a9b0a9b198b09861a5b265b18487a38793a983b08398739673b573a273827352738173217390738073a653769296726352))).map Grid.toRows)
private def box27686_25_gram726_run32 : Option (Grid 12) := box27686_25_gram726_run32Rows.map Grid.ofRows
private theorem box27686_25_gram726_run32_eq : (box27686_25_gram726_run0.bind (run row27686Orientation.signs 32 0xb873b753b3a2ba82b382a382ba32b732b532b2618261b74086b9b3a9b0a9b198b09861a5b265b18487a38793a983b08398739673b573a273827352738173217390738073a653769296726352)) = box27686_25_gram726_run32 := by decide +kernel

private def box27686_25_gram726_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram726_run32.bind (run row27686Orientation.signs 6 0xb873b753b3a2ba82b382a382))).map Grid.toRows)
private def box27686_25_gram726_run64 : Option (Grid 12) := box27686_25_gram726_run64Rows.map Grid.ofRows
private theorem box27686_25_gram726_run64_eq : (box27686_25_gram726_run32.bind (run row27686Orientation.signs 6 0xb873b753b3a2ba82b382a382)) = box27686_25_gram726_run64 := by decide +kernel

private theorem box27686_25_gram726_run : box27686_25_gram725_left.bind (run row27686Orientation.signs 70 0xb873b753b3a2ba82b382a382ba32b732b532b2618261b74086b9b3a9b0a9b198b09861a5b265b18487a38793a983b08398739673b573a273827352738173217390738073a65376929672635253718741a3418041403192a032a03270a940974084a7b79497a387a392a390a38493b193a983a27352738173a0737653914375a1a471a3716371537143717031) = box27686_25_gram726_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xb873b753b3a2ba82b382a382ba32b732b532b2618261b74086b9b3a9b0a9b198b09861a5b265b18487a38793a983b08398739673b573a273827352738173217390738073a65376929672635253718741a3418041403192a032a03270a940974084a7b79497a387a392a390a38493b193a983a27352738173a0737653914375a1a471a3716371537143717031 box27686_25_gram726_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xb873b753b3a2ba82b382a382ba32b732b532b2618261b74086b9b3a9b0a9b198b09861a5b265b18487a38793a983b08398739673b573a273827352738173217390738073a653769296726352 box27686_25_gram726_run32_eq (box27686_25_gram726_run64_eq))

def box27686_25_gram726 : Tree 12 := .close 70 0xb873b753b3a2ba82b382a382ba32b732b532b2618261b74086b9b3a9b0a9b198b09861a5b265b18487a38793a983b08398739673b573a273827352738173217390738073a65376929672635253718741a3418041403192a032a03270a940974084a7b79497a387a392a390a38493b193a983a27352738173a0737653914375a1a471a3716371537143717031
private theorem box27686_25_gram726_checked : box27686_25_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram725_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram726_run (by decide +kernel)

private def box27686_25_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram725_right.bind (run row27686Orientation.signs 30 0x529696a59571a62192a0a9409740914061a592a390a3a983a27352732173a073a65363525371a341403132705273914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram727_run0 : Option (Grid 12) := box27686_25_gram727_run0Rows.map Grid.ofRows
private theorem box27686_25_gram727_run0_eq : (box27686_25_gram725_right.bind (run row27686Orientation.signs 30 0x529696a59571a62192a0a9409740914061a592a390a3a983a27352732173a073a65363525371a341403132705273914375a1a471a371537143717031)) = box27686_25_gram727_run0 := by decide +kernel

private theorem box27686_25_gram727_run : box27686_25_gram725_right.bind (run row27686Orientation.signs 30 0x529696a59571a62192a0a9409740914061a592a390a3a983a27352732173a073a65363525371a341403132705273914375a1a471a371537143717031) = box27686_25_gram727_run0 :=
  box27686_25_gram727_run0_eq

def box27686_25_gram727 : Tree 12 := .close 30 0x529696a59571a62192a0a9409740914061a592a390a3a983a27352732173a073a65363525371a341403132705273914375a1a471a371537143717031
private theorem box27686_25_gram727_checked : box27686_25_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram725_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram727_run (by decide +kernel)

def box27686_25_gram725 : Tree 12 := .split 16 0xb783a940b3988793987387939740a07390736372a34140313270974043717031 1 7 (-100851307866963) box27686_25_gram726 box27686_25_gram727
private theorem box27686_25_gram725_checked : box27686_25_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram721_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram725_run box27686_25_gram725_left_eq box27686_25_gram725_right_eq box27686_25_gram726_checked box27686_25_gram727_checked

def box27686_25_gram721 : Tree 12 := .split 2 0x75a1a471 3 7 (13781092813378) box27686_25_gram722 box27686_25_gram725
private theorem box27686_25_gram721_checked : box27686_25_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram720_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram721_run box27686_25_gram721_left_eq box27686_25_gram721_right_eq box27686_25_gram722_checked box27686_25_gram725_checked

private def box27686_25_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram720_right.bind (run row27686Orientation.signs 5 0xa940a073a34175a1a471))).map Grid.toRows)
private def box27686_25_gram728_run0 : Option (Grid 12) := box27686_25_gram728_run0Rows.map Grid.ofRows
private theorem box27686_25_gram728_run0_eq : (box27686_25_gram720_right.bind (run row27686Orientation.signs 5 0xa940a073a34175a1a471)) = box27686_25_gram728_run0 := by decide +kernel

private theorem box27686_25_gram728_run : box27686_25_gram720_right.bind (run row27686Orientation.signs 5 0xa940a073a34175a1a471) = box27686_25_gram728_run0 :=
  box27686_25_gram728_run0_eq

private def box27686_25_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram728_run0 0 0 3 7 (13781092813378) false).map Grid.toRows)
private def box27686_25_gram728_left : Option (Grid 12) := box27686_25_gram728_leftRows.map Grid.ofRows
private theorem box27686_25_gram728_left_eq : splitChild? row27686Orientation.signs box27686_25_gram728_run0 0 0 3 7 (13781092813378) false = box27686_25_gram728_left := by decide +kernel

private def box27686_25_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram728_run0 0 0 3 7 (13781092813378) true).map Grid.toRows)
private def box27686_25_gram728_right : Option (Grid 12) := box27686_25_gram728_rightRows.map Grid.ofRows
private theorem box27686_25_gram728_right_eq : splitChild? row27686Orientation.signs box27686_25_gram728_run0 0 0 3 7 (13781092813378) true = box27686_25_gram728_right := by decide +kernel

private def box27686_25_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram728_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b732b7a8b2a8b375b265ba938793b5738273ba92b792a940b7a8b398b375b2659873b573ba92b792ba3292a0b26592a390a3b57352735371a9409740b7a8b39890a38793ba83b7839873a9409740b39887a375a390a387939873a273a0735371a34140313270a940974087a375a390a3a073537143717031))).map Grid.toRows)
private def box27686_25_gram729_run0 : Option (Grid 12) := box27686_25_gram729_run0Rows.map Grid.ofRows
private theorem box27686_25_gram729_run0_eq : (box27686_25_gram728_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b732b7a8b2a8b375b265ba938793b5738273ba92b792a940b7a8b398b375b2659873b573ba92b792ba3292a0b26592a390a3b57352735371a9409740b7a8b39890a38793ba83b7839873a9409740b39887a375a390a387939873a273a0735371a34140313270a940974087a375a390a3a073537143717031)) = box27686_25_gram729_run0 := by decide +kernel

private def box27686_25_gram729_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram729_run0.bind (run row27686Orientation.signs 31 0x52b6b573b562b732b7a8b2a8b375b265ba938793b5738273ba92b792a940b7a8b398b375b2659873b573ba92b792ba3292a0b26592a390a3b57352735371))).map Grid.toRows)
private def box27686_25_gram729_run32 : Option (Grid 12) := box27686_25_gram729_run32Rows.map Grid.ofRows
private theorem box27686_25_gram729_run32_eq : (box27686_25_gram729_run0.bind (run row27686Orientation.signs 31 0x52b6b573b562b732b7a8b2a8b375b265ba938793b5738273ba92b792a940b7a8b398b375b2659873b573ba92b792ba3292a0b26592a390a3b57352735371)) = box27686_25_gram729_run32 := by decide +kernel

private theorem box27686_25_gram729_run : box27686_25_gram728_left.bind (run row27686Orientation.signs 63 0x52b6b573b562b732b7a8b2a8b375b265ba938793b5738273ba92b792a940b7a8b398b375b2659873b573ba92b792ba3292a0b26592a390a3b57352735371a9409740b7a8b39890a38793ba83b7839873a9409740b39887a375a390a387939873a273a0735371a34140313270a940974087a375a390a3a073537143717031) = box27686_25_gram729_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x52b6b573b562b732b7a8b2a8b375b265ba938793b5738273ba92b792a940b7a8b398b375b2659873b573ba92b792ba3292a0b26592a390a3b57352735371a9409740b7a8b39890a38793ba83b7839873a9409740b39887a375a390a387939873a273a0735371a34140313270a940974087a375a390a3a073537143717031 box27686_25_gram729_run0_eq (box27686_25_gram729_run32_eq)

def box27686_25_gram729 : Tree 12 := .close 63 0x52b6b573b562b732b7a8b2a8b375b265ba938793b5738273ba92b792a940b7a8b398b375b2659873b573ba92b792ba3292a0b26592a390a3b57352735371a9409740b7a8b39890a38793ba83b7839873a9409740b39887a375a390a387939873a273a0735371a34140313270a940974087a375a390a3a073537143717031
private theorem box27686_25_gram729_checked : box27686_25_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram728_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram729_run (by decide +kernel)

private def box27686_25_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram728_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b265ba93b375b5738273b792b7a8b265b573ba92b79292a0a9409740b26592a3b573b7a8ba83b783b39890a3879398735273a940974087a375a390a3a273a073a34140313270537143717031))).map Grid.toRows)
private def box27686_25_gram730_run0 : Option (Grid 12) := box27686_25_gram730_run0Rows.map Grid.ofRows
private theorem box27686_25_gram730_run0_eq : (box27686_25_gram728_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8b265ba93b375b5738273b792b7a8b265b573ba92b79292a0a9409740b26592a3b573b7a8ba83b783b39890a3879398735273a940974087a375a390a3a273a073a34140313270537143717031)) = box27686_25_gram730_run0 := by decide +kernel

private def box27686_25_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram730_run0.bind (run row27686Orientation.signs 11 0x52b6b573b732b7a8b2a8b265ba93b375b5738273b792))).map Grid.toRows)
private def box27686_25_gram730_run32 : Option (Grid 12) := box27686_25_gram730_run32Rows.map Grid.ofRows
private theorem box27686_25_gram730_run32_eq : (box27686_25_gram730_run0.bind (run row27686Orientation.signs 11 0x52b6b573b732b7a8b2a8b265ba93b375b5738273b792)) = box27686_25_gram730_run32 := by decide +kernel

private theorem box27686_25_gram730_run : box27686_25_gram728_right.bind (run row27686Orientation.signs 43 0x52b6b573b732b7a8b2a8b265ba93b375b5738273b792b7a8b265b573ba92b79292a0a9409740b26592a3b573b7a8ba83b783b39890a3879398735273a940974087a375a390a3a273a073a34140313270537143717031) = box27686_25_gram730_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x52b6b573b732b7a8b2a8b265ba93b375b5738273b792b7a8b265b573ba92b79292a0a9409740b26592a3b573b7a8ba83b783b39890a3879398735273a940974087a375a390a3a273a073a34140313270537143717031 box27686_25_gram730_run0_eq (box27686_25_gram730_run32_eq)

def box27686_25_gram730 : Tree 12 := .close 43 0x52b6b573b732b7a8b2a8b265ba93b375b5738273b792b7a8b265b573ba92b79292a0a9409740b26592a3b573b7a8ba83b783b39890a3879398735273a940974087a375a390a3a273a073a34140313270537143717031
private theorem box27686_25_gram730_checked : box27686_25_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram728_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram730_run (by decide +kernel)

def box27686_25_gram728 : Tree 12 := .split 5 0xa940a073a34175a1a471 3 7 (13781092813378) box27686_25_gram729 box27686_25_gram730
private theorem box27686_25_gram728_checked : box27686_25_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram720_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram728_run box27686_25_gram728_left_eq box27686_25_gram728_right_eq box27686_25_gram729_checked box27686_25_gram730_checked

def box27686_25_gram720 : Tree 12 := .split 14 0x984084938471981084a787a3a3419731403180739143a47143717031 1 10 (151801487603032) box27686_25_gram721 box27686_25_gram728
private theorem box27686_25_gram720_checked : box27686_25_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram712_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram720_run box27686_25_gram720_left_eq box27686_25_gram720_right_eq box27686_25_gram721_checked box27686_25_gram728_checked

def box27686_25_gram712 : Tree 12 := .split 2 0x87a3a341 1 7 (-106521794291262) box27686_25_gram713 box27686_25_gram720
theorem box27686_25_gram712_checked : box27686_25_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram692_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram712_run box27686_25_gram712_left_eq box27686_25_gram712_right_eq box27686_25_gram713_checked box27686_25_gram720_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
