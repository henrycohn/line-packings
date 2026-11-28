module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram922_right.bind (run row27686Orientation.signs 6 0x87a3a3419230917343713270))).map Grid.toRows)
private def box27686_31_gram944_run0 : Option (Grid 12) := box27686_31_gram944_run0Rows.map Grid.ofRows
private theorem box27686_31_gram944_run0_eq : (box27686_31_gram922_right.bind (run row27686Orientation.signs 6 0x87a3a3419230917343713270)) = box27686_31_gram944_run0 := by decide +kernel

private theorem box27686_31_gram944_run : box27686_31_gram922_right.bind (run row27686Orientation.signs 6 0x87a3a3419230917343713270) = box27686_31_gram944_run0 :=
  box27686_31_gram944_run0_eq

private def box27686_31_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram944_run0 0 0 1 7 (-108857933793625) false).map Grid.toRows)
private def box27686_31_gram944_left : Option (Grid 12) := box27686_31_gram944_leftRows.map Grid.ofRows
private theorem box27686_31_gram944_left_eq : splitChild? row27686Orientation.signs box27686_31_gram944_run0 0 0 1 7 (-108857933793625) false = box27686_31_gram944_left := by decide +kernel

private def box27686_31_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram944_run0 0 0 1 7 (-108857933793625) true).map Grid.toRows)
private def box27686_31_gram944_right : Option (Grid 12) := box27686_31_gram944_rightRows.map Grid.ofRows
private theorem box27686_31_gram944_right_eq : splitChild? row27686Orientation.signs box27686_31_gram944_run0 0 0 1 7 (-108857933793625) true = box27686_31_gram944_right := by decide +kernel

private def box27686_31_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram944_left.bind (run row27686Orientation.signs 14 0x974098408073847184a787a38493a34140315073a471437197417031))).map Grid.toRows)
private def box27686_31_gram945_run0 : Option (Grid 12) := box27686_31_gram945_run0Rows.map Grid.ofRows
private theorem box27686_31_gram945_run0_eq : (box27686_31_gram944_left.bind (run row27686Orientation.signs 14 0x974098408073847184a787a38493a34140315073a471437197417031)) = box27686_31_gram945_run0 := by decide +kernel

private theorem box27686_31_gram945_run : box27686_31_gram944_left.bind (run row27686Orientation.signs 14 0x974098408073847184a787a38493a34140315073a471437197417031) = box27686_31_gram945_run0 :=
  box27686_31_gram945_run0_eq

private def box27686_31_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram945_run0 0 0 1 10 (152168384766561) false).map Grid.toRows)
private def box27686_31_gram945_left : Option (Grid 12) := box27686_31_gram945_leftRows.map Grid.ofRows
private theorem box27686_31_gram945_left_eq : splitChild? row27686Orientation.signs box27686_31_gram945_run0 0 0 1 10 (152168384766561) false = box27686_31_gram945_left := by decide +kernel

private def box27686_31_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram945_run0 0 0 1 10 (152168384766561) true).map Grid.toRows)
private def box27686_31_gram945_right : Option (Grid 12) := box27686_31_gram945_rightRows.map Grid.ofRows
private theorem box27686_31_gram945_right_eq : splitChild? row27686Orientation.signs box27686_31_gram945_run0 0 0 1 10 (152168384766561) true = box27686_31_gram945_right := by decide +kernel

private def box27686_31_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram945_left.bind (run row27686Orientation.signs 5 0x537175a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram946_run0 : Option (Grid 12) := box27686_31_gram946_run0Rows.map Grid.ofRows
private theorem box27686_31_gram946_run0_eq : (box27686_31_gram945_left.bind (run row27686Orientation.signs 5 0x537175a1a471a051a341)) = box27686_31_gram946_run0 := by decide +kernel

private theorem box27686_31_gram946_run : box27686_31_gram945_left.bind (run row27686Orientation.signs 5 0x537175a1a471a051a341) = box27686_31_gram946_run0 :=
  box27686_31_gram946_run0_eq

private def box27686_31_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram946_run0 0 0 3 7 (16378429726693) false).map Grid.toRows)
private def box27686_31_gram946_left : Option (Grid 12) := box27686_31_gram946_leftRows.map Grid.ofRows
private theorem box27686_31_gram946_left_eq : splitChild? row27686Orientation.signs box27686_31_gram946_run0 0 0 3 7 (16378429726693) false = box27686_31_gram946_left := by decide +kernel

private def box27686_31_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram946_run0 0 0 3 7 (16378429726693) true).map Grid.toRows)
private def box27686_31_gram946_right : Option (Grid 12) := box27686_31_gram946_rightRows.map Grid.ofRows
private theorem box27686_31_gram946_right_eq : splitChild? row27686Orientation.signs box27686_31_gram946_run0 0 0 3 7 (16378429726693) true = box27686_31_gram946_right := by decide +kernel

private def box27686_31_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram946_left.bind (run row27686Orientation.signs 32 0xb7535372b562b7327532b3a9a9b852b6b265ba73b573b273b732b7a852b6b2658793b573b273b3a9a9b8b7a8ba81b781a9409740b1988793b1938193987352739173907332a097409140b39887a39873a0739073a34140313270974087a3879343717031))).map Grid.toRows)
private def box27686_31_gram947_run0 : Option (Grid 12) := box27686_31_gram947_run0Rows.map Grid.ofRows
private theorem box27686_31_gram947_run0_eq : (box27686_31_gram946_left.bind (run row27686Orientation.signs 32 0xb7535372b562b7327532b3a9a9b852b6b265ba73b573b273b732b7a852b6b2658793b573b273b3a9a9b8b7a8ba81b781a9409740b1988793b1938193987352739173907332a097409140b39887a39873a0739073a34140313270974087a3879343717031)) = box27686_31_gram947_run0 := by decide +kernel

private def box27686_31_gram947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram947_run0.bind (run row27686Orientation.signs 18 0xb7535372b562b7327532b3a9a9b852b6b265ba73b573b273b732b7a852b6b2658793b573))).map Grid.toRows)
private def box27686_31_gram947_run32 : Option (Grid 12) := box27686_31_gram947_run32Rows.map Grid.ofRows
private theorem box27686_31_gram947_run32_eq : (box27686_31_gram947_run0.bind (run row27686Orientation.signs 18 0xb7535372b562b7327532b3a9a9b852b6b265ba73b573b273b732b7a852b6b2658793b573)) = box27686_31_gram947_run32 := by decide +kernel

private theorem box27686_31_gram947_run : box27686_31_gram946_left.bind (run row27686Orientation.signs 50 0xb7535372b562b7327532b3a9a9b852b6b265ba73b573b273b732b7a852b6b2658793b573b273b3a9a9b8b7a8ba81b781a9409740b1988793b1938193987352739173907332a097409140b39887a39873a0739073a34140313270974087a3879343717031) = box27686_31_gram947_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xb7535372b562b7327532b3a9a9b852b6b265ba73b573b273b732b7a852b6b2658793b573b273b3a9a9b8b7a8ba81b781a9409740b1988793b1938193987352739173907332a097409140b39887a39873a0739073a34140313270974087a3879343717031 box27686_31_gram947_run0_eq (box27686_31_gram947_run32_eq)

def box27686_31_gram947 : Tree 12 := .close 50 0xb7535372b562b7327532b3a9a9b852b6b265ba73b573b273b732b7a852b6b2658793b573b273b3a9a9b8b7a8ba81b781a9409740b1988793b1938193987352739173907332a097409140b39887a39873a0739073a34140313270974087a3879343717031
private theorem box27686_31_gram947_checked : box27686_31_gram947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram946_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram947_run (by decide +kernel)

private def box27686_31_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram946_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b732b3a9b265b7a3b573ba81a940b3a9b7a8b198b1938193ba83b783917321739073a9409740b3a9b3988793a9839873a2735273a0739073a34140313270a940974087a38793a073907343717031))).map Grid.toRows)
private def box27686_31_gram948_run0 : Option (Grid 12) := box27686_31_gram948_run0Rows.map Grid.ofRows
private theorem box27686_31_gram948_run0_eq : (box27686_31_gram946_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b732b3a9b265b7a3b573ba81a940b3a9b7a8b198b1938193ba83b783917321739073a9409740b3a9b3988793a9839873a2735273a0739073a34140313270a940974087a38793a073907343717031)) = box27686_31_gram948_run0 := by decide +kernel

private def box27686_31_gram948_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram948_run0.bind (run row27686Orientation.signs 13 0xa152a25152b6b265b573b273b732b3a9b265b7a3b573ba81a940))).map Grid.toRows)
private def box27686_31_gram948_run32 : Option (Grid 12) := box27686_31_gram948_run32Rows.map Grid.ofRows
private theorem box27686_31_gram948_run32_eq : (box27686_31_gram948_run0.bind (run row27686Orientation.signs 13 0xa152a25152b6b265b573b273b732b3a9b265b7a3b573ba81a940)) = box27686_31_gram948_run32 := by decide +kernel

private theorem box27686_31_gram948_run : box27686_31_gram946_right.bind (run row27686Orientation.signs 45 0xa152a25152b6b265b573b273b732b3a9b265b7a3b573ba81a940b3a9b7a8b198b1938193ba83b783917321739073a9409740b3a9b3988793a9839873a2735273a0739073a34140313270a940974087a38793a073907343717031) = box27686_31_gram948_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa152a25152b6b265b573b273b732b3a9b265b7a3b573ba81a940b3a9b7a8b198b1938193ba83b783917321739073a9409740b3a9b3988793a9839873a2735273a0739073a34140313270a940974087a38793a073907343717031 box27686_31_gram948_run0_eq (box27686_31_gram948_run32_eq)

def box27686_31_gram948 : Tree 12 := .close 45 0xa152a25152b6b265b573b273b732b3a9b265b7a3b573ba81a940b3a9b7a8b198b1938193ba83b783917321739073a9409740b3a9b3988793a9839873a2735273a0739073a34140313270a940974087a38793a073907343717031
private theorem box27686_31_gram948_checked : box27686_31_gram948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram946_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram948_run (by decide +kernel)

def box27686_31_gram946 : Tree 12 := .split 5 0x537175a1a471a051a341 3 7 (16378429726693) box27686_31_gram947 box27686_31_gram948
private theorem box27686_31_gram946_checked : box27686_31_gram946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram945_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram946_run box27686_31_gram946_left_eq box27686_31_gram946_right_eq box27686_31_gram947_checked box27686_31_gram948_checked

private def box27686_31_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram945_right.bind (run row27686Orientation.signs 5 0xb3a887a3a34175a1a471))).map Grid.toRows)
private def box27686_31_gram949_run0 : Option (Grid 12) := box27686_31_gram949_run0Rows.map Grid.ofRows
private theorem box27686_31_gram949_run0_eq : (box27686_31_gram945_right.bind (run row27686Orientation.signs 5 0xb3a887a3a34175a1a471)) = box27686_31_gram949_run0 := by decide +kernel

private theorem box27686_31_gram949_run : box27686_31_gram945_right.bind (run row27686Orientation.signs 5 0xb3a887a3a34175a1a471) = box27686_31_gram949_run0 :=
  box27686_31_gram949_run0_eq

private def box27686_31_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram949_run0 0 0 3 7 (16378429726693) false).map Grid.toRows)
private def box27686_31_gram949_left : Option (Grid 12) := box27686_31_gram949_leftRows.map Grid.ofRows
private theorem box27686_31_gram949_left_eq : splitChild? row27686Orientation.signs box27686_31_gram949_run0 0 0 3 7 (16378429726693) false = box27686_31_gram949_left := by decide +kernel

private def box27686_31_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram949_run0 0 0 3 7 (16378429726693) true).map Grid.toRows)
private def box27686_31_gram949_right : Option (Grid 12) := box27686_31_gram949_rightRows.map Grid.ofRows
private theorem box27686_31_gram949_right_eq : splitChild? row27686Orientation.signs box27686_31_gram949_run0 0 0 3 7 (16378429726693) true = box27686_31_gram949_right := by decide +kernel

private def box27686_31_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram949_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b397b265b573b7819740b7a8b398ba81b1988793b1938193987352739173403132a0327097409140b39887a39873a073907343717031))).map Grid.toRows)
private def box27686_31_gram950_run0 : Option (Grid 12) := box27686_31_gram950_run0Rows.map Grid.ofRows
private theorem box27686_31_gram950_run0_eq : (box27686_31_gram949_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b397b265b573b7819740b7a8b398ba81b1988793b1938193987352739173403132a0327097409140b39887a39873a073907343717031)) = box27686_31_gram950_run0 := by decide +kernel

private theorem box27686_31_gram950_run : box27686_31_gram949_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b397b265b573b7819740b7a8b398ba81b1988793b1938193987352739173403132a0327097409140b39887a39873a073907343717031) = box27686_31_gram950_run0 :=
  box27686_31_gram950_run0_eq

def box27686_31_gram950 : Tree 12 := .close 32 0x52b6b265b573b273b732b397b265b573b7819740b7a8b398ba81b1988793b1938193987352739173403132a0327097409140b39887a39873a073907343717031
private theorem box27686_31_gram950_checked : box27686_31_gram950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram949_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram950_run (by decide +kernel)

private def box27686_31_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram949_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7325371b7a8b397b265b5735273ba81b781b7a8b398b19875a38793819398739173ba819740b198b1938193987391735371a341403132709740b39898739073437132717031))).map Grid.toRows)
private def box27686_31_gram951_run0 : Option (Grid 12) := box27686_31_gram951_run0Rows.map Grid.ofRows
private theorem box27686_31_gram951_run0_eq : (box27686_31_gram949_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7325371b7a8b397b265b5735273ba81b781b7a8b398b19875a38793819398739173ba819740b198b1938193987391735371a341403132709740b39898739073437132717031)) = box27686_31_gram951_run0 := by decide +kernel

private def box27686_31_gram951_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram951_run0.bind (run row27686Orientation.signs 8 0x52b6b265b573b2735273b7325371b7a8))).map Grid.toRows)
private def box27686_31_gram951_run32 : Option (Grid 12) := box27686_31_gram951_run32Rows.map Grid.ofRows
private theorem box27686_31_gram951_run32_eq : (box27686_31_gram951_run0.bind (run row27686Orientation.signs 8 0x52b6b265b573b2735273b7325371b7a8)) = box27686_31_gram951_run32 := by decide +kernel

private theorem box27686_31_gram951_run : box27686_31_gram949_right.bind (run row27686Orientation.signs 40 0x52b6b265b573b2735273b7325371b7a8b397b265b5735273ba81b781b7a8b398b19875a38793819398739173ba819740b198b1938193987391735371a341403132709740b39898739073437132717031) = box27686_31_gram951_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b265b573b2735273b7325371b7a8b397b265b5735273ba81b781b7a8b398b19875a38793819398739173ba819740b198b1938193987391735371a341403132709740b39898739073437132717031 box27686_31_gram951_run0_eq (box27686_31_gram951_run32_eq)

def box27686_31_gram951 : Tree 12 := .close 40 0x52b6b265b573b2735273b7325371b7a8b397b265b5735273ba81b781b7a8b398b19875a38793819398739173ba819740b198b1938193987391735371a341403132709740b39898739073437132717031
private theorem box27686_31_gram951_checked : box27686_31_gram951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram949_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram951_run (by decide +kernel)

def box27686_31_gram949 : Tree 12 := .split 5 0xb3a887a3a34175a1a471 3 7 (16378429726693) box27686_31_gram950 box27686_31_gram951
private theorem box27686_31_gram949_checked : box27686_31_gram949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram945_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram949_run box27686_31_gram949_left_eq box27686_31_gram949_right_eq box27686_31_gram950_checked box27686_31_gram951_checked

def box27686_31_gram945 : Tree 12 := .split 14 0x974098408073847184a787a38493a34140315073a471437197417031 1 10 (152168384766561) box27686_31_gram946 box27686_31_gram949
private theorem box27686_31_gram945_checked : box27686_31_gram945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram944_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram945_run box27686_31_gram945_left_eq box27686_31_gram945_right_eq box27686_31_gram946_checked box27686_31_gram949_checked

private def box27686_31_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram944_right.bind (run row27686Orientation.signs 15 0x984084938073847184a787a3a3414031981080739143a471437197417031))).map Grid.toRows)
private def box27686_31_gram952_run0 : Option (Grid 12) := box27686_31_gram952_run0Rows.map Grid.ofRows
private theorem box27686_31_gram952_run0_eq : (box27686_31_gram944_right.bind (run row27686Orientation.signs 15 0x984084938073847184a787a3a3414031981080739143a471437197417031)) = box27686_31_gram952_run0 := by decide +kernel

private theorem box27686_31_gram952_run : box27686_31_gram944_right.bind (run row27686Orientation.signs 15 0x984084938073847184a787a3a3414031981080739143a471437197417031) = box27686_31_gram952_run0 :=
  box27686_31_gram952_run0_eq

private def box27686_31_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram952_run0 0 0 1 10 (152168384766561) false).map Grid.toRows)
private def box27686_31_gram952_left : Option (Grid 12) := box27686_31_gram952_leftRows.map Grid.ofRows
private theorem box27686_31_gram952_left_eq : splitChild? row27686Orientation.signs box27686_31_gram952_run0 0 0 1 10 (152168384766561) false = box27686_31_gram952_left := by decide +kernel

private def box27686_31_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram952_run0 0 0 1 10 (152168384766561) true).map Grid.toRows)
private def box27686_31_gram952_right : Option (Grid 12) := box27686_31_gram952_rightRows.map Grid.ofRows
private theorem box27686_31_gram952_right_eq : splitChild? row27686Orientation.signs box27686_31_gram952_run0 0 0 1 10 (152168384766561) true = box27686_31_gram952_right := by decide +kernel

private theorem box27686_31_gram953_run : box27686_31_gram952_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram952_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram952_left

private def box27686_31_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram952_left 0 0 3 7 (16378429726693) false).map Grid.toRows)
private def box27686_31_gram953_left : Option (Grid 12) := box27686_31_gram953_leftRows.map Grid.ofRows
private theorem box27686_31_gram953_left_eq : splitChild? row27686Orientation.signs box27686_31_gram952_left 0 0 3 7 (16378429726693) false = box27686_31_gram953_left := by decide +kernel

private def box27686_31_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram952_left 0 0 3 7 (16378429726693) true).map Grid.toRows)
private def box27686_31_gram953_right : Option (Grid 12) := box27686_31_gram953_rightRows.map Grid.ofRows
private theorem box27686_31_gram953_right_eq : splitChild? row27686Orientation.signs box27686_31_gram952_left 0 0 3 7 (16378429726693) true = box27686_31_gram953_right := by decide +kernel

private def box27686_31_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram953_left.bind (run row27686Orientation.signs 9 0xb7839740b398879398739073974087a3a341))).map Grid.toRows)
private def box27686_31_gram954_run0 : Option (Grid 12) := box27686_31_gram954_run0Rows.map Grid.ofRows
private theorem box27686_31_gram954_run0_eq : (box27686_31_gram953_left.bind (run row27686Orientation.signs 9 0xb7839740b398879398739073974087a3a341)) = box27686_31_gram954_run0 := by decide +kernel

private theorem box27686_31_gram954_run : box27686_31_gram953_left.bind (run row27686Orientation.signs 9 0xb7839740b398879398739073974087a3a341) = box27686_31_gram954_run0 :=
  box27686_31_gram954_run0_eq

private def box27686_31_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram954_run0 0 0 1 7 (-103255660246080) false).map Grid.toRows)
private def box27686_31_gram954_left : Option (Grid 12) := box27686_31_gram954_leftRows.map Grid.ofRows
private theorem box27686_31_gram954_left_eq : splitChild? row27686Orientation.signs box27686_31_gram954_run0 0 0 1 7 (-103255660246080) false = box27686_31_gram954_left := by decide +kernel

private def box27686_31_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram954_run0 0 0 1 7 (-103255660246080) true).map Grid.toRows)
private def box27686_31_gram954_right : Option (Grid 12) := box27686_31_gram954_rightRows.map Grid.ofRows
private theorem box27686_31_gram954_right_eq : splitChild? row27686Orientation.signs box27686_31_gram954_run0 0 0 1 7 (-103255660246080) true = box27686_31_gram954_right := by decide +kernel

private def box27686_31_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram954_left.bind (run row27686Orientation.signs 32 0x21b661a5b175b7a3b2a3b173b3a2ba32b732b261a621b3a9b398b19861a5b265b1848493b19381939873b573a27352739173a653635232a0a94097409140b398b79487a3987352732173a073907363725371a34140313270974087a3907375a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram955_run0 : Option (Grid 12) := box27686_31_gram955_run0Rows.map Grid.ofRows
private theorem box27686_31_gram955_run0_eq : (box27686_31_gram954_left.bind (run row27686Orientation.signs 32 0x21b661a5b175b7a3b2a3b173b3a2ba32b732b261a621b3a9b398b19861a5b265b1848493b19381939873b573a27352739173a653635232a0a94097409140b398b79487a3987352732173a073907363725371a34140313270974087a3907375a1a471a37143717031)) = box27686_31_gram955_run0 := by decide +kernel

private def box27686_31_gram955_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram955_run0.bind (run row27686Orientation.signs 20 0x21b661a5b175b7a3b2a3b173b3a2ba32b732b261a621b3a9b398b19861a5b265b1848493b1938193))).map Grid.toRows)
private def box27686_31_gram955_run32 : Option (Grid 12) := box27686_31_gram955_run32Rows.map Grid.ofRows
private theorem box27686_31_gram955_run32_eq : (box27686_31_gram955_run0.bind (run row27686Orientation.signs 20 0x21b661a5b175b7a3b2a3b173b3a2ba32b732b261a621b3a9b398b19861a5b265b1848493b1938193)) = box27686_31_gram955_run32 := by decide +kernel

private theorem box27686_31_gram955_run : box27686_31_gram954_left.bind (run row27686Orientation.signs 52 0x21b661a5b175b7a3b2a3b173b3a2ba32b732b261a621b3a9b398b19861a5b265b1848493b19381939873b573a27352739173a653635232a0a94097409140b398b79487a3987352732173a073907363725371a34140313270974087a3907375a1a471a37143717031) = box27686_31_gram955_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x21b661a5b175b7a3b2a3b173b3a2ba32b732b261a621b3a9b398b19861a5b265b1848493b19381939873b573a27352739173a653635232a0a94097409140b398b79487a3987352732173a073907363725371a34140313270974087a3907375a1a471a37143717031 box27686_31_gram955_run0_eq (box27686_31_gram955_run32_eq)

def box27686_31_gram955 : Tree 12 := .close 52 0x21b661a5b175b7a3b2a3b173b3a2ba32b732b261a621b3a9b398b19861a5b265b1848493b19381939873b573a27352739173a653635232a0a94097409140b398b79487a3987352732173a073907363725371a34140313270974087a3907375a1a471a37143717031
private theorem box27686_31_gram955_checked : box27686_31_gram955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram954_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram955_run (by decide +kernel)

private def box27686_31_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram954_right.bind (run row27686Orientation.signs 32 0x81b6b1a6ba8661a5a695b175ba65a673b573b173b7639562b162965263527632b781862186b996b8b1986397529661a5b79492a38793b19381939873967396719571a6218621762192a0a94097409140b39861a5819398738273917321739073a653769263529740914087a392a390a3a2735273a07363725371a341403192a032a03270a940a07375a1a471a371637143717031))).map Grid.toRows)
private def box27686_31_gram956_run0 : Option (Grid 12) := box27686_31_gram956_run0Rows.map Grid.ofRows
private theorem box27686_31_gram956_run0_eq : (box27686_31_gram954_right.bind (run row27686Orientation.signs 32 0x81b6b1a6ba8661a5a695b175ba65a673b573b173b7639562b162965263527632b781862186b996b8b1986397529661a5b79492a38793b19381939873967396719571a6218621762192a0a94097409140b39861a5819398738273917321739073a653769263529740914087a392a390a3a2735273a07363725371a341403192a032a03270a940a07375a1a471a371637143717031)) = box27686_31_gram956_run0 := by decide +kernel

private def box27686_31_gram956_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram956_run0.bind (run row27686Orientation.signs 32 0x81b6b1a6ba8661a5a695b175ba65a673b573b173b7639562b162965263527632b781862186b996b8b1986397529661a5b79492a38793b19381939873967396719571a6218621762192a0a94097409140b39861a5))).map Grid.toRows)
private def box27686_31_gram956_run32 : Option (Grid 12) := box27686_31_gram956_run32Rows.map Grid.ofRows
private theorem box27686_31_gram956_run32_eq : (box27686_31_gram956_run0.bind (run row27686Orientation.signs 32 0x81b6b1a6ba8661a5a695b175ba65a673b573b173b7639562b162965263527632b781862186b996b8b1986397529661a5b79492a38793b19381939873967396719571a6218621762192a0a94097409140b39861a5)) = box27686_31_gram956_run32 := by decide +kernel

private def box27686_31_gram956_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram956_run32.bind (run row27686Orientation.signs 10 0x81b6b1a6ba8661a5a695b175ba65a673b573b173))).map Grid.toRows)
private def box27686_31_gram956_run64 : Option (Grid 12) := box27686_31_gram956_run64Rows.map Grid.ofRows
private theorem box27686_31_gram956_run64_eq : (box27686_31_gram956_run32.bind (run row27686Orientation.signs 10 0x81b6b1a6ba8661a5a695b175ba65a673b573b173)) = box27686_31_gram956_run64 := by decide +kernel

private theorem box27686_31_gram956_run : box27686_31_gram954_right.bind (run row27686Orientation.signs 74 0x81b6b1a6ba8661a5a695b175ba65a673b573b173b7639562b162965263527632b781862186b996b8b1986397529661a5b79492a38793b19381939873967396719571a6218621762192a0a94097409140b39861a5819398738273917321739073a653769263529740914087a392a390a3a2735273a07363725371a341403192a032a03270a940a07375a1a471a371637143717031) = box27686_31_gram956_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x81b6b1a6ba8661a5a695b175ba65a673b573b173b7639562b162965263527632b781862186b996b8b1986397529661a5b79492a38793b19381939873967396719571a6218621762192a0a94097409140b39861a5819398738273917321739073a653769263529740914087a392a390a3a2735273a07363725371a341403192a032a03270a940a07375a1a471a371637143717031 box27686_31_gram956_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x81b6b1a6ba8661a5a695b175ba65a673b573b173b7639562b162965263527632b781862186b996b8b1986397529661a5b79492a38793b19381939873967396719571a6218621762192a0a94097409140b39861a5 box27686_31_gram956_run32_eq (box27686_31_gram956_run64_eq))

def box27686_31_gram956 : Tree 12 := .close 74 0x81b6b1a6ba8661a5a695b175ba65a673b573b173b7639562b162965263527632b781862186b996b8b1986397529661a5b79492a38793b19381939873967396719571a6218621762192a0a94097409140b39861a5819398738273917321739073a653769263529740914087a392a390a3a2735273a07363725371a341403192a032a03270a940a07375a1a471a371637143717031
private theorem box27686_31_gram956_checked : box27686_31_gram956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram954_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram956_run (by decide +kernel)

def box27686_31_gram954 : Tree 12 := .split 9 0xb7839740b398879398739073974087a3a341 1 7 (-103255660246080) box27686_31_gram955 box27686_31_gram956
private theorem box27686_31_gram954_checked : box27686_31_gram954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram953_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram954_run box27686_31_gram954_left_eq box27686_31_gram954_right_eq box27686_31_gram955_checked box27686_31_gram956_checked

private def box27686_31_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram953_right.bind (run row27686Orientation.signs 12 0xb7839740b398879398739073974087a3a341403143717031))).map Grid.toRows)
private def box27686_31_gram957_run0 : Option (Grid 12) := box27686_31_gram957_run0Rows.map Grid.ofRows
private theorem box27686_31_gram957_run0_eq : (box27686_31_gram953_right.bind (run row27686Orientation.signs 12 0xb7839740b398879398739073974087a3a341403143717031)) = box27686_31_gram957_run0 := by decide +kernel

private theorem box27686_31_gram957_run : box27686_31_gram953_right.bind (run row27686Orientation.signs 12 0xb7839740b398879398739073974087a3a341403143717031) = box27686_31_gram957_run0 :=
  box27686_31_gram957_run0_eq

private def box27686_31_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram957_run0 0 0 1 7 (-103255660246080) false).map Grid.toRows)
private def box27686_31_gram957_left : Option (Grid 12) := box27686_31_gram957_leftRows.map Grid.ofRows
private theorem box27686_31_gram957_left_eq : splitChild? row27686Orientation.signs box27686_31_gram957_run0 0 0 1 7 (-103255660246080) false = box27686_31_gram957_left := by decide +kernel

private def box27686_31_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram957_run0 0 0 1 7 (-103255660246080) true).map Grid.toRows)
private def box27686_31_gram957_right : Option (Grid 12) := box27686_31_gram957_rightRows.map Grid.ofRows
private theorem box27686_31_gram957_right_eq : splitChild? row27686Orientation.signs box27686_31_gram957_run0 0 0 1 7 (-103255660246080) true = box27686_31_gram957_right := by decide +kernel

private def box27686_31_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram957_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b261b19852b661a5b265b184b2a3b1938193ba839873b5739173a6536352b3a9b398b79497a387a3a9839873a2735273217363725371a3413270a94097408493a073907375a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram958_run0 : Option (Grid 12) := box27686_31_gram958_run0Rows.map Grid.ofRows
private theorem box27686_31_gram958_run0_eq : (box27686_31_gram957_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b261b19852b661a5b265b184b2a3b1938193ba839873b5739173a6536352b3a9b398b79497a387a3a9839873a2735273217363725371a3413270a94097408493a073907375a1a471a37143717031)) = box27686_31_gram958_run0 := by decide +kernel

private def box27686_31_gram958_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram958_run0.bind (run row27686Orientation.signs 11 0xb253b562b352b532b261b19852b661a5b265b184b2a3))).map Grid.toRows)
private def box27686_31_gram958_run32 : Option (Grid 12) := box27686_31_gram958_run32Rows.map Grid.ofRows
private theorem box27686_31_gram958_run32_eq : (box27686_31_gram958_run0.bind (run row27686Orientation.signs 11 0xb253b562b352b532b261b19852b661a5b265b184b2a3)) = box27686_31_gram958_run32 := by decide +kernel

private theorem box27686_31_gram958_run : box27686_31_gram957_left.bind (run row27686Orientation.signs 43 0xb253b562b352b532b261b19852b661a5b265b184b2a3b1938193ba839873b5739173a6536352b3a9b398b79497a387a3a9839873a2735273217363725371a3413270a94097408493a073907375a1a471a37143717031) = box27686_31_gram958_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb253b562b352b532b261b19852b661a5b265b184b2a3b1938193ba839873b5739173a6536352b3a9b398b79497a387a3a9839873a2735273217363725371a3413270a94097408493a073907375a1a471a37143717031 box27686_31_gram958_run0_eq (box27686_31_gram958_run32_eq)

def box27686_31_gram958 : Tree 12 := .close 43 0xb253b562b352b532b261b19852b661a5b265b184b2a3b1938193ba839873b5739173a6536352b3a9b398b79497a387a3a9839873a2735273217363725371a3413270a94097408493a073907375a1a471a37143717031
private theorem box27686_31_gram958_checked : box27686_31_gram958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram957_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram958_run (by decide +kernel)

private def box27686_31_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram957_right.bind (run row27686Orientation.signs 32 0x63b9b3a9a9b896b898b696a5b375b7a3b783b573b3a2ba32b7329571b261a6218621a94086b9b398b19861a5b265b18496a38493b1938193b7839873b57382735273917321739073a6539672635232a0a94097409140b398b79487a392a3a9839873a2735273a073907363725371a341403132a03270a9409740a67587a3a0739073765375a1a471a371637143717031))).map Grid.toRows)
private def box27686_31_gram959_run0 : Option (Grid 12) := box27686_31_gram959_run0Rows.map Grid.ofRows
private theorem box27686_31_gram959_run0_eq : (box27686_31_gram957_right.bind (run row27686Orientation.signs 32 0x63b9b3a9a9b896b898b696a5b375b7a3b783b573b3a2ba32b7329571b261a6218621a94086b9b398b19861a5b265b18496a38493b1938193b7839873b57382735273917321739073a6539672635232a0a94097409140b398b79487a392a3a9839873a2735273a073907363725371a341403132a03270a9409740a67587a3a0739073765375a1a471a371637143717031)) = box27686_31_gram959_run0 := by decide +kernel

private def box27686_31_gram959_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram959_run0.bind (run row27686Orientation.signs 32 0x63b9b3a9a9b896b898b696a5b375b7a3b783b573b3a2ba32b7329571b261a6218621a94086b9b398b19861a5b265b18496a38493b1938193b7839873b57382735273917321739073a6539672635232a0))).map Grid.toRows)
private def box27686_31_gram959_run32 : Option (Grid 12) := box27686_31_gram959_run32Rows.map Grid.ofRows
private theorem box27686_31_gram959_run32_eq : (box27686_31_gram959_run0.bind (run row27686Orientation.signs 32 0x63b9b3a9a9b896b898b696a5b375b7a3b783b573b3a2ba32b7329571b261a6218621a94086b9b398b19861a5b265b18496a38493b1938193b7839873b57382735273917321739073a6539672635232a0)) = box27686_31_gram959_run32 := by decide +kernel

private def box27686_31_gram959_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram959_run32.bind (run row27686Orientation.signs 8 0x63b9b3a9a9b896b898b696a5b375b7a3))).map Grid.toRows)
private def box27686_31_gram959_run64 : Option (Grid 12) := box27686_31_gram959_run64Rows.map Grid.ofRows
private theorem box27686_31_gram959_run64_eq : (box27686_31_gram959_run32.bind (run row27686Orientation.signs 8 0x63b9b3a9a9b896b898b696a5b375b7a3)) = box27686_31_gram959_run64 := by decide +kernel

private theorem box27686_31_gram959_run : box27686_31_gram957_right.bind (run row27686Orientation.signs 72 0x63b9b3a9a9b896b898b696a5b375b7a3b783b573b3a2ba32b7329571b261a6218621a94086b9b398b19861a5b265b18496a38493b1938193b7839873b57382735273917321739073a6539672635232a0a94097409140b398b79487a392a3a9839873a2735273a073907363725371a341403132a03270a9409740a67587a3a0739073765375a1a471a371637143717031) = box27686_31_gram959_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x63b9b3a9a9b896b898b696a5b375b7a3b783b573b3a2ba32b7329571b261a6218621a94086b9b398b19861a5b265b18496a38493b1938193b7839873b57382735273917321739073a6539672635232a0a94097409140b398b79487a392a3a9839873a2735273a073907363725371a341403132a03270a9409740a67587a3a0739073765375a1a471a371637143717031 box27686_31_gram959_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x63b9b3a9a9b896b898b696a5b375b7a3b783b573b3a2ba32b7329571b261a6218621a94086b9b398b19861a5b265b18496a38493b1938193b7839873b57382735273917321739073a6539672635232a0 box27686_31_gram959_run32_eq (box27686_31_gram959_run64_eq))

def box27686_31_gram959 : Tree 12 := .close 72 0x63b9b3a9a9b896b898b696a5b375b7a3b783b573b3a2ba32b7329571b261a6218621a94086b9b398b19861a5b265b18496a38493b1938193b7839873b57382735273917321739073a6539672635232a0a94097409140b398b79487a392a3a9839873a2735273a073907363725371a341403132a03270a9409740a67587a3a0739073765375a1a471a371637143717031
private theorem box27686_31_gram959_checked : box27686_31_gram959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram957_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram959_run (by decide +kernel)

def box27686_31_gram957 : Tree 12 := .split 12 0xb7839740b398879398739073974087a3a341403143717031 1 7 (-103255660246080) box27686_31_gram958 box27686_31_gram959
private theorem box27686_31_gram957_checked : box27686_31_gram957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram953_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram957_run box27686_31_gram957_left_eq box27686_31_gram957_right_eq box27686_31_gram958_checked box27686_31_gram959_checked

def box27686_31_gram953 : Tree 12 := .split 0 0x0 3 7 (16378429726693) box27686_31_gram954 box27686_31_gram957
private theorem box27686_31_gram953_checked : box27686_31_gram953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram952_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram953_run box27686_31_gram953_left_eq box27686_31_gram953_right_eq box27686_31_gram954_checked box27686_31_gram957_checked

private def box27686_31_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram952_right.bind (run row27686Orientation.signs 9 0x50735371a341a940a07375a182a1a471a341))).map Grid.toRows)
private def box27686_31_gram960_run0 : Option (Grid 12) := box27686_31_gram960_run0Rows.map Grid.ofRows
private theorem box27686_31_gram960_run0_eq : (box27686_31_gram952_right.bind (run row27686Orientation.signs 9 0x50735371a341a940a07375a182a1a471a341)) = box27686_31_gram960_run0 := by decide +kernel

private theorem box27686_31_gram960_run : box27686_31_gram952_right.bind (run row27686Orientation.signs 9 0x50735371a341a940a07375a182a1a471a341) = box27686_31_gram960_run0 :=
  box27686_31_gram960_run0_eq

private def box27686_31_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram960_run0 0 0 3 7 (16378429726693) false).map Grid.toRows)
private def box27686_31_gram960_left : Option (Grid 12) := box27686_31_gram960_leftRows.map Grid.ofRows
private theorem box27686_31_gram960_left_eq : splitChild? row27686Orientation.signs box27686_31_gram960_run0 0 0 3 7 (16378429726693) false = box27686_31_gram960_left := by decide +kernel

private def box27686_31_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram960_run0 0 0 3 7 (16378429726693) true).map Grid.toRows)
private def box27686_31_gram960_right : Option (Grid 12) := box27686_31_gram960_rightRows.map Grid.ofRows
private theorem box27686_31_gram960_right_eq : splitChild? row27686Orientation.signs box27686_31_gram960_run0 0 0 3 7 (16378429726693) true = box27686_31_gram960_right := by decide +kernel

private def box27686_31_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram960_left.bind (run row27686Orientation.signs 32 0x3285327585b4b573b562b7327532b49052b6b265b573b073b792b492b562b062605292a0a9409740b7a8b2a8b39852b6b26597a392a390a39873b573b792ba8192a0a9409740a9b8b398b19852b6b26597a392a390a39873b5739173b79292a0a9409740a9b8b7a8b2a8b265b5735273ba81b78153714231b7a8b398b19892a390a3b193ba83b0839873a27382739173217385a18471547132a04270a9409740b3a8b39887a375a381a390a39873a0735371a341423140313270a940974087a375a390a384932173a073437170313270))).map Grid.toRows)
private def box27686_31_gram961_run0 : Option (Grid 12) := box27686_31_gram961_run0Rows.map Grid.ofRows
private theorem box27686_31_gram961_run0_eq : (box27686_31_gram960_left.bind (run row27686Orientation.signs 32 0x3285327585b4b573b562b7327532b49052b6b265b573b073b792b492b562b062605292a0a9409740b7a8b2a8b39852b6b26597a392a390a39873b573b792ba8192a0a9409740a9b8b398b19852b6b26597a392a390a39873b5739173b79292a0a9409740a9b8b7a8b2a8b265b5735273ba81b78153714231b7a8b398b19892a390a3b193ba83b0839873a27382739173217385a18471547132a04270a9409740b3a8b39887a375a381a390a39873a0735371a341423140313270a940974087a375a390a384932173a073437170313270)) = box27686_31_gram961_run0 := by decide +kernel

private def box27686_31_gram961_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram961_run0.bind (run row27686Orientation.signs 32 0x3285327585b4b573b562b7327532b49052b6b265b573b073b792b492b562b062605292a0a9409740b7a8b2a8b39852b6b26597a392a390a39873b573b792ba8192a0a9409740a9b8b398b19852b6b26597a392a390a39873b5739173b79292a0a9409740a9b8b7a8b2a8b265b5735273ba81b78153714231b7a8b398b19892a390a3b193ba83b0839873a27382739173))).map Grid.toRows)
private def box27686_31_gram961_run32 : Option (Grid 12) := box27686_31_gram961_run32Rows.map Grid.ofRows
private theorem box27686_31_gram961_run32_eq : (box27686_31_gram961_run0.bind (run row27686Orientation.signs 32 0x3285327585b4b573b562b7327532b49052b6b265b573b073b792b492b562b062605292a0a9409740b7a8b2a8b39852b6b26597a392a390a39873b573b792ba8192a0a9409740a9b8b398b19852b6b26597a392a390a39873b5739173b79292a0a9409740a9b8b7a8b2a8b265b5735273ba81b78153714231b7a8b398b19892a390a3b193ba83b0839873a27382739173)) = box27686_31_gram961_run32 := by decide +kernel

private def box27686_31_gram961_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram961_run32.bind (run row27686Orientation.signs 32 0x3285327585b4b573b562b7327532b49052b6b265b573b073b792b492b562b062605292a0a9409740b7a8b2a8b39852b6b26597a392a390a39873b573b792ba8192a0a9409740a9b8b398b19852b6b265))).map Grid.toRows)
private def box27686_31_gram961_run64 : Option (Grid 12) := box27686_31_gram961_run64Rows.map Grid.ofRows
private theorem box27686_31_gram961_run64_eq : (box27686_31_gram961_run32.bind (run row27686Orientation.signs 32 0x3285327585b4b573b562b7327532b49052b6b265b573b073b792b492b562b062605292a0a9409740b7a8b2a8b39852b6b26597a392a390a39873b573b792ba8192a0a9409740a9b8b398b19852b6b265)) = box27686_31_gram961_run64 := by decide +kernel

private def box27686_31_gram961_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram961_run64.bind (run row27686Orientation.signs 8 0x3285327585b4b573b562b7327532b490))).map Grid.toRows)
private def box27686_31_gram961_run96 : Option (Grid 12) := box27686_31_gram961_run96Rows.map Grid.ofRows
private theorem box27686_31_gram961_run96_eq : (box27686_31_gram961_run64.bind (run row27686Orientation.signs 8 0x3285327585b4b573b562b7327532b490)) = box27686_31_gram961_run96 := by decide +kernel

private theorem box27686_31_gram961_run : box27686_31_gram960_left.bind (run row27686Orientation.signs 104 0x3285327585b4b573b562b7327532b49052b6b265b573b073b792b492b562b062605292a0a9409740b7a8b2a8b39852b6b26597a392a390a39873b573b792ba8192a0a9409740a9b8b398b19852b6b26597a392a390a39873b5739173b79292a0a9409740a9b8b7a8b2a8b265b5735273ba81b78153714231b7a8b398b19892a390a3b193ba83b0839873a27382739173217385a18471547132a04270a9409740b3a8b39887a375a381a390a39873a0735371a341423140313270a940974087a375a390a384932173a073437170313270) = box27686_31_gram961_run96 :=
  run_from_eq row27686Orientation.signs 32 72 0x3285327585b4b573b562b7327532b49052b6b265b573b073b792b492b562b062605292a0a9409740b7a8b2a8b39852b6b26597a392a390a39873b573b792ba8192a0a9409740a9b8b398b19852b6b26597a392a390a39873b5739173b79292a0a9409740a9b8b7a8b2a8b265b5735273ba81b78153714231b7a8b398b19892a390a3b193ba83b0839873a27382739173217385a18471547132a04270a9409740b3a8b39887a375a381a390a39873a0735371a341423140313270a940974087a375a390a384932173a073437170313270 box27686_31_gram961_run0_eq (run_from_eq row27686Orientation.signs 32 40 0x3285327585b4b573b562b7327532b49052b6b265b573b073b792b492b562b062605292a0a9409740b7a8b2a8b39852b6b26597a392a390a39873b573b792ba8192a0a9409740a9b8b398b19852b6b26597a392a390a39873b5739173b79292a0a9409740a9b8b7a8b2a8b265b5735273ba81b78153714231b7a8b398b19892a390a3b193ba83b0839873a27382739173 box27686_31_gram961_run32_eq (run_from_eq row27686Orientation.signs 32 8 0x3285327585b4b573b562b7327532b49052b6b265b573b073b792b492b562b062605292a0a9409740b7a8b2a8b39852b6b26597a392a390a39873b573b792ba8192a0a9409740a9b8b398b19852b6b265 box27686_31_gram961_run64_eq (box27686_31_gram961_run96_eq)))

def box27686_31_gram961 : Tree 12 := .close 104 0x3285327585b4b573b562b7327532b49052b6b265b573b073b792b492b562b062605292a0a9409740b7a8b2a8b39852b6b26597a392a390a39873b573b792ba8192a0a9409740a9b8b398b19852b6b26597a392a390a39873b5739173b79292a0a9409740a9b8b7a8b2a8b265b5735273ba81b78153714231b7a8b398b19892a390a3b193ba83b0839873a27382739173217385a18471547132a04270a9409740b3a8b39887a375a381a390a39873a0735371a341423140313270a940974087a375a390a384932173a073437170313270
private theorem box27686_31_gram961_checked : box27686_31_gram961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram960_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram961_run (by decide +kernel)

private def box27686_31_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram960_right.bind (run row27686Orientation.signs 32 0xb753b562b732b2a852b6b265ba93b573b562b73282b152b6b375b175b265b573b792b562b16252b6b26592a3b573b7926152a9b8b39852b6b2659873b573b7929740b2a8b39852b6b26592a390a39873b573ba81b78192a0a9409740a9b8b7a8b2a8b398b19890a398739173ba81a9409740b19890a3b1939873a273827352739173217332a0a9409740b3a8b39887a375a381a390a39873a073a34140313270a940974087a390a3537143717031))).map Grid.toRows)
private def box27686_31_gram962_run0 : Option (Grid 12) := box27686_31_gram962_run0Rows.map Grid.ofRows
private theorem box27686_31_gram962_run0_eq : (box27686_31_gram960_right.bind (run row27686Orientation.signs 32 0xb753b562b732b2a852b6b265ba93b573b562b73282b152b6b375b175b265b573b792b562b16252b6b26592a3b573b7926152a9b8b39852b6b2659873b573b7929740b2a8b39852b6b26592a390a39873b573ba81b78192a0a9409740a9b8b7a8b2a8b398b19890a398739173ba81a9409740b19890a3b1939873a273827352739173217332a0a9409740b3a8b39887a375a381a390a39873a073a34140313270a940974087a390a3537143717031)) = box27686_31_gram962_run0 := by decide +kernel

private def box27686_31_gram962_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram962_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b2a852b6b265ba93b573b562b73282b152b6b375b175b265b573b792b562b16252b6b26592a3b573b7926152a9b8b39852b6b2659873b573b7929740b2a8b39852b6b26592a390a39873b573ba81b78192a0a9409740a9b8b7a8b2a8b398b19890a398739173ba81))).map Grid.toRows)
private def box27686_31_gram962_run32 : Option (Grid 12) := box27686_31_gram962_run32Rows.map Grid.ofRows
private theorem box27686_31_gram962_run32_eq : (box27686_31_gram962_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b2a852b6b265ba93b573b562b73282b152b6b375b175b265b573b792b562b16252b6b26592a3b573b7926152a9b8b39852b6b2659873b573b7929740b2a8b39852b6b26592a390a39873b573ba81b78192a0a9409740a9b8b7a8b2a8b398b19890a398739173ba81)) = box27686_31_gram962_run32 := by decide +kernel

private def box27686_31_gram962_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram962_run32.bind (run row27686Orientation.signs 23 0xb753b562b732b2a852b6b265ba93b573b562b73282b152b6b375b175b265b573b792b562b16252b6b26592a3b573))).map Grid.toRows)
private def box27686_31_gram962_run64 : Option (Grid 12) := box27686_31_gram962_run64Rows.map Grid.ofRows
private theorem box27686_31_gram962_run64_eq : (box27686_31_gram962_run32.bind (run row27686Orientation.signs 23 0xb753b562b732b2a852b6b265ba93b573b562b73282b152b6b375b175b265b573b792b562b16252b6b26592a3b573)) = box27686_31_gram962_run64 := by decide +kernel

private theorem box27686_31_gram962_run : box27686_31_gram960_right.bind (run row27686Orientation.signs 87 0xb753b562b732b2a852b6b265ba93b573b562b73282b152b6b375b175b265b573b792b562b16252b6b26592a3b573b7926152a9b8b39852b6b2659873b573b7929740b2a8b39852b6b26592a390a39873b573ba81b78192a0a9409740a9b8b7a8b2a8b398b19890a398739173ba81a9409740b19890a3b1939873a273827352739173217332a0a9409740b3a8b39887a375a381a390a39873a073a34140313270a940974087a390a3537143717031) = box27686_31_gram962_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0xb753b562b732b2a852b6b265ba93b573b562b73282b152b6b375b175b265b573b792b562b16252b6b26592a3b573b7926152a9b8b39852b6b2659873b573b7929740b2a8b39852b6b26592a390a39873b573ba81b78192a0a9409740a9b8b7a8b2a8b398b19890a398739173ba81a9409740b19890a3b1939873a273827352739173217332a0a9409740b3a8b39887a375a381a390a39873a073a34140313270a940974087a390a3537143717031 box27686_31_gram962_run0_eq (run_from_eq row27686Orientation.signs 32 23 0xb753b562b732b2a852b6b265ba93b573b562b73282b152b6b375b175b265b573b792b562b16252b6b26592a3b573b7926152a9b8b39852b6b2659873b573b7929740b2a8b39852b6b26592a390a39873b573ba81b78192a0a9409740a9b8b7a8b2a8b398b19890a398739173ba81 box27686_31_gram962_run32_eq (box27686_31_gram962_run64_eq))

def box27686_31_gram962 : Tree 12 := .close 87 0xb753b562b732b2a852b6b265ba93b573b562b73282b152b6b375b175b265b573b792b562b16252b6b26592a3b573b7926152a9b8b39852b6b2659873b573b7929740b2a8b39852b6b26592a390a39873b573ba81b78192a0a9409740a9b8b7a8b2a8b398b19890a398739173ba81a9409740b19890a3b1939873a273827352739173217332a0a9409740b3a8b39887a375a381a390a39873a073a34140313270a940974087a390a3537143717031
private theorem box27686_31_gram962_checked : box27686_31_gram962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram960_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram962_run (by decide +kernel)

def box27686_31_gram960 : Tree 12 := .split 9 0x50735371a341a940a07375a182a1a471a341 3 7 (16378429726693) box27686_31_gram961 box27686_31_gram962
private theorem box27686_31_gram960_checked : box27686_31_gram960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram952_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram960_run box27686_31_gram960_left_eq box27686_31_gram960_right_eq box27686_31_gram961_checked box27686_31_gram962_checked

def box27686_31_gram952 : Tree 12 := .split 15 0x984084938073847184a787a3a3414031981080739143a471437197417031 1 10 (152168384766561) box27686_31_gram953 box27686_31_gram960
private theorem box27686_31_gram952_checked : box27686_31_gram952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram944_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram952_run box27686_31_gram952_left_eq box27686_31_gram952_right_eq box27686_31_gram953_checked box27686_31_gram960_checked

def box27686_31_gram944 : Tree 12 := .split 6 0x87a3a3419230917343713270 1 7 (-108857933793625) box27686_31_gram945 box27686_31_gram952
theorem box27686_31_gram944_checked : box27686_31_gram944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram922_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram944_run box27686_31_gram944_left_eq box27686_31_gram944_right_eq box27686_31_gram945_checked box27686_31_gram952_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
