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
private def box27686_14_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram873_left.bind (run row27686Orientation.signs 2 0x75a1a941))).map Grid.toRows)
private def box27686_14_gram874_run0 : Option (Grid 12) := box27686_14_gram874_run0Rows.map Grid.ofRows
private theorem box27686_14_gram874_run0_eq : (box27686_14_gram873_left.bind (run row27686Orientation.signs 2 0x75a1a941)) = box27686_14_gram874_run0 := by decide +kernel

private theorem box27686_14_gram874_run : box27686_14_gram873_left.bind (run row27686Orientation.signs 2 0x75a1a941) = box27686_14_gram874_run0 :=
  box27686_14_gram874_run0_eq

private def box27686_14_gram874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram874_run0 0 0 3 7 (27071641644031) false).map Grid.toRows)
private def box27686_14_gram874_left : Option (Grid 12) := box27686_14_gram874_leftRows.map Grid.ofRows
private theorem box27686_14_gram874_left_eq : splitChild? row27686Orientation.signs box27686_14_gram874_run0 0 0 3 7 (27071641644031) false = box27686_14_gram874_left := by decide +kernel

private def box27686_14_gram874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram874_run0 0 0 3 7 (27071641644031) true).map Grid.toRows)
private def box27686_14_gram874_right : Option (Grid 12) := box27686_14_gram874_rightRows.map Grid.ofRows
private theorem box27686_14_gram874_right_eq : splitChild? row27686Orientation.signs box27686_14_gram874_run0 0 0 3 7 (27071641644031) true = box27686_14_gram874_right := by decide +kernel

private theorem box27686_14_gram875_run : box27686_14_gram874_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram874_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram874_left

private def box27686_14_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram874_left 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram875_left : Option (Grid 12) := box27686_14_gram875_leftRows.map Grid.ofRows
private theorem box27686_14_gram875_left_eq : splitChild? row27686Orientation.signs box27686_14_gram874_left 0 0 1 7 (-79087867400196) false = box27686_14_gram875_left := by decide +kernel

private def box27686_14_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram874_left 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram875_right : Option (Grid 12) := box27686_14_gram875_rightRows.map Grid.ofRows
private theorem box27686_14_gram875_right_eq : splitChild? row27686Orientation.signs box27686_14_gram874_left 0 0 1 7 (-79087867400196) true = box27686_14_gram875_right := by decide +kernel

private def box27686_14_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram875_left.bind (run row27686Orientation.signs 27 0xb783b39881738741b794849381939873a94097409140981087a3a07380735371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_14_gram876_run0 : Option (Grid 12) := box27686_14_gram876_run0Rows.map Grid.ofRows
private theorem box27686_14_gram876_run0_eq : (box27686_14_gram875_left.bind (run row27686Orientation.signs 27 0xb783b39881738741b794849381939873a94097409140981087a3a07380735371a34197314031327087a3914375a1a471a37143717031)) = box27686_14_gram876_run0 := by decide +kernel

private theorem box27686_14_gram876_run : box27686_14_gram875_left.bind (run row27686Orientation.signs 27 0xb783b39881738741b794849381939873a94097409140981087a3a07380735371a34197314031327087a3914375a1a471a37143717031) = box27686_14_gram876_run0 :=
  box27686_14_gram876_run0_eq

private def box27686_14_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram876_run0 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram876_left : Option (Grid 12) := box27686_14_gram876_leftRows.map Grid.ofRows
private theorem box27686_14_gram876_left_eq : splitChild? row27686Orientation.signs box27686_14_gram876_run0 0 0 1 10 (125440880142127) false = box27686_14_gram876_left := by decide +kernel

private def box27686_14_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram876_run0 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram876_right : Option (Grid 12) := box27686_14_gram876_rightRows.map Grid.ofRows
private theorem box27686_14_gram876_right_eq : splitChild? row27686Orientation.signs box27686_14_gram876_run0 0 0 1 10 (125440880142127) true = box27686_14_gram876_right := by decide +kernel

private def box27686_14_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram876_left.bind (run row27686Orientation.signs 8 0x80a4a094a983807387a184a1a471a371))).map Grid.toRows)
private def box27686_14_gram877_run0 : Option (Grid 12) := box27686_14_gram877_run0Rows.map Grid.ofRows
private theorem box27686_14_gram877_run0_eq : (box27686_14_gram876_left.bind (run row27686Orientation.signs 8 0x80a4a094a983807387a184a1a471a371)) = box27686_14_gram877_run0 := by decide +kernel

private theorem box27686_14_gram877_run : box27686_14_gram876_left.bind (run row27686Orientation.signs 8 0x80a4a094a983807387a184a1a471a371) = box27686_14_gram877_run0 :=
  box27686_14_gram877_run0_eq

def box27686_14_gram877 : Tree 12 := .close 8 0x80a4a094a983807387a184a1a471a371
private theorem box27686_14_gram877_checked : box27686_14_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram876_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram877_run (by decide +kernel)

private def box27686_14_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram876_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a2735273b792ba325371a34192a0a490a9409740b398b265b79498a397a392a390a3a983b573a2735273a07375a1a341))).map Grid.toRows)
private def box27686_14_gram878_run0 : Option (Grid 12) := box27686_14_gram878_run0Rows.map Grid.ofRows
private theorem box27686_14_gram878_run0_eq : (box27686_14_gram876_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a2735273b792ba325371a34192a0a490a9409740b398b265b79498a397a392a390a3a983b573a2735273a07375a1a341)) = box27686_14_gram878_run0 := by decide +kernel

private theorem box27686_14_gram878_run : box27686_14_gram876_right.bind (run row27686Orientation.signs 27 0x52b6b2a3b573a2735273b792ba325371a34192a0a490a9409740b398b265b79498a397a392a390a3a983b573a2735273a07375a1a341) = box27686_14_gram878_run0 :=
  box27686_14_gram878_run0_eq

def box27686_14_gram878 : Tree 12 := .close 27 0x52b6b2a3b573a2735273b792ba325371a34192a0a490a9409740b398b265b79498a397a392a390a3a983b573a2735273a07375a1a341
private theorem box27686_14_gram878_checked : box27686_14_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram876_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram878_run (by decide +kernel)

def box27686_14_gram876 : Tree 12 := .split 27 0xb783b39881738741b794849381939873a94097409140981087a3a07380735371a34197314031327087a3914375a1a471a37143717031 1 10 (125440880142127) box27686_14_gram877 box27686_14_gram878
private theorem box27686_14_gram876_checked : box27686_14_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram875_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram876_run box27686_14_gram876_left_eq box27686_14_gram876_right_eq box27686_14_gram877_checked box27686_14_gram878_checked

private def box27686_14_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram875_right.bind (run row27686Orientation.signs 32 0x8173217387413210527381732173847187413210849381732173874198408471874132108493817321738741984032108493847321738073a9409840321087a3849384732173a07380739871a341973150314031327087a3914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_14_gram879_run0 : Option (Grid 12) := box27686_14_gram879_run0Rows.map Grid.ofRows
private theorem box27686_14_gram879_run0_eq : (box27686_14_gram875_right.bind (run row27686Orientation.signs 32 0x8173217387413210527381732173847187413210849381732173874198408471874132108493817321738741984032108493847321738073a9409840321087a3849384732173a07380739871a341973150314031327087a3914375a1a471a371537143717031)) = box27686_14_gram879_run0 := by decide +kernel

private def box27686_14_gram879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram879_run0.bind (run row27686Orientation.signs 19 0x8173217387413210527381732173847187413210849381732173874198408471874132108493))).map Grid.toRows)
private def box27686_14_gram879_run32 : Option (Grid 12) := box27686_14_gram879_run32Rows.map Grid.ofRows
private theorem box27686_14_gram879_run32_eq : (box27686_14_gram879_run0.bind (run row27686Orientation.signs 19 0x8173217387413210527381732173847187413210849381732173874198408471874132108493)) = box27686_14_gram879_run32 := by decide +kernel

private theorem box27686_14_gram879_run : box27686_14_gram875_right.bind (run row27686Orientation.signs 51 0x8173217387413210527381732173847187413210849381732173874198408471874132108493817321738741984032108493847321738073a9409840321087a3849384732173a07380739871a341973150314031327087a3914375a1a471a371537143717031) = box27686_14_gram879_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x8173217387413210527381732173847187413210849381732173874198408471874132108493817321738741984032108493847321738073a9409840321087a3849384732173a07380739871a341973150314031327087a3914375a1a471a371537143717031 box27686_14_gram879_run0_eq (box27686_14_gram879_run32_eq)

private def box27686_14_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram879_run32 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram879_left : Option (Grid 12) := box27686_14_gram879_leftRows.map Grid.ofRows
private theorem box27686_14_gram879_left_eq : splitChild? row27686Orientation.signs box27686_14_gram879_run32 0 0 1 10 (125440880142127) false = box27686_14_gram879_left := by decide +kernel

private def box27686_14_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram879_run32 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram879_right : Option (Grid 12) := box27686_14_gram879_rightRows.map Grid.ofRows
private theorem box27686_14_gram879_right_eq : splitChild? row27686Orientation.signs box27686_14_gram879_run32 0 0 1 10 (125440880142127) true = box27686_14_gram879_right := by decide +kernel

private def box27686_14_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram879_left.bind (run row27686Orientation.signs 32 0x976296a1a69176919671a6519731a690a9409140961061a960a996b861a5a685917498a392a390a3a98397838573a073a65376536352605287a18571537170518741a3418621a94087a382a390a3a983a273827352738173a07350736372615287a175a1a471a3718741a3413210))).map Grid.toRows)
private def box27686_14_gram880_run0 : Option (Grid 12) := box27686_14_gram880_run0Rows.map Grid.ofRows
private theorem box27686_14_gram880_run0_eq : (box27686_14_gram879_left.bind (run row27686Orientation.signs 32 0x976296a1a69176919671a6519731a690a9409140961061a960a996b861a5a685917498a392a390a3a98397838573a073a65376536352605287a18571537170518741a3418621a94087a382a390a3a983a273827352738173a07350736372615287a175a1a471a3718741a3413210)) = box27686_14_gram880_run0 := by decide +kernel

private def box27686_14_gram880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram880_run0.bind (run row27686Orientation.signs 23 0x976296a1a69176919671a6519731a690a9409140961061a960a996b861a5a685917498a392a390a3a98397838573))).map Grid.toRows)
private def box27686_14_gram880_run32 : Option (Grid 12) := box27686_14_gram880_run32Rows.map Grid.ofRows
private theorem box27686_14_gram880_run32_eq : (box27686_14_gram880_run0.bind (run row27686Orientation.signs 23 0x976296a1a69176919671a6519731a690a9409140961061a960a996b861a5a685917498a392a390a3a98397838573)) = box27686_14_gram880_run32 := by decide +kernel

private theorem box27686_14_gram880_run : box27686_14_gram879_left.bind (run row27686Orientation.signs 55 0x976296a1a69176919671a6519731a690a9409140961061a960a996b861a5a685917498a392a390a3a98397838573a073a65376536352605287a18571537170518741a3418621a94087a382a390a3a983a273827352738173a07350736372615287a175a1a471a3718741a3413210) = box27686_14_gram880_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x976296a1a69176919671a6519731a690a9409140961061a960a996b861a5a685917498a392a390a3a98397838573a073a65376536352605287a18571537170518741a3418621a94087a382a390a3a983a273827352738173a07350736372615287a175a1a471a3718741a3413210 box27686_14_gram880_run0_eq (box27686_14_gram880_run32_eq)

def box27686_14_gram880 : Tree 12 := .close 55 0x976296a1a69176919671a6519731a690a9409140961061a960a996b861a5a685917498a392a390a3a98397838573a073a65376536352605287a18571537170518741a3418621a94087a382a390a3a983a273827352738173a07350736372615287a175a1a471a3718741a3413210
private theorem box27686_14_gram880_checked : box27686_14_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram879_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram880_run (by decide +kernel)

private def box27686_14_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram879_right.bind (run row27686Orientation.signs 32 0x76a1a69176919671a9619761a6517621a69061909140961060a996b861a590a37692605296a1a05197415031a6218621a9409840914061a592a382a390a3a9839783a273827352738173a07380735073a653635284715371a051a3413210a67587a352735073637275a1a471a341))).map Grid.toRows)
private def box27686_14_gram881_run0 : Option (Grid 12) := box27686_14_gram881_run0Rows.map Grid.ofRows
private theorem box27686_14_gram881_run0_eq : (box27686_14_gram879_right.bind (run row27686Orientation.signs 32 0x76a1a69176919671a9619761a6517621a69061909140961060a996b861a590a37692605296a1a05197415031a6218621a9409840914061a592a382a390a3a9839783a273827352738173a07380735073a653635284715371a051a3413210a67587a352735073637275a1a471a341)) = box27686_14_gram881_run0 := by decide +kernel

private def box27686_14_gram881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram881_run0.bind (run row27686Orientation.signs 23 0x76a1a69176919671a9619761a6517621a69061909140961060a996b861a590a37692605296a1a05197415031a621))).map Grid.toRows)
private def box27686_14_gram881_run32 : Option (Grid 12) := box27686_14_gram881_run32Rows.map Grid.ofRows
private theorem box27686_14_gram881_run32_eq : (box27686_14_gram881_run0.bind (run row27686Orientation.signs 23 0x76a1a69176919671a9619761a6517621a69061909140961060a996b861a590a37692605296a1a05197415031a621)) = box27686_14_gram881_run32 := by decide +kernel

private theorem box27686_14_gram881_run : box27686_14_gram879_right.bind (run row27686Orientation.signs 55 0x76a1a69176919671a9619761a6517621a69061909140961060a996b861a590a37692605296a1a05197415031a6218621a9409840914061a592a382a390a3a9839783a273827352738173a07380735073a653635284715371a051a3413210a67587a352735073637275a1a471a341) = box27686_14_gram881_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x76a1a69176919671a9619761a6517621a69061909140961060a996b861a590a37692605296a1a05197415031a6218621a9409840914061a592a382a390a3a9839783a273827352738173a07380735073a653635284715371a051a3413210a67587a352735073637275a1a471a341 box27686_14_gram881_run0_eq (box27686_14_gram881_run32_eq)

def box27686_14_gram881 : Tree 12 := .close 55 0x76a1a69176919671a9619761a6517621a69061909140961060a996b861a590a37692605296a1a05197415031a6218621a9409840914061a592a382a390a3a9839783a273827352738173a07380735073a653635284715371a051a3413210a67587a352735073637275a1a471a341
private theorem box27686_14_gram881_checked : box27686_14_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram879_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram881_run (by decide +kernel)

def box27686_14_gram879 : Tree 12 := .split 51 0x8173217387413210527381732173847187413210849381732173874198408471874132108493817321738741984032108493847321738073a9409840321087a3849384732173a07380739871a341973150314031327087a3914375a1a471a371537143717031 1 10 (125440880142127) box27686_14_gram880 box27686_14_gram881
private theorem box27686_14_gram879_checked : box27686_14_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram875_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram879_run box27686_14_gram879_left_eq box27686_14_gram879_right_eq box27686_14_gram880_checked box27686_14_gram881_checked

def box27686_14_gram875 : Tree 12 := .split 0 0x0 1 7 (-79087867400196) box27686_14_gram876 box27686_14_gram879
private theorem box27686_14_gram875_checked : box27686_14_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram874_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram875_run box27686_14_gram875_left_eq box27686_14_gram875_right_eq box27686_14_gram876_checked box27686_14_gram879_checked

private theorem box27686_14_gram882_run : box27686_14_gram874_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram874_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram874_right

private def box27686_14_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram874_right 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram882_left : Option (Grid 12) := box27686_14_gram882_leftRows.map Grid.ofRows
private theorem box27686_14_gram882_left_eq : splitChild? row27686Orientation.signs box27686_14_gram874_right 0 0 1 7 (-79087867400196) false = box27686_14_gram882_left := by decide +kernel

private def box27686_14_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram874_right 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram882_right : Option (Grid 12) := box27686_14_gram882_rightRows.map Grid.ofRows
private theorem box27686_14_gram882_right_eq : splitChild? row27686Orientation.signs box27686_14_gram874_right 0 0 1 7 (-79087867400196) true = box27686_14_gram882_right := by decide +kernel

private def box27686_14_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram882_left.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a8b39852b6b265b2a39873b5738273b792ba3287a18741b39852b6b26598a3b2a392a3a983b573a273817387a1ba81b7818741a34192a0a490a9409740b398b198b79498a3b193a9838173a0738741a3419031a490a940b398917484938193a983978398739871847197409140843087a35273a07380735371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_14_gram883_run0 : Option (Grid 12) := box27686_14_gram883_run0Rows.map Grid.ofRows
private theorem box27686_14_gram883_run0_eq : (box27686_14_gram882_left.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a8b39852b6b265b2a39873b5738273b792ba3287a18741b39852b6b26598a3b2a392a3a983b573a273817387a1ba81b7818741a34192a0a490a9409740b398b198b79498a3b193a9838173a0738741a3419031a490a940b398917484938193a983978398739871847197409140843087a35273a07380735371a34197314031327087a3914375a1a471a37143717031)) = box27686_14_gram883_run0 := by decide +kernel

private def box27686_14_gram883_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram883_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a8b39852b6b265b2a39873b5738273b792ba3287a18741b39852b6b26598a3b2a392a3a983b573a273817387a1ba81b7818741a34192a0a490a9409740b398b198b79498a3b193a9838173a0738741))).map Grid.toRows)
private def box27686_14_gram883_run32 : Option (Grid 12) := box27686_14_gram883_run32Rows.map Grid.ofRows
private theorem box27686_14_gram883_run32_eq : (box27686_14_gram883_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a8b39852b6b265b2a39873b5738273b792ba3287a18741b39852b6b26598a3b2a392a3a983b573a273817387a1ba81b7818741a34192a0a490a9409740b398b198b79498a3b193a9838173a0738741)) = box27686_14_gram883_run32 := by decide +kernel

private def box27686_14_gram883_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram883_run32.bind (run row27686Orientation.signs 12 0xb753b562b732b7a8b2a8b39852b6b265b2a39873b5738273))).map Grid.toRows)
private def box27686_14_gram883_run64 : Option (Grid 12) := box27686_14_gram883_run64Rows.map Grid.ofRows
private theorem box27686_14_gram883_run64_eq : (box27686_14_gram883_run32.bind (run row27686Orientation.signs 12 0xb753b562b732b7a8b2a8b39852b6b265b2a39873b5738273)) = box27686_14_gram883_run64 := by decide +kernel

private theorem box27686_14_gram883_run : box27686_14_gram882_left.bind (run row27686Orientation.signs 76 0xb753b562b732b7a8b2a8b39852b6b265b2a39873b5738273b792ba3287a18741b39852b6b26598a3b2a392a3a983b573a273817387a1ba81b7818741a34192a0a490a9409740b398b198b79498a3b193a9838173a0738741a3419031a490a940b398917484938193a983978398739871847197409140843087a35273a07380735371a34197314031327087a3914375a1a471a37143717031) = box27686_14_gram883_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0xb753b562b732b7a8b2a8b39852b6b265b2a39873b5738273b792ba3287a18741b39852b6b26598a3b2a392a3a983b573a273817387a1ba81b7818741a34192a0a490a9409740b398b198b79498a3b193a9838173a0738741a3419031a490a940b398917484938193a983978398739871847197409140843087a35273a07380735371a34197314031327087a3914375a1a471a37143717031 box27686_14_gram883_run0_eq (run_from_eq row27686Orientation.signs 32 12 0xb753b562b732b7a8b2a8b39852b6b265b2a39873b5738273b792ba3287a18741b39852b6b26598a3b2a392a3a983b573a273817387a1ba81b7818741a34192a0a490a9409740b398b198b79498a3b193a9838173a0738741 box27686_14_gram883_run32_eq (box27686_14_gram883_run64_eq))

def box27686_14_gram883 : Tree 12 := .close 76 0xb753b562b732b7a8b2a8b39852b6b265b2a39873b5738273b792ba3287a18741b39852b6b26598a3b2a392a3a983b573a273817387a1ba81b7818741a34192a0a490a9409740b398b198b79498a3b193a9838173a0738741a3419031a490a940b398917484938193a983978398739871847197409140843087a35273a07380735371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_14_gram883_checked : box27686_14_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram882_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram883_run (by decide +kernel)

private def box27686_14_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram882_right.bind (run row27686Orientation.signs 31 0xb3988173807384718741984081738073874184718741849384739871a9409740914087a32173a0736372a3419731403132709143a471a371537143717031))).map Grid.toRows)
private def box27686_14_gram884_run0 : Option (Grid 12) := box27686_14_gram884_run0Rows.map Grid.ofRows
private theorem box27686_14_gram884_run0_eq : (box27686_14_gram882_right.bind (run row27686Orientation.signs 31 0xb3988173807384718741984081738073874184718741849384739871a9409740914087a32173a0736372a3419731403132709143a471a371537143717031)) = box27686_14_gram884_run0 := by decide +kernel

private theorem box27686_14_gram884_run : box27686_14_gram882_right.bind (run row27686Orientation.signs 31 0xb3988173807384718741984081738073874184718741849384739871a9409740914087a32173a0736372a3419731403132709143a471a371537143717031) = box27686_14_gram884_run0 :=
  box27686_14_gram884_run0_eq

private def box27686_14_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram884_run0 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram884_left : Option (Grid 12) := box27686_14_gram884_leftRows.map Grid.ofRows
private theorem box27686_14_gram884_left_eq : splitChild? row27686Orientation.signs box27686_14_gram884_run0 0 0 1 10 (125440880142127) false = box27686_14_gram884_left := by decide +kernel

private def box27686_14_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram884_run0 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram884_right : Option (Grid 12) := box27686_14_gram884_rightRows.map Grid.ofRows
private theorem box27686_14_gram884_right_eq : splitChild? row27686Orientation.signs box27686_14_gram884_run0 0 0 1 10 (125440880142127) true = box27686_14_gram884_right := by decide +kernel

private def box27686_14_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram884_left.bind (run row27686Orientation.signs 32 0x956296529681967195719731862192a0819086b996b895b8b598a098b59752b686a561a5b785b794a094917498a395a3b2a3a9839783b5738573a273827352738073a65376929672635287a180919571857153718741a34197319031a490a940b39884a79574917498a387a392a390a3a983b7839783a27352738173a07387a175a1a471a3718741a341))).map Grid.toRows)
private def box27686_14_gram885_run0 : Option (Grid 12) := box27686_14_gram885_run0Rows.map Grid.ofRows
private theorem box27686_14_gram885_run0_eq : (box27686_14_gram884_left.bind (run row27686Orientation.signs 32 0x956296529681967195719731862192a0819086b996b895b8b598a098b59752b686a561a5b785b794a094917498a395a3b2a3a9839783b5738573a273827352738073a65376929672635287a180919571857153718741a34197319031a490a940b39884a79574917498a387a392a390a3a983b7839783a27352738173a07387a175a1a471a3718741a341)) = box27686_14_gram885_run0 := by decide +kernel

private def box27686_14_gram885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram885_run0.bind (run row27686Orientation.signs 32 0x956296529681967195719731862192a0819086b996b895b8b598a098b59752b686a561a5b785b794a094917498a395a3b2a3a9839783b5738573a273827352738073a653769296726352))).map Grid.toRows)
private def box27686_14_gram885_run32 : Option (Grid 12) := box27686_14_gram885_run32Rows.map Grid.ofRows
private theorem box27686_14_gram885_run32_eq : (box27686_14_gram885_run0.bind (run row27686Orientation.signs 32 0x956296529681967195719731862192a0819086b996b895b8b598a098b59752b686a561a5b785b794a094917498a395a3b2a3a9839783b5738573a273827352738073a653769296726352)) = box27686_14_gram885_run32 := by decide +kernel

private def box27686_14_gram885_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram885_run32.bind (run row27686Orientation.signs 5 0x95629652968196719571))).map Grid.toRows)
private def box27686_14_gram885_run64 : Option (Grid 12) := box27686_14_gram885_run64Rows.map Grid.ofRows
private theorem box27686_14_gram885_run64_eq : (box27686_14_gram885_run32.bind (run row27686Orientation.signs 5 0x95629652968196719571)) = box27686_14_gram885_run64 := by decide +kernel

private theorem box27686_14_gram885_run : box27686_14_gram884_left.bind (run row27686Orientation.signs 69 0x956296529681967195719731862192a0819086b996b895b8b598a098b59752b686a561a5b785b794a094917498a395a3b2a3a9839783b5738573a273827352738073a65376929672635287a180919571857153718741a34197319031a490a940b39884a79574917498a387a392a390a3a983b7839783a27352738173a07387a175a1a471a3718741a341) = box27686_14_gram885_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x956296529681967195719731862192a0819086b996b895b8b598a098b59752b686a561a5b785b794a094917498a395a3b2a3a9839783b5738573a273827352738073a65376929672635287a180919571857153718741a34197319031a490a940b39884a79574917498a387a392a390a3a983b7839783a27352738173a07387a175a1a471a3718741a341 box27686_14_gram885_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x956296529681967195719731862192a0819086b996b895b8b598a098b59752b686a561a5b785b794a094917498a395a3b2a3a9839783b5738573a273827352738073a653769296726352 box27686_14_gram885_run32_eq (box27686_14_gram885_run64_eq))

def box27686_14_gram885 : Tree 12 := .close 69 0x956296529681967195719731862192a0819086b996b895b8b598a098b59752b686a561a5b785b794a094917498a395a3b2a3a9839783b5738573a273827352738073a65376929672635287a180919571857153718741a34197319031a490a940b39884a79574917498a387a392a390a3a983b7839783a27352738173a07387a175a1a471a3718741a341
private theorem box27686_14_gram885_checked : box27686_14_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram884_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram885_run (by decide +kernel)

private def box27686_14_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram884_right.bind (run row27686Orientation.signs 24 0x52b6b2a3b573ba81b781b398b198b794917498a3b1939783a940b39898a387a390a3a983a2735273a07375a1a3419840))).map Grid.toRows)
private def box27686_14_gram886_run0 : Option (Grid 12) := box27686_14_gram886_run0Rows.map Grid.ofRows
private theorem box27686_14_gram886_run0_eq : (box27686_14_gram884_right.bind (run row27686Orientation.signs 24 0x52b6b2a3b573ba81b781b398b198b794917498a3b1939783a940b39898a387a390a3a983a2735273a07375a1a3419840)) = box27686_14_gram886_run0 := by decide +kernel

private theorem box27686_14_gram886_run : box27686_14_gram884_right.bind (run row27686Orientation.signs 24 0x52b6b2a3b573ba81b781b398b198b794917498a3b1939783a940b39898a387a390a3a983a2735273a07375a1a3419840) = box27686_14_gram886_run0 :=
  box27686_14_gram886_run0_eq

def box27686_14_gram886 : Tree 12 := .close 24 0x52b6b2a3b573ba81b781b398b198b794917498a3b1939783a940b39898a387a390a3a983a2735273a07375a1a3419840
private theorem box27686_14_gram886_checked : box27686_14_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram884_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram886_run (by decide +kernel)

def box27686_14_gram884 : Tree 12 := .split 31 0xb3988173807384718741984081738073874184718741849384739871a9409740914087a32173a0736372a3419731403132709143a471a371537143717031 1 10 (125440880142127) box27686_14_gram885 box27686_14_gram886
private theorem box27686_14_gram884_checked : box27686_14_gram884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram882_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram884_run box27686_14_gram884_left_eq box27686_14_gram884_right_eq box27686_14_gram885_checked box27686_14_gram886_checked

def box27686_14_gram882 : Tree 12 := .split 0 0x0 1 7 (-79087867400196) box27686_14_gram883 box27686_14_gram884
private theorem box27686_14_gram882_checked : box27686_14_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram874_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram882_run box27686_14_gram882_left_eq box27686_14_gram882_right_eq box27686_14_gram883_checked box27686_14_gram884_checked

def box27686_14_gram874 : Tree 12 := .split 2 0x75a1a941 3 7 (27071641644031) box27686_14_gram875 box27686_14_gram882
theorem box27686_14_gram874_checked : box27686_14_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram873_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram874_run box27686_14_gram874_left_eq box27686_14_gram874_right_eq box27686_14_gram875_checked box27686_14_gram882_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
