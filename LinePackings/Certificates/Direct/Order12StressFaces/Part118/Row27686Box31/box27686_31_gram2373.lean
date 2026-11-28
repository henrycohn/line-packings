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
private theorem box27686_31_gram2373_run : box27686_31_gram2365_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2365_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2365_right

private def box27686_31_gram2373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2365_right 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram2373_left : Option (Grid 12) := box27686_31_gram2373_leftRows.map Grid.ofRows
private theorem box27686_31_gram2373_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2365_right 0 0 1 7 (-84797596348971) false = box27686_31_gram2373_left := by decide +kernel

private def box27686_31_gram2373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2365_right 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram2373_right : Option (Grid 12) := box27686_31_gram2373_rightRows.map Grid.ofRows
private theorem box27686_31_gram2373_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2365_right 0 0 1 7 (-84797596348971) true = box27686_31_gram2373_right := by decide +kernel

private def box27686_31_gram2374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2373_left.bind (run row27686Orientation.signs 26 0x984090a38493a98380738471a0515031a940984084a787a3a07380735371a341403187a3507375a184a1a471a371637143717031))).map Grid.toRows)
private def box27686_31_gram2374_run0 : Option (Grid 12) := box27686_31_gram2374_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2374_run0_eq : (box27686_31_gram2373_left.bind (run row27686Orientation.signs 26 0x984090a38493a98380738471a0515031a940984084a787a3a07380735371a341403187a3507375a184a1a471a371637143717031)) = box27686_31_gram2374_run0 := by decide +kernel

private theorem box27686_31_gram2374_run : box27686_31_gram2373_left.bind (run row27686Orientation.signs 26 0x984090a38493a98380738471a0515031a940984084a787a3a07380735371a341403187a3507375a184a1a471a371637143717031) = box27686_31_gram2374_run0 :=
  box27686_31_gram2374_run0_eq

private def box27686_31_gram2374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2374_run0 0 0 3 7 (28094819297768) false).map Grid.toRows)
private def box27686_31_gram2374_left : Option (Grid 12) := box27686_31_gram2374_leftRows.map Grid.ofRows
private theorem box27686_31_gram2374_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2374_run0 0 0 3 7 (28094819297768) false = box27686_31_gram2374_left := by decide +kernel

private def box27686_31_gram2374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2374_run0 0 0 3 7 (28094819297768) true).map Grid.toRows)
private def box27686_31_gram2374_right : Option (Grid 12) := box27686_31_gram2374_rightRows.map Grid.ofRows
private theorem box27686_31_gram2374_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2374_run0 0 0 3 7 (28094819297768) true = box27686_31_gram2374_right := by decide +kernel

private def box27686_31_gram2375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2374_left.bind (run row27686Orientation.signs 19 0x87939873a940974097a390a3a9832173a0736372a3415031403132709143a371537143717031))).map Grid.toRows)
private def box27686_31_gram2375_run0 : Option (Grid 12) := box27686_31_gram2375_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2375_run0_eq : (box27686_31_gram2374_left.bind (run row27686Orientation.signs 19 0x87939873a940974097a390a3a9832173a0736372a3415031403132709143a371537143717031)) = box27686_31_gram2375_run0 := by decide +kernel

private theorem box27686_31_gram2375_run : box27686_31_gram2374_left.bind (run row27686Orientation.signs 19 0x87939873a940974097a390a3a9832173a0736372a3415031403132709143a371537143717031) = box27686_31_gram2375_run0 :=
  box27686_31_gram2375_run0_eq

private def box27686_31_gram2375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2375_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2375_left : Option (Grid 12) := box27686_31_gram2375_leftRows.map Grid.ofRows
private theorem box27686_31_gram2375_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2375_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2375_left := by decide +kernel

private def box27686_31_gram2375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2375_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2375_right : Option (Grid 12) := box27686_31_gram2375_rightRows.map Grid.ofRows
private theorem box27686_31_gram2375_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2375_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2375_right := by decide +kernel

private def box27686_31_gram2376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2375_left.bind (run row27686Orientation.signs 31 0x98b696a36352a621862186b963b9b39861a598a396a3a9839873a273827352738173a65363525371a341a940a67587a390a3a9835273a07375a1a471a371))).map Grid.toRows)
private def box27686_31_gram2376_run0 : Option (Grid 12) := box27686_31_gram2376_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2376_run0_eq : (box27686_31_gram2375_left.bind (run row27686Orientation.signs 31 0x98b696a36352a621862186b963b9b39861a598a396a3a9839873a273827352738173a65363525371a341a940a67587a390a3a9835273a07375a1a471a371)) = box27686_31_gram2376_run0 := by decide +kernel

private theorem box27686_31_gram2376_run : box27686_31_gram2375_left.bind (run row27686Orientation.signs 31 0x98b696a36352a621862186b963b9b39861a598a396a3a9839873a273827352738173a65363525371a341a940a67587a390a3a9835273a07375a1a471a371) = box27686_31_gram2376_run0 :=
  box27686_31_gram2376_run0_eq

def box27686_31_gram2376 : Tree 12 := .close 31 0x98b696a36352a621862186b963b9b39861a598a396a3a9839873a273827352738173a65363525371a341a940a67587a390a3a9835273a07375a1a471a371
private theorem box27686_31_gram2376_checked : box27686_31_gram2376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2375_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2376_run (by decide +kernel)

private def box27686_31_gram2377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2375_right.bind (run row27686Orientation.signs 32 0x876287327632769197618261763197409140762086b963a960a996b861a596a390a39873827363526052a0515031a6218621a940974086b961a597a387a396a390a38193a9839873a273827352732173a073a65363525371a34132a0a94097409140a67587a390a3a9835273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2377_run0 : Option (Grid 12) := box27686_31_gram2377_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2377_run0_eq : (box27686_31_gram2375_right.bind (run row27686Orientation.signs 32 0x876287327632769197618261763197409140762086b963a960a996b861a596a390a39873827363526052a0515031a6218621a940974086b961a597a387a396a390a38193a9839873a273827352732173a073a65363525371a34132a0a94097409140a67587a390a3a9835273a07375a1a471a051a341)) = box27686_31_gram2377_run0 := by decide +kernel

private def box27686_31_gram2377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2377_run0.bind (run row27686Orientation.signs 27 0x876287327632769197618261763197409140762086b963a960a996b861a596a390a39873827363526052a0515031a6218621a9409740))).map Grid.toRows)
private def box27686_31_gram2377_run32 : Option (Grid 12) := box27686_31_gram2377_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2377_run32_eq : (box27686_31_gram2377_run0.bind (run row27686Orientation.signs 27 0x876287327632769197618261763197409140762086b963a960a996b861a596a390a39873827363526052a0515031a6218621a9409740)) = box27686_31_gram2377_run32 := by decide +kernel

private theorem box27686_31_gram2377_run : box27686_31_gram2375_right.bind (run row27686Orientation.signs 59 0x876287327632769197618261763197409140762086b963a960a996b861a596a390a39873827363526052a0515031a6218621a940974086b961a597a387a396a390a38193a9839873a273827352732173a073a65363525371a34132a0a94097409140a67587a390a3a9835273a07375a1a471a051a341) = box27686_31_gram2377_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x876287327632769197618261763197409140762086b963a960a996b861a596a390a39873827363526052a0515031a6218621a940974086b961a597a387a396a390a38193a9839873a273827352732173a073a65363525371a34132a0a94097409140a67587a390a3a9835273a07375a1a471a051a341 box27686_31_gram2377_run0_eq (box27686_31_gram2377_run32_eq)

def box27686_31_gram2377 : Tree 12 := .close 59 0x876287327632769197618261763197409140762086b963a960a996b861a596a390a39873827363526052a0515031a6218621a940974086b961a597a387a396a390a38193a9839873a273827352732173a073a65363525371a34132a0a94097409140a67587a390a3a9835273a07375a1a471a051a341
private theorem box27686_31_gram2377_checked : box27686_31_gram2377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2375_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2377_run (by decide +kernel)

def box27686_31_gram2375 : Tree 12 := .split 19 0x87939873a940974097a390a3a9832173a0736372a3415031403132709143a371537143717031 1 10 (136869301531349) box27686_31_gram2376 box27686_31_gram2377
private theorem box27686_31_gram2375_checked : box27686_31_gram2375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2374_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2375_run box27686_31_gram2375_left_eq box27686_31_gram2375_right_eq box27686_31_gram2376_checked box27686_31_gram2377_checked

private def box27686_31_gram2378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2374_right.bind (run row27686Orientation.signs 32 0x8193b7839873a94097409140b39890a38793a940974087a390a3a9839873a0736372a34140313270a940974097a387a390a38493a983a0739143a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram2378_run0 : Option (Grid 12) := box27686_31_gram2378_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2378_run0_eq : (box27686_31_gram2374_right.bind (run row27686Orientation.signs 32 0x8193b7839873a94097409140b39890a38793a940974087a390a3a9839873a0736372a34140313270a940974097a387a390a38493a983a0739143a3716371537143717031)) = box27686_31_gram2378_run0 := by decide +kernel

private def box27686_31_gram2378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2378_run0.bind (run row27686Orientation.signs 2 0x8193b783))).map Grid.toRows)
private def box27686_31_gram2378_run32 : Option (Grid 12) := box27686_31_gram2378_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2378_run32_eq : (box27686_31_gram2378_run0.bind (run row27686Orientation.signs 2 0x8193b783)) = box27686_31_gram2378_run32 := by decide +kernel

private theorem box27686_31_gram2378_run : box27686_31_gram2374_right.bind (run row27686Orientation.signs 34 0x8193b7839873a94097409140b39890a38793a940974087a390a3a9839873a0736372a34140313270a940974097a387a390a38493a983a0739143a3716371537143717031) = box27686_31_gram2378_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x8193b7839873a94097409140b39890a38793a940974087a390a3a9839873a0736372a34140313270a940974097a387a390a38493a983a0739143a3716371537143717031 box27686_31_gram2378_run0_eq (box27686_31_gram2378_run32_eq)

private def box27686_31_gram2378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2378_run32 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2378_left : Option (Grid 12) := box27686_31_gram2378_leftRows.map Grid.ofRows
private theorem box27686_31_gram2378_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2378_run32 0 0 1 10 (136869301531349) false = box27686_31_gram2378_left := by decide +kernel

private def box27686_31_gram2378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2378_run32 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2378_right : Option (Grid 12) := box27686_31_gram2378_rightRows.map Grid.ofRows
private theorem box27686_31_gram2378_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2378_run32 0 0 1 10 (136869301531349) true = box27686_31_gram2378_right := by decide +kernel

private def box27686_31_gram2379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2378_left.bind (run row27686Orientation.signs 32 0x218686b561a58193b573857382739173b382b562b732b781b2818571b2618261a621862132a086b9b398b19861a5b265b794b184917498a397a387a396a382a38793b1938193a9839873b573a273827352732173a073a653635284715371a34132a0a94097409140b398a67598a387a390a3a9835273a07375a1a471a341))).map Grid.toRows)
private def box27686_31_gram2379_run0 : Option (Grid 12) := box27686_31_gram2379_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2379_run0_eq : (box27686_31_gram2378_left.bind (run row27686Orientation.signs 32 0x218686b561a58193b573857382739173b382b562b732b781b2818571b2618261a621862132a086b9b398b19861a5b265b794b184917498a397a387a396a382a38793b1938193a9839873b573a273827352732173a073a653635284715371a34132a0a94097409140b398a67598a387a390a3a9835273a07375a1a471a341)) = box27686_31_gram2379_run0 := by decide +kernel

private def box27686_31_gram2379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2379_run0.bind (run row27686Orientation.signs 31 0x218686b561a58193b573857382739173b382b562b732b781b2818571b2618261a621862132a086b9b398b19861a5b265b794b184917498a397a387a396a3))).map Grid.toRows)
private def box27686_31_gram2379_run32 : Option (Grid 12) := box27686_31_gram2379_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2379_run32_eq : (box27686_31_gram2379_run0.bind (run row27686Orientation.signs 31 0x218686b561a58193b573857382739173b382b562b732b781b2818571b2618261a621862132a086b9b398b19861a5b265b794b184917498a397a387a396a3)) = box27686_31_gram2379_run32 := by decide +kernel

private theorem box27686_31_gram2379_run : box27686_31_gram2378_left.bind (run row27686Orientation.signs 63 0x218686b561a58193b573857382739173b382b562b732b781b2818571b2618261a621862132a086b9b398b19861a5b265b794b184917498a397a387a396a382a38793b1938193a9839873b573a273827352732173a073a653635284715371a34132a0a94097409140b398a67598a387a390a3a9835273a07375a1a471a341) = box27686_31_gram2379_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x218686b561a58193b573857382739173b382b562b732b781b2818571b2618261a621862132a086b9b398b19861a5b265b794b184917498a397a387a396a382a38793b1938193a9839873b573a273827352732173a073a653635284715371a34132a0a94097409140b398a67598a387a390a3a9835273a07375a1a471a341 box27686_31_gram2379_run0_eq (box27686_31_gram2379_run32_eq)

def box27686_31_gram2379 : Tree 12 := .close 63 0x218686b561a58193b573857382739173b382b562b732b781b2818571b2618261a621862132a086b9b398b19861a5b265b794b184917498a397a387a396a382a38793b1938193a9839873b573a273827352732173a073a653635284715371a34132a0a94097409140b398a67598a387a390a3a9835273a07375a1a471a341
private theorem box27686_31_gram2379_checked : box27686_31_gram2379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2378_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2379_run (by decide +kernel)

private def box27686_31_gram2380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2378_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a598a396a363528261a621862132a0a94086b961a598a396a390a38193a9839873a273827352732173a073a65363525371a341a67587a3527375a1a471a341))).map Grid.toRows)
private def box27686_31_gram2380_run0 : Option (Grid 12) := box27686_31_gram2380_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2380_run0_eq : (box27686_31_gram2378_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a598a396a363528261a621862132a0a94086b961a598a396a390a38193a9839873a273827352732173a073a65363525371a341a67587a3527375a1a471a341)) = box27686_31_gram2380_run0 := by decide +kernel

private def box27686_31_gram2380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2380_run0.bind (run row27686Orientation.signs 4 0x862186b996b898b6))).map Grid.toRows)
private def box27686_31_gram2380_run32 : Option (Grid 12) := box27686_31_gram2380_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2380_run32_eq : (box27686_31_gram2380_run0.bind (run row27686Orientation.signs 4 0x862186b996b898b6)) = box27686_31_gram2380_run32 := by decide +kernel

private theorem box27686_31_gram2380_run : box27686_31_gram2378_right.bind (run row27686Orientation.signs 36 0x862186b996b898b661a598a396a363528261a621862132a0a94086b961a598a396a390a38193a9839873a273827352732173a073a65363525371a341a67587a3527375a1a471a341) = box27686_31_gram2380_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x862186b996b898b661a598a396a363528261a621862132a0a94086b961a598a396a390a38193a9839873a273827352732173a073a65363525371a341a67587a3527375a1a471a341 box27686_31_gram2380_run0_eq (box27686_31_gram2380_run32_eq)

def box27686_31_gram2380 : Tree 12 := .close 36 0x862186b996b898b661a598a396a363528261a621862132a0a94086b961a598a396a390a38193a9839873a273827352732173a073a65363525371a341a67587a3527375a1a471a341
private theorem box27686_31_gram2380_checked : box27686_31_gram2380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2378_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2380_run (by decide +kernel)

def box27686_31_gram2378 : Tree 12 := .split 34 0x8193b7839873a94097409140b39890a38793a940974087a390a3a9839873a0736372a34140313270a940974097a387a390a38493a983a0739143a3716371537143717031 1 10 (136869301531349) box27686_31_gram2379 box27686_31_gram2380
private theorem box27686_31_gram2378_checked : box27686_31_gram2378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2374_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2378_run box27686_31_gram2378_left_eq box27686_31_gram2378_right_eq box27686_31_gram2379_checked box27686_31_gram2380_checked

def box27686_31_gram2374 : Tree 12 := .split 26 0x984090a38493a98380738471a0515031a940984084a787a3a07380735371a341403187a3507375a184a1a471a371637143717031 3 7 (28094819297768) box27686_31_gram2375 box27686_31_gram2378
private theorem box27686_31_gram2374_checked : box27686_31_gram2374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2373_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2374_run box27686_31_gram2374_left_eq box27686_31_gram2374_right_eq box27686_31_gram2375_checked box27686_31_gram2378_checked

private def box27686_31_gram2381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2373_right.bind (run row27686Orientation.signs 8 0x87a3a341403187a175a1a47143717031))).map Grid.toRows)
private def box27686_31_gram2381_run0 : Option (Grid 12) := box27686_31_gram2381_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2381_run0_eq : (box27686_31_gram2373_right.bind (run row27686Orientation.signs 8 0x87a3a341403187a175a1a47143717031)) = box27686_31_gram2381_run0 := by decide +kernel

private theorem box27686_31_gram2381_run : box27686_31_gram2373_right.bind (run row27686Orientation.signs 8 0x87a3a341403187a175a1a47143717031) = box27686_31_gram2381_run0 :=
  box27686_31_gram2381_run0_eq

private def box27686_31_gram2381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2381_run0 0 0 3 7 (28094819297768) false).map Grid.toRows)
private def box27686_31_gram2381_left : Option (Grid 12) := box27686_31_gram2381_leftRows.map Grid.ofRows
private theorem box27686_31_gram2381_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2381_run0 0 0 3 7 (28094819297768) false = box27686_31_gram2381_left := by decide +kernel

private def box27686_31_gram2381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2381_run0 0 0 3 7 (28094819297768) true).map Grid.toRows)
private def box27686_31_gram2381_right : Option (Grid 12) := box27686_31_gram2381_rightRows.map Grid.ofRows
private theorem box27686_31_gram2381_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2381_run0 0 0 3 7 (28094819297768) true = box27686_31_gram2381_right := by decide +kernel

private def box27686_31_gram2382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2381_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5987376a29731a6219740914061a590a39731a621a94061a590a3a621a94061a590a3a621a94061a590a3a653635298408493a273827352732173a07380738471a34140313270a940984084a787a3a073807391436372a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram2382_run0 : Option (Grid 12) := box27686_31_gram2382_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2382_run0_eq : (box27686_31_gram2381_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5987376a29731a6219740914061a590a39731a621a94061a590a3a621a94061a590a3a621a94061a590a3a653635298408493a273827352732173a07380738471a34140313270a940984084a787a3a073807391436372a3715371437170313270)) = box27686_31_gram2382_run0 := by decide +kernel

private def box27686_31_gram2382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2382_run0.bind (run row27686Orientation.signs 19 0x61a5a62161a5987376a29731a6219740914061a590a39731a621a94061a590a3a621a94061a5))).map Grid.toRows)
private def box27686_31_gram2382_run32 : Option (Grid 12) := box27686_31_gram2382_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2382_run32_eq : (box27686_31_gram2382_run0.bind (run row27686Orientation.signs 19 0x61a5a62161a5987376a29731a6219740914061a590a39731a621a94061a590a3a621a94061a5)) = box27686_31_gram2382_run32 := by decide +kernel

private theorem box27686_31_gram2382_run : box27686_31_gram2381_left.bind (run row27686Orientation.signs 51 0x61a5a62161a5987376a29731a6219740914061a590a39731a621a94061a590a3a621a94061a590a3a621a94061a590a3a653635298408493a273827352732173a07380738471a34140313270a940984084a787a3a073807391436372a3715371437170313270) = box27686_31_gram2382_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x61a5a62161a5987376a29731a6219740914061a590a39731a621a94061a590a3a621a94061a590a3a621a94061a590a3a653635298408493a273827352732173a07380738471a34140313270a940984084a787a3a073807391436372a3715371437170313270 box27686_31_gram2382_run0_eq (box27686_31_gram2382_run32_eq)

private def box27686_31_gram2382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2382_run32 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2382_left : Option (Grid 12) := box27686_31_gram2382_leftRows.map Grid.ofRows
private theorem box27686_31_gram2382_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2382_run32 0 0 1 10 (136869301531349) false = box27686_31_gram2382_left := by decide +kernel

private def box27686_31_gram2382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2382_run32 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2382_right : Option (Grid 12) := box27686_31_gram2382_rightRows.map Grid.ofRows
private theorem box27686_31_gram2382_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2382_run32 0 0 1 10 (136869301531349) true = box27686_31_gram2382_right := by decide +kernel

private def box27686_31_gram2383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2382_left.bind (run row27686Orientation.signs 32 0x409898b698739671847186217621914086b996b861a587a390a3978398738273817380739671a341a62186217621a9409740914086b961a597a387a390a3a983a273a07382a19671a471a371a341a6217621))).map Grid.toRows)
private def box27686_31_gram2383_run0 : Option (Grid 12) := box27686_31_gram2383_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2383_run0_eq : (box27686_31_gram2382_left.bind (run row27686Orientation.signs 32 0x409898b698739671847186217621914086b996b861a587a390a3978398738273817380739671a341a62186217621a9409740914086b961a597a387a390a3a983a273a07382a19671a471a371a341a6217621)) = box27686_31_gram2383_run0 := by decide +kernel

private def box27686_31_gram2383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2383_run0.bind (run row27686Orientation.signs 9 0x409898b698739671847186217621914086b9))).map Grid.toRows)
private def box27686_31_gram2383_run32 : Option (Grid 12) := box27686_31_gram2383_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2383_run32_eq : (box27686_31_gram2383_run0.bind (run row27686Orientation.signs 9 0x409898b698739671847186217621914086b9)) = box27686_31_gram2383_run32 := by decide +kernel

private theorem box27686_31_gram2383_run : box27686_31_gram2382_left.bind (run row27686Orientation.signs 41 0x409898b698739671847186217621914086b996b861a587a390a3978398738273817380739671a341a62186217621a9409740914086b961a597a387a390a3a983a273a07382a19671a471a371a341a6217621) = box27686_31_gram2383_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x409898b698739671847186217621914086b996b861a587a390a3978398738273817380739671a341a62186217621a9409740914086b961a597a387a390a3a983a273a07382a19671a471a371a341a6217621 box27686_31_gram2383_run0_eq (box27686_31_gram2383_run32_eq)

def box27686_31_gram2383 : Tree 12 := .close 41 0x409898b698739671847186217621914086b996b861a587a390a3978398738273817380739671a341a62186217621a9409740914086b961a597a387a390a3a983a273a07382a19671a471a371a341a6217621
private theorem box27686_31_gram2383_checked : box27686_31_gram2383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2382_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2383_run (by decide +kernel)

private def box27686_31_gram2384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2382_right.bind (run row27686Orientation.signs 32 0x97617631769063a960a996b898b69671862176216321974086b996b898b661a590a398738273217391439671a6218621762132a0a9409740914086b996b843a761a587a390a39873a273827381739143605287a19671a051a34150314031a62186217621a9409740914086b943a761a587a390a39873a273827352738173a07387a196715371a3414031a6217621a9409740914043a761a5a67587a390a3a273a073507375a182a1a471a341a621))).map Grid.toRows)
private def box27686_31_gram2384_run0 : Option (Grid 12) := box27686_31_gram2384_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2384_run0_eq : (box27686_31_gram2382_right.bind (run row27686Orientation.signs 32 0x97617631769063a960a996b898b69671862176216321974086b996b898b661a590a398738273217391439671a6218621762132a0a9409740914086b996b843a761a587a390a39873a273827381739143605287a19671a051a34150314031a62186217621a9409740914086b943a761a587a390a39873a273827352738173a07387a196715371a3414031a6217621a9409740914043a761a5a67587a390a3a273a073507375a182a1a471a341a621)) = box27686_31_gram2384_run0 := by decide +kernel

private def box27686_31_gram2384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2384_run0.bind (run row27686Orientation.signs 32 0x97617631769063a960a996b898b69671862176216321974086b996b898b661a590a398738273217391439671a6218621762132a0a9409740914086b996b843a761a587a390a39873a273827381739143605287a19671a051a34150314031a62186217621a9409740914086b943a7))).map Grid.toRows)
private def box27686_31_gram2384_run32 : Option (Grid 12) := box27686_31_gram2384_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2384_run32_eq : (box27686_31_gram2384_run0.bind (run row27686Orientation.signs 32 0x97617631769063a960a996b898b69671862176216321974086b996b898b661a590a398738273217391439671a6218621762132a0a9409740914086b996b843a761a587a390a39873a273827381739143605287a19671a051a34150314031a62186217621a9409740914086b943a7)) = box27686_31_gram2384_run32 := by decide +kernel

private def box27686_31_gram2384_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2384_run32.bind (run row27686Orientation.signs 23 0x97617631769063a960a996b898b69671862176216321974086b996b898b661a590a398738273217391439671a621))).map Grid.toRows)
private def box27686_31_gram2384_run64 : Option (Grid 12) := box27686_31_gram2384_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2384_run64_eq : (box27686_31_gram2384_run32.bind (run row27686Orientation.signs 23 0x97617631769063a960a996b898b69671862176216321974086b996b898b661a590a398738273217391439671a621)) = box27686_31_gram2384_run64 := by decide +kernel

private theorem box27686_31_gram2384_run : box27686_31_gram2382_right.bind (run row27686Orientation.signs 87 0x97617631769063a960a996b898b69671862176216321974086b996b898b661a590a398738273217391439671a6218621762132a0a9409740914086b996b843a761a587a390a39873a273827381739143605287a19671a051a34150314031a62186217621a9409740914086b943a761a587a390a39873a273827352738173a07387a196715371a3414031a6217621a9409740914043a761a5a67587a390a3a273a073507375a182a1a471a341a621) = box27686_31_gram2384_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x97617631769063a960a996b898b69671862176216321974086b996b898b661a590a398738273217391439671a6218621762132a0a9409740914086b996b843a761a587a390a39873a273827381739143605287a19671a051a34150314031a62186217621a9409740914086b943a761a587a390a39873a273827352738173a07387a196715371a3414031a6217621a9409740914043a761a5a67587a390a3a273a073507375a182a1a471a341a621 box27686_31_gram2384_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x97617631769063a960a996b898b69671862176216321974086b996b898b661a590a398738273217391439671a6218621762132a0a9409740914086b996b843a761a587a390a39873a273827381739143605287a19671a051a34150314031a62186217621a9409740914086b943a7 box27686_31_gram2384_run32_eq (box27686_31_gram2384_run64_eq))

def box27686_31_gram2384 : Tree 12 := .close 87 0x97617631769063a960a996b898b69671862176216321974086b996b898b661a590a398738273217391439671a6218621762132a0a9409740914086b996b843a761a587a390a39873a273827381739143605287a19671a051a34150314031a62186217621a9409740914086b943a761a587a390a39873a273827352738173a07387a196715371a3414031a6217621a9409740914043a761a5a67587a390a3a273a073507375a182a1a471a341a621
private theorem box27686_31_gram2384_checked : box27686_31_gram2384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2382_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2384_run (by decide +kernel)

def box27686_31_gram2382 : Tree 12 := .split 51 0x61a5a62161a5987376a29731a6219740914061a590a39731a621a94061a590a3a621a94061a590a3a621a94061a590a3a653635298408493a273827352732173a07380738471a34140313270a940984084a787a3a073807391436372a3715371437170313270 1 10 (136869301531349) box27686_31_gram2383 box27686_31_gram2384
private theorem box27686_31_gram2382_checked : box27686_31_gram2382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2381_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2382_run box27686_31_gram2382_left_eq box27686_31_gram2382_right_eq box27686_31_gram2383_checked box27686_31_gram2384_checked

private def box27686_31_gram2385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2381_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5987376a2a6219740914061a5a62161a59731a621984061a590a38493a27382732173a65363528471503140313270a940984084a787a35273a0738073507391436372a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram2385_run0 : Option (Grid 12) := box27686_31_gram2385_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2385_run0_eq : (box27686_31_gram2381_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5987376a2a6219740914061a5a62161a59731a621984061a590a38493a27382732173a65363528471503140313270a940984084a787a35273a0738073507391436372a3715371437170313270)) = box27686_31_gram2385_run0 := by decide +kernel

private def box27686_31_gram2385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2385_run0.bind (run row27686Orientation.signs 15 0x61a5a62161a5a62161a5a62161a5a62161a5987376a2a6219740914061a5))).map Grid.toRows)
private def box27686_31_gram2385_run32 : Option (Grid 12) := box27686_31_gram2385_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2385_run32_eq : (box27686_31_gram2385_run0.bind (run row27686Orientation.signs 15 0x61a5a62161a5a62161a5a62161a5a62161a5987376a2a6219740914061a5)) = box27686_31_gram2385_run32 := by decide +kernel

private theorem box27686_31_gram2385_run : box27686_31_gram2381_right.bind (run row27686Orientation.signs 47 0x61a5a62161a5a62161a5a62161a5a62161a5987376a2a6219740914061a5a62161a59731a621984061a590a38493a27382732173a65363528471503140313270a940984084a787a35273a0738073507391436372a3715371437170313270) = box27686_31_gram2385_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x61a5a62161a5a62161a5a62161a5a62161a5987376a2a6219740914061a5a62161a59731a621984061a590a38493a27382732173a65363528471503140313270a940984084a787a35273a0738073507391436372a3715371437170313270 box27686_31_gram2385_run0_eq (box27686_31_gram2385_run32_eq)

private def box27686_31_gram2385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2385_run32 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2385_left : Option (Grid 12) := box27686_31_gram2385_leftRows.map Grid.ofRows
private theorem box27686_31_gram2385_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2385_run32 0 0 1 10 (136869301531349) false = box27686_31_gram2385_left := by decide +kernel

private def box27686_31_gram2385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2385_run32 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2385_right : Option (Grid 12) := box27686_31_gram2385_rightRows.map Grid.ofRows
private theorem box27686_31_gram2385_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2385_run32 0 0 1 10 (136869301531349) true = box27686_31_gram2385_right := by decide +kernel

private def box27686_31_gram2386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2385_left.bind (run row27686Orientation.signs 32 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a587a381939873a2738273527396715371a341a6218621762182709740914086b961a597a387a390a380a3a983a273a073807375a182a19671a471a371a341a6217621))).map Grid.toRows)
private def box27686_31_gram2386_run0 : Option (Grid 12) := box27686_31_gram2386_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2386_run0_eq : (box27686_31_gram2385_left.bind (run row27686Orientation.signs 32 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a587a381939873a2738273527396715371a341a6218621762182709740914086b961a597a387a390a380a3a983a273a073807375a182a19671a471a371a341a6217621)) = box27686_31_gram2386_run0 := by decide +kernel

private def box27686_31_gram2386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2386_run0.bind (run row27686Orientation.signs 16 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a587a3))).map Grid.toRows)
private def box27686_31_gram2386_run32 : Option (Grid 12) := box27686_31_gram2386_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2386_run32_eq : (box27686_31_gram2386_run0.bind (run row27686Orientation.signs 16 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a587a3)) = box27686_31_gram2386_run32 := by decide +kernel

private theorem box27686_31_gram2386_run : box27686_31_gram2385_left.bind (run row27686Orientation.signs 48 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a587a381939873a2738273527396715371a341a6218621762182709740914086b961a597a387a390a380a3a983a273a073807375a182a19671a471a371a341a6217621) = box27686_31_gram2386_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a587a381939873a2738273527396715371a341a6218621762182709740914086b961a597a387a390a380a3a983a273a073807375a182a19671a471a371a341a6217621 box27686_31_gram2386_run0_eq (box27686_31_gram2386_run32_eq)

def box27686_31_gram2386 : Tree 12 := .close 48 0x218661a5216582a3a2738173a382618287328261a621862186b996b861a587a381939873a2738273527396715371a341a6218621762182709740914086b961a597a387a390a380a3a983a273a073807375a182a19671a471a371a341a6217621
private theorem box27686_31_gram2386_checked : box27686_31_gram2386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2385_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2386_run (by decide +kernel)

private def box27686_31_gram2387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2385_right.bind (run row27686Orientation.signs 32 0xa98398739863a3826372769196718261a9409740914086b963a996b898b661a590a3819398738273914396714031a621862176216321a9409740914086b943a761a587a390a381939873a2738273a07391439671a3414031a6217621a9409740914043a761a5a67587a390a3a983a273a07375a182a1a471a051a341a621))).map Grid.toRows)
private def box27686_31_gram2387_run0 : Option (Grid 12) := box27686_31_gram2387_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2387_run0_eq : (box27686_31_gram2385_right.bind (run row27686Orientation.signs 32 0xa98398739863a3826372769196718261a9409740914086b963a996b898b661a590a3819398738273914396714031a621862176216321a9409740914086b943a761a587a390a381939873a2738273a07391439671a3414031a6217621a9409740914043a761a5a67587a390a3a983a273a07375a182a1a471a051a341a621)) = box27686_31_gram2387_run0 := by decide +kernel

private def box27686_31_gram2387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2387_run0.bind (run row27686Orientation.signs 31 0xa98398739863a3826372769196718261a9409740914086b963a996b898b661a590a3819398738273914396714031a621862176216321a9409740914086b9))).map Grid.toRows)
private def box27686_31_gram2387_run32 : Option (Grid 12) := box27686_31_gram2387_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2387_run32_eq : (box27686_31_gram2387_run0.bind (run row27686Orientation.signs 31 0xa98398739863a3826372769196718261a9409740914086b963a996b898b661a590a3819398738273914396714031a621862176216321a9409740914086b9)) = box27686_31_gram2387_run32 := by decide +kernel

private theorem box27686_31_gram2387_run : box27686_31_gram2385_right.bind (run row27686Orientation.signs 63 0xa98398739863a3826372769196718261a9409740914086b963a996b898b661a590a3819398738273914396714031a621862176216321a9409740914086b943a761a587a390a381939873a2738273a07391439671a3414031a6217621a9409740914043a761a5a67587a390a3a983a273a07375a182a1a471a051a341a621) = box27686_31_gram2387_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xa98398739863a3826372769196718261a9409740914086b963a996b898b661a590a3819398738273914396714031a621862176216321a9409740914086b943a761a587a390a381939873a2738273a07391439671a3414031a6217621a9409740914043a761a5a67587a390a3a983a273a07375a182a1a471a051a341a621 box27686_31_gram2387_run0_eq (box27686_31_gram2387_run32_eq)

def box27686_31_gram2387 : Tree 12 := .close 63 0xa98398739863a3826372769196718261a9409740914086b963a996b898b661a590a3819398738273914396714031a621862176216321a9409740914086b943a761a587a390a381939873a2738273a07391439671a3414031a6217621a9409740914043a761a5a67587a390a3a983a273a07375a182a1a471a051a341a621
private theorem box27686_31_gram2387_checked : box27686_31_gram2387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2385_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2387_run (by decide +kernel)

def box27686_31_gram2385 : Tree 12 := .split 47 0x61a5a62161a5a62161a5a62161a5a62161a5987376a2a6219740914061a5a62161a59731a621984061a590a38493a27382732173a65363528471503140313270a940984084a787a35273a0738073507391436372a3715371437170313270 1 10 (136869301531349) box27686_31_gram2386 box27686_31_gram2387
private theorem box27686_31_gram2385_checked : box27686_31_gram2385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2381_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2385_run box27686_31_gram2385_left_eq box27686_31_gram2385_right_eq box27686_31_gram2386_checked box27686_31_gram2387_checked

def box27686_31_gram2381 : Tree 12 := .split 8 0x87a3a341403187a175a1a47143717031 3 7 (28094819297768) box27686_31_gram2382 box27686_31_gram2385
private theorem box27686_31_gram2381_checked : box27686_31_gram2381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2373_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2381_run box27686_31_gram2381_left_eq box27686_31_gram2381_right_eq box27686_31_gram2382_checked box27686_31_gram2385_checked

def box27686_31_gram2373 : Tree 12 := .split 0 0x0 1 7 (-84797596348971) box27686_31_gram2374 box27686_31_gram2381
theorem box27686_31_gram2373_checked : box27686_31_gram2373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2365_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2373_run box27686_31_gram2373_left_eq box27686_31_gram2373_right_eq box27686_31_gram2374_checked box27686_31_gram2381_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
