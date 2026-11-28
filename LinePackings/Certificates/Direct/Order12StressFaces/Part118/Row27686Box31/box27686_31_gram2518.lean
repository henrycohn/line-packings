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
private theorem box27686_31_gram2518_run : box27686_31_gram2510_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2510_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2510_right

private def box27686_31_gram2518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2510_right 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram2518_left : Option (Grid 12) := box27686_31_gram2518_leftRows.map Grid.ofRows
private theorem box27686_31_gram2518_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2510_right 0 0 1 7 (-84797596348971) false = box27686_31_gram2518_left := by decide +kernel

private def box27686_31_gram2518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2510_right 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram2518_right : Option (Grid 12) := box27686_31_gram2518_rightRows.map Grid.ofRows
private theorem box27686_31_gram2518_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2510_right 0 0 1 7 (-84797596348971) true = box27686_31_gram2518_right := by decide +kernel

private def box27686_31_gram2519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2518_left.bind (run row27686Orientation.signs 14 0xa051984084a787a380a3a073a3414031507375a1a471637143717031))).map Grid.toRows)
private def box27686_31_gram2519_run0 : Option (Grid 12) := box27686_31_gram2519_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2519_run0_eq : (box27686_31_gram2518_left.bind (run row27686Orientation.signs 14 0xa051984084a787a380a3a073a3414031507375a1a471637143717031)) = box27686_31_gram2519_run0 := by decide +kernel

private theorem box27686_31_gram2519_run : box27686_31_gram2518_left.bind (run row27686Orientation.signs 14 0xa051984084a787a380a3a073a3414031507375a1a471637143717031) = box27686_31_gram2519_run0 :=
  box27686_31_gram2519_run0_eq

private def box27686_31_gram2519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2519_run0 0 0 3 7 (51527598439919) false).map Grid.toRows)
private def box27686_31_gram2519_left : Option (Grid 12) := box27686_31_gram2519_leftRows.map Grid.ofRows
private theorem box27686_31_gram2519_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2519_run0 0 0 3 7 (51527598439919) false = box27686_31_gram2519_left := by decide +kernel

private def box27686_31_gram2519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2519_run0 0 0 3 7 (51527598439919) true).map Grid.toRows)
private def box27686_31_gram2519_right : Option (Grid 12) := box27686_31_gram2519_rightRows.map Grid.ofRows
private theorem box27686_31_gram2519_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2519_run0 0 0 3 7 (51527598439919) true = box27686_31_gram2519_right := by decide +kernel

private def box27686_31_gram2520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2519_left.bind (run row27686Orientation.signs 26 0xb183a940b39887938193987390739740914097a387a3a9832173a07390436372a341403132a03270a94084939143537143717031))).map Grid.toRows)
private def box27686_31_gram2520_run0 : Option (Grid 12) := box27686_31_gram2520_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2520_run0_eq : (box27686_31_gram2519_left.bind (run row27686Orientation.signs 26 0xb183a940b39887938193987390739740914097a387a3a9832173a07390436372a341403132a03270a94084939143537143717031)) = box27686_31_gram2520_run0 := by decide +kernel

private theorem box27686_31_gram2520_run : box27686_31_gram2519_left.bind (run row27686Orientation.signs 26 0xb183a940b39887938193987390739740914097a387a3a9832173a07390436372a341403132a03270a94084939143537143717031) = box27686_31_gram2520_run0 :=
  box27686_31_gram2520_run0_eq

private def box27686_31_gram2520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2520_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2520_left : Option (Grid 12) := box27686_31_gram2520_leftRows.map Grid.ofRows
private theorem box27686_31_gram2520_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2520_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2520_left := by decide +kernel

private def box27686_31_gram2520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2520_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2520_right : Option (Grid 12) := box27686_31_gram2520_rightRows.map Grid.ofRows
private theorem box27686_31_gram2520_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2520_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2520_right := by decide +kernel

private def box27686_31_gram2521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2520_left.bind (run row27686Orientation.signs 32 0xb753b562b732b281b261826132a086b9b398b19852b661a5b265b184917498a396a3b2a38193a98397839873b573a273827352739173a073a6536352ba81b78184715371a34132a0a9409740b398b198a675b794917498a397a387a390a3a983527375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2521_run0 : Option (Grid 12) := box27686_31_gram2521_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2521_run0_eq : (box27686_31_gram2520_left.bind (run row27686Orientation.signs 32 0xb753b562b732b281b261826132a086b9b398b19852b661a5b265b184917498a396a3b2a38193a98397839873b573a273827352739173a073a6536352ba81b78184715371a34132a0a9409740b398b198a675b794917498a397a387a390a3a983527375a1a471a051a341)) = box27686_31_gram2521_run0 := by decide +kernel

private def box27686_31_gram2521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2521_run0.bind (run row27686Orientation.signs 21 0xb753b562b732b281b261826132a086b9b398b19852b661a5b265b184917498a396a3b2a38193a9839783))).map Grid.toRows)
private def box27686_31_gram2521_run32 : Option (Grid 12) := box27686_31_gram2521_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2521_run32_eq : (box27686_31_gram2521_run0.bind (run row27686Orientation.signs 21 0xb753b562b732b281b261826132a086b9b398b19852b661a5b265b184917498a396a3b2a38193a9839783)) = box27686_31_gram2521_run32 := by decide +kernel

private theorem box27686_31_gram2521_run : box27686_31_gram2520_left.bind (run row27686Orientation.signs 53 0xb753b562b732b281b261826132a086b9b398b19852b661a5b265b184917498a396a3b2a38193a98397839873b573a273827352739173a073a6536352ba81b78184715371a34132a0a9409740b398b198a675b794917498a397a387a390a3a983527375a1a471a051a341) = box27686_31_gram2521_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb753b562b732b281b261826132a086b9b398b19852b661a5b265b184917498a396a3b2a38193a98397839873b573a273827352739173a073a6536352ba81b78184715371a34132a0a9409740b398b198a675b794917498a397a387a390a3a983527375a1a471a051a341 box27686_31_gram2521_run0_eq (box27686_31_gram2521_run32_eq)

def box27686_31_gram2521 : Tree 12 := .close 53 0xb753b562b732b281b261826132a086b9b398b19852b661a5b265b184917498a396a3b2a38193a98397839873b573a273827352739173a073a6536352ba81b78184715371a34132a0a9409740b398b198a675b794917498a397a387a390a3a983527375a1a471a051a341
private theorem box27686_31_gram2521_checked : box27686_31_gram2521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2520_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2521_run (by decide +kernel)

private def box27686_31_gram2522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2520_right.bind (run row27686Orientation.signs 32 0x862186b996b861a598a396a382736352a621862132a0a94086b961a598a387a396a390a38193a983a273827352739173a65363525371a34132a0a67597a387a3a9835273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2522_run0 : Option (Grid 12) := box27686_31_gram2522_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2522_run0_eq : (box27686_31_gram2520_right.bind (run row27686Orientation.signs 32 0x862186b996b861a598a396a382736352a621862132a0a94086b961a598a387a396a390a38193a983a273827352739173a65363525371a34132a0a67597a387a3a9835273a07375a1a471a051a341)) = box27686_31_gram2522_run0 := by decide +kernel

private def box27686_31_gram2522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2522_run0.bind (run row27686Orientation.signs 7 0x862186b996b861a598a396a38273))).map Grid.toRows)
private def box27686_31_gram2522_run32 : Option (Grid 12) := box27686_31_gram2522_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2522_run32_eq : (box27686_31_gram2522_run0.bind (run row27686Orientation.signs 7 0x862186b996b861a598a396a38273)) = box27686_31_gram2522_run32 := by decide +kernel

private theorem box27686_31_gram2522_run : box27686_31_gram2520_right.bind (run row27686Orientation.signs 39 0x862186b996b861a598a396a382736352a621862132a0a94086b961a598a387a396a390a38193a983a273827352739173a65363525371a34132a0a67597a387a3a9835273a07375a1a471a051a341) = box27686_31_gram2522_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x862186b996b861a598a396a382736352a621862132a0a94086b961a598a387a396a390a38193a983a273827352739173a65363525371a34132a0a67597a387a3a9835273a07375a1a471a051a341 box27686_31_gram2522_run0_eq (box27686_31_gram2522_run32_eq)

def box27686_31_gram2522 : Tree 12 := .close 39 0x862186b996b861a598a396a382736352a621862132a0a94086b961a598a387a396a390a38193a983a273827352739173a65363525371a34132a0a67597a387a3a9835273a07375a1a471a051a341
private theorem box27686_31_gram2522_checked : box27686_31_gram2522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2520_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2522_run (by decide +kernel)

def box27686_31_gram2520 : Tree 12 := .split 26 0xb183a940b39887938193987390739740914097a387a3a9832173a07390436372a341403132a03270a94084939143537143717031 1 10 (136869301531349) box27686_31_gram2521 box27686_31_gram2522
private theorem box27686_31_gram2520_checked : box27686_31_gram2520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2519_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2520_run box27686_31_gram2520_left_eq box27686_31_gram2520_right_eq box27686_31_gram2521_checked box27686_31_gram2522_checked

private def box27686_31_gram2523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2519_right.bind (run row27686Orientation.signs 12 0x9873974097a3217363723270a94063715371437132717031))).map Grid.toRows)
private def box27686_31_gram2523_run0 : Option (Grid 12) := box27686_31_gram2523_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2523_run0_eq : (box27686_31_gram2519_right.bind (run row27686Orientation.signs 12 0x9873974097a3217363723270a94063715371437132717031)) = box27686_31_gram2523_run0 := by decide +kernel

private theorem box27686_31_gram2523_run : box27686_31_gram2519_right.bind (run row27686Orientation.signs 12 0x9873974097a3217363723270a94063715371437132717031) = box27686_31_gram2523_run0 :=
  box27686_31_gram2523_run0_eq

private def box27686_31_gram2523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2523_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2523_left : Option (Grid 12) := box27686_31_gram2523_leftRows.map Grid.ofRows
private theorem box27686_31_gram2523_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2523_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2523_left := by decide +kernel

private def box27686_31_gram2523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2523_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2523_right : Option (Grid 12) := box27686_31_gram2523_rightRows.map Grid.ofRows
private theorem box27686_31_gram2523_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2523_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2523_right := by decide +kernel

private def box27686_31_gram2524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2523_left.bind (run row27686Orientation.signs 32 0x862186b996b861a598a396a38261a621862121a0a94086b961a598a396a390a38193a27382739173a073a65363525371a341a940a675917497a387a390a3a983527375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2524_run0 : Option (Grid 12) := box27686_31_gram2524_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2524_run0_eq : (box27686_31_gram2523_left.bind (run row27686Orientation.signs 32 0x862186b996b861a598a396a38261a621862121a0a94086b961a598a396a390a38193a27382739173a073a65363525371a341a940a675917497a387a390a3a983527375a1a471a051a341)) = box27686_31_gram2524_run0 := by decide +kernel

private def box27686_31_gram2524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2524_run0.bind (run row27686Orientation.signs 5 0x862186b996b861a598a3))).map Grid.toRows)
private def box27686_31_gram2524_run32 : Option (Grid 12) := box27686_31_gram2524_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2524_run32_eq : (box27686_31_gram2524_run0.bind (run row27686Orientation.signs 5 0x862186b996b861a598a3)) = box27686_31_gram2524_run32 := by decide +kernel

private theorem box27686_31_gram2524_run : box27686_31_gram2523_left.bind (run row27686Orientation.signs 37 0x862186b996b861a598a396a38261a621862121a0a94086b961a598a396a390a38193a27382739173a073a65363525371a341a940a675917497a387a390a3a983527375a1a471a051a341) = box27686_31_gram2524_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x862186b996b861a598a396a38261a621862121a0a94086b961a598a396a390a38193a27382739173a073a65363525371a341a940a675917497a387a390a3a983527375a1a471a051a341 box27686_31_gram2524_run0_eq (box27686_31_gram2524_run32_eq)

def box27686_31_gram2524 : Tree 12 := .close 37 0x862186b996b861a598a396a38261a621862121a0a94086b961a598a396a390a38193a27382739173a073a65363525371a341a940a675917497a387a390a3a983527375a1a471a051a341
private theorem box27686_31_gram2524_checked : box27686_31_gram2524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2523_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2524_run (by decide +kernel)

private def box27686_31_gram2525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2523_right.bind (run row27686Orientation.signs 32 0x81626132826186b963a996b861a598a396a382736352a621862121a0a94086b961a598a387a396a38193a983827352739173a073a65363525371a341a9409740a67597a387a390a3a983a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2525_run0 : Option (Grid 12) := box27686_31_gram2525_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2525_run0_eq : (box27686_31_gram2523_right.bind (run row27686Orientation.signs 32 0x81626132826186b963a996b861a598a396a382736352a621862121a0a94086b961a598a387a396a38193a983827352739173a073a65363525371a341a9409740a67597a387a390a3a983a2735273a07375a1a471a051a341)) = box27686_31_gram2525_run0 := by decide +kernel

private def box27686_31_gram2525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2525_run0.bind (run row27686Orientation.signs 12 0x81626132826186b963a996b861a598a396a382736352a621))).map Grid.toRows)
private def box27686_31_gram2525_run32 : Option (Grid 12) := box27686_31_gram2525_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2525_run32_eq : (box27686_31_gram2525_run0.bind (run row27686Orientation.signs 12 0x81626132826186b963a996b861a598a396a382736352a621)) = box27686_31_gram2525_run32 := by decide +kernel

private theorem box27686_31_gram2525_run : box27686_31_gram2523_right.bind (run row27686Orientation.signs 44 0x81626132826186b963a996b861a598a396a382736352a621862121a0a94086b961a598a387a396a38193a983827352739173a073a65363525371a341a9409740a67597a387a390a3a983a2735273a07375a1a471a051a341) = box27686_31_gram2525_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x81626132826186b963a996b861a598a396a382736352a621862121a0a94086b961a598a387a396a38193a983827352739173a073a65363525371a341a9409740a67597a387a390a3a983a2735273a07375a1a471a051a341 box27686_31_gram2525_run0_eq (box27686_31_gram2525_run32_eq)

def box27686_31_gram2525 : Tree 12 := .close 44 0x81626132826186b963a996b861a598a396a382736352a621862121a0a94086b961a598a387a396a38193a983827352739173a073a65363525371a341a9409740a67597a387a390a3a983a2735273a07375a1a471a051a341
private theorem box27686_31_gram2525_checked : box27686_31_gram2525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2523_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2525_run (by decide +kernel)

def box27686_31_gram2523 : Tree 12 := .split 12 0x9873974097a3217363723270a94063715371437132717031 1 10 (136869301531349) box27686_31_gram2524 box27686_31_gram2525
private theorem box27686_31_gram2523_checked : box27686_31_gram2523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2519_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2523_run box27686_31_gram2523_left_eq box27686_31_gram2523_right_eq box27686_31_gram2524_checked box27686_31_gram2525_checked

def box27686_31_gram2519 : Tree 12 := .split 14 0xa051984084a787a380a3a073a3414031507375a1a471637143717031 3 7 (51527598439919) box27686_31_gram2520 box27686_31_gram2523
private theorem box27686_31_gram2519_checked : box27686_31_gram2519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2518_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2519_run box27686_31_gram2519_left_eq box27686_31_gram2519_right_eq box27686_31_gram2520_checked box27686_31_gram2523_checked

private def box27686_31_gram2526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2518_right.bind (run row27686Orientation.signs 7 0x97314031507375a1a47163714371))).map Grid.toRows)
private def box27686_31_gram2526_run0 : Option (Grid 12) := box27686_31_gram2526_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2526_run0_eq : (box27686_31_gram2518_right.bind (run row27686Orientation.signs 7 0x97314031507375a1a47163714371)) = box27686_31_gram2526_run0 := by decide +kernel

private theorem box27686_31_gram2526_run : box27686_31_gram2518_right.bind (run row27686Orientation.signs 7 0x97314031507375a1a47163714371) = box27686_31_gram2526_run0 :=
  box27686_31_gram2526_run0_eq

private def box27686_31_gram2526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2526_run0 0 0 3 7 (51527598439919) false).map Grid.toRows)
private def box27686_31_gram2526_left : Option (Grid 12) := box27686_31_gram2526_leftRows.map Grid.ofRows
private theorem box27686_31_gram2526_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2526_run0 0 0 3 7 (51527598439919) false = box27686_31_gram2526_left := by decide +kernel

private def box27686_31_gram2526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2526_run0 0 0 3 7 (51527598439919) true).map Grid.toRows)
private def box27686_31_gram2526_right : Option (Grid 12) := box27686_31_gram2526_rightRows.map Grid.ofRows
private theorem box27686_31_gram2526_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2526_run0 0 0 3 7 (51527598439919) true = box27686_31_gram2526_right := by decide +kernel

private def box27686_31_gram2527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2526_left.bind (run row27686Orientation.signs 22 0x98409740914084a787a38493217380736372a34140313270984084a787a3807391439043a371537143717031))).map Grid.toRows)
private def box27686_31_gram2527_run0 : Option (Grid 12) := box27686_31_gram2527_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2527_run0_eq : (box27686_31_gram2526_left.bind (run row27686Orientation.signs 22 0x98409740914084a787a38493217380736372a34140313270984084a787a3807391439043a371537143717031)) = box27686_31_gram2527_run0 := by decide +kernel

private theorem box27686_31_gram2527_run : box27686_31_gram2526_left.bind (run row27686Orientation.signs 22 0x98409740914084a787a38493217380736372a34140313270984084a787a3807391439043a371537143717031) = box27686_31_gram2527_run0 :=
  box27686_31_gram2527_run0_eq

private def box27686_31_gram2527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2527_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2527_left : Option (Grid 12) := box27686_31_gram2527_leftRows.map Grid.ofRows
private theorem box27686_31_gram2527_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2527_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2527_left := by decide +kernel

private def box27686_31_gram2527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2527_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2527_right : Option (Grid 12) := box27686_31_gram2527_rightRows.map Grid.ofRows
private theorem box27686_31_gram2527_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2527_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2527_right := by decide +kernel

private def box27686_31_gram2528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2527_left.bind (run row27686Orientation.signs 32 0x216552736182826186b996b861a598a396a382736352a621862132a0a94086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a34132a0a940a67587a35273a07375a182a1a471a371a341))).map Grid.toRows)
private def box27686_31_gram2528_run0 : Option (Grid 12) := box27686_31_gram2528_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2528_run0_eq : (box27686_31_gram2527_left.bind (run row27686Orientation.signs 32 0x216552736182826186b996b861a598a396a382736352a621862132a0a94086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a34132a0a940a67587a35273a07375a182a1a471a371a341)) = box27686_31_gram2528_run0 := by decide +kernel

private def box27686_31_gram2528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2528_run0.bind (run row27686Orientation.signs 11 0x216552736182826186b996b861a598a396a382736352))).map Grid.toRows)
private def box27686_31_gram2528_run32 : Option (Grid 12) := box27686_31_gram2528_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2528_run32_eq : (box27686_31_gram2528_run0.bind (run row27686Orientation.signs 11 0x216552736182826186b996b861a598a396a382736352)) = box27686_31_gram2528_run32 := by decide +kernel

private theorem box27686_31_gram2528_run : box27686_31_gram2527_left.bind (run row27686Orientation.signs 43 0x216552736182826186b996b861a598a396a382736352a621862132a0a94086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a34132a0a940a67587a35273a07375a182a1a471a371a341) = box27686_31_gram2528_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x216552736182826186b996b861a598a396a382736352a621862132a0a94086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a34132a0a940a67587a35273a07375a182a1a471a371a341 box27686_31_gram2528_run0_eq (box27686_31_gram2528_run32_eq)

def box27686_31_gram2528 : Tree 12 := .close 43 0x216552736182826186b996b861a598a396a382736352a621862132a0a94086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a34132a0a940a67587a35273a07375a182a1a471a371a341
private theorem box27686_31_gram2528_checked : box27686_31_gram2528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2527_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2528_run (by decide +kernel)

private def box27686_31_gram2529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2527_right.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b996b861a587a396a38193a9839783987382739143904376926352a3414031a621862132a0a9409740914086b943a761a587a396a392a382a38193a9839873a27382735273a073a653904363525371a341403132a0a94043a7a67587a35273a07375a182a1a471a341))).map Grid.toRows)
private def box27686_31_gram2529_run0 : Option (Grid 12) := box27686_31_gram2529_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2529_run0_eq : (box27686_31_gram2527_right.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b996b861a587a396a38193a9839783987382739143904376926352a3414031a621862132a0a9409740914086b943a761a587a396a392a382a38193a9839873a27382735273a073a653904363525371a341403132a0a94043a7a67587a35273a07375a182a1a471a341)) = box27686_31_gram2529_run0 := by decide +kernel

private def box27686_31_gram2529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2529_run0.bind (run row27686Orientation.signs 29 0x96b898b698739671862176219740914086b996b861a587a396a38193a9839783987382739143904376926352a3414031a621862132a0a9409740))).map Grid.toRows)
private def box27686_31_gram2529_run32 : Option (Grid 12) := box27686_31_gram2529_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2529_run32_eq : (box27686_31_gram2529_run0.bind (run row27686Orientation.signs 29 0x96b898b698739671862176219740914086b996b861a587a396a38193a9839783987382739143904376926352a3414031a621862132a0a9409740)) = box27686_31_gram2529_run32 := by decide +kernel

private theorem box27686_31_gram2529_run : box27686_31_gram2527_right.bind (run row27686Orientation.signs 61 0x96b898b698739671862176219740914086b996b861a587a396a38193a9839783987382739143904376926352a3414031a621862132a0a9409740914086b943a761a587a396a392a382a38193a9839873a27382735273a073a653904363525371a341403132a0a94043a7a67587a35273a07375a182a1a471a341) = box27686_31_gram2529_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x96b898b698739671862176219740914086b996b861a587a396a38193a9839783987382739143904376926352a3414031a621862132a0a9409740914086b943a761a587a396a392a382a38193a9839873a27382735273a073a653904363525371a341403132a0a94043a7a67587a35273a07375a182a1a471a341 box27686_31_gram2529_run0_eq (box27686_31_gram2529_run32_eq)

def box27686_31_gram2529 : Tree 12 := .close 61 0x96b898b698739671862176219740914086b996b861a587a396a38193a9839783987382739143904376926352a3414031a621862132a0a9409740914086b943a761a587a396a392a382a38193a9839873a27382735273a073a653904363525371a341403132a0a94043a7a67587a35273a07375a182a1a471a341
private theorem box27686_31_gram2529_checked : box27686_31_gram2529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2527_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2529_run (by decide +kernel)

def box27686_31_gram2527 : Tree 12 := .split 22 0x98409740914084a787a38493217380736372a34140313270984084a787a3807391439043a371537143717031 1 10 (136869301531349) box27686_31_gram2528 box27686_31_gram2529
private theorem box27686_31_gram2527_checked : box27686_31_gram2527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2526_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2527_run box27686_31_gram2527_left_eq box27686_31_gram2527_right_eq box27686_31_gram2528_checked box27686_31_gram2529_checked

private def box27686_31_gram2530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2526_right.bind (run row27686Orientation.signs 12 0x974021736372503140313270914390436371537143717031))).map Grid.toRows)
private def box27686_31_gram2530_run0 : Option (Grid 12) := box27686_31_gram2530_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2530_run0_eq : (box27686_31_gram2526_right.bind (run row27686Orientation.signs 12 0x974021736372503140313270914390436371537143717031)) = box27686_31_gram2530_run0 := by decide +kernel

private theorem box27686_31_gram2530_run : box27686_31_gram2526_right.bind (run row27686Orientation.signs 12 0x974021736372503140313270914390436371537143717031) = box27686_31_gram2530_run0 :=
  box27686_31_gram2530_run0_eq

private def box27686_31_gram2530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2530_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2530_left : Option (Grid 12) := box27686_31_gram2530_leftRows.map Grid.ofRows
private theorem box27686_31_gram2530_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2530_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2530_left := by decide +kernel

private def box27686_31_gram2530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2530_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2530_right : Option (Grid 12) := box27686_31_gram2530_rightRows.map Grid.ofRows
private theorem box27686_31_gram2530_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2530_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2530_right := by decide +kernel

private def box27686_31_gram2531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2530_left.bind (run row27686Orientation.signs 32 0x98b6967598a3978395627632967195718621762192a032a0a9409740914086b963a996b861a598a387a396a392a38193a983978382739143904376926352a051a34150314031a621862192a032a0a940914086b943a761a598a387a396a392a390a38193a9839873a27382735273a073a65363525371a34132a0a940984084a7a67587a380a3527375a182a1a471a371a051a341))).map Grid.toRows)
private def box27686_31_gram2531_run0 : Option (Grid 12) := box27686_31_gram2531_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2531_run0_eq : (box27686_31_gram2530_left.bind (run row27686Orientation.signs 32 0x98b6967598a3978395627632967195718621762192a032a0a9409740914086b963a996b861a598a387a396a392a38193a983978382739143904376926352a051a34150314031a621862192a032a0a940914086b943a761a598a387a396a392a390a38193a9839873a27382735273a073a65363525371a34132a0a940984084a7a67587a380a3527375a182a1a471a371a051a341)) = box27686_31_gram2531_run0 := by decide +kernel

private def box27686_31_gram2531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2531_run0.bind (run row27686Orientation.signs 32 0x98b6967598a3978395627632967195718621762192a032a0a9409740914086b963a996b861a598a387a396a392a38193a983978382739143904376926352a051a34150314031a621862192a032a0a940914086b9))).map Grid.toRows)
private def box27686_31_gram2531_run32 : Option (Grid 12) := box27686_31_gram2531_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2531_run32_eq : (box27686_31_gram2531_run0.bind (run row27686Orientation.signs 32 0x98b6967598a3978395627632967195718621762192a032a0a9409740914086b963a996b861a598a387a396a392a38193a983978382739143904376926352a051a34150314031a621862192a032a0a940914086b9)) = box27686_31_gram2531_run32 := by decide +kernel

private def box27686_31_gram2531_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2531_run32.bind (run row27686Orientation.signs 10 0x98b6967598a39783956276329671957186217621))).map Grid.toRows)
private def box27686_31_gram2531_run64 : Option (Grid 12) := box27686_31_gram2531_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2531_run64_eq : (box27686_31_gram2531_run32.bind (run row27686Orientation.signs 10 0x98b6967598a39783956276329671957186217621)) = box27686_31_gram2531_run64 := by decide +kernel

private theorem box27686_31_gram2531_run : box27686_31_gram2530_left.bind (run row27686Orientation.signs 74 0x98b6967598a3978395627632967195718621762192a032a0a9409740914086b963a996b861a598a387a396a392a38193a983978382739143904376926352a051a34150314031a621862192a032a0a940914086b943a761a598a387a396a392a390a38193a9839873a27382735273a073a65363525371a34132a0a940984084a7a67587a380a3527375a182a1a471a371a051a341) = box27686_31_gram2531_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x98b6967598a3978395627632967195718621762192a032a0a9409740914086b963a996b861a598a387a396a392a38193a983978382739143904376926352a051a34150314031a621862192a032a0a940914086b943a761a598a387a396a392a390a38193a9839873a27382735273a073a65363525371a34132a0a940984084a7a67587a380a3527375a182a1a471a371a051a341 box27686_31_gram2531_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x98b6967598a3978395627632967195718621762192a032a0a9409740914086b963a996b861a598a387a396a392a38193a983978382739143904376926352a051a34150314031a621862192a032a0a940914086b9 box27686_31_gram2531_run32_eq (box27686_31_gram2531_run64_eq))

def box27686_31_gram2531 : Tree 12 := .close 74 0x98b6967598a3978395627632967195718621762192a032a0a9409740914086b963a996b861a598a387a396a392a38193a983978382739143904376926352a051a34150314031a621862192a032a0a940914086b943a761a598a387a396a392a390a38193a9839873a27382735273a073a65363525371a34132a0a940984084a7a67587a380a3527375a182a1a471a371a051a341
private theorem box27686_31_gram2531_checked : box27686_31_gram2531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2530_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2531_run (by decide +kernel)

private def box27686_31_gram2532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2530_right.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b996b861a587a396a38193a983978398738273914376926352a3414031a621862192a032a0a940974086b943a761a587a396a392a382a381939873a27382735273a073a653904363525371a3414031a940984084a743a7a67587a380a3527375a182a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2532_run0 : Option (Grid 12) := box27686_31_gram2532_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2532_run0_eq : (box27686_31_gram2530_right.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974086b996b861a587a396a38193a983978398738273914376926352a3414031a621862192a032a0a940974086b943a761a587a396a392a382a381939873a27382735273a073a653904363525371a3414031a940984084a743a7a67587a380a3527375a182a1a471a051a341)) = box27686_31_gram2532_run0 := by decide +kernel

private def box27686_31_gram2532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2532_run0.bind (run row27686Orientation.signs 29 0x86b996b898b69873967186217621974086b996b861a587a396a38193a983978398738273914376926352a3414031a621862192a032a0a9409740))).map Grid.toRows)
private def box27686_31_gram2532_run32 : Option (Grid 12) := box27686_31_gram2532_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2532_run32_eq : (box27686_31_gram2532_run0.bind (run row27686Orientation.signs 29 0x86b996b898b69873967186217621974086b996b861a587a396a38193a983978398738273914376926352a3414031a621862192a032a0a9409740)) = box27686_31_gram2532_run32 := by decide +kernel

private theorem box27686_31_gram2532_run : box27686_31_gram2530_right.bind (run row27686Orientation.signs 61 0x86b996b898b69873967186217621974086b996b861a587a396a38193a983978398738273914376926352a3414031a621862192a032a0a940974086b943a761a587a396a392a382a381939873a27382735273a073a653904363525371a3414031a940984084a743a7a67587a380a3527375a182a1a471a051a341) = box27686_31_gram2532_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x86b996b898b69873967186217621974086b996b861a587a396a38193a983978398738273914376926352a3414031a621862192a032a0a940974086b943a761a587a396a392a382a381939873a27382735273a073a653904363525371a3414031a940984084a743a7a67587a380a3527375a182a1a471a051a341 box27686_31_gram2532_run0_eq (box27686_31_gram2532_run32_eq)

def box27686_31_gram2532 : Tree 12 := .close 61 0x86b996b898b69873967186217621974086b996b861a587a396a38193a983978398738273914376926352a3414031a621862192a032a0a940974086b943a761a587a396a392a382a381939873a27382735273a073a653904363525371a3414031a940984084a743a7a67587a380a3527375a182a1a471a051a341
private theorem box27686_31_gram2532_checked : box27686_31_gram2532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2530_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2532_run (by decide +kernel)

def box27686_31_gram2530 : Tree 12 := .split 12 0x974021736372503140313270914390436371537143717031 1 10 (136869301531349) box27686_31_gram2531 box27686_31_gram2532
private theorem box27686_31_gram2530_checked : box27686_31_gram2530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2526_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2530_run box27686_31_gram2530_left_eq box27686_31_gram2530_right_eq box27686_31_gram2531_checked box27686_31_gram2532_checked

def box27686_31_gram2526 : Tree 12 := .split 7 0x97314031507375a1a47163714371 3 7 (51527598439919) box27686_31_gram2527 box27686_31_gram2530
private theorem box27686_31_gram2526_checked : box27686_31_gram2526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2518_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2526_run box27686_31_gram2526_left_eq box27686_31_gram2526_right_eq box27686_31_gram2527_checked box27686_31_gram2530_checked

def box27686_31_gram2518 : Tree 12 := .split 0 0x0 1 7 (-84797596348971) box27686_31_gram2519 box27686_31_gram2526
theorem box27686_31_gram2518_checked : box27686_31_gram2518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2510_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2518_run box27686_31_gram2518_left_eq box27686_31_gram2518_right_eq box27686_31_gram2519_checked box27686_31_gram2526_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
