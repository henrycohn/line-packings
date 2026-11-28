module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram2171_run : box27686_29_gram2153_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2153_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2153_right

private def box27686_29_gram2171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2153_right 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram2171_left : Option (Grid 12) := box27686_29_gram2171_leftRows.map Grid.ofRows
private theorem box27686_29_gram2171_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2153_right 0 0 1 10 (153078703905422) false = box27686_29_gram2171_left := by decide +kernel

private def box27686_29_gram2171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2153_right 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram2171_right : Option (Grid 12) := box27686_29_gram2171_rightRows.map Grid.ofRows
private theorem box27686_29_gram2171_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2153_right 0 0 1 10 (153078703905422) true = box27686_29_gram2171_right := by decide +kernel

private theorem box27686_29_gram2172_run : box27686_29_gram2171_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2171_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2171_left

private def box27686_29_gram2172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2171_left 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2172_left : Option (Grid 12) := box27686_29_gram2172_leftRows.map Grid.ofRows
private theorem box27686_29_gram2172_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2171_left 0 0 1 7 (-84480856542188) false = box27686_29_gram2172_left := by decide +kernel

private def box27686_29_gram2172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2171_left 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2172_right : Option (Grid 12) := box27686_29_gram2172_rightRows.map Grid.ofRows
private theorem box27686_29_gram2172_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2171_left 0 0 1 7 (-84480856542188) true = box27686_29_gram2172_right := by decide +kernel

private def box27686_29_gram2173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2172_left.bind (run row27686Orientation.signs 14 0x9840807384a787a3a051a3414031507375a1a4716371437197317031))).map Grid.toRows)
private def box27686_29_gram2173_run0 : Option (Grid 12) := box27686_29_gram2173_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2173_run0_eq : (box27686_29_gram2172_left.bind (run row27686Orientation.signs 14 0x9840807384a787a3a051a3414031507375a1a4716371437197317031)) = box27686_29_gram2173_run0 := by decide +kernel

private theorem box27686_29_gram2173_run : box27686_29_gram2172_left.bind (run row27686Orientation.signs 14 0x9840807384a787a3a051a3414031507375a1a4716371437197317031) = box27686_29_gram2173_run0 :=
  box27686_29_gram2173_run0_eq

private def box27686_29_gram2173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2173_run0 0 0 3 7 (39001679325525) false).map Grid.toRows)
private def box27686_29_gram2173_left : Option (Grid 12) := box27686_29_gram2173_leftRows.map Grid.ofRows
private theorem box27686_29_gram2173_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2173_run0 0 0 3 7 (39001679325525) false = box27686_29_gram2173_left := by decide +kernel

private def box27686_29_gram2173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2173_run0 0 0 3 7 (39001679325525) true).map Grid.toRows)
private def box27686_29_gram2173_right : Option (Grid 12) := box27686_29_gram2173_rightRows.map Grid.ofRows
private theorem box27686_29_gram2173_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2173_run0 0 0 3 7 (39001679325525) true = box27686_29_gram2173_right := by decide +kernel

private def box27686_29_gram2174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2173_left.bind (run row27686Orientation.signs 7 0xa940637232709143537143717031))).map Grid.toRows)
private def box27686_29_gram2174_run0 : Option (Grid 12) := box27686_29_gram2174_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2174_run0_eq : (box27686_29_gram2173_left.bind (run row27686Orientation.signs 7 0xa940637232709143537143717031)) = box27686_29_gram2174_run0 := by decide +kernel

private theorem box27686_29_gram2174_run : box27686_29_gram2173_left.bind (run row27686Orientation.signs 7 0xa940637232709143537143717031) = box27686_29_gram2174_run0 :=
  box27686_29_gram2174_run0_eq

private def box27686_29_gram2174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2174_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2174_left : Option (Grid 12) := box27686_29_gram2174_leftRows.map Grid.ofRows
private theorem box27686_29_gram2174_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2174_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2174_left := by decide +kernel

private def box27686_29_gram2174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2174_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2174_right : Option (Grid 12) := box27686_29_gram2174_rightRows.map Grid.ofRows
private theorem box27686_29_gram2174_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2174_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2174_right := by decide +kernel

private def box27686_29_gram2175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2174_left.bind (run row27686Orientation.signs 32 0x87628732763276919761826186217621914086b963a996b861a596a397839873827376926352a621862192a032a0a94086b961a587a396a390a38193a9839873a273827352732173a073a65363525371a34132a0a94097409140a67587a390a3a9835273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2175_run0 : Option (Grid 12) := box27686_29_gram2175_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2175_run0_eq : (box27686_29_gram2174_left.bind (run row27686Orientation.signs 32 0x87628732763276919761826186217621914086b963a996b861a596a397839873827376926352a621862192a032a0a94086b961a587a396a390a38193a9839873a273827352732173a073a65363525371a34132a0a94097409140a67587a390a3a9835273a07375a182a1a471a051a341)) = box27686_29_gram2175_run0 := by decide +kernel

private def box27686_29_gram2175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2175_run0.bind (run row27686Orientation.signs 24 0x87628732763276919761826186217621914086b963a996b861a596a397839873827376926352a621862192a032a0a940))).map Grid.toRows)
private def box27686_29_gram2175_run32 : Option (Grid 12) := box27686_29_gram2175_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2175_run32_eq : (box27686_29_gram2175_run0.bind (run row27686Orientation.signs 24 0x87628732763276919761826186217621914086b963a996b861a596a397839873827376926352a621862192a032a0a940)) = box27686_29_gram2175_run32 := by decide +kernel

private theorem box27686_29_gram2175_run : box27686_29_gram2174_left.bind (run row27686Orientation.signs 56 0x87628732763276919761826186217621914086b963a996b861a596a397839873827376926352a621862192a032a0a94086b961a587a396a390a38193a9839873a273827352732173a073a65363525371a34132a0a94097409140a67587a390a3a9835273a07375a182a1a471a051a341) = box27686_29_gram2175_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x87628732763276919761826186217621914086b963a996b861a596a397839873827376926352a621862192a032a0a94086b961a587a396a390a38193a9839873a273827352732173a073a65363525371a34132a0a94097409140a67587a390a3a9835273a07375a182a1a471a051a341 box27686_29_gram2175_run0_eq (box27686_29_gram2175_run32_eq)

def box27686_29_gram2175 : Tree 12 := .close 56 0x87628732763276919761826186217621914086b963a996b861a596a397839873827376926352a621862192a032a0a94086b961a587a396a390a38193a9839873a273827352732173a073a65363525371a34132a0a94097409140a67587a390a3a9835273a07375a182a1a471a051a341
private theorem box27686_29_gram2175_checked : box27686_29_gram2175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2174_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2175_run (by decide +kernel)

private def box27686_29_gram2176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2174_right.bind (run row27686Orientation.signs 32 0x76327691976163a996b898b661a5987391439671a621862176219740914086b943a761a587a396a390a381939873a273827376926352a3414031a62192a032a0a9409740914043a761a587a392a390a3a27352732173a073a653914363525371a341403132a0a94043a7a67590a35273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2176_run0 : Option (Grid 12) := box27686_29_gram2176_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2176_run0_eq : (box27686_29_gram2174_right.bind (run row27686Orientation.signs 32 0x76327691976163a996b898b661a5987391439671a621862176219740914086b943a761a587a396a390a381939873a273827376926352a3414031a62192a032a0a9409740914043a761a587a392a390a3a27352732173a073a653914363525371a341403132a0a94043a7a67590a35273a07375a1a471a051a341)) = box27686_29_gram2176_run0 := by decide +kernel

private def box27686_29_gram2176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2176_run0.bind (run row27686Orientation.signs 29 0x76327691976163a996b898b661a5987391439671a621862176219740914086b943a761a587a396a390a381939873a273827376926352a3414031))).map Grid.toRows)
private def box27686_29_gram2176_run32 : Option (Grid 12) := box27686_29_gram2176_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2176_run32_eq : (box27686_29_gram2176_run0.bind (run row27686Orientation.signs 29 0x76327691976163a996b898b661a5987391439671a621862176219740914086b943a761a587a396a390a381939873a273827376926352a3414031)) = box27686_29_gram2176_run32 := by decide +kernel

private theorem box27686_29_gram2176_run : box27686_29_gram2174_right.bind (run row27686Orientation.signs 61 0x76327691976163a996b898b661a5987391439671a621862176219740914086b943a761a587a396a390a381939873a273827376926352a3414031a62192a032a0a9409740914043a761a587a392a390a3a27352732173a073a653914363525371a341403132a0a94043a7a67590a35273a07375a1a471a051a341) = box27686_29_gram2176_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x76327691976163a996b898b661a5987391439671a621862176219740914086b943a761a587a396a390a381939873a273827376926352a3414031a62192a032a0a9409740914043a761a587a392a390a3a27352732173a073a653914363525371a341403132a0a94043a7a67590a35273a07375a1a471a051a341 box27686_29_gram2176_run0_eq (box27686_29_gram2176_run32_eq)

def box27686_29_gram2176 : Tree 12 := .close 61 0x76327691976163a996b898b661a5987391439671a621862176219740914086b943a761a587a396a390a381939873a273827376926352a3414031a62192a032a0a9409740914043a761a587a392a390a3a27352732173a073a653914363525371a341403132a0a94043a7a67590a35273a07375a1a471a051a341
private theorem box27686_29_gram2176_checked : box27686_29_gram2176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2174_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2176_run (by decide +kernel)

def box27686_29_gram2174 : Tree 12 := .split 7 0xa940637232709143537143717031 1 10 (147453632121714) box27686_29_gram2175 box27686_29_gram2176
private theorem box27686_29_gram2174_checked : box27686_29_gram2174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2173_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2174_run box27686_29_gram2174_left_eq box27686_29_gram2174_right_eq box27686_29_gram2175_checked box27686_29_gram2176_checked

private def box27686_29_gram2177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2173_right.bind (run row27686Orientation.signs 14 0x32a0a9402173a07390736372a3414031327097406371537143717031))).map Grid.toRows)
private def box27686_29_gram2177_run0 : Option (Grid 12) := box27686_29_gram2177_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2177_run0_eq : (box27686_29_gram2173_right.bind (run row27686Orientation.signs 14 0x32a0a9402173a07390736372a3414031327097406371537143717031)) = box27686_29_gram2177_run0 := by decide +kernel

private theorem box27686_29_gram2177_run : box27686_29_gram2173_right.bind (run row27686Orientation.signs 14 0x32a0a9402173a07390736372a3414031327097406371537143717031) = box27686_29_gram2177_run0 :=
  box27686_29_gram2177_run0_eq

private def box27686_29_gram2177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2177_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2177_left : Option (Grid 12) := box27686_29_gram2177_leftRows.map Grid.ofRows
private theorem box27686_29_gram2177_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2177_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2177_left := by decide +kernel

private def box27686_29_gram2177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2177_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2177_right : Option (Grid 12) := box27686_29_gram2177_rightRows.map Grid.ofRows
private theorem box27686_29_gram2177_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2177_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2177_right := by decide +kernel

private def box27686_29_gram2178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2177_left.bind (run row27686Orientation.signs 32 0x862186b996b861a598a396a381939873827391436352a6218621a940914086b961a587a396a382a390a3a9839873a27382735273a073a65363525371a34132a0a9409740a67587a390a3527375a182a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2178_run0 : Option (Grid 12) := box27686_29_gram2178_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2178_run0_eq : (box27686_29_gram2177_left.bind (run row27686Orientation.signs 32 0x862186b996b861a598a396a381939873827391436352a6218621a940914086b961a587a396a382a390a3a9839873a27382735273a073a65363525371a34132a0a9409740a67587a390a3527375a182a1a471a051a341)) = box27686_29_gram2178_run0 := by decide +kernel

private def box27686_29_gram2178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2178_run0.bind (run row27686Orientation.signs 11 0x862186b996b861a598a396a381939873827391436352))).map Grid.toRows)
private def box27686_29_gram2178_run32 : Option (Grid 12) := box27686_29_gram2178_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2178_run32_eq : (box27686_29_gram2178_run0.bind (run row27686Orientation.signs 11 0x862186b996b861a598a396a381939873827391436352)) = box27686_29_gram2178_run32 := by decide +kernel

private theorem box27686_29_gram2178_run : box27686_29_gram2177_left.bind (run row27686Orientation.signs 43 0x862186b996b861a598a396a381939873827391436352a6218621a940914086b961a587a396a382a390a3a9839873a27382735273a073a65363525371a34132a0a9409740a67587a390a3527375a182a1a471a051a341) = box27686_29_gram2178_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x862186b996b861a598a396a381939873827391436352a6218621a940914086b961a587a396a382a390a3a9839873a27382735273a073a65363525371a34132a0a9409740a67587a390a3527375a182a1a471a051a341 box27686_29_gram2178_run0_eq (box27686_29_gram2178_run32_eq)

def box27686_29_gram2178 : Tree 12 := .close 43 0x862186b996b861a598a396a381939873827391436352a6218621a940914086b961a587a396a382a390a3a9839873a27382735273a073a65363525371a34132a0a9409740a67587a390a3527375a182a1a471a051a341
private theorem box27686_29_gram2178_checked : box27686_29_gram2178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2177_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2178_run (by decide +kernel)

private def box27686_29_gram2179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2177_right.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b996b861a587a396a390a38193a98398738273914376926352a3414031a6218621a9409740914086b943a761a587a396a392a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2179_run0 : Option (Grid 12) := box27686_29_gram2179_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2179_run0_eq : (box27686_29_gram2177_right.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b996b861a587a396a390a38193a98398738273914376926352a3414031a6218621a9409740914086b943a761a587a396a392a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a1a471a051a341)) = box27686_29_gram2179_run0 := by decide +kernel

private def box27686_29_gram2179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2179_run0.bind (run row27686Orientation.signs 29 0x98b69873967186217621974086b996b861a587a396a390a38193a98398738273914376926352a3414031a6218621a9409740914086b943a761a5))).map Grid.toRows)
private def box27686_29_gram2179_run32 : Option (Grid 12) := box27686_29_gram2179_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2179_run32_eq : (box27686_29_gram2179_run0.bind (run row27686Orientation.signs 29 0x98b69873967186217621974086b996b861a587a396a390a38193a98398738273914376926352a3414031a6218621a9409740914086b943a761a5)) = box27686_29_gram2179_run32 := by decide +kernel

private theorem box27686_29_gram2179_run : box27686_29_gram2177_right.bind (run row27686Orientation.signs 61 0x98b69873967186217621974086b996b861a587a396a390a38193a98398738273914376926352a3414031a6218621a9409740914086b943a761a587a396a392a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a1a471a051a341) = box27686_29_gram2179_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x98b69873967186217621974086b996b861a587a396a390a38193a98398738273914376926352a3414031a6218621a9409740914086b943a761a587a396a392a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a1a471a051a341 box27686_29_gram2179_run0_eq (box27686_29_gram2179_run32_eq)

def box27686_29_gram2179 : Tree 12 := .close 61 0x98b69873967186217621974086b996b861a587a396a390a38193a98398738273914376926352a3414031a6218621a9409740914086b943a761a587a396a392a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a1a471a051a341
private theorem box27686_29_gram2179_checked : box27686_29_gram2179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2177_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2179_run (by decide +kernel)

def box27686_29_gram2177 : Tree 12 := .split 14 0x32a0a9402173a07390736372a3414031327097406371537143717031 1 10 (147453632121714) box27686_29_gram2178 box27686_29_gram2179
private theorem box27686_29_gram2177_checked : box27686_29_gram2177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2173_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2177_run box27686_29_gram2177_left_eq box27686_29_gram2177_right_eq box27686_29_gram2178_checked box27686_29_gram2179_checked

def box27686_29_gram2173 : Tree 12 := .split 14 0x9840807384a787a3a051a3414031507375a1a4716371437197317031 3 7 (39001679325525) box27686_29_gram2174 box27686_29_gram2177
private theorem box27686_29_gram2173_checked : box27686_29_gram2173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2172_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2173_run box27686_29_gram2173_left_eq box27686_29_gram2173_right_eq box27686_29_gram2174_checked box27686_29_gram2177_checked

private def box27686_29_gram2180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2172_right.bind (run row27686Orientation.signs 15 0x4031984043a787a38073a341403184a743a787a387a175a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram2180_run0 : Option (Grid 12) := box27686_29_gram2180_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2180_run0_eq : (box27686_29_gram2172_right.bind (run row27686Orientation.signs 15 0x4031984043a787a38073a341403184a743a787a387a175a1a471a3717031)) = box27686_29_gram2180_run0 := by decide +kernel

private theorem box27686_29_gram2180_run : box27686_29_gram2172_right.bind (run row27686Orientation.signs 15 0x4031984043a787a38073a341403184a743a787a387a175a1a471a3717031) = box27686_29_gram2180_run0 :=
  box27686_29_gram2180_run0_eq

private def box27686_29_gram2180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2180_run0 0 0 3 7 (39001679325525) false).map Grid.toRows)
private def box27686_29_gram2180_left : Option (Grid 12) := box27686_29_gram2180_leftRows.map Grid.ofRows
private theorem box27686_29_gram2180_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2180_run0 0 0 3 7 (39001679325525) false = box27686_29_gram2180_left := by decide +kernel

private def box27686_29_gram2180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2180_run0 0 0 3 7 (39001679325525) true).map Grid.toRows)
private def box27686_29_gram2180_right : Option (Grid 12) := box27686_29_gram2180_rightRows.map Grid.ofRows
private theorem box27686_29_gram2180_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2180_run0 0 0 3 7 (39001679325525) true = box27686_29_gram2180_right := by decide +kernel

private def box27686_29_gram2181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2180_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632186b996b898b661a59671a621862186b961a5819398738273914396719731a62176219740914061a587a390a397314031a62143a761a5a62161a5a2732173a653765391436352a3413270a940984084a787a384935273a0738073904363725371437170313270))).map Grid.toRows)
private def box27686_29_gram2181_run0 : Option (Grid 12) := box27686_29_gram2181_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2181_run0_eq : (box27686_29_gram2180_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632186b996b898b661a59671a621862186b961a5819398738273914396719731a62176219740914061a587a390a397314031a62143a761a5a62161a5a2732173a653765391436352a3413270a940984084a787a384935273a0738073904363725371437170313270)) = box27686_29_gram2181_run0 := by decide +kernel

private def box27686_29_gram2181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2181_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6967186217621632186b996b898b661a59671a621862186b961a5819398738273914396719731a621762197409140))).map Grid.toRows)
private def box27686_29_gram2181_run32 : Option (Grid 12) := box27686_29_gram2181_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2181_run32_eq : (box27686_29_gram2181_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6967186217621632186b996b898b661a59671a621862186b961a5819398738273914396719731a621762197409140)) = box27686_29_gram2181_run32 := by decide +kernel

private theorem box27686_29_gram2181_run : box27686_29_gram2180_left.bind (run row27686Orientation.signs 59 0x63b996b8b39898b6967186217621632186b996b898b661a59671a621862186b961a5819398738273914396719731a62176219740914061a587a390a397314031a62143a761a5a62161a5a2732173a653765391436352a3413270a940984084a787a384935273a0738073904363725371437170313270) = box27686_29_gram2181_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63b996b8b39898b6967186217621632186b996b898b661a59671a621862186b961a5819398738273914396719731a62176219740914061a587a390a397314031a62143a761a5a62161a5a2732173a653765391436352a3413270a940984084a787a384935273a0738073904363725371437170313270 box27686_29_gram2181_run0_eq (box27686_29_gram2181_run32_eq)

def box27686_29_gram2181 : Tree 12 := .close 59 0x63b996b8b39898b6967186217621632186b996b898b661a59671a621862186b961a5819398738273914396719731a62176219740914061a587a390a397314031a62143a761a5a62161a5a2732173a653765391436352a3413270a940984084a787a384935273a0738073904363725371437170313270
private theorem box27686_29_gram2181_checked : box27686_29_gram2181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2180_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2181_run (by decide +kernel)

private def box27686_29_gram2182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2180_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967186217621632186b996b898b661a5819396719731a621862176219740914086b961a581939873a2738273967197314031a62176219740914061a587a391439043a62143a761a57692a34197314031a621914043a761a5a62192a061a592a3a2732173a6536352a3413270a940984084935273a07380739143904363725371437170313270))).map Grid.toRows)
private def box27686_29_gram2182_run0 : Option (Grid 12) := box27686_29_gram2182_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2182_run0_eq : (box27686_29_gram2180_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967186217621632186b996b898b661a5819396719731a621862176219740914086b961a581939873a2738273967197314031a62176219740914061a587a391439043a62143a761a57692a34197314031a621914043a761a5a62192a061a592a3a2732173a6536352a3413270a940984084935273a07380739143904363725371437170313270)) = box27686_29_gram2182_run0 := by decide +kernel

private def box27686_29_gram2182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2182_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967186217621632186b996b898b661a5819396719731a621862176219740914086b961a581939873a2738273967197314031a62176219740914061a587a391439043a62143a7))).map Grid.toRows)
private def box27686_29_gram2182_run32 : Option (Grid 12) := box27686_29_gram2182_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2182_run32_eq : (box27686_29_gram2182_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967186217621632186b996b898b661a5819396719731a621862176219740914086b961a581939873a2738273967197314031a62176219740914061a587a391439043a62143a7)) = box27686_29_gram2182_run32 := by decide +kernel

private def box27686_29_gram2182_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2182_run32.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69873967186217621))).map Grid.toRows)
private def box27686_29_gram2182_run64 : Option (Grid 12) := box27686_29_gram2182_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2182_run64_eq : (box27686_29_gram2182_run32.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69873967186217621)) = box27686_29_gram2182_run64 := by decide +kernel

private theorem box27686_29_gram2182_run : box27686_29_gram2180_right.bind (run row27686Orientation.signs 72 0x63b996b8b39898b69873967186217621632186b996b898b661a5819396719731a621862176219740914086b961a581939873a2738273967197314031a62176219740914061a587a391439043a62143a761a57692a34197314031a621914043a761a5a62192a061a592a3a2732173a6536352a3413270a940984084935273a07380739143904363725371437170313270) = box27686_29_gram2182_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x63b996b8b39898b69873967186217621632186b996b898b661a5819396719731a621862176219740914086b961a581939873a2738273967197314031a62176219740914061a587a391439043a62143a761a57692a34197314031a621914043a761a5a62192a061a592a3a2732173a6536352a3413270a940984084935273a07380739143904363725371437170313270 box27686_29_gram2182_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b69873967186217621632186b996b898b661a5819396719731a621862176219740914086b961a581939873a2738273967197314031a62176219740914061a587a391439043a62143a7 box27686_29_gram2182_run32_eq (box27686_29_gram2182_run64_eq))

def box27686_29_gram2182 : Tree 12 := .close 72 0x63b996b8b39898b69873967186217621632186b996b898b661a5819396719731a621862176219740914086b961a581939873a2738273967197314031a62176219740914061a587a391439043a62143a761a57692a34197314031a621914043a761a5a62192a061a592a3a2732173a6536352a3413270a940984084935273a07380739143904363725371437170313270
private theorem box27686_29_gram2182_checked : box27686_29_gram2182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2180_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2182_run (by decide +kernel)

def box27686_29_gram2180 : Tree 12 := .split 15 0x4031984043a787a38073a341403184a743a787a387a175a1a471a3717031 3 7 (39001679325525) box27686_29_gram2181 box27686_29_gram2182
private theorem box27686_29_gram2180_checked : box27686_29_gram2180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2172_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2180_run box27686_29_gram2180_left_eq box27686_29_gram2180_right_eq box27686_29_gram2181_checked box27686_29_gram2182_checked

def box27686_29_gram2172 : Tree 12 := .split 0 0x0 1 7 (-84480856542188) box27686_29_gram2173 box27686_29_gram2180
private theorem box27686_29_gram2172_checked : box27686_29_gram2172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2171_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2172_run box27686_29_gram2172_left_eq box27686_29_gram2172_right_eq box27686_29_gram2173_checked box27686_29_gram2180_checked

private def box27686_29_gram2183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2171_right.bind (run row27686Orientation.signs 7 0x9143403143a787a3a34143a7a471))).map Grid.toRows)
private def box27686_29_gram2183_run0 : Option (Grid 12) := box27686_29_gram2183_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2183_run0_eq : (box27686_29_gram2171_right.bind (run row27686Orientation.signs 7 0x9143403143a787a3a34143a7a471)) = box27686_29_gram2183_run0 := by decide +kernel

private theorem box27686_29_gram2183_run : box27686_29_gram2171_right.bind (run row27686Orientation.signs 7 0x9143403143a787a3a34143a7a471) = box27686_29_gram2183_run0 :=
  box27686_29_gram2183_run0_eq

private def box27686_29_gram2183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2183_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2183_left : Option (Grid 12) := box27686_29_gram2183_leftRows.map Grid.ofRows
private theorem box27686_29_gram2183_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2183_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram2183_left := by decide +kernel

private def box27686_29_gram2183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2183_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2183_right : Option (Grid 12) := box27686_29_gram2183_rightRows.map Grid.ofRows
private theorem box27686_29_gram2183_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2183_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram2183_right := by decide +kernel

private def box27686_29_gram2184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2183_left.bind (run row27686Orientation.signs 13 0x5371a051a341984084a7a6758073507375a1a471637197417031))).map Grid.toRows)
private def box27686_29_gram2184_run0 : Option (Grid 12) := box27686_29_gram2184_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2184_run0_eq : (box27686_29_gram2183_left.bind (run row27686Orientation.signs 13 0x5371a051a341984084a7a6758073507375a1a471637197417031)) = box27686_29_gram2184_run0 := by decide +kernel

private theorem box27686_29_gram2184_run : box27686_29_gram2183_left.bind (run row27686Orientation.signs 13 0x5371a051a341984084a7a6758073507375a1a471637197417031) = box27686_29_gram2184_run0 :=
  box27686_29_gram2184_run0_eq

private def box27686_29_gram2184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2184_run0 0 0 3 7 (39001679325525) false).map Grid.toRows)
private def box27686_29_gram2184_left : Option (Grid 12) := box27686_29_gram2184_leftRows.map Grid.ofRows
private theorem box27686_29_gram2184_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2184_run0 0 0 3 7 (39001679325525) false = box27686_29_gram2184_left := by decide +kernel

private def box27686_29_gram2184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2184_run0 0 0 3 7 (39001679325525) true).map Grid.toRows)
private def box27686_29_gram2184_right : Option (Grid 12) := box27686_29_gram2184_rightRows.map Grid.ofRows
private theorem box27686_29_gram2184_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2184_run0 0 0 3 7 (39001679325525) true = box27686_29_gram2184_right := by decide +kernel

private def box27686_29_gram2185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2184_left.bind (run row27686Orientation.signs 32 0x98b69671862186b996b861a5819398739671a62186217621974086b961a590a381937692a62161a596a39873a2738273a653914396726352a341403192a032a0a9409740914043a787a392a390a3a27352732173a0736372a34140313270a94043a7a0737031))).map Grid.toRows)
private def box27686_29_gram2185_run0 : Option (Grid 12) := box27686_29_gram2185_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2185_run0_eq : (box27686_29_gram2184_left.bind (run row27686Orientation.signs 32 0x98b69671862186b996b861a5819398739671a62186217621974086b961a590a381937692a62161a596a39873a2738273a653914396726352a341403192a032a0a9409740914043a787a392a390a3a27352732173a0736372a34140313270a94043a7a0737031)) = box27686_29_gram2185_run0 := by decide +kernel

private def box27686_29_gram2185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2185_run0.bind (run row27686Orientation.signs 19 0x98b69671862186b996b861a5819398739671a62186217621974086b961a590a381937692a621))).map Grid.toRows)
private def box27686_29_gram2185_run32 : Option (Grid 12) := box27686_29_gram2185_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2185_run32_eq : (box27686_29_gram2185_run0.bind (run row27686Orientation.signs 19 0x98b69671862186b996b861a5819398739671a62186217621974086b961a590a381937692a621)) = box27686_29_gram2185_run32 := by decide +kernel

private theorem box27686_29_gram2185_run : box27686_29_gram2184_left.bind (run row27686Orientation.signs 51 0x98b69671862186b996b861a5819398739671a62186217621974086b961a590a381937692a62161a596a39873a2738273a653914396726352a341403192a032a0a9409740914043a787a392a390a3a27352732173a0736372a34140313270a94043a7a0737031) = box27686_29_gram2185_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b69671862186b996b861a5819398739671a62186217621974086b961a590a381937692a62161a596a39873a2738273a653914396726352a341403192a032a0a9409740914043a787a392a390a3a27352732173a0736372a34140313270a94043a7a0737031 box27686_29_gram2185_run0_eq (box27686_29_gram2185_run32_eq)

def box27686_29_gram2185 : Tree 12 := .close 51 0x98b69671862186b996b861a5819398739671a62186217621974086b961a590a381937692a62161a596a39873a2738273a653914396726352a341403192a032a0a9409740914043a787a392a390a3a27352732173a0736372a34140313270a94043a7a0737031
private theorem box27686_29_gram2185_checked : box27686_29_gram2185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2184_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2185_run (by decide +kernel)

private def box27686_29_gram2186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2184_right.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b996b861a5914396714031a6218621762186b943a761a590a3819398739673a2738273914376926352a62192a0a9409740914061a587a396a392a390a35273a6536352a341403132a0a94043a7a27352732173a07390436372a3414031327043a7637153717031))).map Grid.toRows)
private def box27686_29_gram2186_run0 : Option (Grid 12) := box27686_29_gram2186_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2186_run0_eq : (box27686_29_gram2184_right.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b996b861a5914396714031a6218621762186b943a761a590a3819398739673a2738273914376926352a62192a0a9409740914061a587a396a392a390a35273a6536352a341403132a0a94043a7a27352732173a07390436372a3414031327043a7637153717031)) = box27686_29_gram2186_run0 := by decide +kernel

private def box27686_29_gram2186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2186_run0.bind (run row27686Orientation.signs 26 0x98b69873967186217621974086b996b861a5914396714031a6218621762186b943a761a590a3819398739673a273827391437692))).map Grid.toRows)
private def box27686_29_gram2186_run32 : Option (Grid 12) := box27686_29_gram2186_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2186_run32_eq : (box27686_29_gram2186_run0.bind (run row27686Orientation.signs 26 0x98b69873967186217621974086b996b861a5914396714031a6218621762186b943a761a590a3819398739673a273827391437692)) = box27686_29_gram2186_run32 := by decide +kernel

private theorem box27686_29_gram2186_run : box27686_29_gram2184_right.bind (run row27686Orientation.signs 58 0x98b69873967186217621974086b996b861a5914396714031a6218621762186b943a761a590a3819398739673a2738273914376926352a62192a0a9409740914061a587a396a392a390a35273a6536352a341403132a0a94043a7a27352732173a07390436372a3414031327043a7637153717031) = box27686_29_gram2186_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x98b69873967186217621974086b996b861a5914396714031a6218621762186b943a761a590a3819398739673a2738273914376926352a62192a0a9409740914061a587a396a392a390a35273a6536352a341403132a0a94043a7a27352732173a07390436372a3414031327043a7637153717031 box27686_29_gram2186_run0_eq (box27686_29_gram2186_run32_eq)

def box27686_29_gram2186 : Tree 12 := .close 58 0x98b69873967186217621974086b996b861a5914396714031a6218621762186b943a761a590a3819398739673a2738273914376926352a62192a0a9409740914061a587a396a392a390a35273a6536352a341403132a0a94043a7a27352732173a07390436372a3414031327043a7637153717031
private theorem box27686_29_gram2186_checked : box27686_29_gram2186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2184_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2186_run (by decide +kernel)

def box27686_29_gram2184 : Tree 12 := .split 13 0x5371a051a341984084a7a6758073507375a1a471637197417031 3 7 (39001679325525) box27686_29_gram2185 box27686_29_gram2186
private theorem box27686_29_gram2184_checked : box27686_29_gram2184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2183_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2184_run box27686_29_gram2184_left_eq box27686_29_gram2184_right_eq box27686_29_gram2185_checked box27686_29_gram2186_checked

private def box27686_29_gram2187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2183_right.bind (run row27686Orientation.signs 25 0xa341a94043a790a3a3414031a94043a7a051a341503143a75371a341984084a743a7a675a0738073507387a175a1a4717031))).map Grid.toRows)
private def box27686_29_gram2187_run0 : Option (Grid 12) := box27686_29_gram2187_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2187_run0_eq : (box27686_29_gram2183_right.bind (run row27686Orientation.signs 25 0xa341a94043a790a3a3414031a94043a7a051a341503143a75371a341984084a743a7a675a0738073507387a175a1a4717031)) = box27686_29_gram2187_run0 := by decide +kernel

private theorem box27686_29_gram2187_run : box27686_29_gram2183_right.bind (run row27686Orientation.signs 25 0xa341a94043a790a3a3414031a94043a7a051a341503143a75371a341984084a743a7a675a0738073507387a175a1a4717031) = box27686_29_gram2187_run0 :=
  box27686_29_gram2187_run0_eq

private def box27686_29_gram2187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2187_run0 0 0 3 7 (39001679325525) false).map Grid.toRows)
private def box27686_29_gram2187_left : Option (Grid 12) := box27686_29_gram2187_leftRows.map Grid.ofRows
private theorem box27686_29_gram2187_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2187_run0 0 0 3 7 (39001679325525) false = box27686_29_gram2187_left := by decide +kernel

private def box27686_29_gram2187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2187_run0 0 0 3 7 (39001679325525) true).map Grid.toRows)
private def box27686_29_gram2187_right : Option (Grid 12) := box27686_29_gram2187_rightRows.map Grid.ofRows
private theorem box27686_29_gram2187_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2187_run0 0 0 3 7 (39001679325525) true = box27686_29_gram2187_right := by decide +kernel

private def box27686_29_gram2188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2187_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698739671973186217621632132a09740914086b961a587a381a390a39873a27382732173a0739143965296719571a34197314031a621762192a032a0a9409740914043a761a587a392a390a3a27352732173a073a653914376926352a051a34197315031403192a032a03270a940914043a790a3a2735273a07391436372537170313270))).map Grid.toRows)
private def box27686_29_gram2188_run0 : Option (Grid 12) := box27686_29_gram2188_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2188_run0_eq : (box27686_29_gram2187_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698739671973186217621632132a09740914086b961a587a381a390a39873a27382732173a0739143965296719571a34197314031a621762192a032a0a9409740914043a761a587a392a390a3a27352732173a073a653914376926352a051a34197315031403192a032a03270a940914043a790a3a2735273a07391436372537170313270)) = box27686_29_gram2188_run0 := by decide +kernel

private def box27686_29_gram2188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2188_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698739671973186217621632132a09740914086b961a587a381a390a39873a27382732173a0739143965296719571a34197314031a621762192a032a0a9409740914043a7))).map Grid.toRows)
private def box27686_29_gram2188_run32 : Option (Grid 12) := box27686_29_gram2188_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2188_run32_eq : (box27686_29_gram2188_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698739671973186217621632132a09740914086b961a587a381a390a39873a27382732173a0739143965296719571a34197314031a621762192a032a0a9409740914043a7)) = box27686_29_gram2188_run32 := by decide +kernel

private def box27686_29_gram2188_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2188_run32.bind (run row27686Orientation.signs 6 0x63b996b8b39898b698739671))).map Grid.toRows)
private def box27686_29_gram2188_run64 : Option (Grid 12) := box27686_29_gram2188_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2188_run64_eq : (box27686_29_gram2188_run32.bind (run row27686Orientation.signs 6 0x63b996b8b39898b698739671)) = box27686_29_gram2188_run64 := by decide +kernel

private theorem box27686_29_gram2188_run : box27686_29_gram2187_left.bind (run row27686Orientation.signs 70 0x63b996b8b39898b698739671973186217621632132a09740914086b961a587a381a390a39873a27382732173a0739143965296719571a34197314031a621762192a032a0a9409740914043a761a587a392a390a3a27352732173a073a653914376926352a051a34197315031403192a032a03270a940914043a790a3a2735273a07391436372537170313270) = box27686_29_gram2188_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x63b996b8b39898b698739671973186217621632132a09740914086b961a587a381a390a39873a27382732173a0739143965296719571a34197314031a621762192a032a0a9409740914043a761a587a392a390a3a27352732173a073a653914376926352a051a34197315031403192a032a03270a940914043a790a3a2735273a07391436372537170313270 box27686_29_gram2188_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x63b996b8b39898b698739671973186217621632132a09740914086b961a587a381a390a39873a27382732173a0739143965296719571a34197314031a621762192a032a0a9409740914043a7 box27686_29_gram2188_run32_eq (box27686_29_gram2188_run64_eq))

def box27686_29_gram2188 : Tree 12 := .close 70 0x63b996b8b39898b698739671973186217621632132a09740914086b961a587a381a390a39873a27382732173a0739143965296719571a34197314031a621762192a032a0a9409740914043a761a587a392a390a3a27352732173a073a653914376926352a051a34197315031403192a032a03270a940914043a790a3a2735273a07391436372537170313270
private theorem box27686_29_gram2188_checked : box27686_29_gram2188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2187_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2188_run (by decide +kernel)

private def box27686_29_gram2189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2187_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5987396719731a621862176219740914086b961a5819398739652967195714031a621762192a0a9409740914043a761a587a392a3a273827352732173a6539143904376926352a341403192a032a03270a94043a797a387a392a3a2735273a0736372537170313270))).map Grid.toRows)
private def box27686_29_gram2189_run0 : Option (Grid 12) := box27686_29_gram2189_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2189_run0_eq : (box27686_29_gram2187_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5987396719731a621862176219740914086b961a5819398739652967195714031a621762192a0a9409740914043a761a587a392a3a273827352732173a6539143904376926352a341403192a032a03270a94043a797a387a392a3a2735273a0736372537170313270)) = box27686_29_gram2189_run0 := by decide +kernel

private def box27686_29_gram2189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2189_run0.bind (run row27686Orientation.signs 26 0x8691862186b996b898b661a5987396719731a621862176219740914086b961a5819398739652967195714031a621762192a0a940))).map Grid.toRows)
private def box27686_29_gram2189_run32 : Option (Grid 12) := box27686_29_gram2189_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2189_run32_eq : (box27686_29_gram2189_run0.bind (run row27686Orientation.signs 26 0x8691862186b996b898b661a5987396719731a621862176219740914086b961a5819398739652967195714031a621762192a0a940)) = box27686_29_gram2189_run32 := by decide +kernel

private theorem box27686_29_gram2189_run : box27686_29_gram2187_right.bind (run row27686Orientation.signs 58 0x8691862186b996b898b661a5987396719731a621862176219740914086b961a5819398739652967195714031a621762192a0a9409740914043a761a587a392a3a273827352732173a6539143904376926352a341403192a032a03270a94043a797a387a392a3a2735273a0736372537170313270) = box27686_29_gram2189_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x8691862186b996b898b661a5987396719731a621862176219740914086b961a5819398739652967195714031a621762192a0a9409740914043a761a587a392a3a273827352732173a6539143904376926352a341403192a032a03270a94043a797a387a392a3a2735273a0736372537170313270 box27686_29_gram2189_run0_eq (box27686_29_gram2189_run32_eq)

def box27686_29_gram2189 : Tree 12 := .close 58 0x8691862186b996b898b661a5987396719731a621862176219740914086b961a5819398739652967195714031a621762192a0a9409740914043a761a587a392a3a273827352732173a6539143904376926352a341403192a032a03270a94043a797a387a392a3a2735273a0736372537170313270
private theorem box27686_29_gram2189_checked : box27686_29_gram2189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2187_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2189_run (by decide +kernel)

def box27686_29_gram2187 : Tree 12 := .split 25 0xa341a94043a790a3a3414031a94043a7a051a341503143a75371a341984084a743a7a675a0738073507387a175a1a4717031 3 7 (39001679325525) box27686_29_gram2188 box27686_29_gram2189
private theorem box27686_29_gram2187_checked : box27686_29_gram2187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2183_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2187_run box27686_29_gram2187_left_eq box27686_29_gram2187_right_eq box27686_29_gram2188_checked box27686_29_gram2189_checked

def box27686_29_gram2183 : Tree 12 := .split 7 0x9143403143a787a3a34143a7a471 1 7 (-84480856542188) box27686_29_gram2184 box27686_29_gram2187
private theorem box27686_29_gram2183_checked : box27686_29_gram2183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2171_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2183_run box27686_29_gram2183_left_eq box27686_29_gram2183_right_eq box27686_29_gram2184_checked box27686_29_gram2187_checked

def box27686_29_gram2171 : Tree 12 := .split 0 0x0 1 10 (153078703905422) box27686_29_gram2172 box27686_29_gram2183
theorem box27686_29_gram2171_checked : box27686_29_gram2171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2153_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2171_run box27686_29_gram2171_left_eq box27686_29_gram2171_right_eq box27686_29_gram2172_checked box27686_29_gram2183_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
