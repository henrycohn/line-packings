module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1490_left.bind (run row27686Orientation.signs 6 0xa0519541507375a154a1a941))).map Grid.toRows)
private def box27686_23_gram1491_run0 : Option (Grid 12) := box27686_23_gram1491_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1491_run0_eq : (box27686_23_gram1490_left.bind (run row27686Orientation.signs 6 0xa0519541507375a154a1a941)) = box27686_23_gram1491_run0 := by decide +kernel

private theorem box27686_23_gram1491_run : box27686_23_gram1490_left.bind (run row27686Orientation.signs 6 0xa0519541507375a154a1a941) = box27686_23_gram1491_run0 :=
  box27686_23_gram1491_run0_eq

private def box27686_23_gram1491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1491_run0 0 0 3 7 (54350821577073) false).map Grid.toRows)
private def box27686_23_gram1491_left : Option (Grid 12) := box27686_23_gram1491_leftRows.map Grid.ofRows
private theorem box27686_23_gram1491_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1491_run0 0 0 3 7 (54350821577073) false = box27686_23_gram1491_left := by decide +kernel

private def box27686_23_gram1491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1491_run0 0 0 3 7 (54350821577073) true).map Grid.toRows)
private def box27686_23_gram1491_right : Option (Grid 12) := box27686_23_gram1491_rightRows.map Grid.ofRows
private theorem box27686_23_gram1491_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1491_run0 0 0 3 7 (54350821577073) true = box27686_23_gram1491_right := by decide +kernel

private def box27686_23_gram1492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1491_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_23_gram1492_run0 : Option (Grid 12) := box27686_23_gram1492_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1492_run0_eq : (box27686_23_gram1491_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_23_gram1492_run0 := by decide +kernel

private theorem box27686_23_gram1492_run : box27686_23_gram1491_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_23_gram1492_run0 :=
  box27686_23_gram1492_run0_eq

private def box27686_23_gram1492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1492_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram1492_left : Option (Grid 12) := box27686_23_gram1492_leftRows.map Grid.ofRows
private theorem box27686_23_gram1492_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1492_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram1492_left := by decide +kernel

private def box27686_23_gram1492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1492_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram1492_right : Option (Grid 12) := box27686_23_gram1492_rightRows.map Grid.ofRows
private theorem box27686_23_gram1492_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1492_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram1492_right := by decide +kernel

private def box27686_23_gram1493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1492_left.bind (run row27686Orientation.signs 18 0x8493819398739871a9409740914087a32173a073a341403132709143a471437197317031))).map Grid.toRows)
private def box27686_23_gram1493_run0 : Option (Grid 12) := box27686_23_gram1493_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1493_run0_eq : (box27686_23_gram1492_left.bind (run row27686Orientation.signs 18 0x8493819398739871a9409740914087a32173a073a341403132709143a471437197317031)) = box27686_23_gram1493_run0 := by decide +kernel

private theorem box27686_23_gram1493_run : box27686_23_gram1492_left.bind (run row27686Orientation.signs 18 0x8493819398739871a9409740914087a32173a073a341403132709143a471437197317031) = box27686_23_gram1493_run0 :=
  box27686_23_gram1493_run0_eq

private def box27686_23_gram1493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1493_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1493_left : Option (Grid 12) := box27686_23_gram1493_leftRows.map Grid.ofRows
private theorem box27686_23_gram1493_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1493_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1493_left := by decide +kernel

private def box27686_23_gram1493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1493_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1493_right : Option (Grid 12) := box27686_23_gram1493_rightRows.map Grid.ofRows
private theorem box27686_23_gram1493_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1493_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1493_right := by decide +kernel

private def box27686_23_gram1494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1493_left.bind (run row27686Orientation.signs 12 0xa91090a4a094a08491749074a9839783807387a1a471a341))).map Grid.toRows)
private def box27686_23_gram1494_run0 : Option (Grid 12) := box27686_23_gram1494_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1494_run0_eq : (box27686_23_gram1493_left.bind (run row27686Orientation.signs 12 0xa91090a4a094a08491749074a9839783807387a1a471a341)) = box27686_23_gram1494_run0 := by decide +kernel

private theorem box27686_23_gram1494_run : box27686_23_gram1493_left.bind (run row27686Orientation.signs 12 0xa91090a4a094a08491749074a9839783807387a1a471a341) = box27686_23_gram1494_run0 :=
  box27686_23_gram1494_run0_eq

def box27686_23_gram1494 : Tree 12 := .close 12 0xa91090a4a094a08491749074a9839783807387a1a471a341
private theorem box27686_23_gram1494_checked : box27686_23_gram1494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1493_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1494_run (by decide +kernel)

private def box27686_23_gram1495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1493_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b781b281874182b9b398b19852b6b265b184917498a3b2a392a381939783b573a27382739173ba81b78184718741a34192a0a490a940b398b198917498a387a390a3b793b1938193a98397835273917384715371a341a940b39898a397a387a390a3a983a07375a1a471a051a341))).map Grid.toRows)
private def box27686_23_gram1495_run0 : Option (Grid 12) := box27686_23_gram1495_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1495_run0_eq : (box27686_23_gram1493_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b781b281874182b9b398b19852b6b265b184917498a3b2a392a381939783b573a27382739173ba81b78184718741a34192a0a490a940b398b198917498a387a390a3b793b1938193a98397835273917384715371a341a940b39898a397a387a390a3a983a07375a1a471a051a341)) = box27686_23_gram1495_run0 := by decide +kernel

private def box27686_23_gram1495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1495_run0.bind (run row27686Orientation.signs 28 0xb265b573b273b753b562b781b281874182b9b398b19852b6b265b184917498a3b2a392a381939783b573a27382739173ba81b78184718741))).map Grid.toRows)
private def box27686_23_gram1495_run32 : Option (Grid 12) := box27686_23_gram1495_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1495_run32_eq : (box27686_23_gram1495_run0.bind (run row27686Orientation.signs 28 0xb265b573b273b753b562b781b281874182b9b398b19852b6b265b184917498a3b2a392a381939783b573a27382739173ba81b78184718741)) = box27686_23_gram1495_run32 := by decide +kernel

private theorem box27686_23_gram1495_run : box27686_23_gram1493_right.bind (run row27686Orientation.signs 60 0xb265b573b273b753b562b781b281874182b9b398b19852b6b265b184917498a3b2a392a381939783b573a27382739173ba81b78184718741a34192a0a490a940b398b198917498a387a390a3b793b1938193a98397835273917384715371a341a940b39898a397a387a390a3a983a07375a1a471a051a341) = box27686_23_gram1495_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xb265b573b273b753b562b781b281874182b9b398b19852b6b265b184917498a3b2a392a381939783b573a27382739173ba81b78184718741a34192a0a490a940b398b198917498a387a390a3b793b1938193a98397835273917384715371a341a940b39898a397a387a390a3a983a07375a1a471a051a341 box27686_23_gram1495_run0_eq (box27686_23_gram1495_run32_eq)

def box27686_23_gram1495 : Tree 12 := .close 60 0xb265b573b273b753b562b781b281874182b9b398b19852b6b265b184917498a3b2a392a381939783b573a27382739173ba81b78184718741a34192a0a490a940b398b198917498a387a390a3b793b1938193a98397835273917384715371a341a940b39898a397a387a390a3a983a07375a1a471a051a341
private theorem box27686_23_gram1495_checked : box27686_23_gram1495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1493_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1495_run (by decide +kernel)

def box27686_23_gram1493 : Tree 12 := .split 18 0x8493819398739871a9409740914087a32173a073a341403132709143a471437197317031 1 10 (128517674419536) box27686_23_gram1494 box27686_23_gram1495
private theorem box27686_23_gram1493_checked : box27686_23_gram1493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1492_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1493_run box27686_23_gram1493_left_eq box27686_23_gram1493_right_eq box27686_23_gram1494_checked box27686_23_gram1495_checked

private def box27686_23_gram1496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1492_right.bind (run row27686Orientation.signs 10 0x9740914021739731403132709143a47143717031))).map Grid.toRows)
private def box27686_23_gram1496_run0 : Option (Grid 12) := box27686_23_gram1496_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1496_run0_eq : (box27686_23_gram1492_right.bind (run row27686Orientation.signs 10 0x9740914021739731403132709143a47143717031)) = box27686_23_gram1496_run0 := by decide +kernel

private theorem box27686_23_gram1496_run : box27686_23_gram1492_right.bind (run row27686Orientation.signs 10 0x9740914021739731403132709143a47143717031) = box27686_23_gram1496_run0 :=
  box27686_23_gram1496_run0_eq

private def box27686_23_gram1496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1496_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1496_left : Option (Grid 12) := box27686_23_gram1496_leftRows.map Grid.ofRows
private theorem box27686_23_gram1496_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1496_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1496_left := by decide +kernel

private def box27686_23_gram1496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1496_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1496_right : Option (Grid 12) := box27686_23_gram1496_rightRows.map Grid.ofRows
private theorem box27686_23_gram1496_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1496_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1496_right := by decide +kernel

private def box27686_23_gram1497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1496_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b792b562b281973192a03270b2a8b398b198b2657094b184917492a381939783b5738273917387a184a1ba81b78187419031a9409840b398b198b794917498a3b193819397839173807387a1847187419031a940917498a38193978387a18471a0515031a940b39898a384938193a9839873a2735273a07398715371a341a94087a375a1a471a371a051a341))).map Grid.toRows)
private def box27686_23_gram1497_run0 : Option (Grid 12) := box27686_23_gram1497_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1497_run0_eq : (box27686_23_gram1496_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b792b562b281973192a03270b2a8b398b198b2657094b184917492a381939783b5738273917387a184a1ba81b78187419031a9409840b398b198b794917498a3b193819397839173807387a1847187419031a940917498a38193978387a18471a0515031a940b39898a384938193a9839873a2735273a07398715371a341a94087a375a1a471a371a051a341)) = box27686_23_gram1497_run0 := by decide +kernel

private def box27686_23_gram1497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1497_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b792b562b281973192a03270b2a8b398b198b2657094b184917492a381939783b5738273917387a184a1ba81b78187419031a9409840b398b198b794917498a3b193819397839173807387a1))).map Grid.toRows)
private def box27686_23_gram1497_run32 : Option (Grid 12) := box27686_23_gram1497_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1497_run32_eq : (box27686_23_gram1497_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b792b562b281973192a03270b2a8b398b198b2657094b184917492a381939783b5738273917387a184a1ba81b78187419031a9409840b398b198b794917498a3b193819397839173807387a1)) = box27686_23_gram1497_run32 := by decide +kernel

private def box27686_23_gram1497_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1497_run32.bind (run row27686Orientation.signs 11 0xb265b573b2735273b753b792b562b281973192a03270))).map Grid.toRows)
private def box27686_23_gram1497_run64 : Option (Grid 12) := box27686_23_gram1497_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1497_run64_eq : (box27686_23_gram1497_run32.bind (run row27686Orientation.signs 11 0xb265b573b2735273b753b792b562b281973192a03270)) = box27686_23_gram1497_run64 := by decide +kernel

private theorem box27686_23_gram1497_run : box27686_23_gram1496_left.bind (run row27686Orientation.signs 75 0xb265b573b2735273b753b792b562b281973192a03270b2a8b398b198b2657094b184917492a381939783b5738273917387a184a1ba81b78187419031a9409840b398b198b794917498a3b193819397839173807387a1847187419031a940917498a38193978387a18471a0515031a940b39898a384938193a9839873a2735273a07398715371a341a94087a375a1a471a371a051a341) = box27686_23_gram1497_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0xb265b573b2735273b753b792b562b281973192a03270b2a8b398b198b2657094b184917492a381939783b5738273917387a184a1ba81b78187419031a9409840b398b198b794917498a3b193819397839173807387a1847187419031a940917498a38193978387a18471a0515031a940b39898a384938193a9839873a2735273a07398715371a341a94087a375a1a471a371a051a341 box27686_23_gram1497_run0_eq (run_from_eq row27686Orientation.signs 32 11 0xb265b573b2735273b753b792b562b281973192a03270b2a8b398b198b2657094b184917492a381939783b5738273917387a184a1ba81b78187419031a9409840b398b198b794917498a3b193819397839173807387a1 box27686_23_gram1497_run32_eq (box27686_23_gram1497_run64_eq))

def box27686_23_gram1497 : Tree 12 := .close 75 0xb265b573b2735273b753b792b562b281973192a03270b2a8b398b198b2657094b184917492a381939783b5738273917387a184a1ba81b78187419031a9409840b398b198b794917498a3b193819397839173807387a1847187419031a940917498a38193978387a18471a0515031a940b39898a384938193a9839873a2735273a07398715371a341a94087a375a1a471a371a051a341
private theorem box27686_23_gram1497_checked : box27686_23_gram1497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1496_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1497_run (by decide +kernel)

private def box27686_23_gram1498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1496_right.bind (run row27686Orientation.signs 17 0x819398408073847187a38493a341a940984084a7a67587a380a375a1a471a341a041))).map Grid.toRows)
private def box27686_23_gram1498_run0 : Option (Grid 12) := box27686_23_gram1498_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1498_run0_eq : (box27686_23_gram1496_right.bind (run row27686Orientation.signs 17 0x819398408073847187a38493a341a940984084a7a67587a380a375a1a471a341a041)) = box27686_23_gram1498_run0 := by decide +kernel

private theorem box27686_23_gram1498_run : box27686_23_gram1496_right.bind (run row27686Orientation.signs 17 0x819398408073847187a38493a341a940984084a7a67587a380a375a1a471a341a041) = box27686_23_gram1498_run0 :=
  box27686_23_gram1498_run0_eq

private def box27686_23_gram1498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1498_run0 0 0 3 7 (48432733406125) false).map Grid.toRows)
private def box27686_23_gram1498_left : Option (Grid 12) := box27686_23_gram1498_leftRows.map Grid.ofRows
private theorem box27686_23_gram1498_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1498_run0 0 0 3 7 (48432733406125) false = box27686_23_gram1498_left := by decide +kernel

private def box27686_23_gram1498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1498_run0 0 0 3 7 (48432733406125) true).map Grid.toRows)
private def box27686_23_gram1498_right : Option (Grid 12) := box27686_23_gram1498_rightRows.map Grid.ofRows
private theorem box27686_23_gram1498_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1498_run0 0 0 3 7 (48432733406125) true = box27686_23_gram1498_right := by decide +kernel

private def box27686_23_gram1499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1498_left.bind (run row27686Orientation.signs 32 0x98b6967598a3769295629671957186217621a940974086b996b861a598a390a3819397838273769296728741a621862192a0a9409740914061a587a392a390a38193a98397839873a273827352732173a073a653635284718741a34140313270a9409740914087a38493819398735273a0739143904363728471a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1499_run0 : Option (Grid 12) := box27686_23_gram1499_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1499_run0_eq : (box27686_23_gram1498_left.bind (run row27686Orientation.signs 32 0x98b6967598a3769295629671957186217621a940974086b996b861a598a390a3819397838273769296728741a621862192a0a9409740914061a587a392a390a38193a98397839873a273827352732173a073a653635284718741a34140313270a9409740914087a38493819398735273a0739143904363728471a3715371437170313270)) = box27686_23_gram1499_run0 := by decide +kernel

private def box27686_23_gram1499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1499_run0.bind (run row27686Orientation.signs 32 0x98b6967598a3769295629671957186217621a940974086b996b861a598a390a3819397838273769296728741a621862192a0a9409740914061a587a392a390a38193a983))).map Grid.toRows)
private def box27686_23_gram1499_run32 : Option (Grid 12) := box27686_23_gram1499_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1499_run32_eq : (box27686_23_gram1499_run0.bind (run row27686Orientation.signs 32 0x98b6967598a3769295629671957186217621a940974086b996b861a598a390a3819397838273769296728741a621862192a0a9409740914061a587a392a390a38193a983)) = box27686_23_gram1499_run32 := by decide +kernel

private def box27686_23_gram1499_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1499_run32.bind (run row27686Orientation.signs 2 0x98b69675))).map Grid.toRows)
private def box27686_23_gram1499_run64 : Option (Grid 12) := box27686_23_gram1499_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1499_run64_eq : (box27686_23_gram1499_run32.bind (run row27686Orientation.signs 2 0x98b69675)) = box27686_23_gram1499_run64 := by decide +kernel

private theorem box27686_23_gram1499_run : box27686_23_gram1498_left.bind (run row27686Orientation.signs 66 0x98b6967598a3769295629671957186217621a940974086b996b861a598a390a3819397838273769296728741a621862192a0a9409740914061a587a392a390a38193a98397839873a273827352732173a073a653635284718741a34140313270a9409740914087a38493819398735273a0739143904363728471a3715371437170313270) = box27686_23_gram1499_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x98b6967598a3769295629671957186217621a940974086b996b861a598a390a3819397838273769296728741a621862192a0a9409740914061a587a392a390a38193a98397839873a273827352732173a073a653635284718741a34140313270a9409740914087a38493819398735273a0739143904363728471a3715371437170313270 box27686_23_gram1499_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x98b6967598a3769295629671957186217621a940974086b996b861a598a390a3819397838273769296728741a621862192a0a9409740914061a587a392a390a38193a983 box27686_23_gram1499_run32_eq (box27686_23_gram1499_run64_eq))

def box27686_23_gram1499 : Tree 12 := .close 66 0x98b6967598a3769295629671957186217621a940974086b996b861a598a390a3819397838273769296728741a621862192a0a9409740914061a587a392a390a38193a98397839873a273827352732173a073a653635284718741a34140313270a9409740914087a38493819398735273a0739143904363728471a3715371437170313270
private theorem box27686_23_gram1499_checked : box27686_23_gram1499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1498_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1499_run (by decide +kernel)

private def box27686_23_gram1500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1498_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b861a598a396a3819397838273769263528741a621862192a0a9409740914061a587a392a38193a9839873a273827352732173a073a6539043967263528741a341403192a03270974097a387a392a38493a983a27352739143904363728471a37163715371437170313270))).map Grid.toRows)
private def box27686_23_gram1500_run0 : Option (Grid 12) := box27686_23_gram1500_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1500_run0_eq : (box27686_23_gram1498_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b861a598a396a3819397838273769263528741a621862192a0a9409740914061a587a392a38193a9839873a273827352732173a073a6539043967263528741a341403192a03270974097a387a392a38493a983a27352739143904363728471a37163715371437170313270)) = box27686_23_gram1500_run0 := by decide +kernel

private def box27686_23_gram1500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1500_run0.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6637596718621762186b996b861a598a396a3819397838273769263528741a621862192a0a9409740914061a587a392a38193a9839873))).map Grid.toRows)
private def box27686_23_gram1500_run32 : Option (Grid 12) := box27686_23_gram1500_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1500_run32_eq : (box27686_23_gram1500_run0.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6637596718621762186b996b861a598a396a3819397838273769263528741a621862192a0a9409740914061a587a392a38193a9839873)) = box27686_23_gram1500_run32 := by decide +kernel

private theorem box27686_23_gram1500_run : box27686_23_gram1498_right.bind (run row27686Orientation.signs 63 0x63b996b8b39898b6637596718621762186b996b861a598a396a3819397838273769263528741a621862192a0a9409740914061a587a392a38193a9839873a273827352732173a073a6539043967263528741a341403192a03270974097a387a392a38493a983a27352739143904363728471a37163715371437170313270) = box27686_23_gram1500_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x63b996b8b39898b6637596718621762186b996b861a598a396a3819397838273769263528741a621862192a0a9409740914061a587a392a38193a9839873a273827352732173a073a6539043967263528741a341403192a03270974097a387a392a38493a983a27352739143904363728471a37163715371437170313270 box27686_23_gram1500_run0_eq (box27686_23_gram1500_run32_eq)

def box27686_23_gram1500 : Tree 12 := .close 63 0x63b996b8b39898b6637596718621762186b996b861a598a396a3819397838273769263528741a621862192a0a9409740914061a587a392a38193a9839873a273827352732173a073a6539043967263528741a341403192a03270974097a387a392a38493a983a27352739143904363728471a37163715371437170313270
private theorem box27686_23_gram1500_checked : box27686_23_gram1500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1498_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1500_run (by decide +kernel)

def box27686_23_gram1498 : Tree 12 := .split 17 0x819398408073847187a38493a341a940984084a7a67587a380a375a1a471a341a041 3 7 (48432733406125) box27686_23_gram1499 box27686_23_gram1500
private theorem box27686_23_gram1498_checked : box27686_23_gram1498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1496_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1498_run box27686_23_gram1498_left_eq box27686_23_gram1498_right_eq box27686_23_gram1499_checked box27686_23_gram1500_checked

def box27686_23_gram1496 : Tree 12 := .split 10 0x9740914021739731403132709143a47143717031 1 10 (128517674419536) box27686_23_gram1497 box27686_23_gram1498
private theorem box27686_23_gram1496_checked : box27686_23_gram1496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1492_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1496_run box27686_23_gram1496_left_eq box27686_23_gram1496_right_eq box27686_23_gram1497_checked box27686_23_gram1498_checked

def box27686_23_gram1492 : Tree 12 := .split 2 0x92303270 1 7 (-82972851789727) box27686_23_gram1493 box27686_23_gram1496
private theorem box27686_23_gram1492_checked : box27686_23_gram1492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1491_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1492_run box27686_23_gram1492_left_eq box27686_23_gram1492_right_eq box27686_23_gram1493_checked box27686_23_gram1496_checked

private def box27686_23_gram1501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1491_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_23_gram1501_run0 : Option (Grid 12) := box27686_23_gram1501_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1501_run0_eq : (box27686_23_gram1491_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_23_gram1501_run0 := by decide +kernel

private theorem box27686_23_gram1501_run : box27686_23_gram1491_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_23_gram1501_run0 :=
  box27686_23_gram1501_run0_eq

private def box27686_23_gram1501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1501_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram1501_left : Option (Grid 12) := box27686_23_gram1501_leftRows.map Grid.ofRows
private theorem box27686_23_gram1501_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1501_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram1501_left := by decide +kernel

private def box27686_23_gram1501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1501_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram1501_right : Option (Grid 12) := box27686_23_gram1501_rightRows.map Grid.ofRows
private theorem box27686_23_gram1501_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1501_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram1501_right := by decide +kernel

private def box27686_23_gram1502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1501_left.bind (run row27686Orientation.signs 18 0x849398a080739871a940974087a3a073a341503140319143a47153714371327197317031))).map Grid.toRows)
private def box27686_23_gram1502_run0 : Option (Grid 12) := box27686_23_gram1502_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1502_run0_eq : (box27686_23_gram1501_left.bind (run row27686Orientation.signs 18 0x849398a080739871a940974087a3a073a341503140319143a47153714371327197317031)) = box27686_23_gram1502_run0 := by decide +kernel

private theorem box27686_23_gram1502_run : box27686_23_gram1501_left.bind (run row27686Orientation.signs 18 0x849398a080739871a940974087a3a073a341503140319143a47153714371327197317031) = box27686_23_gram1502_run0 :=
  box27686_23_gram1502_run0_eq

private def box27686_23_gram1502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1502_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1502_left : Option (Grid 12) := box27686_23_gram1502_leftRows.map Grid.ofRows
private theorem box27686_23_gram1502_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1502_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1502_left := by decide +kernel

private def box27686_23_gram1502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1502_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1502_right : Option (Grid 12) := box27686_23_gram1502_rightRows.map Grid.ofRows
private theorem box27686_23_gram1502_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1502_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1502_right := by decide +kernel

private def box27686_23_gram1503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1502_left.bind (run row27686Orientation.signs 12 0xa1949174a98397839173a341a49097a387a3a983a471a341))).map Grid.toRows)
private def box27686_23_gram1503_run0 : Option (Grid 12) := box27686_23_gram1503_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1503_run0_eq : (box27686_23_gram1502_left.bind (run row27686Orientation.signs 12 0xa1949174a98397839173a341a49097a387a3a983a471a341)) = box27686_23_gram1503_run0 := by decide +kernel

private theorem box27686_23_gram1503_run : box27686_23_gram1502_left.bind (run row27686Orientation.signs 12 0xa1949174a98397839173a341a49097a387a3a983a471a341) = box27686_23_gram1503_run0 :=
  box27686_23_gram1503_run0_eq

def box27686_23_gram1503 : Tree 12 := .close 12 0xa1949174a98397839173a341a49097a387a3a983a471a341
private theorem box27686_23_gram1503_checked : box27686_23_gram1503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1502_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1503_run (by decide +kernel)

private def box27686_23_gram1504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1502_right.bind (run row27686Orientation.signs 32 0x97b5b79595749783b573b753b792b56287a1b781b28195718271874192a08490a9409740b398b19852b6b265b184917498a381939783b573827391738073b79287a1b281903184a092a021a0a9409740b398b19852b6b265b184917498a3b2a392a390a381939783b573827391738073b79287a184a1ba8182718741a341a490a9409740b398b198b265917498a3b2a392a390a38193a9839783b573a2739173ba81b7818741a34184a092a0a490a940b398b198917498a387a390a3b7938193a9839783b1835273917321738073a051a34154315031a4903270a940b398917498a397a387a390a38193a9839873a073547153717051a341a94087a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_23_gram1504_run0 : Option (Grid 12) := box27686_23_gram1504_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1504_run0_eq : (box27686_23_gram1502_right.bind (run row27686Orientation.signs 32 0x97b5b79595749783b573b753b792b56287a1b781b28195718271874192a08490a9409740b398b19852b6b265b184917498a381939783b573827391738073b79287a1b281903184a092a021a0a9409740b398b19852b6b265b184917498a3b2a392a390a381939783b573827391738073b79287a184a1ba8182718741a341a490a9409740b398b198b265917498a3b2a392a390a38193a9839783b573a2739173ba81b7818741a34184a092a0a490a940b398b198917498a387a390a3b7938193a9839783b1835273917321738073a051a34154315031a4903270a940b398917498a397a387a390a38193a9839873a073547153717051a341a94087a3a07375a1a471a051a341)) = box27686_23_gram1504_run0 := by decide +kernel

private def box27686_23_gram1504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1504_run0.bind (run row27686Orientation.signs 32 0x97b5b79595749783b573b753b792b56287a1b781b28195718271874192a08490a9409740b398b19852b6b265b184917498a381939783b573827391738073b79287a1b281903184a092a021a0a9409740b398b19852b6b265b184917498a3b2a392a390a381939783b573827391738073b79287a184a1ba8182718741a341a490a9409740b398b198b265917498a3b2a392a390a38193a9839783b573a2739173ba81b7818741a34184a092a0a490a940b398b198917498a387a390a3b7938193a9839783b183))).map Grid.toRows)
private def box27686_23_gram1504_run32 : Option (Grid 12) := box27686_23_gram1504_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1504_run32_eq : (box27686_23_gram1504_run0.bind (run row27686Orientation.signs 32 0x97b5b79595749783b573b753b792b56287a1b781b28195718271874192a08490a9409740b398b19852b6b265b184917498a381939783b573827391738073b79287a1b281903184a092a021a0a9409740b398b19852b6b265b184917498a3b2a392a390a381939783b573827391738073b79287a184a1ba8182718741a341a490a9409740b398b198b265917498a3b2a392a390a38193a9839783b573a2739173ba81b7818741a34184a092a0a490a940b398b198917498a387a390a3b7938193a9839783b183)) = box27686_23_gram1504_run32 := by decide +kernel

private def box27686_23_gram1504_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1504_run32.bind (run row27686Orientation.signs 32 0x97b5b79595749783b573b753b792b56287a1b781b28195718271874192a08490a9409740b398b19852b6b265b184917498a381939783b573827391738073b79287a1b281903184a092a021a0a9409740b398b19852b6b265b184917498a3b2a392a390a381939783b573827391738073b79287a184a1ba8182718741a341a490a9409740b398))).map Grid.toRows)
private def box27686_23_gram1504_run64 : Option (Grid 12) := box27686_23_gram1504_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1504_run64_eq : (box27686_23_gram1504_run32.bind (run row27686Orientation.signs 32 0x97b5b79595749783b573b753b792b56287a1b781b28195718271874192a08490a9409740b398b19852b6b265b184917498a381939783b573827391738073b79287a1b281903184a092a021a0a9409740b398b19852b6b265b184917498a3b2a392a390a381939783b573827391738073b79287a184a1ba8182718741a341a490a9409740b398)) = box27686_23_gram1504_run64 := by decide +kernel

private def box27686_23_gram1504_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1504_run64.bind (run row27686Orientation.signs 32 0x97b5b79595749783b573b753b792b56287a1b781b28195718271874192a08490a9409740b398b19852b6b265b184917498a381939783b573827391738073b79287a1b2819031))).map Grid.toRows)
private def box27686_23_gram1504_run96 : Option (Grid 12) := box27686_23_gram1504_run96Rows.map Grid.ofRows
private theorem box27686_23_gram1504_run96_eq : (box27686_23_gram1504_run64.bind (run row27686Orientation.signs 32 0x97b5b79595749783b573b753b792b56287a1b781b28195718271874192a08490a9409740b398b19852b6b265b184917498a381939783b573827391738073b79287a1b2819031)) = box27686_23_gram1504_run96 := by decide +kernel

private def box27686_23_gram1504_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1504_run96.bind (run row27686Orientation.signs 3 0x97b5b7959574))).map Grid.toRows)
private def box27686_23_gram1504_run128 : Option (Grid 12) := box27686_23_gram1504_run128Rows.map Grid.ofRows
private theorem box27686_23_gram1504_run128_eq : (box27686_23_gram1504_run96.bind (run row27686Orientation.signs 3 0x97b5b7959574)) = box27686_23_gram1504_run128 := by decide +kernel

private theorem box27686_23_gram1504_run : box27686_23_gram1502_right.bind (run row27686Orientation.signs 131 0x97b5b79595749783b573b753b792b56287a1b781b28195718271874192a08490a9409740b398b19852b6b265b184917498a381939783b573827391738073b79287a1b281903184a092a021a0a9409740b398b19852b6b265b184917498a3b2a392a390a381939783b573827391738073b79287a184a1ba8182718741a341a490a9409740b398b198b265917498a3b2a392a390a38193a9839783b573a2739173ba81b7818741a34184a092a0a490a940b398b198917498a387a390a3b7938193a9839783b1835273917321738073a051a34154315031a4903270a940b398917498a397a387a390a38193a9839873a073547153717051a341a94087a3a07375a1a471a051a341) = box27686_23_gram1504_run128 :=
  run_from_eq row27686Orientation.signs 32 99 0x97b5b79595749783b573b753b792b56287a1b781b28195718271874192a08490a9409740b398b19852b6b265b184917498a381939783b573827391738073b79287a1b281903184a092a021a0a9409740b398b19852b6b265b184917498a3b2a392a390a381939783b573827391738073b79287a184a1ba8182718741a341a490a9409740b398b198b265917498a3b2a392a390a38193a9839783b573a2739173ba81b7818741a34184a092a0a490a940b398b198917498a387a390a3b7938193a9839783b1835273917321738073a051a34154315031a4903270a940b398917498a397a387a390a38193a9839873a073547153717051a341a94087a3a07375a1a471a051a341 box27686_23_gram1504_run0_eq (run_from_eq row27686Orientation.signs 32 67 0x97b5b79595749783b573b753b792b56287a1b781b28195718271874192a08490a9409740b398b19852b6b265b184917498a381939783b573827391738073b79287a1b281903184a092a021a0a9409740b398b19852b6b265b184917498a3b2a392a390a381939783b573827391738073b79287a184a1ba8182718741a341a490a9409740b398b198b265917498a3b2a392a390a38193a9839783b573a2739173ba81b7818741a34184a092a0a490a940b398b198917498a387a390a3b7938193a9839783b183 box27686_23_gram1504_run32_eq (run_from_eq row27686Orientation.signs 32 35 0x97b5b79595749783b573b753b792b56287a1b781b28195718271874192a08490a9409740b398b19852b6b265b184917498a381939783b573827391738073b79287a1b281903184a092a021a0a9409740b398b19852b6b265b184917498a3b2a392a390a381939783b573827391738073b79287a184a1ba8182718741a341a490a9409740b398 box27686_23_gram1504_run64_eq (run_from_eq row27686Orientation.signs 32 3 0x97b5b79595749783b573b753b792b56287a1b781b28195718271874192a08490a9409740b398b19852b6b265b184917498a381939783b573827391738073b79287a1b2819031 box27686_23_gram1504_run96_eq (box27686_23_gram1504_run128_eq))))

def box27686_23_gram1504 : Tree 12 := .close 131 0x97b5b79595749783b573b753b792b56287a1b781b28195718271874192a08490a9409740b398b19852b6b265b184917498a381939783b573827391738073b79287a1b281903184a092a021a0a9409740b398b19852b6b265b184917498a3b2a392a390a381939783b573827391738073b79287a184a1ba8182718741a341a490a9409740b398b198b265917498a3b2a392a390a38193a9839783b573a2739173ba81b7818741a34184a092a0a490a940b398b198917498a387a390a3b7938193a9839783b1835273917321738073a051a34154315031a4903270a940b398917498a397a387a390a38193a9839873a073547153717051a341a94087a3a07375a1a471a051a341
private theorem box27686_23_gram1504_checked : box27686_23_gram1504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1502_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1504_run (by decide +kernel)

def box27686_23_gram1502 : Tree 12 := .split 18 0x849398a080739871a940974087a3a073a341503140319143a47153714371327197317031 1 10 (128517674419536) box27686_23_gram1503 box27686_23_gram1504
private theorem box27686_23_gram1502_checked : box27686_23_gram1502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1501_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1502_run box27686_23_gram1502_left_eq box27686_23_gram1502_right_eq box27686_23_gram1503_checked box27686_23_gram1504_checked

private def box27686_23_gram1505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1501_right.bind (run row27686Orientation.signs 8 0x9140403132709143a471637143717031))).map Grid.toRows)
private def box27686_23_gram1505_run0 : Option (Grid 12) := box27686_23_gram1505_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1505_run0_eq : (box27686_23_gram1501_right.bind (run row27686Orientation.signs 8 0x9140403132709143a471637143717031)) = box27686_23_gram1505_run0 := by decide +kernel

private theorem box27686_23_gram1505_run : box27686_23_gram1501_right.bind (run row27686Orientation.signs 8 0x9140403132709143a471637143717031) = box27686_23_gram1505_run0 :=
  box27686_23_gram1505_run0_eq

private def box27686_23_gram1505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1505_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1505_left : Option (Grid 12) := box27686_23_gram1505_leftRows.map Grid.ofRows
private theorem box27686_23_gram1505_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1505_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1505_left := by decide +kernel

private def box27686_23_gram1505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1505_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1505_right : Option (Grid 12) := box27686_23_gram1505_rightRows.map Grid.ofRows
private theorem box27686_23_gram1505_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1505_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1505_right := by decide +kernel

private def box27686_23_gram1506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1505_left.bind (run row27686Orientation.signs 32 0x93a8a398a974a9839783987387a1a4818741973184909174819397839173807387a19031917481939783917387a1917498a381939783984087a38493a98380738471a34184a0a9409840981084a787a380a3a073a471a371a051))).map Grid.toRows)
private def box27686_23_gram1506_run0 : Option (Grid 12) := box27686_23_gram1506_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1506_run0_eq : (box27686_23_gram1505_left.bind (run row27686Orientation.signs 32 0x93a8a398a974a9839783987387a1a4818741973184909174819397839173807387a19031917481939783917387a1917498a381939783984087a38493a98380738471a34184a0a9409840981084a787a380a3a073a471a371a051)) = box27686_23_gram1506_run0 := by decide +kernel

private def box27686_23_gram1506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1506_run0.bind (run row27686Orientation.signs 13 0x93a8a398a974a9839783987387a1a48187419731849091748193))).map Grid.toRows)
private def box27686_23_gram1506_run32 : Option (Grid 12) := box27686_23_gram1506_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1506_run32_eq : (box27686_23_gram1506_run0.bind (run row27686Orientation.signs 13 0x93a8a398a974a9839783987387a1a48187419731849091748193)) = box27686_23_gram1506_run32 := by decide +kernel

private theorem box27686_23_gram1506_run : box27686_23_gram1505_left.bind (run row27686Orientation.signs 45 0x93a8a398a974a9839783987387a1a4818741973184909174819397839173807387a19031917481939783917387a1917498a381939783984087a38493a98380738471a34184a0a9409840981084a787a380a3a073a471a371a051) = box27686_23_gram1506_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x93a8a398a974a9839783987387a1a4818741973184909174819397839173807387a19031917481939783917387a1917498a381939783984087a38493a98380738471a34184a0a9409840981084a787a380a3a073a471a371a051 box27686_23_gram1506_run0_eq (box27686_23_gram1506_run32_eq)

def box27686_23_gram1506 : Tree 12 := .close 45 0x93a8a398a974a9839783987387a1a4818741973184909174819397839173807387a19031917481939783917387a1917498a381939783984087a38493a98380738471a34184a0a9409840981084a787a380a3a073a471a371a051
private theorem box27686_23_gram1506_checked : box27686_23_gram1506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1505_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1506_run (by decide +kernel)

private def box27686_23_gram1507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1505_right.bind (run row27686Orientation.signs 18 0x8073765363728471a0515031a94087a3765363725371a34184a7a67587a375a1a471a341))).map Grid.toRows)
private def box27686_23_gram1507_run0 : Option (Grid 12) := box27686_23_gram1507_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1507_run0_eq : (box27686_23_gram1505_right.bind (run row27686Orientation.signs 18 0x8073765363728471a0515031a94087a3765363725371a34184a7a67587a375a1a471a341)) = box27686_23_gram1507_run0 := by decide +kernel

private theorem box27686_23_gram1507_run : box27686_23_gram1505_right.bind (run row27686Orientation.signs 18 0x8073765363728471a0515031a94087a3765363725371a34184a7a67587a375a1a471a341) = box27686_23_gram1507_run0 :=
  box27686_23_gram1507_run0_eq

private def box27686_23_gram1507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1507_run0 0 0 3 7 (60268909748020) false).map Grid.toRows)
private def box27686_23_gram1507_left : Option (Grid 12) := box27686_23_gram1507_leftRows.map Grid.ofRows
private theorem box27686_23_gram1507_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1507_run0 0 0 3 7 (60268909748020) false = box27686_23_gram1507_left := by decide +kernel

private def box27686_23_gram1507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1507_run0 0 0 3 7 (60268909748020) true).map Grid.toRows)
private def box27686_23_gram1507_right : Option (Grid 12) := box27686_23_gram1507_rightRows.map Grid.ofRows
private theorem box27686_23_gram1507_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1507_run0 0 0 3 7 (60268909748020) true = box27686_23_gram1507_right := by decide +kernel

private def box27686_23_gram1508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1507_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b861a59671a6218621762161a598a381939783827380737692a621a9409740914061a587a396a392a3a98397839873a2732173a65390436352a341403192a03270a9409840974097a387a3527391436372a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1508_run0 : Option (Grid 12) := box27686_23_gram1508_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1508_run0_eq : (box27686_23_gram1507_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b861a59671a6218621762161a598a381939783827380737692a621a9409740914061a587a396a392a3a98397839873a2732173a65390436352a341403192a03270a9409840974097a387a3527391436372a3715371437170313270)) = box27686_23_gram1508_run0 := by decide +kernel

private def box27686_23_gram1508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1508_run0.bind (run row27686Orientation.signs 21 0x60828072607276816081826186b996b861a59671a6218621762161a598a381939783827380737692a621))).map Grid.toRows)
private def box27686_23_gram1508_run32 : Option (Grid 12) := box27686_23_gram1508_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1508_run32_eq : (box27686_23_gram1508_run0.bind (run row27686Orientation.signs 21 0x60828072607276816081826186b996b861a59671a6218621762161a598a381939783827380737692a621)) = box27686_23_gram1508_run32 := by decide +kernel

private theorem box27686_23_gram1508_run : box27686_23_gram1507_left.bind (run row27686Orientation.signs 53 0x60828072607276816081826186b996b861a59671a6218621762161a598a381939783827380737692a621a9409740914061a587a396a392a3a98397839873a2732173a65390436352a341403192a03270a9409840974097a387a3527391436372a3715371437170313270) = box27686_23_gram1508_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x60828072607276816081826186b996b861a59671a6218621762161a598a381939783827380737692a621a9409740914061a587a396a392a3a98397839873a2732173a65390436352a341403192a03270a9409840974097a387a3527391436372a3715371437170313270 box27686_23_gram1508_run0_eq (box27686_23_gram1508_run32_eq)

def box27686_23_gram1508 : Tree 12 := .close 53 0x60828072607276816081826186b996b861a59671a6218621762161a598a381939783827380737692a621a9409740914061a587a396a392a3a98397839873a2732173a65390436352a341403192a03270a9409840974097a387a3527391436372a3715371437170313270
private theorem box27686_23_gram1508_checked : box27686_23_gram1508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1507_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1508_run (by decide +kernel)

private def box27686_23_gram1509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1507_right.bind (run row27686Orientation.signs 32 0x826186b996b861a59675819397838273917387a196719571a6218621762186b996b861a596a38193978382739173769287a18741a621862184a061a598a396a392a3819397839873a27382738073a653635287a1874184a092a032a0a940974091408193a983987352732173807390436372a051a3415031403132a03270974084939783a07391439043a37163715371437170319840))).map Grid.toRows)
private def box27686_23_gram1509_run0 : Option (Grid 12) := box27686_23_gram1509_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1509_run0_eq : (box27686_23_gram1507_right.bind (run row27686Orientation.signs 32 0x826186b996b861a59675819397838273917387a196719571a6218621762186b996b861a596a38193978382739173769287a18741a621862184a061a598a396a392a3819397839873a27382738073a653635287a1874184a092a032a0a940974091408193a983987352732173807390436372a051a3415031403132a03270974084939783a07391439043a37163715371437170319840)) = box27686_23_gram1509_run0 := by decide +kernel

private def box27686_23_gram1509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1509_run0.bind (run row27686Orientation.signs 32 0x826186b996b861a59675819397838273917387a196719571a6218621762186b996b861a596a38193978382739173769287a18741a621862184a061a598a396a392a3819397839873a27382738073a653635287a18741))).map Grid.toRows)
private def box27686_23_gram1509_run32 : Option (Grid 12) := box27686_23_gram1509_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1509_run32_eq : (box27686_23_gram1509_run0.bind (run row27686Orientation.signs 32 0x826186b996b861a59675819397838273917387a196719571a6218621762186b996b861a596a38193978382739173769287a18741a621862184a061a598a396a392a3819397839873a27382738073a653635287a18741)) = box27686_23_gram1509_run32 := by decide +kernel

private def box27686_23_gram1509_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1509_run32.bind (run row27686Orientation.signs 11 0x826186b996b861a59675819397838273917387a19671))).map Grid.toRows)
private def box27686_23_gram1509_run64 : Option (Grid 12) := box27686_23_gram1509_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1509_run64_eq : (box27686_23_gram1509_run32.bind (run row27686Orientation.signs 11 0x826186b996b861a59675819397838273917387a19671)) = box27686_23_gram1509_run64 := by decide +kernel

private theorem box27686_23_gram1509_run : box27686_23_gram1507_right.bind (run row27686Orientation.signs 75 0x826186b996b861a59675819397838273917387a196719571a6218621762186b996b861a596a38193978382739173769287a18741a621862184a061a598a396a392a3819397839873a27382738073a653635287a1874184a092a032a0a940974091408193a983987352732173807390436372a051a3415031403132a03270974084939783a07391439043a37163715371437170319840) = box27686_23_gram1509_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x826186b996b861a59675819397838273917387a196719571a6218621762186b996b861a596a38193978382739173769287a18741a621862184a061a598a396a392a3819397839873a27382738073a653635287a1874184a092a032a0a940974091408193a983987352732173807390436372a051a3415031403132a03270974084939783a07391439043a37163715371437170319840 box27686_23_gram1509_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x826186b996b861a59675819397838273917387a196719571a6218621762186b996b861a596a38193978382739173769287a18741a621862184a061a598a396a392a3819397839873a27382738073a653635287a18741 box27686_23_gram1509_run32_eq (box27686_23_gram1509_run64_eq))

def box27686_23_gram1509 : Tree 12 := .close 75 0x826186b996b861a59675819397838273917387a196719571a6218621762186b996b861a596a38193978382739173769287a18741a621862184a061a598a396a392a3819397839873a27382738073a653635287a1874184a092a032a0a940974091408193a983987352732173807390436372a051a3415031403132a03270974084939783a07391439043a37163715371437170319840
private theorem box27686_23_gram1509_checked : box27686_23_gram1509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1507_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1509_run (by decide +kernel)

def box27686_23_gram1507 : Tree 12 := .split 18 0x8073765363728471a0515031a94087a3765363725371a34184a7a67587a375a1a471a341 3 7 (60268909748020) box27686_23_gram1508 box27686_23_gram1509
private theorem box27686_23_gram1507_checked : box27686_23_gram1507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1505_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1507_run box27686_23_gram1507_left_eq box27686_23_gram1507_right_eq box27686_23_gram1508_checked box27686_23_gram1509_checked

def box27686_23_gram1505 : Tree 12 := .split 8 0x9140403132709143a471637143717031 1 10 (128517674419536) box27686_23_gram1506 box27686_23_gram1507
private theorem box27686_23_gram1505_checked : box27686_23_gram1505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1501_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1505_run box27686_23_gram1505_left_eq box27686_23_gram1505_right_eq box27686_23_gram1506_checked box27686_23_gram1507_checked

def box27686_23_gram1501 : Tree 12 := .split 2 0x92303270 1 7 (-82972851789727) box27686_23_gram1502 box27686_23_gram1505
private theorem box27686_23_gram1501_checked : box27686_23_gram1501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1491_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1501_run box27686_23_gram1501_left_eq box27686_23_gram1501_right_eq box27686_23_gram1502_checked box27686_23_gram1505_checked

def box27686_23_gram1491 : Tree 12 := .split 6 0xa0519541507375a154a1a941 3 7 (54350821577073) box27686_23_gram1492 box27686_23_gram1501
theorem box27686_23_gram1491_checked : box27686_23_gram1491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1490_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1491_run box27686_23_gram1491_left_eq box27686_23_gram1491_right_eq box27686_23_gram1492_checked box27686_23_gram1501_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
