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
private def box27686_29_gram2123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2122_left.bind (run row27686Orientation.signs 10 0x507398a3a34140313270a9409240a07343717031))).map Grid.toRows)
private def box27686_29_gram2123_run0 : Option (Grid 12) := box27686_29_gram2123_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2123_run0_eq : (box27686_29_gram2122_left.bind (run row27686Orientation.signs 10 0x507398a3a34140313270a9409240a07343717031)) = box27686_29_gram2123_run0 := by decide +kernel

private theorem box27686_29_gram2123_run : box27686_29_gram2122_left.bind (run row27686Orientation.signs 10 0x507398a3a34140313270a9409240a07343717031) = box27686_29_gram2123_run0 :=
  box27686_29_gram2123_run0_eq

private def box27686_29_gram2123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2123_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram2123_left : Option (Grid 12) := box27686_29_gram2123_leftRows.map Grid.ofRows
private theorem box27686_29_gram2123_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2123_run0 0 0 1 10 (153078703905422) false = box27686_29_gram2123_left := by decide +kernel

private def box27686_29_gram2123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2123_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram2123_right : Option (Grid 12) := box27686_29_gram2123_rightRows.map Grid.ofRows
private theorem box27686_29_gram2123_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2123_run0 0 0 1 10 (153078703905422) true = box27686_29_gram2123_right := by decide +kernel

private def box27686_29_gram2124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2123_left.bind (run row27686Orientation.signs 8 0x9840807384a787a38493a471a051a341))).map Grid.toRows)
private def box27686_29_gram2124_run0 : Option (Grid 12) := box27686_29_gram2124_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2124_run0_eq : (box27686_29_gram2123_left.bind (run row27686Orientation.signs 8 0x9840807384a787a38493a471a051a341)) = box27686_29_gram2124_run0 := by decide +kernel

private theorem box27686_29_gram2124_run : box27686_29_gram2123_left.bind (run row27686Orientation.signs 8 0x9840807384a787a38493a471a051a341) = box27686_29_gram2124_run0 :=
  box27686_29_gram2124_run0_eq

private def box27686_29_gram2124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2124_run0 0 0 1 7 (-106542349293527) false).map Grid.toRows)
private def box27686_29_gram2124_left : Option (Grid 12) := box27686_29_gram2124_leftRows.map Grid.ofRows
private theorem box27686_29_gram2124_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2124_run0 0 0 1 7 (-106542349293527) false = box27686_29_gram2124_left := by decide +kernel

private def box27686_29_gram2124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2124_run0 0 0 1 7 (-106542349293527) true).map Grid.toRows)
private def box27686_29_gram2124_right : Option (Grid 12) := box27686_29_gram2124_rightRows.map Grid.ofRows
private theorem box27686_29_gram2124_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2124_run0 0 0 1 7 (-106542349293527) true = box27686_29_gram2124_right := by decide +kernel

private def box27686_29_gram2125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2124_left.bind (run row27686Orientation.signs 32 0x7352753252b6b265b573b273b73232a052b6b375b265b7a3ba73b573b273a273b73232a0b3a952b6b265b7a3b573a2735273b79232a0a94052b6b26592a390a3b573a2735273b79252b6b26592a3b57392a032a0b3a9b7a8ba83b783a273527332a0a940b3a9b39890a387939873a27332a0a940974097a387a390a3a9839873a273a0735371a34140313270a940984097408493a073807375a1a4718471437132717031))).map Grid.toRows)
private def box27686_29_gram2125_run0 : Option (Grid 12) := box27686_29_gram2125_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2125_run0_eq : (box27686_29_gram2124_left.bind (run row27686Orientation.signs 32 0x7352753252b6b265b573b273b73232a052b6b375b265b7a3ba73b573b273a273b73232a0b3a952b6b265b7a3b573a2735273b79232a0a94052b6b26592a390a3b573a2735273b79252b6b26592a3b57392a032a0b3a9b7a8ba83b783a273527332a0a940b3a9b39890a387939873a27332a0a940974097a387a390a3a9839873a273a0735371a34140313270a940984097408493a073807375a1a4718471437132717031)) = box27686_29_gram2125_run0 := by decide +kernel

private def box27686_29_gram2125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2125_run0.bind (run row27686Orientation.signs 32 0x7352753252b6b265b573b273b73232a052b6b375b265b7a3ba73b573b273a273b73232a0b3a952b6b265b7a3b573a2735273b79232a0a94052b6b26592a390a3b573a2735273b79252b6b26592a3b57392a032a0b3a9b7a8ba83b783a273527332a0a940))).map Grid.toRows)
private def box27686_29_gram2125_run32 : Option (Grid 12) := box27686_29_gram2125_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2125_run32_eq : (box27686_29_gram2125_run0.bind (run row27686Orientation.signs 32 0x7352753252b6b265b573b273b73232a052b6b375b265b7a3ba73b573b273a273b73232a0b3a952b6b265b7a3b573a2735273b79232a0a94052b6b26592a390a3b573a2735273b79252b6b26592a3b57392a032a0b3a9b7a8ba83b783a273527332a0a940)) = box27686_29_gram2125_run32 := by decide +kernel

private def box27686_29_gram2125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2125_run32.bind (run row27686Orientation.signs 18 0x7352753252b6b265b573b273b73232a052b6b375b265b7a3ba73b573b273a273b73232a0))).map Grid.toRows)
private def box27686_29_gram2125_run64 : Option (Grid 12) := box27686_29_gram2125_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2125_run64_eq : (box27686_29_gram2125_run32.bind (run row27686Orientation.signs 18 0x7352753252b6b265b573b273b73232a052b6b375b265b7a3ba73b573b273a273b73232a0)) = box27686_29_gram2125_run64 := by decide +kernel

private theorem box27686_29_gram2125_run : box27686_29_gram2124_left.bind (run row27686Orientation.signs 82 0x7352753252b6b265b573b273b73232a052b6b375b265b7a3ba73b573b273a273b73232a0b3a952b6b265b7a3b573a2735273b79232a0a94052b6b26592a390a3b573a2735273b79252b6b26592a3b57392a032a0b3a9b7a8ba83b783a273527332a0a940b3a9b39890a387939873a27332a0a940974097a387a390a3a9839873a273a0735371a34140313270a940984097408493a073807375a1a4718471437132717031) = box27686_29_gram2125_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x7352753252b6b265b573b273b73232a052b6b375b265b7a3ba73b573b273a273b73232a0b3a952b6b265b7a3b573a2735273b79232a0a94052b6b26592a390a3b573a2735273b79252b6b26592a3b57392a032a0b3a9b7a8ba83b783a273527332a0a940b3a9b39890a387939873a27332a0a940974097a387a390a3a9839873a273a0735371a34140313270a940984097408493a073807375a1a4718471437132717031 box27686_29_gram2125_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x7352753252b6b265b573b273b73232a052b6b375b265b7a3ba73b573b273a273b73232a0b3a952b6b265b7a3b573a2735273b79232a0a94052b6b26592a390a3b573a2735273b79252b6b26592a3b57392a032a0b3a9b7a8ba83b783a273527332a0a940 box27686_29_gram2125_run32_eq (box27686_29_gram2125_run64_eq))

def box27686_29_gram2125 : Tree 12 := .close 82 0x7352753252b6b265b573b273b73232a052b6b375b265b7a3ba73b573b273a273b73232a0b3a952b6b265b7a3b573a2735273b79232a0a94052b6b26592a390a3b573a2735273b79252b6b26592a3b57392a032a0b3a9b7a8ba83b783a273527332a0a940b3a9b39890a387939873a27332a0a940974097a387a390a3a9839873a273a0735371a34140313270a940984097408493a073807375a1a4718471437132717031
private theorem box27686_29_gram2125_checked : box27686_29_gram2125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2124_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2125_run (by decide +kernel)

private def box27686_29_gram2126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2124_right.bind (run row27686Orientation.signs 7 0x53719840849375a1a47184716371))).map Grid.toRows)
private def box27686_29_gram2126_run0 : Option (Grid 12) := box27686_29_gram2126_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2126_run0_eq : (box27686_29_gram2124_right.bind (run row27686Orientation.signs 7 0x53719840849375a1a47184716371)) = box27686_29_gram2126_run0 := by decide +kernel

private theorem box27686_29_gram2126_run : box27686_29_gram2124_right.bind (run row27686Orientation.signs 7 0x53719840849375a1a47184716371) = box27686_29_gram2126_run0 :=
  box27686_29_gram2126_run0_eq

private def box27686_29_gram2126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2126_run0 0 0 3 7 (27254938469181) false).map Grid.toRows)
private def box27686_29_gram2126_left : Option (Grid 12) := box27686_29_gram2126_leftRows.map Grid.ofRows
private theorem box27686_29_gram2126_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2126_run0 0 0 3 7 (27254938469181) false = box27686_29_gram2126_left := by decide +kernel

private def box27686_29_gram2126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2126_run0 0 0 3 7 (27254938469181) true).map Grid.toRows)
private def box27686_29_gram2126_right : Option (Grid 12) := box27686_29_gram2126_rightRows.map Grid.ofRows
private theorem box27686_29_gram2126_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2126_run0 0 0 3 7 (27254938469181) true = box27686_29_gram2126_right := by decide +kernel

private def box27686_29_gram2127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2126_left.bind (run row27686Orientation.signs 14 0xb39898739740879321739073637240313270a940974087a343717031))).map Grid.toRows)
private def box27686_29_gram2127_run0 : Option (Grid 12) := box27686_29_gram2127_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2127_run0_eq : (box27686_29_gram2126_left.bind (run row27686Orientation.signs 14 0xb39898739740879321739073637240313270a940974087a343717031)) = box27686_29_gram2127_run0 := by decide +kernel

private theorem box27686_29_gram2127_run : box27686_29_gram2126_left.bind (run row27686Orientation.signs 14 0xb39898739740879321739073637240313270a940974087a343717031) = box27686_29_gram2127_run0 :=
  box27686_29_gram2127_run0_eq

private def box27686_29_gram2127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2127_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2127_left : Option (Grid 12) := box27686_29_gram2127_leftRows.map Grid.ofRows
private theorem box27686_29_gram2127_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2127_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2127_left := by decide +kernel

private def box27686_29_gram2127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2127_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2127_right : Option (Grid 12) := box27686_29_gram2127_rightRows.map Grid.ofRows
private theorem box27686_29_gram2127_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2127_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2127_right := by decide +kernel

private def box27686_29_gram2128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2127_left.bind (run row27686Orientation.signs 29 0x52b6b265b2a3b573a273b781b398b198917498a397a38793b193a983987391738173a341a940b79497a387a390a3a9835273a073a471a051a341))).map Grid.toRows)
private def box27686_29_gram2128_run0 : Option (Grid 12) := box27686_29_gram2128_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2128_run0_eq : (box27686_29_gram2127_left.bind (run row27686Orientation.signs 29 0x52b6b265b2a3b573a273b781b398b198917498a397a38793b193a983987391738173a341a940b79497a387a390a3a9835273a073a471a051a341)) = box27686_29_gram2128_run0 := by decide +kernel

private theorem box27686_29_gram2128_run : box27686_29_gram2127_left.bind (run row27686Orientation.signs 29 0x52b6b265b2a3b573a273b781b398b198917498a397a38793b193a983987391738173a341a940b79497a387a390a3a9835273a073a471a051a341) = box27686_29_gram2128_run0 :=
  box27686_29_gram2128_run0_eq

def box27686_29_gram2128 : Tree 12 := .close 29 0x52b6b265b2a3b573a273b781b398b198917498a397a38793b193a983987391738173a341a940b79497a387a390a3a9835273a073a471a051a341
private theorem box27686_29_gram2128_checked : box27686_29_gram2128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2127_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2128_run (by decide +kernel)

private def box27686_29_gram2129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2127_right.bind (run row27686Orientation.signs 32 0x632163a9a9b896b898b661a5ba929671a6218621762186b961a5b26596a3b57382739173b79276929671a6216321b7a8b39861a5b26587938193ba839873b573a62192a0a94097409140b7a8b39861a5ba83b7839873a621b39887a392a390a38793a9839873a273527391732173a07361525371a34132a0a940a67587a35273a073765375a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2129_run0 : Option (Grid 12) := box27686_29_gram2129_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2129_run0_eq : (box27686_29_gram2127_right.bind (run row27686Orientation.signs 32 0x632163a9a9b896b898b661a5ba929671a6218621762186b961a5b26596a3b57382739173b79276929671a6216321b7a8b39861a5b26587938193ba839873b573a62192a0a94097409140b7a8b39861a5ba83b7839873a621b39887a392a390a38793a9839873a273527391732173a07361525371a34132a0a940a67587a35273a073765375a1a471a051a341)) = box27686_29_gram2129_run0 := by decide +kernel

private def box27686_29_gram2129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2129_run0.bind (run row27686Orientation.signs 32 0x632163a9a9b896b898b661a5ba929671a6218621762186b961a5b26596a3b57382739173b79276929671a6216321b7a8b39861a5b26587938193ba839873b573a62192a0a94097409140b7a8))).map Grid.toRows)
private def box27686_29_gram2129_run32 : Option (Grid 12) := box27686_29_gram2129_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2129_run32_eq : (box27686_29_gram2129_run0.bind (run row27686Orientation.signs 32 0x632163a9a9b896b898b661a5ba929671a6218621762186b961a5b26596a3b57382739173b79276929671a6216321b7a8b39861a5b26587938193ba839873b573a62192a0a94097409140b7a8)) = box27686_29_gram2129_run32 := by decide +kernel

private def box27686_29_gram2129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2129_run32.bind (run row27686Orientation.signs 6 0x632163a9a9b896b898b661a5))).map Grid.toRows)
private def box27686_29_gram2129_run64 : Option (Grid 12) := box27686_29_gram2129_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2129_run64_eq : (box27686_29_gram2129_run32.bind (run row27686Orientation.signs 6 0x632163a9a9b896b898b661a5)) = box27686_29_gram2129_run64 := by decide +kernel

private theorem box27686_29_gram2129_run : box27686_29_gram2127_right.bind (run row27686Orientation.signs 70 0x632163a9a9b896b898b661a5ba929671a6218621762186b961a5b26596a3b57382739173b79276929671a6216321b7a8b39861a5b26587938193ba839873b573a62192a0a94097409140b7a8b39861a5ba83b7839873a621b39887a392a390a38793a9839873a273527391732173a07361525371a34132a0a940a67587a35273a073765375a1a471a051a341) = box27686_29_gram2129_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x632163a9a9b896b898b661a5ba929671a6218621762186b961a5b26596a3b57382739173b79276929671a6216321b7a8b39861a5b26587938193ba839873b573a62192a0a94097409140b7a8b39861a5ba83b7839873a621b39887a392a390a38793a9839873a273527391732173a07361525371a34132a0a940a67587a35273a073765375a1a471a051a341 box27686_29_gram2129_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x632163a9a9b896b898b661a5ba929671a6218621762186b961a5b26596a3b57382739173b79276929671a6216321b7a8b39861a5b26587938193ba839873b573a62192a0a94097409140b7a8 box27686_29_gram2129_run32_eq (box27686_29_gram2129_run64_eq))

def box27686_29_gram2129 : Tree 12 := .close 70 0x632163a9a9b896b898b661a5ba929671a6218621762186b961a5b26596a3b57382739173b79276929671a6216321b7a8b39861a5b26587938193ba839873b573a62192a0a94097409140b7a8b39861a5ba83b7839873a621b39887a392a390a38793a9839873a273527391732173a07361525371a34132a0a940a67587a35273a073765375a1a471a051a341
private theorem box27686_29_gram2129_checked : box27686_29_gram2129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2127_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2129_run (by decide +kernel)

def box27686_29_gram2127 : Tree 12 := .split 14 0xb39898739740879321739073637240313270a940974087a343717031 1 10 (147453632121714) box27686_29_gram2128 box27686_29_gram2129
private theorem box27686_29_gram2127_checked : box27686_29_gram2127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2126_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2127_run box27686_29_gram2127_left_eq box27686_29_gram2127_right_eq box27686_29_gram2128_checked box27686_29_gram2129_checked

private def box27686_29_gram2130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2126_right.bind (run row27686Orientation.signs 20 0xb783b39887939873974090a3a9402173907332a0974087a3a983a073a34140313270537143717031))).map Grid.toRows)
private def box27686_29_gram2130_run0 : Option (Grid 12) := box27686_29_gram2130_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2130_run0_eq : (box27686_29_gram2126_right.bind (run row27686Orientation.signs 20 0xb783b39887939873974090a3a9402173907332a0974087a3a983a073a34140313270537143717031)) = box27686_29_gram2130_run0 := by decide +kernel

private theorem box27686_29_gram2130_run : box27686_29_gram2126_right.bind (run row27686Orientation.signs 20 0xb783b39887939873974090a3a9402173907332a0974087a3a983a073a34140313270537143717031) = box27686_29_gram2130_run0 :=
  box27686_29_gram2130_run0_eq

private def box27686_29_gram2130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2130_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2130_left : Option (Grid 12) := box27686_29_gram2130_leftRows.map Grid.ofRows
private theorem box27686_29_gram2130_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2130_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2130_left := by decide +kernel

private def box27686_29_gram2130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2130_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2130_right : Option (Grid 12) := box27686_29_gram2130_rightRows.map Grid.ofRows
private theorem box27686_29_gram2130_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2130_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2130_right := by decide +kernel

private def box27686_29_gram2131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2130_left.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3ba81a621b598b398b1989574917498a397a395a3b1938193a9839873b5738573a2739173615254a18571a34132a0a940b794917497a387a390a3a983527375a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2131_run0 : Option (Grid 12) := box27686_29_gram2131_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2131_run0_eq : (box27686_29_gram2130_left.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3ba81a621b598b398b1989574917498a397a395a3b1938193a9839873b5738573a2739173615254a18571a34132a0a940b794917497a387a390a3a983527375a1a471a051a341)) = box27686_29_gram2131_run0 := by decide +kernel

private def box27686_29_gram2131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2131_run0.bind (run row27686Orientation.signs 7 0x21b6b1a561a5b2a3ba81a621b598))).map Grid.toRows)
private def box27686_29_gram2131_run32 : Option (Grid 12) := box27686_29_gram2131_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2131_run32_eq : (box27686_29_gram2131_run0.bind (run row27686Orientation.signs 7 0x21b6b1a561a5b2a3ba81a621b598)) = box27686_29_gram2131_run32 := by decide +kernel

private theorem box27686_29_gram2131_run : box27686_29_gram2130_left.bind (run row27686Orientation.signs 39 0x21b6b1a561a5b2a3ba81a621b598b398b1989574917498a397a395a3b1938193a9839873b5738573a2739173615254a18571a34132a0a940b794917497a387a390a3a983527375a1a471a051a341) = box27686_29_gram2131_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x21b6b1a561a5b2a3ba81a621b598b398b1989574917498a397a395a3b1938193a9839873b5738573a2739173615254a18571a34132a0a940b794917497a387a390a3a983527375a1a471a051a341 box27686_29_gram2131_run0_eq (box27686_29_gram2131_run32_eq)

def box27686_29_gram2131 : Tree 12 := .close 39 0x21b6b1a561a5b2a3ba81a621b598b398b1989574917498a397a395a3b1938193a9839873b5738573a2739173615254a18571a34132a0a940b794917497a387a390a3a983527375a1a471a051a341
private theorem box27686_29_gram2131_checked : box27686_29_gram2131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2130_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2131_run (by decide +kernel)

private def box27686_29_gram2132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2130_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3ba83b573a273b79292a032a0a9409740b3a9b7a8b3a8b398b26597a387a392a390a3a9839873b573a2735273a0735371a34132a0a940b7a887a390a3ba83a983a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2132_run0 : Option (Grid 12) := box27686_29_gram2132_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2132_run0_eq : (box27686_29_gram2130_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3ba83b573a273b79292a032a0a9409740b3a9b7a8b3a8b398b26597a387a392a390a3a9839873b573a2735273a0735371a34132a0a940b7a887a390a3ba83a983a273a07375a1a471a051a341)) = box27686_29_gram2132_run0 := by decide +kernel

private def box27686_29_gram2132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2132_run0.bind (run row27686Orientation.signs 9 0xa15252b6b2a3ba83b573a273b79292a032a0))).map Grid.toRows)
private def box27686_29_gram2132_run32 : Option (Grid 12) := box27686_29_gram2132_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2132_run32_eq : (box27686_29_gram2132_run0.bind (run row27686Orientation.signs 9 0xa15252b6b2a3ba83b573a273b79292a032a0)) = box27686_29_gram2132_run32 := by decide +kernel

private theorem box27686_29_gram2132_run : box27686_29_gram2130_right.bind (run row27686Orientation.signs 41 0xa15252b6b2a3ba83b573a273b79292a032a0a9409740b3a9b7a8b3a8b398b26597a387a392a390a3a9839873b573a2735273a0735371a34132a0a940b7a887a390a3ba83a983a273a07375a1a471a051a341) = box27686_29_gram2132_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa15252b6b2a3ba83b573a273b79292a032a0a9409740b3a9b7a8b3a8b398b26597a387a392a390a3a9839873b573a2735273a0735371a34132a0a940b7a887a390a3ba83a983a273a07375a1a471a051a341 box27686_29_gram2132_run0_eq (box27686_29_gram2132_run32_eq)

def box27686_29_gram2132 : Tree 12 := .close 41 0xa15252b6b2a3ba83b573a273b79292a032a0a9409740b3a9b7a8b3a8b398b26597a387a392a390a3a9839873b573a2735273a0735371a34132a0a940b7a887a390a3ba83a983a273a07375a1a471a051a341
private theorem box27686_29_gram2132_checked : box27686_29_gram2132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2130_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2132_run (by decide +kernel)

def box27686_29_gram2130 : Tree 12 := .split 20 0xb783b39887939873974090a3a9402173907332a0974087a3a983a073a34140313270537143717031 1 10 (147453632121714) box27686_29_gram2131 box27686_29_gram2132
private theorem box27686_29_gram2130_checked : box27686_29_gram2130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2126_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2130_run box27686_29_gram2130_left_eq box27686_29_gram2130_right_eq box27686_29_gram2131_checked box27686_29_gram2132_checked

def box27686_29_gram2126 : Tree 12 := .split 7 0x53719840849375a1a47184716371 3 7 (27254938469181) box27686_29_gram2127 box27686_29_gram2130
private theorem box27686_29_gram2126_checked : box27686_29_gram2126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2124_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2126_run box27686_29_gram2126_left_eq box27686_29_gram2126_right_eq box27686_29_gram2127_checked box27686_29_gram2130_checked

def box27686_29_gram2124 : Tree 12 := .split 8 0x9840807384a787a38493a471a051a341 1 7 (-106542349293527) box27686_29_gram2125 box27686_29_gram2126
private theorem box27686_29_gram2124_checked : box27686_29_gram2124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2123_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2124_run box27686_29_gram2124_left_eq box27686_29_gram2124_right_eq box27686_29_gram2125_checked box27686_29_gram2126_checked

private def box27686_29_gram2133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2123_right.bind (run row27686Orientation.signs 12 0x984084a787a384938073a34198a387a382a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2133_run0 : Option (Grid 12) := box27686_29_gram2133_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2133_run0_eq : (box27686_29_gram2123_right.bind (run row27686Orientation.signs 12 0x984084a787a384938073a34198a387a382a1a471a051a341)) = box27686_29_gram2133_run0 := by decide +kernel

private theorem box27686_29_gram2133_run : box27686_29_gram2123_right.bind (run row27686Orientation.signs 12 0x984084a787a384938073a34198a387a382a1a471a051a341) = box27686_29_gram2133_run0 :=
  box27686_29_gram2133_run0_eq

private def box27686_29_gram2133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2133_run0 0 0 1 7 (-106542349293527) false).map Grid.toRows)
private def box27686_29_gram2133_left : Option (Grid 12) := box27686_29_gram2133_leftRows.map Grid.ofRows
private theorem box27686_29_gram2133_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2133_run0 0 0 1 7 (-106542349293527) false = box27686_29_gram2133_left := by decide +kernel

private def box27686_29_gram2133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2133_run0 0 0 1 7 (-106542349293527) true).map Grid.toRows)
private def box27686_29_gram2133_right : Option (Grid 12) := box27686_29_gram2133_rightRows.map Grid.ofRows
private theorem box27686_29_gram2133_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2133_run0 0 0 1 7 (-106542349293527) true = box27686_29_gram2133_right := by decide +kernel

private def box27686_29_gram2134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2133_left.bind (run row27686Orientation.signs 22 0x5371b3989873a27332a097409140b3a887a375a390a3a273a341403132a0a940a273a073a471537143717031))).map Grid.toRows)
private def box27686_29_gram2134_run0 : Option (Grid 12) := box27686_29_gram2134_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2134_run0_eq : (box27686_29_gram2133_left.bind (run row27686Orientation.signs 22 0x5371b3989873a27332a097409140b3a887a375a390a3a273a341403132a0a940a273a073a471537143717031)) = box27686_29_gram2134_run0 := by decide +kernel

private theorem box27686_29_gram2134_run : box27686_29_gram2133_left.bind (run row27686Orientation.signs 22 0x5371b3989873a27332a097409140b3a887a375a390a3a273a341403132a0a940a273a073a471537143717031) = box27686_29_gram2134_run0 :=
  box27686_29_gram2134_run0_eq

private def box27686_29_gram2134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2134_run0 0 0 3 7 (27254938469181) false).map Grid.toRows)
private def box27686_29_gram2134_left : Option (Grid 12) := box27686_29_gram2134_leftRows.map Grid.ofRows
private theorem box27686_29_gram2134_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2134_run0 0 0 3 7 (27254938469181) false = box27686_29_gram2134_left := by decide +kernel

private def box27686_29_gram2134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2134_run0 0 0 3 7 (27254938469181) true).map Grid.toRows)
private def box27686_29_gram2134_right : Option (Grid 12) := box27686_29_gram2134_rightRows.map Grid.ofRows
private theorem box27686_29_gram2134_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2134_run0 0 0 3 7 (27254938469181) true = box27686_29_gram2134_right := by decide +kernel

private def box27686_29_gram2135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2134_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a8b39752b6b375b265b573a27382735273ba81b781827132a0b7a8b2a8b398b198879381939873a27382739173ba8132a09740b19887a375a38793b19381939873a2739173a0739073703132a0))).map Grid.toRows)
private def box27686_29_gram2135_run0 : Option (Grid 12) := box27686_29_gram2135_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2135_run0_eq : (box27686_29_gram2134_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a8b39752b6b375b265b573a27382735273ba81b781827132a0b7a8b2a8b398b198879381939873a27382739173ba8132a09740b19887a375a38793b19381939873a2739173a0739073703132a0)) = box27686_29_gram2135_run0 := by decide +kernel

private def box27686_29_gram2135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2135_run0.bind (run row27686Orientation.signs 14 0xb265b573b273b753b562b732b7a8b2a8b39752b6b375b265b573a273))).map Grid.toRows)
private def box27686_29_gram2135_run32 : Option (Grid 12) := box27686_29_gram2135_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2135_run32_eq : (box27686_29_gram2135_run0.bind (run row27686Orientation.signs 14 0xb265b573b273b753b562b732b7a8b2a8b39752b6b375b265b573a273)) = box27686_29_gram2135_run32 := by decide +kernel

private theorem box27686_29_gram2135_run : box27686_29_gram2134_left.bind (run row27686Orientation.signs 46 0xb265b573b273b753b562b732b7a8b2a8b39752b6b375b265b573a27382735273ba81b781827132a0b7a8b2a8b398b198879381939873a27382739173ba8132a09740b19887a375a38793b19381939873a2739173a0739073703132a0) = box27686_29_gram2135_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb265b573b273b753b562b732b7a8b2a8b39752b6b375b265b573a27382735273ba81b781827132a0b7a8b2a8b398b198879381939873a27382739173ba8132a09740b19887a375a38793b19381939873a2739173a0739073703132a0 box27686_29_gram2135_run0_eq (box27686_29_gram2135_run32_eq)

def box27686_29_gram2135 : Tree 12 := .close 46 0xb265b573b273b753b562b732b7a8b2a8b39752b6b375b265b573a27382735273ba81b781827132a0b7a8b2a8b398b198879381939873a27382739173ba8132a09740b19887a375a38793b19381939873a2739173a0739073703132a0
private theorem box27686_29_gram2135_checked : box27686_29_gram2135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2134_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2135_run (by decide +kernel)

private def box27686_29_gram2136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2134_right.bind (run row27686Orientation.signs 32 0xb753b562b732b26132a0b3a9a9b8b2a8b398b19861a5a675b175b265b184b7a381939873b573a273827352739173ba81b78153718271a62132a0a94097409140b7a8b398b19887a375a38793b1938193ba839873a27391732173a07390736152a341403132a09740b39884939873a27352732173a07390735371437132717531703132a0))).map Grid.toRows)
private def box27686_29_gram2136_run0 : Option (Grid 12) := box27686_29_gram2136_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2136_run0_eq : (box27686_29_gram2134_right.bind (run row27686Orientation.signs 32 0xb753b562b732b26132a0b3a9a9b8b2a8b398b19861a5a675b175b265b184b7a381939873b573a273827352739173ba81b78153718271a62132a0a94097409140b7a8b398b19887a375a38793b1938193ba839873a27391732173a07390736152a341403132a09740b39884939873a27352732173a07390735371437132717531703132a0)) = box27686_29_gram2136_run0 := by decide +kernel

private def box27686_29_gram2136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2136_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b26132a0b3a9a9b8b2a8b398b19861a5a675b175b265b184b7a381939873b573a273827352739173ba81b78153718271a62132a0a94097409140b7a8b398))).map Grid.toRows)
private def box27686_29_gram2136_run32 : Option (Grid 12) := box27686_29_gram2136_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2136_run32_eq : (box27686_29_gram2136_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b26132a0b3a9a9b8b2a8b398b19861a5a675b175b265b184b7a381939873b573a273827352739173ba81b78153718271a62132a0a94097409140b7a8b398)) = box27686_29_gram2136_run32 := by decide +kernel

private def box27686_29_gram2136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2136_run32.bind (run row27686Orientation.signs 2 0xb753b562))).map Grid.toRows)
private def box27686_29_gram2136_run64 : Option (Grid 12) := box27686_29_gram2136_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2136_run64_eq : (box27686_29_gram2136_run32.bind (run row27686Orientation.signs 2 0xb753b562)) = box27686_29_gram2136_run64 := by decide +kernel

private theorem box27686_29_gram2136_run : box27686_29_gram2134_right.bind (run row27686Orientation.signs 66 0xb753b562b732b26132a0b3a9a9b8b2a8b398b19861a5a675b175b265b184b7a381939873b573a273827352739173ba81b78153718271a62132a0a94097409140b7a8b398b19887a375a38793b1938193ba839873a27391732173a07390736152a341403132a09740b39884939873a27352732173a07390735371437132717531703132a0) = box27686_29_gram2136_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb753b562b732b26132a0b3a9a9b8b2a8b398b19861a5a675b175b265b184b7a381939873b573a273827352739173ba81b78153718271a62132a0a94097409140b7a8b398b19887a375a38793b1938193ba839873a27391732173a07390736152a341403132a09740b39884939873a27352732173a07390735371437132717531703132a0 box27686_29_gram2136_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb753b562b732b26132a0b3a9a9b8b2a8b398b19861a5a675b175b265b184b7a381939873b573a273827352739173ba81b78153718271a62132a0a94097409140b7a8b398 box27686_29_gram2136_run32_eq (box27686_29_gram2136_run64_eq))

def box27686_29_gram2136 : Tree 12 := .close 66 0xb753b562b732b26132a0b3a9a9b8b2a8b398b19861a5a675b175b265b184b7a381939873b573a273827352739173ba81b78153718271a62132a0a94097409140b7a8b398b19887a375a38793b1938193ba839873a27391732173a07390736152a341403132a09740b39884939873a27352732173a07390735371437132717531703132a0
private theorem box27686_29_gram2136_checked : box27686_29_gram2136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2134_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2136_run (by decide +kernel)

def box27686_29_gram2134 : Tree 12 := .split 22 0x5371b3989873a27332a097409140b3a887a375a390a3a273a341403132a0a940a273a073a471537143717031 3 7 (27254938469181) box27686_29_gram2135 box27686_29_gram2136
private theorem box27686_29_gram2134_checked : box27686_29_gram2134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2133_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2134_run box27686_29_gram2134_left_eq box27686_29_gram2134_right_eq box27686_29_gram2135_checked box27686_29_gram2136_checked

private def box27686_29_gram2137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2133_right.bind (run row27686Orientation.signs 21 0x537150319740914075a390a35371a940b3a887a375a390a3a0735371a3414031a940a073a47143717031))).map Grid.toRows)
private def box27686_29_gram2137_run0 : Option (Grid 12) := box27686_29_gram2137_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2137_run0_eq : (box27686_29_gram2133_right.bind (run row27686Orientation.signs 21 0x537150319740914075a390a35371a940b3a887a375a390a3a0735371a3414031a940a073a47143717031)) = box27686_29_gram2137_run0 := by decide +kernel

private theorem box27686_29_gram2137_run : box27686_29_gram2133_right.bind (run row27686Orientation.signs 21 0x537150319740914075a390a35371a940b3a887a375a390a3a0735371a3414031a940a073a47143717031) = box27686_29_gram2137_run0 :=
  box27686_29_gram2137_run0_eq

private def box27686_29_gram2137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2137_run0 0 0 3 7 (27254938469181) false).map Grid.toRows)
private def box27686_29_gram2137_left : Option (Grid 12) := box27686_29_gram2137_leftRows.map Grid.ofRows
private theorem box27686_29_gram2137_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2137_run0 0 0 3 7 (27254938469181) false = box27686_29_gram2137_left := by decide +kernel

private def box27686_29_gram2137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2137_run0 0 0 3 7 (27254938469181) true).map Grid.toRows)
private def box27686_29_gram2137_right : Option (Grid 12) := box27686_29_gram2137_rightRows.map Grid.ofRows
private theorem box27686_29_gram2137_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2137_run0 0 0 3 7 (27254938469181) true = box27686_29_gram2137_right := by decide +kernel

private def box27686_29_gram2138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2137_left.bind (run row27686Orientation.signs 32 0x85b4b5738573b562b73275328471b490b39752b6b26590a381939873b573b073b792b562b062605292a0a9409740b2a852b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26592a381939873b5739173ba81b781b48192a0a94097409140b7a8b398b19890a3b1938193ba83b08398739173a94097409140b39890a39873a273827352735471403132a03270a940974087a375a384939873a07343717031))).map Grid.toRows)
private def box27686_29_gram2138_run0 : Option (Grid 12) := box27686_29_gram2138_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2138_run0_eq : (box27686_29_gram2137_left.bind (run row27686Orientation.signs 32 0x85b4b5738573b562b73275328471b490b39752b6b26590a381939873b573b073b792b562b062605292a0a9409740b2a852b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26592a381939873b5739173ba81b781b48192a0a94097409140b7a8b398b19890a3b1938193ba83b08398739173a94097409140b39890a39873a273827352735471403132a03270a940974087a375a384939873a07343717031)) = box27686_29_gram2138_run0 := by decide +kernel

private def box27686_29_gram2138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2138_run0.bind (run row27686Orientation.signs 32 0x85b4b5738573b562b73275328471b490b39752b6b26590a381939873b573b073b792b562b062605292a0a9409740b2a852b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26592a381939873b5739173ba81b781b48192a0a94097409140))).map Grid.toRows)
private def box27686_29_gram2138_run32 : Option (Grid 12) := box27686_29_gram2138_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2138_run32_eq : (box27686_29_gram2138_run0.bind (run row27686Orientation.signs 32 0x85b4b5738573b562b73275328471b490b39752b6b26590a381939873b573b073b792b562b062605292a0a9409740b2a852b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26592a381939873b5739173ba81b781b48192a0a94097409140)) = box27686_29_gram2138_run32 := by decide +kernel

private def box27686_29_gram2138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2138_run32.bind (run row27686Orientation.signs 17 0x85b4b5738573b562b73275328471b490b39752b6b26590a381939873b573b073b792))).map Grid.toRows)
private def box27686_29_gram2138_run64 : Option (Grid 12) := box27686_29_gram2138_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2138_run64_eq : (box27686_29_gram2138_run32.bind (run row27686Orientation.signs 17 0x85b4b5738573b562b73275328471b490b39752b6b26590a381939873b573b073b792)) = box27686_29_gram2138_run64 := by decide +kernel

private theorem box27686_29_gram2138_run : box27686_29_gram2137_left.bind (run row27686Orientation.signs 81 0x85b4b5738573b562b73275328471b490b39752b6b26590a381939873b573b073b792b562b062605292a0a9409740b2a852b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26592a381939873b5739173ba81b781b48192a0a94097409140b7a8b398b19890a3b1938193ba83b08398739173a94097409140b39890a39873a273827352735471403132a03270a940974087a375a384939873a07343717031) = box27686_29_gram2138_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x85b4b5738573b562b73275328471b490b39752b6b26590a381939873b573b073b792b562b062605292a0a9409740b2a852b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26592a381939873b5739173ba81b781b48192a0a94097409140b7a8b398b19890a3b1938193ba83b08398739173a94097409140b39890a39873a273827352735471403132a03270a940974087a375a384939873a07343717031 box27686_29_gram2138_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x85b4b5738573b562b73275328471b490b39752b6b26590a381939873b573b073b792b562b062605292a0a9409740b2a852b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26592a381939873b5739173ba81b781b48192a0a94097409140 box27686_29_gram2138_run32_eq (box27686_29_gram2138_run64_eq))

def box27686_29_gram2138 : Tree 12 := .close 81 0x85b4b5738573b562b73275328471b490b39752b6b26590a381939873b573b073b792b562b062605292a0a9409740b2a852b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26592a381939873b5739173ba81b781b48192a0a94097409140b7a8b398b19890a3b1938193ba83b08398739173a94097409140b39890a39873a273827352735471403132a03270a940974087a375a384939873a07343717031
private theorem box27686_29_gram2138_checked : box27686_29_gram2138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2137_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2138_run (by decide +kernel)

private def box27686_29_gram2139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2137_right.bind (run row27686Orientation.signs 32 0xb75475a3b7535372b56273527532b490b2a8b39752b6b265b573b073b792b562b0626052ba81b4819740b7a8b2a8b198b39752b6b375b26592a390a381939873b57352739173b792ba81503192a0a94097409140a9b8b7a8b2a8b398b198b26575a392a390a381939873b57352739173ba81b78154715371a94097409140b7a8b398b19875a390a38493b1938193b0839873a27382739173ba8153715431403132a0a94097409140b3a8b39843a787a375a381a390a3b1939873a0735371a34140313270a9409740b39843a79873a073914343717031))).map Grid.toRows)
private def box27686_29_gram2139_run0 : Option (Grid 12) := box27686_29_gram2139_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2139_run0_eq : (box27686_29_gram2137_right.bind (run row27686Orientation.signs 32 0xb75475a3b7535372b56273527532b490b2a8b39752b6b265b573b073b792b562b0626052ba81b4819740b7a8b2a8b198b39752b6b375b26592a390a381939873b57352739173b792ba81503192a0a94097409140a9b8b7a8b2a8b398b198b26575a392a390a381939873b57352739173ba81b78154715371a94097409140b7a8b398b19875a390a38493b1938193b0839873a27382739173ba8153715431403132a0a94097409140b3a8b39843a787a375a381a390a3b1939873a0735371a34140313270a9409740b39843a79873a073914343717031)) = box27686_29_gram2139_run0 := by decide +kernel

private def box27686_29_gram2139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2139_run0.bind (run row27686Orientation.signs 32 0xb75475a3b7535372b56273527532b490b2a8b39752b6b265b573b073b792b562b0626052ba81b4819740b7a8b2a8b198b39752b6b375b26592a390a381939873b57352739173b792ba81503192a0a94097409140a9b8b7a8b2a8b398b198b26575a392a390a381939873b57352739173ba81b78154715371a94097409140b7a8b398b19875a390a38493b1938193b0839873a2738273))).map Grid.toRows)
private def box27686_29_gram2139_run32 : Option (Grid 12) := box27686_29_gram2139_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2139_run32_eq : (box27686_29_gram2139_run0.bind (run row27686Orientation.signs 32 0xb75475a3b7535372b56273527532b490b2a8b39752b6b265b573b073b792b562b0626052ba81b4819740b7a8b2a8b198b39752b6b375b26592a390a381939873b57352739173b792ba81503192a0a94097409140a9b8b7a8b2a8b398b198b26575a392a390a381939873b57352739173ba81b78154715371a94097409140b7a8b398b19875a390a38493b1938193b0839873a2738273)) = box27686_29_gram2139_run32 := by decide +kernel

private def box27686_29_gram2139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2139_run32.bind (run row27686Orientation.signs 32 0xb75475a3b7535372b56273527532b490b2a8b39752b6b265b573b073b792b562b0626052ba81b4819740b7a8b2a8b198b39752b6b375b26592a390a381939873b57352739173b792ba81503192a0a94097409140a9b8))).map Grid.toRows)
private def box27686_29_gram2139_run64 : Option (Grid 12) := box27686_29_gram2139_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2139_run64_eq : (box27686_29_gram2139_run32.bind (run row27686Orientation.signs 32 0xb75475a3b7535372b56273527532b490b2a8b39752b6b265b573b073b792b562b0626052ba81b4819740b7a8b2a8b198b39752b6b375b26592a390a381939873b57352739173b792ba81503192a0a94097409140a9b8)) = box27686_29_gram2139_run64 := by decide +kernel

private def box27686_29_gram2139_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2139_run64.bind (run row27686Orientation.signs 11 0xb75475a3b7535372b56273527532b490b2a8b39752b6))).map Grid.toRows)
private def box27686_29_gram2139_run96 : Option (Grid 12) := box27686_29_gram2139_run96Rows.map Grid.ofRows
private theorem box27686_29_gram2139_run96_eq : (box27686_29_gram2139_run64.bind (run row27686Orientation.signs 11 0xb75475a3b7535372b56273527532b490b2a8b39752b6)) = box27686_29_gram2139_run96 := by decide +kernel

private theorem box27686_29_gram2139_run : box27686_29_gram2137_right.bind (run row27686Orientation.signs 107 0xb75475a3b7535372b56273527532b490b2a8b39752b6b265b573b073b792b562b0626052ba81b4819740b7a8b2a8b198b39752b6b375b26592a390a381939873b57352739173b792ba81503192a0a94097409140a9b8b7a8b2a8b398b198b26575a392a390a381939873b57352739173ba81b78154715371a94097409140b7a8b398b19875a390a38493b1938193b0839873a27382739173ba8153715431403132a0a94097409140b3a8b39843a787a375a381a390a3b1939873a0735371a34140313270a9409740b39843a79873a073914343717031) = box27686_29_gram2139_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0xb75475a3b7535372b56273527532b490b2a8b39752b6b265b573b073b792b562b0626052ba81b4819740b7a8b2a8b198b39752b6b375b26592a390a381939873b57352739173b792ba81503192a0a94097409140a9b8b7a8b2a8b398b198b26575a392a390a381939873b57352739173ba81b78154715371a94097409140b7a8b398b19875a390a38493b1938193b0839873a27382739173ba8153715431403132a0a94097409140b3a8b39843a787a375a381a390a3b1939873a0735371a34140313270a9409740b39843a79873a073914343717031 box27686_29_gram2139_run0_eq (run_from_eq row27686Orientation.signs 32 43 0xb75475a3b7535372b56273527532b490b2a8b39752b6b265b573b073b792b562b0626052ba81b4819740b7a8b2a8b198b39752b6b375b26592a390a381939873b57352739173b792ba81503192a0a94097409140a9b8b7a8b2a8b398b198b26575a392a390a381939873b57352739173ba81b78154715371a94097409140b7a8b398b19875a390a38493b1938193b0839873a2738273 box27686_29_gram2139_run32_eq (run_from_eq row27686Orientation.signs 32 11 0xb75475a3b7535372b56273527532b490b2a8b39752b6b265b573b073b792b562b0626052ba81b4819740b7a8b2a8b198b39752b6b375b26592a390a381939873b57352739173b792ba81503192a0a94097409140a9b8 box27686_29_gram2139_run64_eq (box27686_29_gram2139_run96_eq)))

def box27686_29_gram2139 : Tree 12 := .close 107 0xb75475a3b7535372b56273527532b490b2a8b39752b6b265b573b073b792b562b0626052ba81b4819740b7a8b2a8b198b39752b6b375b26592a390a381939873b57352739173b792ba81503192a0a94097409140a9b8b7a8b2a8b398b198b26575a392a390a381939873b57352739173ba81b78154715371a94097409140b7a8b398b19875a390a38493b1938193b0839873a27382739173ba8153715431403132a0a94097409140b3a8b39843a787a375a381a390a3b1939873a0735371a34140313270a9409740b39843a79873a073914343717031
private theorem box27686_29_gram2139_checked : box27686_29_gram2139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2137_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2139_run (by decide +kernel)

def box27686_29_gram2137 : Tree 12 := .split 21 0x537150319740914075a390a35371a940b3a887a375a390a3a0735371a3414031a940a073a47143717031 3 7 (27254938469181) box27686_29_gram2138 box27686_29_gram2139
private theorem box27686_29_gram2137_checked : box27686_29_gram2137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2133_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2137_run box27686_29_gram2137_left_eq box27686_29_gram2137_right_eq box27686_29_gram2138_checked box27686_29_gram2139_checked

def box27686_29_gram2133 : Tree 12 := .split 12 0x984084a787a384938073a34198a387a382a1a471a051a341 1 7 (-106542349293527) box27686_29_gram2134 box27686_29_gram2137
private theorem box27686_29_gram2133_checked : box27686_29_gram2133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2123_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2133_run box27686_29_gram2133_left_eq box27686_29_gram2133_right_eq box27686_29_gram2134_checked box27686_29_gram2137_checked

def box27686_29_gram2123 : Tree 12 := .split 10 0x507398a3a34140313270a9409240a07343717031 1 10 (153078703905422) box27686_29_gram2124 box27686_29_gram2133
theorem box27686_29_gram2123_checked : box27686_29_gram2123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2122_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2123_run box27686_29_gram2123_left_eq box27686_29_gram2123_right_eq box27686_29_gram2124_checked box27686_29_gram2133_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
