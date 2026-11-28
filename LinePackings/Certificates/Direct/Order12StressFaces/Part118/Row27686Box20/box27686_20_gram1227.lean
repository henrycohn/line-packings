module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1226_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_20_gram1227_run0 : Option (Grid 12) := box27686_20_gram1227_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1227_run0_eq : (box27686_20_gram1226_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_20_gram1227_run0 := by decide +kernel

private theorem box27686_20_gram1227_run : box27686_20_gram1226_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_20_gram1227_run0 :=
  box27686_20_gram1227_run0_eq

private def box27686_20_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1227_run0 0 0 3 7 (53227133008841) false).map Grid.toRows)
private def box27686_20_gram1227_left : Option (Grid 12) := box27686_20_gram1227_leftRows.map Grid.ofRows
private theorem box27686_20_gram1227_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1227_run0 0 0 3 7 (53227133008841) false = box27686_20_gram1227_left := by decide +kernel

private def box27686_20_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1227_run0 0 0 3 7 (53227133008841) true).map Grid.toRows)
private def box27686_20_gram1227_right : Option (Grid 12) := box27686_20_gram1227_rightRows.map Grid.ofRows
private theorem box27686_20_gram1227_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1227_run0 0 0 3 7 (53227133008841) true = box27686_20_gram1227_right := by decide +kernel

private def box27686_20_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1227_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_20_gram1228_run0 : Option (Grid 12) := box27686_20_gram1228_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1228_run0_eq : (box27686_20_gram1227_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_20_gram1228_run0 := by decide +kernel

private theorem box27686_20_gram1228_run : box27686_20_gram1227_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_20_gram1228_run0 :=
  box27686_20_gram1228_run0_eq

private def box27686_20_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1228_run0 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram1228_left : Option (Grid 12) := box27686_20_gram1228_leftRows.map Grid.ofRows
private theorem box27686_20_gram1228_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1228_run0 0 0 1 7 (-81674856769581) false = box27686_20_gram1228_left := by decide +kernel

private def box27686_20_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1228_run0 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram1228_right : Option (Grid 12) := box27686_20_gram1228_rightRows.map Grid.ofRows
private theorem box27686_20_gram1228_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1228_run0 0 0 1 7 (-81674856769581) true = box27686_20_gram1228_right := by decide +kernel

private def box27686_20_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1228_left.bind (run row27686Orientation.signs 32 0x52b6b273b753b562b781b281b571b7a8b398b19852b6b265b1849174819397839873b573b2738273917387a1ba81b78184718741b7a8b398b1989174819397839873917387a1ba819740b198917481939783987387a18741903197408193b18391739073b39891749783987387a1847184938193987398719740914087a3527321735371a34140313270914375a1a471437197317031))).map Grid.toRows)
private def box27686_20_gram1229_run0 : Option (Grid 12) := box27686_20_gram1229_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1229_run0_eq : (box27686_20_gram1228_left.bind (run row27686Orientation.signs 32 0x52b6b273b753b562b781b281b571b7a8b398b19852b6b265b1849174819397839873b573b2738273917387a1ba81b78184718741b7a8b398b1989174819397839873917387a1ba819740b198917481939783987387a18741903197408193b18391739073b39891749783987387a1847184938193987398719740914087a3527321735371a34140313270914375a1a471437197317031)) = box27686_20_gram1229_run0 := by decide +kernel

private def box27686_20_gram1229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1229_run0.bind (run row27686Orientation.signs 32 0x52b6b273b753b562b781b281b571b7a8b398b19852b6b265b1849174819397839873b573b2738273917387a1ba81b78184718741b7a8b398b1989174819397839873917387a1ba819740b198917481939783987387a1))).map Grid.toRows)
private def box27686_20_gram1229_run32 : Option (Grid 12) := box27686_20_gram1229_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1229_run32_eq : (box27686_20_gram1229_run0.bind (run row27686Orientation.signs 32 0x52b6b273b753b562b781b281b571b7a8b398b19852b6b265b1849174819397839873b573b2738273917387a1ba81b78184718741b7a8b398b1989174819397839873917387a1ba819740b198917481939783987387a1)) = box27686_20_gram1229_run32 := by decide +kernel

private def box27686_20_gram1229_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1229_run32.bind (run row27686Orientation.signs 11 0x52b6b273b753b562b781b281b571b7a8b398b19852b6))).map Grid.toRows)
private def box27686_20_gram1229_run64 : Option (Grid 12) := box27686_20_gram1229_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1229_run64_eq : (box27686_20_gram1229_run32.bind (run row27686Orientation.signs 11 0x52b6b273b753b562b781b281b571b7a8b398b19852b6)) = box27686_20_gram1229_run64 := by decide +kernel

private theorem box27686_20_gram1229_run : box27686_20_gram1228_left.bind (run row27686Orientation.signs 75 0x52b6b273b753b562b781b281b571b7a8b398b19852b6b265b1849174819397839873b573b2738273917387a1ba81b78184718741b7a8b398b1989174819397839873917387a1ba819740b198917481939783987387a18741903197408193b18391739073b39891749783987387a1847184938193987398719740914087a3527321735371a34140313270914375a1a471437197317031) = box27686_20_gram1229_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x52b6b273b753b562b781b281b571b7a8b398b19852b6b265b1849174819397839873b573b2738273917387a1ba81b78184718741b7a8b398b1989174819397839873917387a1ba819740b198917481939783987387a18741903197408193b18391739073b39891749783987387a1847184938193987398719740914087a3527321735371a34140313270914375a1a471437197317031 box27686_20_gram1229_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x52b6b273b753b562b781b281b571b7a8b398b19852b6b265b1849174819397839873b573b2738273917387a1ba81b78184718741b7a8b398b1989174819397839873917387a1ba819740b198917481939783987387a1 box27686_20_gram1229_run32_eq (box27686_20_gram1229_run64_eq))

def box27686_20_gram1229 : Tree 12 := .close 75 0x52b6b273b753b562b781b281b571b7a8b398b19852b6b265b1849174819397839873b573b2738273917387a1ba81b78184718741b7a8b398b1989174819397839873917387a1ba819740b198917481939783987387a18741903197408193b18391739073b39891749783987387a1847184938193987398719740914087a3527321735371a34140313270914375a1a471437197317031
private theorem box27686_20_gram1229_checked : box27686_20_gram1229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1228_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1229_run (by decide +kernel)

private def box27686_20_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1228_right.bind (run row27686Orientation.signs 13 0x98719740914087a3a341973140319143a471a371637143717031))).map Grid.toRows)
private def box27686_20_gram1230_run0 : Option (Grid 12) := box27686_20_gram1230_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1230_run0_eq : (box27686_20_gram1228_right.bind (run row27686Orientation.signs 13 0x98719740914087a3a341973140319143a471a371637143717031)) = box27686_20_gram1230_run0 := by decide +kernel

private theorem box27686_20_gram1230_run : box27686_20_gram1228_right.bind (run row27686Orientation.signs 13 0x98719740914087a3a341973140319143a471a371637143717031) = box27686_20_gram1230_run0 :=
  box27686_20_gram1230_run0_eq

private def box27686_20_gram1230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1230_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1230_left : Option (Grid 12) := box27686_20_gram1230_leftRows.map Grid.ofRows
private theorem box27686_20_gram1230_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1230_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1230_left := by decide +kernel

private def box27686_20_gram1230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1230_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1230_right : Option (Grid 12) := box27686_20_gram1230_rightRows.map Grid.ofRows
private theorem box27686_20_gram1230_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1230_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1230_right := by decide +kernel

private def box27686_20_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1230_left.bind (run row27686Orientation.signs 32 0xb062605250a1a091a981b281b198b09852b6b2659174819397839873b573b2738273527391732173807387a18091b7818741973190313270b398b1987094b184917498a3b19381939783b083917387a184a190315031a940b398b794917498a38493819397839873a0735371a341a940984084a787a380a38793a983a07387a175a1a471a371a341))).map Grid.toRows)
private def box27686_20_gram1231_run0 : Option (Grid 12) := box27686_20_gram1231_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1231_run0_eq : (box27686_20_gram1230_left.bind (run row27686Orientation.signs 32 0xb062605250a1a091a981b281b198b09852b6b2659174819397839873b573b2738273527391732173807387a18091b7818741973190313270b398b1987094b184917498a3b19381939783b083917387a184a190315031a940b398b794917498a38493819397839873a0735371a341a940984084a787a380a38793a983a07387a175a1a471a371a341)) = box27686_20_gram1231_run0 := by decide +kernel

private def box27686_20_gram1231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1231_run0.bind (run row27686Orientation.signs 32 0xb062605250a1a091a981b281b198b09852b6b2659174819397839873b573b2738273527391732173807387a18091b7818741973190313270b398b1987094b184917498a3b1938193))).map Grid.toRows)
private def box27686_20_gram1231_run32 : Option (Grid 12) := box27686_20_gram1231_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1231_run32_eq : (box27686_20_gram1231_run0.bind (run row27686Orientation.signs 32 0xb062605250a1a091a981b281b198b09852b6b2659174819397839873b573b2738273527391732173807387a18091b7818741973190313270b398b1987094b184917498a3b1938193)) = box27686_20_gram1231_run32 := by decide +kernel

private def box27686_20_gram1231_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1231_run32.bind (run row27686Orientation.signs 4 0xb062605250a1a091))).map Grid.toRows)
private def box27686_20_gram1231_run64 : Option (Grid 12) := box27686_20_gram1231_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1231_run64_eq : (box27686_20_gram1231_run32.bind (run row27686Orientation.signs 4 0xb062605250a1a091)) = box27686_20_gram1231_run64 := by decide +kernel

private theorem box27686_20_gram1231_run : box27686_20_gram1230_left.bind (run row27686Orientation.signs 68 0xb062605250a1a091a981b281b198b09852b6b2659174819397839873b573b2738273527391732173807387a18091b7818741973190313270b398b1987094b184917498a3b19381939783b083917387a184a190315031a940b398b794917498a38493819397839873a0735371a341a940984084a787a380a38793a983a07387a175a1a471a371a341) = box27686_20_gram1231_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xb062605250a1a091a981b281b198b09852b6b2659174819397839873b573b2738273527391732173807387a18091b7818741973190313270b398b1987094b184917498a3b19381939783b083917387a184a190315031a940b398b794917498a38493819397839873a0735371a341a940984084a787a380a38793a983a07387a175a1a471a371a341 box27686_20_gram1231_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xb062605250a1a091a981b281b198b09852b6b2659174819397839873b573b2738273527391732173807387a18091b7818741973190313270b398b1987094b184917498a3b1938193 box27686_20_gram1231_run32_eq (box27686_20_gram1231_run64_eq))

def box27686_20_gram1231 : Tree 12 := .close 68 0xb062605250a1a091a981b281b198b09852b6b2659174819397839873b573b2738273527391732173807387a18091b7818741973190313270b398b1987094b184917498a3b19381939783b083917387a184a190315031a940b398b794917498a38493819397839873a0735371a341a940984084a787a380a38793a983a07387a175a1a471a371a341
private theorem box27686_20_gram1231_checked : box27686_20_gram1231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1230_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1231_run (by decide +kernel)

private def box27686_20_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1230_right.bind (run row27686Orientation.signs 17 0x847181938073a94098408493a9838471a34184a7a67587a3807375a1a471a341a041))).map Grid.toRows)
private def box27686_20_gram1232_run0 : Option (Grid 12) := box27686_20_gram1232_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1232_run0_eq : (box27686_20_gram1230_right.bind (run row27686Orientation.signs 17 0x847181938073a94098408493a9838471a34184a7a67587a3807375a1a471a341a041)) = box27686_20_gram1232_run0 := by decide +kernel

private theorem box27686_20_gram1232_run : box27686_20_gram1230_right.bind (run row27686Orientation.signs 17 0x847181938073a94098408493a9838471a34184a7a67587a3807375a1a471a341a041) = box27686_20_gram1232_run0 :=
  box27686_20_gram1232_run0_eq

private def box27686_20_gram1232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1232_run0 0 0 3 7 (47287139656823) false).map Grid.toRows)
private def box27686_20_gram1232_left : Option (Grid 12) := box27686_20_gram1232_leftRows.map Grid.ofRows
private theorem box27686_20_gram1232_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1232_run0 0 0 3 7 (47287139656823) false = box27686_20_gram1232_left := by decide +kernel

private def box27686_20_gram1232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1232_run0 0 0 3 7 (47287139656823) true).map Grid.toRows)
private def box27686_20_gram1232_right : Option (Grid 12) := box27686_20_gram1232_rightRows.map Grid.ofRows
private theorem box27686_20_gram1232_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1232_run0 0 0 3 7 (47287139656823) true = box27686_20_gram1232_right := by decide +kernel

private def box27686_20_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1232_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a598a39571a6218621a9409740914086b961a596a390a38193a9839873a27382732173a65396726352a34192a03270a940974087a392a3a9839783a2735273a073914390436372a37153714371874170313270))).map Grid.toRows)
private def box27686_20_gram1233_run0 : Option (Grid 12) := box27686_20_gram1233_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1233_run0_eq : (box27686_20_gram1232_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a598a39571a6218621a9409740914086b961a596a390a38193a9839873a27382732173a65396726352a34192a03270a940974087a392a3a9839783a2735273a073914390436372a37153714371874170313270)) = box27686_20_gram1233_run0 := by decide +kernel

private def box27686_20_gram1233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1233_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b696a598a39571a6218621a9409740914086b961a5))).map Grid.toRows)
private def box27686_20_gram1233_run32 : Option (Grid 12) := box27686_20_gram1233_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1233_run32_eq : (box27686_20_gram1233_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b696a598a39571a6218621a9409740914086b961a5)) = box27686_20_gram1233_run32 := by decide +kernel

private theorem box27686_20_gram1233_run : box27686_20_gram1232_left.bind (run row27686Orientation.signs 46 0x63b996b8b39898b696a598a39571a6218621a9409740914086b961a596a390a38193a9839873a27382732173a65396726352a34192a03270a940974087a392a3a9839783a2735273a073914390436372a37153714371874170313270) = box27686_20_gram1233_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63b996b8b39898b696a598a39571a6218621a9409740914086b961a596a390a38193a9839873a27382732173a65396726352a34192a03270a940974087a392a3a9839783a2735273a073914390436372a37153714371874170313270 box27686_20_gram1233_run0_eq (box27686_20_gram1233_run32_eq)

def box27686_20_gram1233 : Tree 12 := .close 46 0x63b996b8b39898b696a598a39571a6218621a9409740914086b961a596a390a38193a9839873a27382732173a65396726352a34192a03270a940974087a392a3a9839783a2735273a073914390436372a37153714371874170313270
private theorem box27686_20_gram1233_checked : box27686_20_gram1233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1232_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1233_run (by decide +kernel)

private def box27686_20_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1232_right.bind (run row27686Orientation.signs 32 0x862186b996b896a561a58193827395718741a62186219740914086b961a5917498a387a396a38193a9839783a27382732173a65396726352a341403192a03270a940974087a392a38493a2735273a07390436372a371637153714371703132709840))).map Grid.toRows)
private def box27686_20_gram1234_run0 : Option (Grid 12) := box27686_20_gram1234_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1234_run0_eq : (box27686_20_gram1232_right.bind (run row27686Orientation.signs 32 0x862186b996b896a561a58193827395718741a62186219740914086b961a5917498a387a396a38193a9839783a27382732173a65396726352a341403192a03270a940974087a392a38493a2735273a07390436372a371637153714371703132709840)) = box27686_20_gram1234_run0 := by decide +kernel

private def box27686_20_gram1234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1234_run0.bind (run row27686Orientation.signs 17 0x862186b996b896a561a58193827395718741a62186219740914086b961a5917498a3))).map Grid.toRows)
private def box27686_20_gram1234_run32 : Option (Grid 12) := box27686_20_gram1234_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1234_run32_eq : (box27686_20_gram1234_run0.bind (run row27686Orientation.signs 17 0x862186b996b896a561a58193827395718741a62186219740914086b961a5917498a3)) = box27686_20_gram1234_run32 := by decide +kernel

private theorem box27686_20_gram1234_run : box27686_20_gram1232_right.bind (run row27686Orientation.signs 49 0x862186b996b896a561a58193827395718741a62186219740914086b961a5917498a387a396a38193a9839783a27382732173a65396726352a341403192a03270a940974087a392a38493a2735273a07390436372a371637153714371703132709840) = box27686_20_gram1234_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x862186b996b896a561a58193827395718741a62186219740914086b961a5917498a387a396a38193a9839783a27382732173a65396726352a341403192a03270a940974087a392a38493a2735273a07390436372a371637153714371703132709840 box27686_20_gram1234_run0_eq (box27686_20_gram1234_run32_eq)

def box27686_20_gram1234 : Tree 12 := .close 49 0x862186b996b896a561a58193827395718741a62186219740914086b961a5917498a387a396a38193a9839783a27382732173a65396726352a341403192a03270a940974087a392a38493a2735273a07390436372a371637153714371703132709840
private theorem box27686_20_gram1234_checked : box27686_20_gram1234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1232_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1234_run (by decide +kernel)

def box27686_20_gram1232 : Tree 12 := .split 17 0x847181938073a94098408493a9838471a34184a7a67587a3807375a1a471a341a041 3 7 (47287139656823) box27686_20_gram1233 box27686_20_gram1234
private theorem box27686_20_gram1232_checked : box27686_20_gram1232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1230_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1232_run box27686_20_gram1232_left_eq box27686_20_gram1232_right_eq box27686_20_gram1233_checked box27686_20_gram1234_checked

def box27686_20_gram1230 : Tree 12 := .split 13 0x98719740914087a3a341973140319143a471a371637143717031 1 10 (127490167093844) box27686_20_gram1231 box27686_20_gram1232
private theorem box27686_20_gram1230_checked : box27686_20_gram1230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1228_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1230_run box27686_20_gram1230_left_eq box27686_20_gram1230_right_eq box27686_20_gram1231_checked box27686_20_gram1232_checked

def box27686_20_gram1228 : Tree 12 := .split 2 0x92303270 1 7 (-81674856769581) box27686_20_gram1229 box27686_20_gram1230
private theorem box27686_20_gram1228_checked : box27686_20_gram1228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1227_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1228_run box27686_20_gram1228_left_eq box27686_20_gram1228_right_eq box27686_20_gram1229_checked box27686_20_gram1230_checked

private theorem box27686_20_gram1235_run : box27686_20_gram1227_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1227_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1227_right

private def box27686_20_gram1235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1227_right 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram1235_left : Option (Grid 12) := box27686_20_gram1235_leftRows.map Grid.ofRows
private theorem box27686_20_gram1235_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1227_right 0 0 1 7 (-81674856769581) false = box27686_20_gram1235_left := by decide +kernel

private def box27686_20_gram1235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1227_right 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram1235_right : Option (Grid 12) := box27686_20_gram1235_rightRows.map Grid.ofRows
private theorem box27686_20_gram1235_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1227_right 0 0 1 7 (-81674856769581) true = box27686_20_gram1235_right := by decide +kernel

private def box27686_20_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1235_left.bind (run row27686Orientation.signs 32 0x52b6b265b5735273b781b2818271874132a03270b398b1987094b184a0849174b79381939783b18398738273807387a184a181939173b39884a791749783987387a1819391739174978387a1879384938193987398719740914087a32173a0735371a34140313270914375a1a471437197317031))).map Grid.toRows)
private def box27686_20_gram1236_run0 : Option (Grid 12) := box27686_20_gram1236_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1236_run0_eq : (box27686_20_gram1235_left.bind (run row27686Orientation.signs 32 0x52b6b265b5735273b781b2818271874132a03270b398b1987094b184a0849174b79381939783b18398738273807387a184a181939173b39884a791749783987387a1819391739174978387a1879384938193987398719740914087a32173a0735371a34140313270914375a1a471437197317031)) = box27686_20_gram1236_run0 := by decide +kernel

private def box27686_20_gram1236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1236_run0.bind (run row27686Orientation.signs 26 0x52b6b265b5735273b781b2818271874132a03270b398b1987094b184a0849174b79381939783b18398738273807387a184a18193))).map Grid.toRows)
private def box27686_20_gram1236_run32 : Option (Grid 12) := box27686_20_gram1236_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1236_run32_eq : (box27686_20_gram1236_run0.bind (run row27686Orientation.signs 26 0x52b6b265b5735273b781b2818271874132a03270b398b1987094b184a0849174b79381939783b18398738273807387a184a18193)) = box27686_20_gram1236_run32 := by decide +kernel

private theorem box27686_20_gram1236_run : box27686_20_gram1235_left.bind (run row27686Orientation.signs 58 0x52b6b265b5735273b781b2818271874132a03270b398b1987094b184a0849174b79381939783b18398738273807387a184a181939173b39884a791749783987387a1819391739174978387a1879384938193987398719740914087a32173a0735371a34140313270914375a1a471437197317031) = box27686_20_gram1236_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x52b6b265b5735273b781b2818271874132a03270b398b1987094b184a0849174b79381939783b18398738273807387a184a181939173b39884a791749783987387a1819391739174978387a1879384938193987398719740914087a32173a0735371a34140313270914375a1a471437197317031 box27686_20_gram1236_run0_eq (box27686_20_gram1236_run32_eq)

def box27686_20_gram1236 : Tree 12 := .close 58 0x52b6b265b5735273b781b2818271874132a03270b398b1987094b184a0849174b79381939783b18398738273807387a184a181939173b39884a791749783987387a1819391739174978387a1879384938193987398719740914087a32173a0735371a34140313270914375a1a471437197317031
private theorem box27686_20_gram1236_checked : box27686_20_gram1236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1235_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1236_run (by decide +kernel)

private def box27686_20_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1235_right.bind (run row27686Orientation.signs 22 0x84939840849384a09840849380739740914084a787a3a073a341403132709143a471a3716371437197317031))).map Grid.toRows)
private def box27686_20_gram1237_run0 : Option (Grid 12) := box27686_20_gram1237_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1237_run0_eq : (box27686_20_gram1235_right.bind (run row27686Orientation.signs 22 0x84939840849384a09840849380739740914084a787a3a073a341403132709143a471a3716371437197317031)) = box27686_20_gram1237_run0 := by decide +kernel

private theorem box27686_20_gram1237_run : box27686_20_gram1235_right.bind (run row27686Orientation.signs 22 0x84939840849384a09840849380739740914084a787a3a073a341403132709143a471a3716371437197317031) = box27686_20_gram1237_run0 :=
  box27686_20_gram1237_run0_eq

private def box27686_20_gram1237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1237_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1237_left : Option (Grid 12) := box27686_20_gram1237_leftRows.map Grid.ofRows
private theorem box27686_20_gram1237_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1237_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1237_left := by decide +kernel

private def box27686_20_gram1237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1237_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1237_right : Option (Grid 12) := box27686_20_gram1237_rightRows.map Grid.ofRows
private theorem box27686_20_gram1237_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1237_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1237_right := by decide +kernel

private def box27686_20_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1237_left.bind (run row27686Orientation.signs 32 0x87a187418490981084a791748193978398739173807387a18091a4818741973190319180981084a79174819397839173807387a1874184a791748193978398738741984084a787a3a471a371a341))).map Grid.toRows)
private def box27686_20_gram1238_run0 : Option (Grid 12) := box27686_20_gram1238_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1238_run0_eq : (box27686_20_gram1237_left.bind (run row27686Orientation.signs 32 0x87a187418490981084a791748193978398739173807387a18091a4818741973190319180981084a79174819397839173807387a1874184a791748193978398738741984084a787a3a471a371a341)) = box27686_20_gram1238_run0 := by decide +kernel

private def box27686_20_gram1238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1238_run0.bind (run row27686Orientation.signs 7 0x87a187418490981084a791748193))).map Grid.toRows)
private def box27686_20_gram1238_run32 : Option (Grid 12) := box27686_20_gram1238_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1238_run32_eq : (box27686_20_gram1238_run0.bind (run row27686Orientation.signs 7 0x87a187418490981084a791748193)) = box27686_20_gram1238_run32 := by decide +kernel

private theorem box27686_20_gram1238_run : box27686_20_gram1237_left.bind (run row27686Orientation.signs 39 0x87a187418490981084a791748193978398739173807387a18091a4818741973190319180981084a79174819397839173807387a1874184a791748193978398738741984084a787a3a471a371a341) = box27686_20_gram1238_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x87a187418490981084a791748193978398739173807387a18091a4818741973190319180981084a79174819397839173807387a1874184a791748193978398738741984084a787a3a471a371a341 box27686_20_gram1238_run0_eq (box27686_20_gram1238_run32_eq)

def box27686_20_gram1238 : Tree 12 := .close 39 0x87a187418490981084a791748193978398739173807387a18091a4818741973190319180981084a79174819397839173807387a1874184a791748193978398738741984084a787a3a471a371a341
private theorem box27686_20_gram1238_checked : box27686_20_gram1238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1237_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1238_run (by decide +kernel)

private def box27686_20_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1237_right.bind (run row27686Orientation.signs 22 0x98408073874197838471a051503187a381939873765363725371a341a940984084a7a67587a375a1a471a341))).map Grid.toRows)
private def box27686_20_gram1239_run0 : Option (Grid 12) := box27686_20_gram1239_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1239_run0_eq : (box27686_20_gram1237_right.bind (run row27686Orientation.signs 22 0x98408073874197838471a051503187a381939873765363725371a341a940984084a7a67587a375a1a471a341)) = box27686_20_gram1239_run0 := by decide +kernel

private theorem box27686_20_gram1239_run : box27686_20_gram1237_right.bind (run row27686Orientation.signs 22 0x98408073874197838471a051503187a381939873765363725371a341a940984084a7a67587a375a1a471a341) = box27686_20_gram1239_run0 :=
  box27686_20_gram1239_run0_eq

private def box27686_20_gram1239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1239_run0 0 0 3 7 (59167126360859) false).map Grid.toRows)
private def box27686_20_gram1239_left : Option (Grid 12) := box27686_20_gram1239_leftRows.map Grid.ofRows
private theorem box27686_20_gram1239_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1239_run0 0 0 3 7 (59167126360859) false = box27686_20_gram1239_left := by decide +kernel

private def box27686_20_gram1239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1239_run0 0 0 3 7 (59167126360859) true).map Grid.toRows)
private def box27686_20_gram1239_right : Option (Grid 12) := box27686_20_gram1239_rightRows.map Grid.ofRows
private theorem box27686_20_gram1239_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1239_run0 0 0 3 7 (59167126360859) true = box27686_20_gram1239_right := by decide +kernel

private def box27686_20_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1239_left.bind (run row27686Orientation.signs 32 0x826186b996b896a561a598a38193827387a19571a6218621a9409740914086b961a598a396a38193a983a27382732173a073a653904363528741a34140313270a94098a387a38193a9835273914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram1240_run0 : Option (Grid 12) := box27686_20_gram1240_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1240_run0_eq : (box27686_20_gram1239_left.bind (run row27686Orientation.signs 32 0x826186b996b896a561a598a38193827387a19571a6218621a9409740914086b961a598a396a38193a983a27382732173a073a653904363528741a34140313270a94098a387a38193a9835273914390436372a3715371437170313270)) = box27686_20_gram1240_run0 := by decide +kernel

private def box27686_20_gram1240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1240_run0.bind (run row27686Orientation.signs 14 0x826186b996b896a561a598a38193827387a19571a6218621a9409740))).map Grid.toRows)
private def box27686_20_gram1240_run32 : Option (Grid 12) := box27686_20_gram1240_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1240_run32_eq : (box27686_20_gram1240_run0.bind (run row27686Orientation.signs 14 0x826186b996b896a561a598a38193827387a19571a6218621a9409740)) = box27686_20_gram1240_run32 := by decide +kernel

private theorem box27686_20_gram1240_run : box27686_20_gram1239_left.bind (run row27686Orientation.signs 46 0x826186b996b896a561a598a38193827387a19571a6218621a9409740914086b961a598a396a38193a983a27382732173a073a653904363528741a34140313270a94098a387a38193a9835273914390436372a3715371437170313270) = box27686_20_gram1240_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x826186b996b896a561a598a38193827387a19571a6218621a9409740914086b961a598a396a38193a983a27382732173a073a653904363528741a34140313270a94098a387a38193a9835273914390436372a3715371437170313270 box27686_20_gram1240_run0_eq (box27686_20_gram1240_run32_eq)

def box27686_20_gram1240 : Tree 12 := .close 46 0x826186b996b896a561a598a38193827387a19571a6218621a9409740914086b961a598a396a38193a983a27382732173a073a653904363528741a34140313270a94098a387a38193a9835273914390436372a3715371437170313270
private theorem box27686_20_gram1240_checked : box27686_20_gram1240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1239_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1240_run (by decide +kernel)

private def box27686_20_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1239_right.bind (run row27686Orientation.signs 32 0x826186b996b896a561a58193987395738273917387a19571a6218621a940974086b961a5917498a396a38193a9839783a273827391732173a6539043635287a18741a341403184a03270a94084938193978352739173a073807391439043637263715371437170313270))).map Grid.toRows)
private def box27686_20_gram1241_run0 : Option (Grid 12) := box27686_20_gram1241_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1241_run0_eq : (box27686_20_gram1239_right.bind (run row27686Orientation.signs 32 0x826186b996b896a561a58193987395738273917387a19571a6218621a940974086b961a5917498a396a38193a9839783a273827391732173a6539043635287a18741a341403184a03270a94084938193978352739173a073807391439043637263715371437170313270)) = box27686_20_gram1241_run0 := by decide +kernel

private def box27686_20_gram1241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1241_run0.bind (run row27686Orientation.signs 21 0x826186b996b896a561a58193987395738273917387a19571a6218621a940974086b961a5917498a396a3))).map Grid.toRows)
private def box27686_20_gram1241_run32 : Option (Grid 12) := box27686_20_gram1241_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1241_run32_eq : (box27686_20_gram1241_run0.bind (run row27686Orientation.signs 21 0x826186b996b896a561a58193987395738273917387a19571a6218621a940974086b961a5917498a396a3)) = box27686_20_gram1241_run32 := by decide +kernel

private theorem box27686_20_gram1241_run : box27686_20_gram1239_right.bind (run row27686Orientation.signs 53 0x826186b996b896a561a58193987395738273917387a19571a6218621a940974086b961a5917498a396a38193a9839783a273827391732173a6539043635287a18741a341403184a03270a94084938193978352739173a073807391439043637263715371437170313270) = box27686_20_gram1241_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x826186b996b896a561a58193987395738273917387a19571a6218621a940974086b961a5917498a396a38193a9839783a273827391732173a6539043635287a18741a341403184a03270a94084938193978352739173a073807391439043637263715371437170313270 box27686_20_gram1241_run0_eq (box27686_20_gram1241_run32_eq)

def box27686_20_gram1241 : Tree 12 := .close 53 0x826186b996b896a561a58193987395738273917387a19571a6218621a940974086b961a5917498a396a38193a9839783a273827391732173a6539043635287a18741a341403184a03270a94084938193978352739173a073807391439043637263715371437170313270
private theorem box27686_20_gram1241_checked : box27686_20_gram1241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1239_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1241_run (by decide +kernel)

def box27686_20_gram1239 : Tree 12 := .split 22 0x98408073874197838471a051503187a381939873765363725371a341a940984084a7a67587a375a1a471a341 3 7 (59167126360859) box27686_20_gram1240 box27686_20_gram1241
private theorem box27686_20_gram1239_checked : box27686_20_gram1239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1237_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1239_run box27686_20_gram1239_left_eq box27686_20_gram1239_right_eq box27686_20_gram1240_checked box27686_20_gram1241_checked

def box27686_20_gram1237 : Tree 12 := .split 22 0x84939840849384a09840849380739740914084a787a3a073a341403132709143a471a3716371437197317031 1 10 (127490167093844) box27686_20_gram1238 box27686_20_gram1239
private theorem box27686_20_gram1237_checked : box27686_20_gram1237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1235_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1237_run box27686_20_gram1237_left_eq box27686_20_gram1237_right_eq box27686_20_gram1238_checked box27686_20_gram1239_checked

def box27686_20_gram1235 : Tree 12 := .split 0 0x0 1 7 (-81674856769581) box27686_20_gram1236 box27686_20_gram1237
private theorem box27686_20_gram1235_checked : box27686_20_gram1235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1227_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1235_run box27686_20_gram1235_left_eq box27686_20_gram1235_right_eq box27686_20_gram1236_checked box27686_20_gram1237_checked

def box27686_20_gram1227 : Tree 12 := .split 3 0xa051507375a1 3 7 (53227133008841) box27686_20_gram1228 box27686_20_gram1235
theorem box27686_20_gram1227_checked : box27686_20_gram1227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1226_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1227_run box27686_20_gram1227_left_eq box27686_20_gram1227_right_eq box27686_20_gram1228_checked box27686_20_gram1235_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
