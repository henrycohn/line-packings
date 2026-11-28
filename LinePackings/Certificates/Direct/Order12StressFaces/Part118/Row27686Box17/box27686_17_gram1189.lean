module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1188_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_17_gram1189_run0 : Option (Grid 12) := box27686_17_gram1189_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1189_run0_eq : (box27686_17_gram1188_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_17_gram1189_run0 := by decide +kernel

private theorem box27686_17_gram1189_run : box27686_17_gram1188_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_17_gram1189_run0 :=
  box27686_17_gram1189_run0_eq

private def box27686_17_gram1189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1189_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram1189_left : Option (Grid 12) := box27686_17_gram1189_leftRows.map Grid.ofRows
private theorem box27686_17_gram1189_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1189_run0 0 0 3 7 (52111280490072) false = box27686_17_gram1189_left := by decide +kernel

private def box27686_17_gram1189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1189_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram1189_right : Option (Grid 12) := box27686_17_gram1189_rightRows.map Grid.ofRows
private theorem box27686_17_gram1189_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1189_run0 0 0 3 7 (52111280490072) true = box27686_17_gram1189_right := by decide +kernel

private def box27686_17_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1189_left.bind (run row27686Orientation.signs 2 0x92303210))).map Grid.toRows)
private def box27686_17_gram1190_run0 : Option (Grid 12) := box27686_17_gram1190_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1190_run0_eq : (box27686_17_gram1189_left.bind (run row27686Orientation.signs 2 0x92303210)) = box27686_17_gram1190_run0 := by decide +kernel

private theorem box27686_17_gram1190_run : box27686_17_gram1189_left.bind (run row27686Orientation.signs 2 0x92303210) = box27686_17_gram1190_run0 :=
  box27686_17_gram1190_run0_eq

private def box27686_17_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1190_run0 0 0 1 7 (-57337508458919) false).map Grid.toRows)
private def box27686_17_gram1190_left : Option (Grid 12) := box27686_17_gram1190_leftRows.map Grid.ofRows
private theorem box27686_17_gram1190_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1190_run0 0 0 1 7 (-57337508458919) false = box27686_17_gram1190_left := by decide +kernel

private def box27686_17_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1190_run0 0 0 1 7 (-57337508458919) true).map Grid.toRows)
private def box27686_17_gram1190_right : Option (Grid 12) := box27686_17_gram1190_rightRows.map Grid.ofRows
private theorem box27686_17_gram1190_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1190_run0 0 0 1 7 (-57337508458919) true = box27686_17_gram1190_right := by decide +kernel

private def box27686_17_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1190_left.bind (run row27686Orientation.signs 13 0x503191402173637253714031327087a3914375a1a37143717031))).map Grid.toRows)
private def box27686_17_gram1191_run0 : Option (Grid 12) := box27686_17_gram1191_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1191_run0_eq : (box27686_17_gram1190_left.bind (run row27686Orientation.signs 13 0x503191402173637253714031327087a3914375a1a37143717031)) = box27686_17_gram1191_run0 := by decide +kernel

private theorem box27686_17_gram1191_run : box27686_17_gram1190_left.bind (run row27686Orientation.signs 13 0x503191402173637253714031327087a3914375a1a37143717031) = box27686_17_gram1191_run0 :=
  box27686_17_gram1191_run0_eq

private def box27686_17_gram1191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1191_run0 0 0 1 10 (126368164543931) false).map Grid.toRows)
private def box27686_17_gram1191_left : Option (Grid 12) := box27686_17_gram1191_leftRows.map Grid.ofRows
private theorem box27686_17_gram1191_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1191_run0 0 0 1 10 (126368164543931) false = box27686_17_gram1191_left := by decide +kernel

private def box27686_17_gram1191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1191_run0 0 0 1 10 (126368164543931) true).map Grid.toRows)
private def box27686_17_gram1191_right : Option (Grid 12) := box27686_17_gram1191_rightRows.map Grid.ofRows
private theorem box27686_17_gram1191_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1191_run0 0 0 1 10 (126368164543931) true = box27686_17_gram1191_right := by decide +kernel

private def box27686_17_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1191_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a5957498a396a39783956287a19671a621862192a0a94063b996b8b39861a598a392a381939783a273827352732173a07376536352a051705187415031a62186213270a940984061a587a38493a983a273827352738173a0738073a65363528471547153717051a3415041984084a784a5a67587a385735273807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_17_gram1192_run0 : Option (Grid 12) := box27686_17_gram1192_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1192_run0_eq : (box27686_17_gram1191_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a5957498a396a39783956287a19671a621862192a0a94063b996b8b39861a598a392a381939783a273827352732173a07376536352a051705187415031a62186213270a940984061a587a38493a983a273827352738173a0738073a65363528471547153717051a3415041984084a784a5a67587a385735273807387a175a154a1a471a371)) = box27686_17_gram1192_run0 := by decide +kernel

private def box27686_17_gram1192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1192_run0.bind (run row27686Orientation.signs 32 0x86b996b898b696a5957498a396a39783956287a19671a621862192a0a94063b996b8b39861a598a392a381939783a273827352732173a07376536352a051705187415031a62186213270a940))).map Grid.toRows)
private def box27686_17_gram1192_run32 : Option (Grid 12) := box27686_17_gram1192_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1192_run32_eq : (box27686_17_gram1192_run0.bind (run row27686Orientation.signs 32 0x86b996b898b696a5957498a396a39783956287a19671a621862192a0a94063b996b8b39861a598a392a381939783a273827352732173a07376536352a051705187415031a62186213270a940)) = box27686_17_gram1192_run32 := by decide +kernel

private def box27686_17_gram1192_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1192_run32.bind (run row27686Orientation.signs 6 0x86b996b898b696a5957498a3))).map Grid.toRows)
private def box27686_17_gram1192_run64 : Option (Grid 12) := box27686_17_gram1192_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1192_run64_eq : (box27686_17_gram1192_run32.bind (run row27686Orientation.signs 6 0x86b996b898b696a5957498a3)) = box27686_17_gram1192_run64 := by decide +kernel

private theorem box27686_17_gram1192_run : box27686_17_gram1191_left.bind (run row27686Orientation.signs 70 0x86b996b898b696a5957498a396a39783956287a19671a621862192a0a94063b996b8b39861a598a392a381939783a273827352732173a07376536352a051705187415031a62186213270a940984061a587a38493a983a273827352738173a0738073a65363528471547153717051a3415041984084a784a5a67587a385735273807387a175a154a1a471a371) = box27686_17_gram1192_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x86b996b898b696a5957498a396a39783956287a19671a621862192a0a94063b996b8b39861a598a392a381939783a273827352732173a07376536352a051705187415031a62186213270a940984061a587a38493a983a273827352738173a0738073a65363528471547153717051a3415041984084a784a5a67587a385735273807387a175a154a1a471a371 box27686_17_gram1192_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x86b996b898b696a5957498a396a39783956287a19671a621862192a0a94063b996b8b39861a598a392a381939783a273827352732173a07376536352a051705187415031a62186213270a940 box27686_17_gram1192_run32_eq (box27686_17_gram1192_run64_eq))

def box27686_17_gram1192 : Tree 12 := .close 70 0x86b996b898b696a5957498a396a39783956287a19671a621862192a0a94063b996b8b39861a598a392a381939783a273827352732173a07376536352a051705187415031a62186213270a940984061a587a38493a983a273827352738173a0738073a65363528471547153717051a3415041984084a784a5a67587a385735273807387a175a154a1a471a371
private theorem box27686_17_gram1192_checked : box27686_17_gram1192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1191_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1192_run (by decide +kernel)

private def box27686_17_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1191_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a5819396719741a62186217621984096b861a576a28471a621862161a5819397838273a621984061a587a38493a2738073a653635284715371a341984084a787a35273807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_17_gram1193_run0 : Option (Grid 12) := box27686_17_gram1193_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1193_run0_eq : (box27686_17_gram1191_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a5819396719741a62186217621984096b861a576a28471a621862161a5819397838273a621984061a587a38493a2738073a653635284715371a341984084a787a35273807387a175a182a1a471a371)) = box27686_17_gram1193_run0 := by decide +kernel

private def box27686_17_gram1193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1193_run0.bind (run row27686Orientation.signs 12 0x826186b996b898b661a5819396719741a621862176219840))).map Grid.toRows)
private def box27686_17_gram1193_run32 : Option (Grid 12) := box27686_17_gram1193_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1193_run32_eq : (box27686_17_gram1193_run0.bind (run row27686Orientation.signs 12 0x826186b996b898b661a5819396719741a621862176219840)) = box27686_17_gram1193_run32 := by decide +kernel

private theorem box27686_17_gram1193_run : box27686_17_gram1191_right.bind (run row27686Orientation.signs 44 0x826186b996b898b661a5819396719741a62186217621984096b861a576a28471a621862161a5819397838273a621984061a587a38493a2738073a653635284715371a341984084a787a35273807387a175a182a1a471a371) = box27686_17_gram1193_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x826186b996b898b661a5819396719741a62186217621984096b861a576a28471a621862161a5819397838273a621984061a587a38493a2738073a653635284715371a341984084a787a35273807387a175a182a1a471a371 box27686_17_gram1193_run0_eq (box27686_17_gram1193_run32_eq)

def box27686_17_gram1193 : Tree 12 := .close 44 0x826186b996b898b661a5819396719741a62186217621984096b861a576a28471a621862161a5819397838273a621984061a587a38493a2738073a653635284715371a341984084a787a35273807387a175a182a1a471a371
private theorem box27686_17_gram1193_checked : box27686_17_gram1193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1191_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1193_run (by decide +kernel)

def box27686_17_gram1191 : Tree 12 := .split 13 0x503191402173637253714031327087a3914375a1a37143717031 1 10 (126368164543931) box27686_17_gram1192 box27686_17_gram1193
private theorem box27686_17_gram1191_checked : box27686_17_gram1191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1190_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1191_run box27686_17_gram1191_left_eq box27686_17_gram1191_right_eq box27686_17_gram1192_checked box27686_17_gram1193_checked

private def box27686_17_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1190_right.bind (run row27686Orientation.signs 32 0x6175217376213210617521737621321061a576a2a62161a5a2732173a621321061a52173a621321061a5a2732173a65363523210849352732173973150319840914084303210217380736372847153714031327087a39143a07275a1a37143717031))).map Grid.toRows)
private def box27686_17_gram1194_run0 : Option (Grid 12) := box27686_17_gram1194_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1194_run0_eq : (box27686_17_gram1190_right.bind (run row27686Orientation.signs 32 0x6175217376213210617521737621321061a576a2a62161a5a2732173a621321061a52173a621321061a5a2732173a65363523210849352732173973150319840914084303210217380736372847153714031327087a39143a07275a1a37143717031)) = box27686_17_gram1194_run0 := by decide +kernel

private def box27686_17_gram1194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1194_run0.bind (run row27686Orientation.signs 17 0x6175217376213210617521737621321061a576a2a62161a5a2732173a621321061a5))).map Grid.toRows)
private def box27686_17_gram1194_run32 : Option (Grid 12) := box27686_17_gram1194_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1194_run32_eq : (box27686_17_gram1194_run0.bind (run row27686Orientation.signs 17 0x6175217376213210617521737621321061a576a2a62161a5a2732173a621321061a5)) = box27686_17_gram1194_run32 := by decide +kernel

private theorem box27686_17_gram1194_run : box27686_17_gram1190_right.bind (run row27686Orientation.signs 49 0x6175217376213210617521737621321061a576a2a62161a5a2732173a621321061a52173a621321061a5a2732173a65363523210849352732173973150319840914084303210217380736372847153714031327087a39143a07275a1a37143717031) = box27686_17_gram1194_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x6175217376213210617521737621321061a576a2a62161a5a2732173a621321061a52173a621321061a5a2732173a65363523210849352732173973150319840914084303210217380736372847153714031327087a39143a07275a1a37143717031 box27686_17_gram1194_run0_eq (box27686_17_gram1194_run32_eq)

private def box27686_17_gram1194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1194_run32 0 0 1 10 (126368164543931) false).map Grid.toRows)
private def box27686_17_gram1194_left : Option (Grid 12) := box27686_17_gram1194_leftRows.map Grid.ofRows
private theorem box27686_17_gram1194_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1194_run32 0 0 1 10 (126368164543931) false = box27686_17_gram1194_left := by decide +kernel

private def box27686_17_gram1194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1194_run32 0 0 1 10 (126368164543931) true).map Grid.toRows)
private def box27686_17_gram1194_right : Option (Grid 12) := box27686_17_gram1194_rightRows.map Grid.ofRows
private theorem box27686_17_gram1194_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1194_run32 0 0 1 10 (126368164543931) true = box27686_17_gram1194_right := by decide +kernel

private def box27686_17_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1194_left.bind (run row27686Orientation.signs 21 0x826186b996b898b682738173967186217621984084a7617587a382a380a38273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram1195_run0 : Option (Grid 12) := box27686_17_gram1195_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1195_run0_eq : (box27686_17_gram1194_left.bind (run row27686Orientation.signs 21 0x826186b996b898b682738173967186217621984084a7617587a382a380a38273a07387a175a1a471a371)) = box27686_17_gram1195_run0 := by decide +kernel

private theorem box27686_17_gram1195_run : box27686_17_gram1194_left.bind (run row27686Orientation.signs 21 0x826186b996b898b682738173967186217621984084a7617587a382a380a38273a07387a175a1a471a371) = box27686_17_gram1195_run0 :=
  box27686_17_gram1195_run0_eq

def box27686_17_gram1195 : Tree 12 := .close 21 0x826186b996b898b682738173967186217621984084a7617587a382a380a38273a07387a175a1a471a371
private theorem box27686_17_gram1195_checked : box27686_17_gram1195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1194_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1195_run (by decide +kernel)

private def box27686_17_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1194_right.bind (run row27686Orientation.signs 32 0x76327691768197619731914086b963b996b8b39898b661a5967197319031a621862176219840914086b961a582a3849382738173217380739143904382a19671705150414031a62176219840321084a743a7617587a380a3a2732173a073807387a175a154a1a471a37176213210))).map Grid.toRows)
private def box27686_17_gram1196_run0 : Option (Grid 12) := box27686_17_gram1196_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1196_run0_eq : (box27686_17_gram1194_right.bind (run row27686Orientation.signs 32 0x76327691768197619731914086b963b996b8b39898b661a5967197319031a621862176219840914086b961a582a3849382738173217380739143904382a19671705150414031a62176219840321084a743a7617587a380a3a2732173a073807387a175a154a1a471a37176213210)) = box27686_17_gram1196_run0 := by decide +kernel

private def box27686_17_gram1196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1196_run0.bind (run row27686Orientation.signs 23 0x76327691768197619731914086b963b996b8b39898b661a5967197319031a621862176219840914086b961a582a3))).map Grid.toRows)
private def box27686_17_gram1196_run32 : Option (Grid 12) := box27686_17_gram1196_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1196_run32_eq : (box27686_17_gram1196_run0.bind (run row27686Orientation.signs 23 0x76327691768197619731914086b963b996b8b39898b661a5967197319031a621862176219840914086b961a582a3)) = box27686_17_gram1196_run32 := by decide +kernel

private theorem box27686_17_gram1196_run : box27686_17_gram1194_right.bind (run row27686Orientation.signs 55 0x76327691768197619731914086b963b996b8b39898b661a5967197319031a621862176219840914086b961a582a3849382738173217380739143904382a19671705150414031a62176219840321084a743a7617587a380a3a2732173a073807387a175a154a1a471a37176213210) = box27686_17_gram1196_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x76327691768197619731914086b963b996b8b39898b661a5967197319031a621862176219840914086b961a582a3849382738173217380739143904382a19671705150414031a62176219840321084a743a7617587a380a3a2732173a073807387a175a154a1a471a37176213210 box27686_17_gram1196_run0_eq (box27686_17_gram1196_run32_eq)

def box27686_17_gram1196 : Tree 12 := .close 55 0x76327691768197619731914086b963b996b8b39898b661a5967197319031a621862176219840914086b961a582a3849382738173217380739143904382a19671705150414031a62176219840321084a743a7617587a380a3a2732173a073807387a175a154a1a471a37176213210
private theorem box27686_17_gram1196_checked : box27686_17_gram1196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1194_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1196_run (by decide +kernel)

def box27686_17_gram1194 : Tree 12 := .split 49 0x6175217376213210617521737621321061a576a2a62161a5a2732173a621321061a52173a621321061a5a2732173a65363523210849352732173973150319840914084303210217380736372847153714031327087a39143a07275a1a37143717031 1 10 (126368164543931) box27686_17_gram1195 box27686_17_gram1196
private theorem box27686_17_gram1194_checked : box27686_17_gram1194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1190_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1194_run box27686_17_gram1194_left_eq box27686_17_gram1194_right_eq box27686_17_gram1195_checked box27686_17_gram1196_checked

def box27686_17_gram1190 : Tree 12 := .split 2 0x92303210 1 7 (-57337508458919) box27686_17_gram1191 box27686_17_gram1194
private theorem box27686_17_gram1190_checked : box27686_17_gram1190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1189_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1190_run box27686_17_gram1190_left_eq box27686_17_gram1190_right_eq box27686_17_gram1191_checked box27686_17_gram1194_checked

private theorem box27686_17_gram1197_run : box27686_17_gram1189_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1189_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1189_right

private def box27686_17_gram1197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1189_right 0 0 1 7 (-57337508458919) false).map Grid.toRows)
private def box27686_17_gram1197_left : Option (Grid 12) := box27686_17_gram1197_leftRows.map Grid.ofRows
private theorem box27686_17_gram1197_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1189_right 0 0 1 7 (-57337508458919) false = box27686_17_gram1197_left := by decide +kernel

private def box27686_17_gram1197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1189_right 0 0 1 7 (-57337508458919) true).map Grid.toRows)
private def box27686_17_gram1197_right : Option (Grid 12) := box27686_17_gram1197_rightRows.map Grid.ofRows
private theorem box27686_17_gram1197_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1189_right 0 0 1 7 (-57337508458919) true = box27686_17_gram1197_right := by decide +kernel

private def box27686_17_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1197_left.bind (run row27686Orientation.signs 15 0x637291408493217376536372987197314031327087a39143a37143717031))).map Grid.toRows)
private def box27686_17_gram1198_run0 : Option (Grid 12) := box27686_17_gram1198_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1198_run0_eq : (box27686_17_gram1197_left.bind (run row27686Orientation.signs 15 0x637291408493217376536372987197314031327087a39143a37143717031)) = box27686_17_gram1198_run0 := by decide +kernel

private theorem box27686_17_gram1198_run : box27686_17_gram1197_left.bind (run row27686Orientation.signs 15 0x637291408493217376536372987197314031327087a39143a37143717031) = box27686_17_gram1198_run0 :=
  box27686_17_gram1198_run0_eq

private def box27686_17_gram1198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1198_run0 0 0 1 10 (126368164543931) false).map Grid.toRows)
private def box27686_17_gram1198_left : Option (Grid 12) := box27686_17_gram1198_leftRows.map Grid.ofRows
private theorem box27686_17_gram1198_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1198_run0 0 0 1 10 (126368164543931) false = box27686_17_gram1198_left := by decide +kernel

private def box27686_17_gram1198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1198_run0 0 0 1 10 (126368164543931) true).map Grid.toRows)
private def box27686_17_gram1198_right : Option (Grid 12) := box27686_17_gram1198_rightRows.map Grid.ofRows
private theorem box27686_17_gram1198_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1198_run0 0 0 1 10 (126368164543931) true = box27686_17_gram1198_right := by decide +kernel

private def box27686_17_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1198_left.bind (run row27686Orientation.signs 32 0x91767695967561759765956276329671957163b996b8b398769297318621984096b861a59574917492a397838273807387a184a18741a621862192a03270a94061a58193a6536352a0517051503198a38493a98382735273984384715371a940984084a787a3a983a273a0738073507387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram1199_run0 : Option (Grid 12) := box27686_17_gram1199_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1199_run0_eq : (box27686_17_gram1198_left.bind (run row27686Orientation.signs 32 0x91767695967561759765956276329671957163b996b8b398769297318621984096b861a59574917492a397838273807387a184a18741a621862192a03270a94061a58193a6536352a0517051503198a38493a98382735273984384715371a940984084a787a3a983a273a0738073507387a175a1a471a371)) = box27686_17_gram1199_run0 := by decide +kernel

private def box27686_17_gram1199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1199_run0.bind (run row27686Orientation.signs 28 0x91767695967561759765956276329671957163b996b8b398769297318621984096b861a59574917492a397838273807387a184a18741a621))).map Grid.toRows)
private def box27686_17_gram1199_run32 : Option (Grid 12) := box27686_17_gram1199_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1199_run32_eq : (box27686_17_gram1199_run0.bind (run row27686Orientation.signs 28 0x91767695967561759765956276329671957163b996b8b398769297318621984096b861a59574917492a397838273807387a184a18741a621)) = box27686_17_gram1199_run32 := by decide +kernel

private theorem box27686_17_gram1199_run : box27686_17_gram1198_left.bind (run row27686Orientation.signs 60 0x91767695967561759765956276329671957163b996b8b398769297318621984096b861a59574917492a397838273807387a184a18741a621862192a03270a94061a58193a6536352a0517051503198a38493a98382735273984384715371a940984084a787a3a983a273a0738073507387a175a1a471a371) = box27686_17_gram1199_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x91767695967561759765956276329671957163b996b8b398769297318621984096b861a59574917492a397838273807387a184a18741a621862192a03270a94061a58193a6536352a0517051503198a38493a98382735273984384715371a940984084a787a3a983a273a0738073507387a175a1a471a371 box27686_17_gram1199_run0_eq (box27686_17_gram1199_run32_eq)

def box27686_17_gram1199 : Tree 12 := .close 60 0x91767695967561759765956276329671957163b996b8b398769297318621984096b861a59574917492a397838273807387a184a18741a621862192a03270a94061a58193a6536352a0517051503198a38493a98382735273984384715371a940984084a787a3a983a273a0738073507387a175a1a471a371
private theorem box27686_17_gram1199_checked : box27686_17_gram1199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1198_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1199_run (by decide +kernel)

private def box27686_17_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1198_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b861a59671a6218621984061a5827376a28471a62161a58193a621984061a5a62161a58471a62161a58073a65363528493978352735371984084a787a3a273807387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram1200_run0 : Option (Grid 12) := box27686_17_gram1200_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1200_run0_eq : (box27686_17_gram1198_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b861a59671a6218621984061a5827376a28471a62161a58193a621984061a5a62161a58471a62161a58073a65363528493978352735371984084a787a3a273807387a175a1a471a371)) = box27686_17_gram1200_run0 := by decide +kernel

private def box27686_17_gram1200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1200_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696718621762186b996b861a59671a6218621))).map Grid.toRows)
private def box27686_17_gram1200_run32 : Option (Grid 12) := box27686_17_gram1200_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1200_run32_eq : (box27686_17_gram1200_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696718621762186b996b861a59671a6218621)) = box27686_17_gram1200_run32 := by decide +kernel

private theorem box27686_17_gram1200_run : box27686_17_gram1198_right.bind (run row27686Orientation.signs 44 0x86b996b898b696718621762186b996b861a59671a6218621984061a5827376a28471a62161a58193a621984061a5a62161a58471a62161a58073a65363528493978352735371984084a787a3a273807387a175a1a471a371) = box27686_17_gram1200_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b696718621762186b996b861a59671a6218621984061a5827376a28471a62161a58193a621984061a5a62161a58471a62161a58073a65363528493978352735371984084a787a3a273807387a175a1a471a371 box27686_17_gram1200_run0_eq (box27686_17_gram1200_run32_eq)

def box27686_17_gram1200 : Tree 12 := .close 44 0x86b996b898b696718621762186b996b861a59671a6218621984061a5827376a28471a62161a58193a621984061a5a62161a58471a62161a58073a65363528493978352735371984084a787a3a273807387a175a1a471a371
private theorem box27686_17_gram1200_checked : box27686_17_gram1200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1198_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1200_run (by decide +kernel)

def box27686_17_gram1198 : Tree 12 := .split 15 0x637291408493217376536372987197314031327087a39143a37143717031 1 10 (126368164543931) box27686_17_gram1199 box27686_17_gram1200
private theorem box27686_17_gram1198_checked : box27686_17_gram1198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1197_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1198_run box27686_17_gram1198_left_eq box27686_17_gram1198_right_eq box27686_17_gram1199_checked box27686_17_gram1200_checked

private def box27686_17_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1197_right.bind (run row27686Orientation.signs 13 0x637297315031914021735371403132709143a07275a143717031))).map Grid.toRows)
private def box27686_17_gram1201_run0 : Option (Grid 12) := box27686_17_gram1201_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1201_run0_eq : (box27686_17_gram1197_right.bind (run row27686Orientation.signs 13 0x637297315031914021735371403132709143a07275a143717031)) = box27686_17_gram1201_run0 := by decide +kernel

private theorem box27686_17_gram1201_run : box27686_17_gram1197_right.bind (run row27686Orientation.signs 13 0x637297315031914021735371403132709143a07275a143717031) = box27686_17_gram1201_run0 :=
  box27686_17_gram1201_run0_eq

private def box27686_17_gram1201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1201_run0 0 0 1 10 (126368164543931) false).map Grid.toRows)
private def box27686_17_gram1201_left : Option (Grid 12) := box27686_17_gram1201_leftRows.map Grid.ofRows
private theorem box27686_17_gram1201_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1201_run0 0 0 1 10 (126368164543931) false = box27686_17_gram1201_left := by decide +kernel

private def box27686_17_gram1201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1201_run0 0 0 1 10 (126368164543931) true).map Grid.toRows)
private def box27686_17_gram1201_right : Option (Grid 12) := box27686_17_gram1201_rightRows.map Grid.ofRows
private theorem box27686_17_gram1201_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1201_run0 0 0 1 10 (126368164543931) true = box27686_17_gram1201_right := by decide +kernel

private def box27686_17_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1201_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762196b861a598a381938273217387a1a62186213270a940984061a5a273827321738471a05170515031a62184a0327061a58493a98397838173a0738073a6537653635253717051984084a787a380a3a2735273a0738073507387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram1202_run0 : Option (Grid 12) := box27686_17_gram1202_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1202_run0_eq : (box27686_17_gram1201_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762196b861a598a381938273217387a1a62186213270a940984061a5a273827321738471a05170515031a62184a0327061a58493a98397838173a0738073a6537653635253717051984084a787a380a3a2735273a0738073507387a175a1a471a371)) = box27686_17_gram1202_run0 := by decide +kernel

private def box27686_17_gram1202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1202_run0.bind (run row27686Orientation.signs 22 0x86b996b898b696718621762196b861a598a381938273217387a1a62186213270a940984061a5a27382732173))).map Grid.toRows)
private def box27686_17_gram1202_run32 : Option (Grid 12) := box27686_17_gram1202_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1202_run32_eq : (box27686_17_gram1202_run0.bind (run row27686Orientation.signs 22 0x86b996b898b696718621762196b861a598a381938273217387a1a62186213270a940984061a5a27382732173)) = box27686_17_gram1202_run32 := by decide +kernel

private theorem box27686_17_gram1202_run : box27686_17_gram1201_left.bind (run row27686Orientation.signs 54 0x86b996b898b696718621762196b861a598a381938273217387a1a62186213270a940984061a5a273827321738471a05170515031a62184a0327061a58493a98397838173a0738073a6537653635253717051984084a787a380a3a2735273a0738073507387a175a1a471a371) = box27686_17_gram1202_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x86b996b898b696718621762196b861a598a381938273217387a1a62186213270a940984061a5a273827321738471a05170515031a62184a0327061a58493a98397838173a0738073a6537653635253717051984084a787a380a3a2735273a0738073507387a175a1a471a371 box27686_17_gram1202_run0_eq (box27686_17_gram1202_run32_eq)

def box27686_17_gram1202 : Tree 12 := .close 54 0x86b996b898b696718621762196b861a598a381938273217387a1a62186213270a940984061a5a273827321738471a05170515031a62184a0327061a58493a98397838173a0738073a6537653635253717051984084a787a380a3a2735273a0738073507387a175a1a471a371
private theorem box27686_17_gram1202_checked : box27686_17_gram1202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1201_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1202_run (by decide +kernel)

private def box27686_17_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1201_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186217621984086b984a7617587a182a196717621984061a582a38493a27382738173217380739731a62132709840914061a5a653765391439043635253717051403184a743a787a3a27352738073507387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram1203_run0 : Option (Grid 12) := box27686_17_gram1203_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1203_run0_eq : (box27686_17_gram1201_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186217621984086b984a7617587a182a196717621984061a582a38493a27382738173217380739731a62132709840914061a5a653765391439043635253717051403184a743a787a3a27352738073507387a175a1a471a371)) = box27686_17_gram1203_run0 := by decide +kernel

private def box27686_17_gram1203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1203_run0.bind (run row27686Orientation.signs 20 0x70627681608186b996b898b66175967186217621984086b984a7617587a182a196717621984061a5))).map Grid.toRows)
private def box27686_17_gram1203_run32 : Option (Grid 12) := box27686_17_gram1203_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1203_run32_eq : (box27686_17_gram1203_run0.bind (run row27686Orientation.signs 20 0x70627681608186b996b898b66175967186217621984086b984a7617587a182a196717621984061a5)) = box27686_17_gram1203_run32 := by decide +kernel

private theorem box27686_17_gram1203_run : box27686_17_gram1201_right.bind (run row27686Orientation.signs 52 0x70627681608186b996b898b66175967186217621984086b984a7617587a182a196717621984061a582a38493a27382738173217380739731a62132709840914061a5a653765391439043635253717051403184a743a787a3a27352738073507387a175a1a471a371) = box27686_17_gram1203_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x70627681608186b996b898b66175967186217621984086b984a7617587a182a196717621984061a582a38493a27382738173217380739731a62132709840914061a5a653765391439043635253717051403184a743a787a3a27352738073507387a175a1a471a371 box27686_17_gram1203_run0_eq (box27686_17_gram1203_run32_eq)

def box27686_17_gram1203 : Tree 12 := .close 52 0x70627681608186b996b898b66175967186217621984086b984a7617587a182a196717621984061a582a38493a27382738173217380739731a62132709840914061a5a653765391439043635253717051403184a743a787a3a27352738073507387a175a1a471a371
private theorem box27686_17_gram1203_checked : box27686_17_gram1203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1201_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1203_run (by decide +kernel)

def box27686_17_gram1201 : Tree 12 := .split 13 0x637297315031914021735371403132709143a07275a143717031 1 10 (126368164543931) box27686_17_gram1202 box27686_17_gram1203
private theorem box27686_17_gram1201_checked : box27686_17_gram1201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1197_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1201_run box27686_17_gram1201_left_eq box27686_17_gram1201_right_eq box27686_17_gram1202_checked box27686_17_gram1203_checked

def box27686_17_gram1197 : Tree 12 := .split 0 0x0 1 7 (-57337508458919) box27686_17_gram1198 box27686_17_gram1201
private theorem box27686_17_gram1197_checked : box27686_17_gram1197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1189_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1197_run box27686_17_gram1197_left_eq box27686_17_gram1197_right_eq box27686_17_gram1198_checked box27686_17_gram1201_checked

def box27686_17_gram1189 : Tree 12 := .split 3 0x43a7a471a371 3 7 (52111280490072) box27686_17_gram1190 box27686_17_gram1197
theorem box27686_17_gram1189_checked : box27686_17_gram1189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1188_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1189_run box27686_17_gram1189_left_eq box27686_17_gram1189_right_eq box27686_17_gram1190_checked box27686_17_gram1197_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
