module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1162_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_15_gram1172_run0 : Option (Grid 12) := box27686_15_gram1172_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1172_run0_eq : (box27686_15_gram1162_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_15_gram1172_run0 := by decide +kernel

private theorem box27686_15_gram1172_run : box27686_15_gram1162_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_15_gram1172_run0 :=
  box27686_15_gram1172_run0_eq

private def box27686_15_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1172_run0 0 0 3 7 (75275052380290) false).map Grid.toRows)
private def box27686_15_gram1172_left : Option (Grid 12) := box27686_15_gram1172_leftRows.map Grid.ofRows
private theorem box27686_15_gram1172_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1172_run0 0 0 3 7 (75275052380290) false = box27686_15_gram1172_left := by decide +kernel

private def box27686_15_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1172_run0 0 0 3 7 (75275052380290) true).map Grid.toRows)
private def box27686_15_gram1172_right : Option (Grid 12) := box27686_15_gram1172_rightRows.map Grid.ofRows
private theorem box27686_15_gram1172_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1172_run0 0 0 3 7 (75275052380290) true = box27686_15_gram1172_right := by decide +kernel

private def box27686_15_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1172_left.bind (run row27686Orientation.signs 4 0x4031923043a7a371))).map Grid.toRows)
private def box27686_15_gram1173_run0 : Option (Grid 12) := box27686_15_gram1173_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1173_run0_eq : (box27686_15_gram1172_left.bind (run row27686Orientation.signs 4 0x4031923043a7a371)) = box27686_15_gram1173_run0 := by decide +kernel

private theorem box27686_15_gram1173_run : box27686_15_gram1172_left.bind (run row27686Orientation.signs 4 0x4031923043a7a371) = box27686_15_gram1173_run0 :=
  box27686_15_gram1173_run0_eq

private def box27686_15_gram1173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1173_run0 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram1173_left : Option (Grid 12) := box27686_15_gram1173_leftRows.map Grid.ofRows
private theorem box27686_15_gram1173_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1173_run0 0 0 1 7 (-79518198899638) false = box27686_15_gram1173_left := by decide +kernel

private def box27686_15_gram1173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1173_run0 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram1173_right : Option (Grid 12) := box27686_15_gram1173_rightRows.map Grid.ofRows
private theorem box27686_15_gram1173_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1173_run0 0 0 1 7 (-79518198899638) true = box27686_15_gram1173_right := by decide +kernel

private def box27686_15_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1173_left.bind (run row27686Orientation.signs 19 0x63723270765363729571537170514031327097405073914375a1a47163714371327175317031))).map Grid.toRows)
private def box27686_15_gram1174_run0 : Option (Grid 12) := box27686_15_gram1174_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1174_run0_eq : (box27686_15_gram1173_left.bind (run row27686Orientation.signs 19 0x63723270765363729571537170514031327097405073914375a1a47163714371327175317031)) = box27686_15_gram1174_run0 := by decide +kernel

private theorem box27686_15_gram1174_run : box27686_15_gram1173_left.bind (run row27686Orientation.signs 19 0x63723270765363729571537170514031327097405073914375a1a47163714371327175317031) = box27686_15_gram1174_run0 :=
  box27686_15_gram1174_run0_eq

private def box27686_15_gram1174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1174_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram1174_left : Option (Grid 12) := box27686_15_gram1174_leftRows.map Grid.ofRows
private theorem box27686_15_gram1174_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1174_run0 0 0 1 10 (148913746987458) false = box27686_15_gram1174_left := by decide +kernel

private def box27686_15_gram1174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1174_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram1174_right : Option (Grid 12) := box27686_15_gram1174_rightRows.map Grid.ofRows
private theorem box27686_15_gram1174_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1174_run0 0 0 1 10 (148913746987458) true = box27686_15_gram1174_right := by decide +kernel

private def box27686_15_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1174_left.bind (run row27686Orientation.signs 32 0x98b6967586217621954086b961a598a396a32173a653769296726352a34198a092a082a032a0a490a940974090a38193a98397839873a2735273807376929672a051503192a032a0a940974087a390a3a983a27353717051a34132a0a940984084a7a67587a380a3a273a07375a154a1a471a051a341))).map Grid.toRows)
private def box27686_15_gram1175_run0 : Option (Grid 12) := box27686_15_gram1175_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1175_run0_eq : (box27686_15_gram1174_left.bind (run row27686Orientation.signs 32 0x98b6967586217621954086b961a598a396a32173a653769296726352a34198a092a082a032a0a490a940974090a38193a98397839873a2735273807376929672a051503192a032a0a940974087a390a3a983a27353717051a34132a0a940984084a7a67587a380a3a273a07375a154a1a471a051a341)) = box27686_15_gram1175_run0 := by decide +kernel

private def box27686_15_gram1175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1175_run0.bind (run row27686Orientation.signs 27 0x98b6967586217621954086b961a598a396a32173a653769296726352a34198a092a082a032a0a490a940974090a38193a98397839873))).map Grid.toRows)
private def box27686_15_gram1175_run32 : Option (Grid 12) := box27686_15_gram1175_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1175_run32_eq : (box27686_15_gram1175_run0.bind (run row27686Orientation.signs 27 0x98b6967586217621954086b961a598a396a32173a653769296726352a34198a092a082a032a0a490a940974090a38193a98397839873)) = box27686_15_gram1175_run32 := by decide +kernel

private theorem box27686_15_gram1175_run : box27686_15_gram1174_left.bind (run row27686Orientation.signs 59 0x98b6967586217621954086b961a598a396a32173a653769296726352a34198a092a082a032a0a490a940974090a38193a98397839873a2735273807376929672a051503192a032a0a940974087a390a3a983a27353717051a34132a0a940984084a7a67587a380a3a273a07375a154a1a471a051a341) = box27686_15_gram1175_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x98b6967586217621954086b961a598a396a32173a653769296726352a34198a092a082a032a0a490a940974090a38193a98397839873a2735273807376929672a051503192a032a0a940974087a390a3a983a27353717051a34132a0a940984084a7a67587a380a3a273a07375a154a1a471a051a341 box27686_15_gram1175_run0_eq (box27686_15_gram1175_run32_eq)

def box27686_15_gram1175 : Tree 12 := .close 59 0x98b6967586217621954086b961a598a396a32173a653769296726352a34198a092a082a032a0a490a940974090a38193a98397839873a2735273807376929672a051503192a032a0a940974087a390a3a983a27353717051a34132a0a940984084a7a67587a380a3a273a07375a154a1a471a051a341
private theorem box27686_15_gram1175_checked : box27686_15_gram1175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1174_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1175_run (by decide +kernel)

private def box27686_15_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1174_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596718621762182a09840974086b984a782a761a5967590a387938193a27321738073954391439671a3514351a621762132a0a9409840974084a743a761a587a390a387938493a27321738073a6537653635254715371a4517051a3415431403132a0a9409840974084a743a7a67587a380a3a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_15_gram1176_run0 : Option (Grid 12) := box27686_15_gram1176_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1176_run0_eq : (box27686_15_gram1174_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596718621762182a09840974086b984a782a761a5967590a387938193a27321738073954391439671a3514351a621762132a0a9409840974084a743a761a587a390a387938493a27321738073a6537653635254715371a4517051a3415431403132a0a9409840974084a743a7a67587a380a3a2735273a07375a1a471a051a341)) = box27686_15_gram1176_run0 := by decide +kernel

private def box27686_15_gram1176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1176_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596718621762182a09840974086b984a782a761a5967590a387938193a27321738073954391439671a3514351a621762132a0a9409840974084a743a761a587a3))).map Grid.toRows)
private def box27686_15_gram1176_run32 : Option (Grid 12) := box27686_15_gram1176_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1176_run32_eq : (box27686_15_gram1176_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596718621762182a09840974086b984a782a761a5967590a387938193a27321738073954391439671a3514351a621762132a0a9409840974084a743a761a587a3)) = box27686_15_gram1176_run32 := by decide +kernel

private def box27686_15_gram1176_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1176_run32.bind (run row27686Orientation.signs 4 0x63b8b39898b66375))).map Grid.toRows)
private def box27686_15_gram1176_run64 : Option (Grid 12) := box27686_15_gram1176_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1176_run64_eq : (box27686_15_gram1176_run32.bind (run row27686Orientation.signs 4 0x63b8b39898b66375)) = box27686_15_gram1176_run64 := by decide +kernel

private theorem box27686_15_gram1176_run : box27686_15_gram1174_right.bind (run row27686Orientation.signs 68 0x63b8b39898b6637596718621762182a09840974086b984a782a761a5967590a387938193a27321738073954391439671a3514351a621762132a0a9409840974084a743a761a587a390a387938493a27321738073a6537653635254715371a4517051a3415431403132a0a9409840974084a743a7a67587a380a3a2735273a07375a1a471a051a341) = box27686_15_gram1176_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x63b8b39898b6637596718621762182a09840974086b984a782a761a5967590a387938193a27321738073954391439671a3514351a621762132a0a9409840974084a743a761a587a390a387938493a27321738073a6537653635254715371a4517051a3415431403132a0a9409840974084a743a7a67587a380a3a2735273a07375a1a471a051a341 box27686_15_gram1176_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x63b8b39898b6637596718621762182a09840974086b984a782a761a5967590a387938193a27321738073954391439671a3514351a621762132a0a9409840974084a743a761a587a3 box27686_15_gram1176_run32_eq (box27686_15_gram1176_run64_eq))

def box27686_15_gram1176 : Tree 12 := .close 68 0x63b8b39898b6637596718621762182a09840974086b984a782a761a5967590a387938193a27321738073954391439671a3514351a621762132a0a9409840974084a743a761a587a390a387938493a27321738073a6537653635254715371a4517051a3415431403132a0a9409840974084a743a7a67587a380a3a2735273a07375a1a471a051a341
private theorem box27686_15_gram1176_checked : box27686_15_gram1176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1174_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1176_run (by decide +kernel)

def box27686_15_gram1174 : Tree 12 := .split 19 0x63723270765363729571537170514031327097405073914375a1a47163714371327175317031 1 10 (148913746987458) box27686_15_gram1175 box27686_15_gram1176
private theorem box27686_15_gram1174_checked : box27686_15_gram1174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1173_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1174_run box27686_15_gram1174_left_eq box27686_15_gram1174_right_eq box27686_15_gram1175_checked box27686_15_gram1176_checked

private def box27686_15_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1173_right.bind (run row27686Orientation.signs 6 0x32705073a471637143717031))).map Grid.toRows)
private def box27686_15_gram1177_run0 : Option (Grid 12) := box27686_15_gram1177_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1177_run0_eq : (box27686_15_gram1173_right.bind (run row27686Orientation.signs 6 0x32705073a471637143717031)) = box27686_15_gram1177_run0 := by decide +kernel

private theorem box27686_15_gram1177_run : box27686_15_gram1173_right.bind (run row27686Orientation.signs 6 0x32705073a471637143717031) = box27686_15_gram1177_run0 :=
  box27686_15_gram1177_run0_eq

private def box27686_15_gram1177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1177_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram1177_left : Option (Grid 12) := box27686_15_gram1177_leftRows.map Grid.ofRows
private theorem box27686_15_gram1177_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1177_run0 0 0 1 10 (148913746987458) false = box27686_15_gram1177_left := by decide +kernel

private def box27686_15_gram1177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1177_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram1177_right : Option (Grid 12) := box27686_15_gram1177_rightRows.map Grid.ofRows
private theorem box27686_15_gram1177_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1177_run0 0 0 1 10 (148913746987458) true = box27686_15_gram1177_right := by decide +kernel

private def box27686_15_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1177_left.bind (run row27686Orientation.signs 18 0x87a3807376536372a341a05150314031a940537184a743a7a67587a375a1a471a371a051))).map Grid.toRows)
private def box27686_15_gram1178_run0 : Option (Grid 12) := box27686_15_gram1178_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1178_run0_eq : (box27686_15_gram1177_left.bind (run row27686Orientation.signs 18 0x87a3807376536372a341a05150314031a940537184a743a7a67587a375a1a471a371a051)) = box27686_15_gram1178_run0 := by decide +kernel

private theorem box27686_15_gram1178_run : box27686_15_gram1177_left.bind (run row27686Orientation.signs 18 0x87a3807376536372a341a05150314031a940537184a743a7a67587a375a1a471a371a051) = box27686_15_gram1178_run0 :=
  box27686_15_gram1178_run0_eq

private def box27686_15_gram1178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1178_run0 0 0 3 7 (69299219743304) false).map Grid.toRows)
private def box27686_15_gram1178_left : Option (Grid 12) := box27686_15_gram1178_leftRows.map Grid.ofRows
private theorem box27686_15_gram1178_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1178_run0 0 0 3 7 (69299219743304) false = box27686_15_gram1178_left := by decide +kernel

private def box27686_15_gram1178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1178_run0 0 0 3 7 (69299219743304) true).map Grid.toRows)
private def box27686_15_gram1178_right : Option (Grid 12) := box27686_15_gram1178_rightRows.map Grid.ofRows
private theorem box27686_15_gram1178_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1178_run0 0 0 3 7 (69299219743304) true = box27686_15_gram1178_right := by decide +kernel

private def box27686_15_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1178_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a5a98398739571a341a6218621a9409740914086b943a761a587a396a382a38193a98397839873a27382732173a65391439043967263528741a341403184a092a032a03270a9409840974043a787a392a38493a983a2735273807390436372a37153714371703132709840))).map Grid.toRows)
private def box27686_15_gram1179_run0 : Option (Grid 12) := box27686_15_gram1179_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1179_run0_eq : (box27686_15_gram1178_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a5a98398739571a341a6218621a9409740914086b943a761a587a396a382a38193a98397839873a27382732173a65391439043967263528741a341403184a092a032a03270a9409840974043a787a392a38493a983a2735273807390436372a37153714371703132709840)) = box27686_15_gram1179_run0 := by decide +kernel

private def box27686_15_gram1179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1179_run0.bind (run row27686Orientation.signs 25 0x86b996b898b696a5a98398739571a341a6218621a9409740914086b943a761a587a396a382a38193a98397839873a2738273))).map Grid.toRows)
private def box27686_15_gram1179_run32 : Option (Grid 12) := box27686_15_gram1179_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1179_run32_eq : (box27686_15_gram1179_run0.bind (run row27686Orientation.signs 25 0x86b996b898b696a5a98398739571a341a6218621a9409740914086b943a761a587a396a382a38193a98397839873a2738273)) = box27686_15_gram1179_run32 := by decide +kernel

private theorem box27686_15_gram1179_run : box27686_15_gram1178_left.bind (run row27686Orientation.signs 57 0x86b996b898b696a5a98398739571a341a6218621a9409740914086b943a761a587a396a382a38193a98397839873a27382732173a65391439043967263528741a341403184a092a032a03270a9409840974043a787a392a38493a983a2735273807390436372a37153714371703132709840) = box27686_15_gram1179_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x86b996b898b696a5a98398739571a341a6218621a9409740914086b943a761a587a396a382a38193a98397839873a27382732173a65391439043967263528741a341403184a092a032a03270a9409840974043a787a392a38493a983a2735273807390436372a37153714371703132709840 box27686_15_gram1179_run0_eq (box27686_15_gram1179_run32_eq)

def box27686_15_gram1179 : Tree 12 := .close 57 0x86b996b898b696a5a98398739571a341a6218621a9409740914086b943a761a587a396a382a38193a98397839873a27382732173a65391439043967263528741a341403184a092a032a03270a9409840974043a787a392a38493a983a2735273807390436372a37153714371703132709840
private theorem box27686_15_gram1179_checked : box27686_15_gram1179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1178_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1179_run (by decide +kernel)

private def box27686_15_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1178_right.bind (run row27686Orientation.signs 32 0x862186b996b882a796a561a5a9839873827387a195718741a6218621974061a5849381939783a27382732173a653984391436352403184a032a03270a940984084a743a787a35273a07380736372a371537170313270))).map Grid.toRows)
private def box27686_15_gram1180_run0 : Option (Grid 12) := box27686_15_gram1180_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1180_run0_eq : (box27686_15_gram1178_right.bind (run row27686Orientation.signs 32 0x862186b996b882a796a561a5a9839873827387a195718741a6218621974061a5849381939783a27382732173a653984391436352403184a032a03270a940984084a743a787a35273a07380736372a371537170313270)) = box27686_15_gram1180_run0 := by decide +kernel

private def box27686_15_gram1180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1180_run0.bind (run row27686Orientation.signs 11 0x862186b996b882a796a561a5a9839873827387a19571))).map Grid.toRows)
private def box27686_15_gram1180_run32 : Option (Grid 12) := box27686_15_gram1180_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1180_run32_eq : (box27686_15_gram1180_run0.bind (run row27686Orientation.signs 11 0x862186b996b882a796a561a5a9839873827387a19571)) = box27686_15_gram1180_run32 := by decide +kernel

private theorem box27686_15_gram1180_run : box27686_15_gram1178_right.bind (run row27686Orientation.signs 43 0x862186b996b882a796a561a5a9839873827387a195718741a6218621974061a5849381939783a27382732173a653984391436352403184a032a03270a940984084a743a787a35273a07380736372a371537170313270) = box27686_15_gram1180_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x862186b996b882a796a561a5a9839873827387a195718741a6218621974061a5849381939783a27382732173a653984391436352403184a032a03270a940984084a743a787a35273a07380736372a371537170313270 box27686_15_gram1180_run0_eq (box27686_15_gram1180_run32_eq)

def box27686_15_gram1180 : Tree 12 := .close 43 0x862186b996b882a796a561a5a9839873827387a195718741a6218621974061a5849381939783a27382732173a653984391436352403184a032a03270a940984084a743a787a35273a07380736372a371537170313270
private theorem box27686_15_gram1180_checked : box27686_15_gram1180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1178_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1180_run (by decide +kernel)

def box27686_15_gram1178 : Tree 12 := .split 18 0x87a3807376536372a341a05150314031a940537184a743a7a67587a375a1a471a371a051 3 7 (69299219743304) box27686_15_gram1179 box27686_15_gram1180
private theorem box27686_15_gram1178_checked : box27686_15_gram1178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1177_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1178_run box27686_15_gram1178_left_eq box27686_15_gram1178_right_eq box27686_15_gram1179_checked box27686_15_gram1180_checked

private def box27686_15_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1177_right.bind (run row27686Orientation.signs 32 0x968398739761762186b963b996b8b39898b661a5637587a3a6719671a65186217621984086b984a798b661a5807391439043873296718261a651a6218621762132a09840974086b984a743a732a761a5967580a38193a27382732173807395439143904387a19671a3414031a621762132a098409740954084a743a732a761a587a380a38193a27321738073765387a1a34154314031a62132a0984084a743a732a761a587a380a38193a2732173a653914390436352a341403132a0984084a743a732a787a380a38493a2735273904363729571a051a3415031403132a09840974084a743a732a7a273807376539143637254715371a341403143a732a7a67587a175a182a1a471a051a341))).map Grid.toRows)
private def box27686_15_gram1181_run0 : Option (Grid 12) := box27686_15_gram1181_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1181_run0_eq : (box27686_15_gram1177_right.bind (run row27686Orientation.signs 32 0x968398739761762186b963b996b8b39898b661a5637587a3a6719671a65186217621984086b984a798b661a5807391439043873296718261a651a6218621762132a09840974086b984a743a732a761a5967580a38193a27382732173807395439143904387a19671a3414031a621762132a098409740954084a743a732a761a587a380a38193a27321738073765387a1a34154314031a62132a0984084a743a732a761a587a380a38193a2732173a653914390436352a341403132a0984084a743a732a787a380a38493a2735273904363729571a051a3415031403132a09840974084a743a732a7a273807376539143637254715371a341403143a732a7a67587a175a182a1a471a051a341)) = box27686_15_gram1181_run0 := by decide +kernel

private def box27686_15_gram1181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1181_run0.bind (run row27686Orientation.signs 32 0x968398739761762186b963b996b8b39898b661a5637587a3a6719671a65186217621984086b984a798b661a5807391439043873296718261a651a6218621762132a09840974086b984a743a732a761a5967580a38193a27382732173807395439143904387a19671a3414031a621762132a098409740954084a743a732a761a587a380a38193a27321738073765387a1a34154314031a62132a0984084a743a732a761a587a380a38193a2732173a653914390436352a341403132a0984084a743a732a787a380a38493a273))).map Grid.toRows)
private def box27686_15_gram1181_run32 : Option (Grid 12) := box27686_15_gram1181_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1181_run32_eq : (box27686_15_gram1181_run0.bind (run row27686Orientation.signs 32 0x968398739761762186b963b996b8b39898b661a5637587a3a6719671a65186217621984086b984a798b661a5807391439043873296718261a651a6218621762132a09840974086b984a743a732a761a5967580a38193a27382732173807395439143904387a19671a3414031a621762132a098409740954084a743a732a761a587a380a38193a27321738073765387a1a34154314031a62132a0984084a743a732a761a587a380a38193a2732173a653914390436352a341403132a0984084a743a732a787a380a38493a273)) = box27686_15_gram1181_run32 := by decide +kernel

private def box27686_15_gram1181_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1181_run32.bind (run row27686Orientation.signs 32 0x968398739761762186b963b996b8b39898b661a5637587a3a6719671a65186217621984086b984a798b661a5807391439043873296718261a651a6218621762132a09840974086b984a743a732a761a5967580a38193a27382732173807395439143904387a19671a3414031a621762132a098409740954084a743a732a761a587a380a38193a27321738073))).map Grid.toRows)
private def box27686_15_gram1181_run64 : Option (Grid 12) := box27686_15_gram1181_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1181_run64_eq : (box27686_15_gram1181_run32.bind (run row27686Orientation.signs 32 0x968398739761762186b963b996b8b39898b661a5637587a3a6719671a65186217621984086b984a798b661a5807391439043873296718261a651a6218621762132a09840974086b984a743a732a761a5967580a38193a27382732173807395439143904387a19671a3414031a621762132a098409740954084a743a732a761a587a380a38193a27321738073)) = box27686_15_gram1181_run64 := by decide +kernel

private def box27686_15_gram1181_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1181_run64.bind (run row27686Orientation.signs 32 0x968398739761762186b963b996b8b39898b661a5637587a3a6719671a65186217621984086b984a798b661a5807391439043873296718261a651a6218621762132a09840974086b984a743a7))).map Grid.toRows)
private def box27686_15_gram1181_run96 : Option (Grid 12) := box27686_15_gram1181_run96Rows.map Grid.ofRows
private theorem box27686_15_gram1181_run96_eq : (box27686_15_gram1181_run64.bind (run row27686Orientation.signs 32 0x968398739761762186b963b996b8b39898b661a5637587a3a6719671a65186217621984086b984a798b661a5807391439043873296718261a651a6218621762132a09840974086b984a743a7)) = box27686_15_gram1181_run96 := by decide +kernel

private def box27686_15_gram1181_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1181_run96.bind (run row27686Orientation.signs 6 0x968398739761762186b963b9))).map Grid.toRows)
private def box27686_15_gram1181_run128 : Option (Grid 12) := box27686_15_gram1181_run128Rows.map Grid.ofRows
private theorem box27686_15_gram1181_run128_eq : (box27686_15_gram1181_run96.bind (run row27686Orientation.signs 6 0x968398739761762186b963b9)) = box27686_15_gram1181_run128 := by decide +kernel

private theorem box27686_15_gram1181_run : box27686_15_gram1177_right.bind (run row27686Orientation.signs 134 0x968398739761762186b963b996b8b39898b661a5637587a3a6719671a65186217621984086b984a798b661a5807391439043873296718261a651a6218621762132a09840974086b984a743a732a761a5967580a38193a27382732173807395439143904387a19671a3414031a621762132a098409740954084a743a732a761a587a380a38193a27321738073765387a1a34154314031a62132a0984084a743a732a761a587a380a38193a2732173a653914390436352a341403132a0984084a743a732a787a380a38493a2735273904363729571a051a3415031403132a09840974084a743a732a7a273807376539143637254715371a341403143a732a7a67587a175a182a1a471a051a341) = box27686_15_gram1181_run128 :=
  run_from_eq row27686Orientation.signs 32 102 0x968398739761762186b963b996b8b39898b661a5637587a3a6719671a65186217621984086b984a798b661a5807391439043873296718261a651a6218621762132a09840974086b984a743a732a761a5967580a38193a27382732173807395439143904387a19671a3414031a621762132a098409740954084a743a732a761a587a380a38193a27321738073765387a1a34154314031a62132a0984084a743a732a761a587a380a38193a2732173a653914390436352a341403132a0984084a743a732a787a380a38493a2735273904363729571a051a3415031403132a09840974084a743a732a7a273807376539143637254715371a341403143a732a7a67587a175a182a1a471a051a341 box27686_15_gram1181_run0_eq (run_from_eq row27686Orientation.signs 32 70 0x968398739761762186b963b996b8b39898b661a5637587a3a6719671a65186217621984086b984a798b661a5807391439043873296718261a651a6218621762132a09840974086b984a743a732a761a5967580a38193a27382732173807395439143904387a19671a3414031a621762132a098409740954084a743a732a761a587a380a38193a27321738073765387a1a34154314031a62132a0984084a743a732a761a587a380a38193a2732173a653914390436352a341403132a0984084a743a732a787a380a38493a273 box27686_15_gram1181_run32_eq (run_from_eq row27686Orientation.signs 32 38 0x968398739761762186b963b996b8b39898b661a5637587a3a6719671a65186217621984086b984a798b661a5807391439043873296718261a651a6218621762132a09840974086b984a743a732a761a5967580a38193a27382732173807395439143904387a19671a3414031a621762132a098409740954084a743a732a761a587a380a38193a27321738073 box27686_15_gram1181_run64_eq (run_from_eq row27686Orientation.signs 32 6 0x968398739761762186b963b996b8b39898b661a5637587a3a6719671a65186217621984086b984a798b661a5807391439043873296718261a651a6218621762132a09840974086b984a743a7 box27686_15_gram1181_run96_eq (box27686_15_gram1181_run128_eq))))

def box27686_15_gram1181 : Tree 12 := .close 134 0x968398739761762186b963b996b8b39898b661a5637587a3a6719671a65186217621984086b984a798b661a5807391439043873296718261a651a6218621762132a09840974086b984a743a732a761a5967580a38193a27382732173807395439143904387a19671a3414031a621762132a098409740954084a743a732a761a587a380a38193a27321738073765387a1a34154314031a62132a0984084a743a732a761a587a380a38193a2732173a653914390436352a341403132a0984084a743a732a787a380a38493a2735273904363729571a051a3415031403132a09840974084a743a732a7a273807376539143637254715371a341403143a732a7a67587a175a182a1a471a051a341
private theorem box27686_15_gram1181_checked : box27686_15_gram1181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1177_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1181_run (by decide +kernel)

def box27686_15_gram1177 : Tree 12 := .split 6 0x32705073a471637143717031 1 10 (148913746987458) box27686_15_gram1178 box27686_15_gram1181
private theorem box27686_15_gram1177_checked : box27686_15_gram1177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1173_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1177_run box27686_15_gram1177_left_eq box27686_15_gram1177_right_eq box27686_15_gram1178_checked box27686_15_gram1181_checked

def box27686_15_gram1173 : Tree 12 := .split 4 0x4031923043a7a371 1 7 (-79518198899638) box27686_15_gram1174 box27686_15_gram1177
private theorem box27686_15_gram1173_checked : box27686_15_gram1173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1172_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1173_run box27686_15_gram1173_left_eq box27686_15_gram1173_right_eq box27686_15_gram1174_checked box27686_15_gram1177_checked

private def box27686_15_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1172_right.bind (run row27686Orientation.signs 3 0x507332717531))).map Grid.toRows)
private def box27686_15_gram1182_run0 : Option (Grid 12) := box27686_15_gram1182_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1182_run0_eq : (box27686_15_gram1172_right.bind (run row27686Orientation.signs 3 0x507332717531)) = box27686_15_gram1182_run0 := by decide +kernel

private theorem box27686_15_gram1182_run : box27686_15_gram1172_right.bind (run row27686Orientation.signs 3 0x507332717531) = box27686_15_gram1182_run0 :=
  box27686_15_gram1182_run0_eq

private def box27686_15_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1182_run0 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram1182_left : Option (Grid 12) := box27686_15_gram1182_leftRows.map Grid.ofRows
private theorem box27686_15_gram1182_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1182_run0 0 0 1 7 (-79518198899638) false = box27686_15_gram1182_left := by decide +kernel

private def box27686_15_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1182_run0 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram1182_right : Option (Grid 12) := box27686_15_gram1182_rightRows.map Grid.ofRows
private theorem box27686_15_gram1182_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1182_run0 0 0 1 7 (-79518198899638) true = box27686_15_gram1182_right := by decide +kernel

private def box27686_15_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1182_left.bind (run row27686Orientation.signs 4 0x753171a575a17531))).map Grid.toRows)
private def box27686_15_gram1183_run0 : Option (Grid 12) := box27686_15_gram1183_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1183_run0_eq : (box27686_15_gram1182_left.bind (run row27686Orientation.signs 4 0x753171a575a17531)) = box27686_15_gram1183_run0 := by decide +kernel

private theorem box27686_15_gram1183_run : box27686_15_gram1182_left.bind (run row27686Orientation.signs 4 0x753171a575a17531) = box27686_15_gram1183_run0 :=
  box27686_15_gram1183_run0_eq

def box27686_15_gram1183 : Tree 12 := .close 4 0x753171a575a17531
private theorem box27686_15_gram1183_checked : box27686_15_gram1183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1182_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1183_run (by decide +kernel)

private def box27686_15_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1182_right.bind (run row27686Orientation.signs 14 0x50313270537170515431503143a7807375a1a471a371637153717031))).map Grid.toRows)
private def box27686_15_gram1184_run0 : Option (Grid 12) := box27686_15_gram1184_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1184_run0_eq : (box27686_15_gram1182_right.bind (run row27686Orientation.signs 14 0x50313270537170515431503143a7807375a1a471a371637153717031)) = box27686_15_gram1184_run0 := by decide +kernel

private theorem box27686_15_gram1184_run : box27686_15_gram1182_right.bind (run row27686Orientation.signs 14 0x50313270537170515431503143a7807375a1a471a371637153717031) = box27686_15_gram1184_run0 :=
  box27686_15_gram1184_run0_eq

private def box27686_15_gram1184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1184_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram1184_left : Option (Grid 12) := box27686_15_gram1184_leftRows.map Grid.ofRows
private theorem box27686_15_gram1184_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1184_run0 0 0 1 10 (148913746987458) false = box27686_15_gram1184_left := by decide +kernel

private def box27686_15_gram1184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1184_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram1184_right : Option (Grid 12) := box27686_15_gram1184_rightRows.map Grid.ofRows
private theorem box27686_15_gram1184_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1184_run0 0 0 1 10 (148913746987458) true = box27686_15_gram1184_right := by decide +kernel

private def box27686_15_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1184_left.bind (run row27686Orientation.signs 24 0x63727653637298a084a0a94084935273807343a732a787a3a351a0513270537170514031984084a7a67587a375a1a471))).map Grid.toRows)
private def box27686_15_gram1185_run0 : Option (Grid 12) := box27686_15_gram1185_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1185_run0_eq : (box27686_15_gram1184_left.bind (run row27686Orientation.signs 24 0x63727653637298a084a0a94084935273807343a732a787a3a351a0513270537170514031984084a7a67587a375a1a471)) = box27686_15_gram1185_run0 := by decide +kernel

private theorem box27686_15_gram1185_run : box27686_15_gram1184_left.bind (run row27686Orientation.signs 24 0x63727653637298a084a0a94084935273807343a732a787a3a351a0513270537170514031984084a7a67587a375a1a471) = box27686_15_gram1185_run0 :=
  box27686_15_gram1185_run0_eq

private def box27686_15_gram1185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1185_run0 0 0 3 7 (81250885017276) false).map Grid.toRows)
private def box27686_15_gram1185_left : Option (Grid 12) := box27686_15_gram1185_leftRows.map Grid.ofRows
private theorem box27686_15_gram1185_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1185_run0 0 0 3 7 (81250885017276) false = box27686_15_gram1185_left := by decide +kernel

private def box27686_15_gram1185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1185_run0 0 0 3 7 (81250885017276) true).map Grid.toRows)
private def box27686_15_gram1185_right : Option (Grid 12) := box27686_15_gram1185_rightRows.map Grid.ofRows
private theorem box27686_15_gram1185_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1185_run0 0 0 3 7 (81250885017276) true = box27686_15_gram1185_right := by decide +kernel

private def box27686_15_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1185_left.bind (run row27686Orientation.signs 32 0x98b696759783984387a195718621762184a082a0974086b982a761a596a3819397839873a27321738073a65376539143635287a1a0518741503140313270a940974043a732a787a384938193a9835273984391439043a371437170313270))).map Grid.toRows)
private def box27686_15_gram1186_run0 : Option (Grid 12) := box27686_15_gram1186_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1186_run0_eq : (box27686_15_gram1185_left.bind (run row27686Orientation.signs 32 0x98b696759783984387a195718621762184a082a0974086b982a761a596a3819397839873a27321738073a65376539143635287a1a0518741503140313270a940974043a732a787a384938193a9835273984391439043a371437170313270)) = box27686_15_gram1186_run0 := by decide +kernel

private def box27686_15_gram1186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1186_run0.bind (run row27686Orientation.signs 15 0x98b696759783984387a195718621762184a082a0974086b982a761a596a3))).map Grid.toRows)
private def box27686_15_gram1186_run32 : Option (Grid 12) := box27686_15_gram1186_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1186_run32_eq : (box27686_15_gram1186_run0.bind (run row27686Orientation.signs 15 0x98b696759783984387a195718621762184a082a0974086b982a761a596a3)) = box27686_15_gram1186_run32 := by decide +kernel

private theorem box27686_15_gram1186_run : box27686_15_gram1185_left.bind (run row27686Orientation.signs 47 0x98b696759783984387a195718621762184a082a0974086b982a761a596a3819397839873a27321738073a65376539143635287a1a0518741503140313270a940974043a732a787a384938193a9835273984391439043a371437170313270) = box27686_15_gram1186_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b696759783984387a195718621762184a082a0974086b982a761a596a3819397839873a27321738073a65376539143635287a1a0518741503140313270a940974043a732a787a384938193a9835273984391439043a371437170313270 box27686_15_gram1186_run0_eq (box27686_15_gram1186_run32_eq)

def box27686_15_gram1186 : Tree 12 := .close 47 0x98b696759783984387a195718621762184a082a0974086b982a761a596a3819397839873a27321738073a65376539143635287a1a0518741503140313270a940974043a732a787a384938193a9835273984391439043a371437170313270
private theorem box27686_15_gram1186_checked : box27686_15_gram1186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1185_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1186_run (by decide +kernel)

private def box27686_15_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1185_right.bind (run row27686Orientation.signs 32 0x862182a0213086b996b882a732a796756175819380739843954391439571a351874154318621762184a082a03270974043a761a5a37587a384938193a2732173a0738073a6537653914363525471a371537143713271753170313270))).map Grid.toRows)
private def box27686_15_gram1187_run0 : Option (Grid 12) := box27686_15_gram1187_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1187_run0_eq : (box27686_15_gram1185_right.bind (run row27686Orientation.signs 32 0x862182a0213086b996b882a732a796756175819380739843954391439571a351874154318621762184a082a03270974043a761a5a37587a384938193a2732173a0738073a6537653914363525471a371537143713271753170313270)) = box27686_15_gram1187_run0 := by decide +kernel

private def box27686_15_gram1187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1187_run0.bind (run row27686Orientation.signs 14 0x862182a0213086b996b882a732a79675617581938073984395439143))).map Grid.toRows)
private def box27686_15_gram1187_run32 : Option (Grid 12) := box27686_15_gram1187_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1187_run32_eq : (box27686_15_gram1187_run0.bind (run row27686Orientation.signs 14 0x862182a0213086b996b882a732a79675617581938073984395439143)) = box27686_15_gram1187_run32 := by decide +kernel

private theorem box27686_15_gram1187_run : box27686_15_gram1185_right.bind (run row27686Orientation.signs 46 0x862182a0213086b996b882a732a796756175819380739843954391439571a351874154318621762184a082a03270974043a761a5a37587a384938193a2732173a0738073a6537653914363525471a371537143713271753170313270) = box27686_15_gram1187_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862182a0213086b996b882a732a796756175819380739843954391439571a351874154318621762184a082a03270974043a761a5a37587a384938193a2732173a0738073a6537653914363525471a371537143713271753170313270 box27686_15_gram1187_run0_eq (box27686_15_gram1187_run32_eq)

def box27686_15_gram1187 : Tree 12 := .close 46 0x862182a0213086b996b882a732a796756175819380739843954391439571a351874154318621762184a082a03270974043a761a5a37587a384938193a2732173a0738073a6537653914363525471a371537143713271753170313270
private theorem box27686_15_gram1187_checked : box27686_15_gram1187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1185_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1187_run (by decide +kernel)

def box27686_15_gram1185 : Tree 12 := .split 24 0x63727653637298a084a0a94084935273807343a732a787a3a351a0513270537170514031984084a7a67587a375a1a471 3 7 (81250885017276) box27686_15_gram1186 box27686_15_gram1187
private theorem box27686_15_gram1185_checked : box27686_15_gram1185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1184_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1185_run box27686_15_gram1185_left_eq box27686_15_gram1185_right_eq box27686_15_gram1186_checked box27686_15_gram1187_checked

private def box27686_15_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1184_right.bind (run row27686Orientation.signs 32 0x98b696718621762198409740213086b984a798b661a5967587a390a381938273807395439143a372a67140318621762132a0a940984097409540213084a743a732a761a587a390a38193a2738273a65391439571a351a05150314031a62163213270a94098409740213084a743a761a58493a2739143637254715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a27375a1a471a451a351a051))).map Grid.toRows)
private def box27686_15_gram1188_run0 : Option (Grid 12) := box27686_15_gram1188_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1188_run0_eq : (box27686_15_gram1184_right.bind (run row27686Orientation.signs 32 0x98b696718621762198409740213086b984a798b661a5967587a390a381938273807395439143a372a67140318621762132a0a940984097409540213084a743a732a761a587a390a38193a2738273a65391439571a351a05150314031a62163213270a94098409740213084a743a761a58493a2739143637254715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a27375a1a471a451a351a051)) = box27686_15_gram1188_run0 := by decide +kernel

private def box27686_15_gram1188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1188_run0.bind (run row27686Orientation.signs 32 0x98b696718621762198409740213086b984a798b661a5967587a390a381938273807395439143a372a67140318621762132a0a940984097409540213084a743a732a761a587a390a38193a2738273a65391439571a351a05150314031a62163213270a940))).map Grid.toRows)
private def box27686_15_gram1188_run32 : Option (Grid 12) := box27686_15_gram1188_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1188_run32_eq : (box27686_15_gram1188_run0.bind (run row27686Orientation.signs 32 0x98b696718621762198409740213086b984a798b661a5967587a390a381938273807395439143a372a67140318621762132a0a940984097409540213084a743a732a761a587a390a38193a2738273a65391439571a351a05150314031a62163213270a940)) = box27686_15_gram1188_run32 := by decide +kernel

private def box27686_15_gram1188_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1188_run32.bind (run row27686Orientation.signs 18 0x98b696718621762198409740213086b984a798b661a5967587a390a38193827380739543))).map Grid.toRows)
private def box27686_15_gram1188_run64 : Option (Grid 12) := box27686_15_gram1188_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1188_run64_eq : (box27686_15_gram1188_run32.bind (run row27686Orientation.signs 18 0x98b696718621762198409740213086b984a798b661a5967587a390a38193827380739543)) = box27686_15_gram1188_run64 := by decide +kernel

private theorem box27686_15_gram1188_run : box27686_15_gram1184_right.bind (run row27686Orientation.signs 82 0x98b696718621762198409740213086b984a798b661a5967587a390a381938273807395439143a372a67140318621762132a0a940984097409540213084a743a732a761a587a390a38193a2738273a65391439571a351a05150314031a62163213270a94098409740213084a743a761a58493a2739143637254715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a27375a1a471a451a351a051) = box27686_15_gram1188_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x98b696718621762198409740213086b984a798b661a5967587a390a381938273807395439143a372a67140318621762132a0a940984097409540213084a743a732a761a587a390a38193a2738273a65391439571a351a05150314031a62163213270a94098409740213084a743a761a58493a2739143637254715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a27375a1a471a451a351a051 box27686_15_gram1188_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x98b696718621762198409740213086b984a798b661a5967587a390a381938273807395439143a372a67140318621762132a0a940984097409540213084a743a732a761a587a390a38193a2738273a65391439571a351a05150314031a62163213270a940 box27686_15_gram1188_run32_eq (box27686_15_gram1188_run64_eq))

def box27686_15_gram1188 : Tree 12 := .close 82 0x98b696718621762198409740213086b984a798b661a5967587a390a381938273807395439143a372a67140318621762132a0a940984097409540213084a743a732a761a587a390a38193a2738273a65391439571a351a05150314031a62163213270a94098409740213084a743a761a58493a2739143637254715371a451705154314031a62132a09840213084a743a732a761a5a67587a3a27375a1a471a451a351a051
private theorem box27686_15_gram1188_checked : box27686_15_gram1188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1184_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1188_run (by decide +kernel)

def box27686_15_gram1184 : Tree 12 := .split 14 0x50313270537170515431503143a7807375a1a471a371637153717031 1 10 (148913746987458) box27686_15_gram1185 box27686_15_gram1188
private theorem box27686_15_gram1184_checked : box27686_15_gram1184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1182_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1184_run box27686_15_gram1184_left_eq box27686_15_gram1184_right_eq box27686_15_gram1185_checked box27686_15_gram1188_checked

def box27686_15_gram1182 : Tree 12 := .split 3 0x507332717531 1 7 (-79518198899638) box27686_15_gram1183 box27686_15_gram1184
private theorem box27686_15_gram1182_checked : box27686_15_gram1182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1172_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1182_run box27686_15_gram1182_left_eq box27686_15_gram1182_right_eq box27686_15_gram1183_checked box27686_15_gram1184_checked

def box27686_15_gram1172 : Tree 12 := .split 2 0x75a1a471 3 7 (75275052380290) box27686_15_gram1173 box27686_15_gram1182
theorem box27686_15_gram1172_checked : box27686_15_gram1172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1162_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1172_run box27686_15_gram1172_left_eq box27686_15_gram1172_right_eq box27686_15_gram1173_checked box27686_15_gram1182_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
