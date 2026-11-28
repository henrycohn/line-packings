module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1249_left.bind (run row27686Orientation.signs 4 0x84a787a3a471a371))).map Grid.toRows)
private def box27686_22_gram1250_run0 : Option (Grid 12) := box27686_22_gram1250_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1250_run0_eq : (box27686_22_gram1249_left.bind (run row27686Orientation.signs 4 0x84a787a3a471a371)) = box27686_22_gram1250_run0 := by decide +kernel

private theorem box27686_22_gram1250_run : box27686_22_gram1249_left.bind (run row27686Orientation.signs 4 0x84a787a3a471a371) = box27686_22_gram1250_run0 :=
  box27686_22_gram1250_run0_eq

private def box27686_22_gram1250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1250_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram1250_left : Option (Grid 12) := box27686_22_gram1250_leftRows.map Grid.ofRows
private theorem box27686_22_gram1250_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1250_run0 0 0 1 10 (105357406632722) false = box27686_22_gram1250_left := by decide +kernel

private def box27686_22_gram1250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1250_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram1250_right : Option (Grid 12) := box27686_22_gram1250_rightRows.map Grid.ofRows
private theorem box27686_22_gram1250_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1250_run0 0 0 1 10 (105357406632722) true = box27686_22_gram1250_right := by decide +kernel

private def box27686_22_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1250_left.bind (run row27686Orientation.signs 8 0x84a0403143a7a073807387a175a1a471))).map Grid.toRows)
private def box27686_22_gram1251_run0 : Option (Grid 12) := box27686_22_gram1251_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1251_run0_eq : (box27686_22_gram1250_left.bind (run row27686Orientation.signs 8 0x84a0403143a7a073807387a175a1a471)) = box27686_22_gram1251_run0 := by decide +kernel

private theorem box27686_22_gram1251_run : box27686_22_gram1250_left.bind (run row27686Orientation.signs 8 0x84a0403143a7a073807387a175a1a471) = box27686_22_gram1251_run0 :=
  box27686_22_gram1251_run0_eq

private def box27686_22_gram1251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1251_run0 0 0 3 7 (95453350801911) false).map Grid.toRows)
private def box27686_22_gram1251_left : Option (Grid 12) := box27686_22_gram1251_leftRows.map Grid.ofRows
private theorem box27686_22_gram1251_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1251_run0 0 0 3 7 (95453350801911) false = box27686_22_gram1251_left := by decide +kernel

private def box27686_22_gram1251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1251_run0 0 0 3 7 (95453350801911) true).map Grid.toRows)
private def box27686_22_gram1251_right : Option (Grid 12) := box27686_22_gram1251_rightRows.map Grid.ofRows
private theorem box27686_22_gram1251_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1251_run0 0 0 3 7 (95453350801911) true = box27686_22_gram1251_right := by decide +kernel

private def box27686_22_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1251_left.bind (run row27686Orientation.signs 32 0x819391749783637287a18193917497837653637287a181939174978387a181939174978387a181939174978387a198408193914340313270984043a78073a37143717031))).map Grid.toRows)
private def box27686_22_gram1252_run0 : Option (Grid 12) := box27686_22_gram1252_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1252_run0_eq : (box27686_22_gram1251_left.bind (run row27686Orientation.signs 32 0x819391749783637287a18193917497837653637287a181939174978387a181939174978387a181939174978387a198408193914340313270984043a78073a37143717031)) = box27686_22_gram1252_run0 := by decide +kernel

private def box27686_22_gram1252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1252_run0.bind (run row27686Orientation.signs 2 0x81939174))).map Grid.toRows)
private def box27686_22_gram1252_run32 : Option (Grid 12) := box27686_22_gram1252_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1252_run32_eq : (box27686_22_gram1252_run0.bind (run row27686Orientation.signs 2 0x81939174)) = box27686_22_gram1252_run32 := by decide +kernel

private theorem box27686_22_gram1252_run : box27686_22_gram1251_left.bind (run row27686Orientation.signs 34 0x819391749783637287a18193917497837653637287a181939174978387a181939174978387a181939174978387a198408193914340313270984043a78073a37143717031) = box27686_22_gram1252_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x819391749783637287a18193917497837653637287a181939174978387a181939174978387a181939174978387a198408193914340313270984043a78073a37143717031 box27686_22_gram1252_run0_eq (box27686_22_gram1252_run32_eq)

private def box27686_22_gram1252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1252_run32 0 0 1 7 (-42609135311018) false).map Grid.toRows)
private def box27686_22_gram1252_left : Option (Grid 12) := box27686_22_gram1252_leftRows.map Grid.ofRows
private theorem box27686_22_gram1252_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1252_run32 0 0 1 7 (-42609135311018) false = box27686_22_gram1252_left := by decide +kernel

private def box27686_22_gram1252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1252_run32 0 0 1 7 (-42609135311018) true).map Grid.toRows)
private def box27686_22_gram1252_right : Option (Grid 12) := box27686_22_gram1252_rightRows.map Grid.ofRows
private theorem box27686_22_gram1252_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1252_run32 0 0 1 7 (-42609135311018) true = box27686_22_gram1252_right := by decide +kernel

private def box27686_22_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1252_left.bind (run row27686Orientation.signs 32 0x7621768086b960a996b896a561a5a6858673857321738073a653984376929672635287a195718571537195419731903184a092a03270a94091748193a9839783a27352738173a073807391439043a072607287a175a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_22_gram1253_run0 : Option (Grid 12) := box27686_22_gram1253_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1253_run0_eq : (box27686_22_gram1252_left.bind (run row27686Orientation.signs 32 0x7621768086b960a996b896a561a5a6858673857321738073a653984376929672635287a195718571537195419731903184a092a03270a94091748193a9839783a27352738173a073807391439043a072607287a175a1a4715471a3716371537143717031)) = box27686_22_gram1253_run0 := by decide +kernel

private def box27686_22_gram1253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1253_run0.bind (run row27686Orientation.signs 18 0x7621768086b960a996b896a561a5a6858673857321738073a653984376929672635287a1))).map Grid.toRows)
private def box27686_22_gram1253_run32 : Option (Grid 12) := box27686_22_gram1253_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1253_run32_eq : (box27686_22_gram1253_run0.bind (run row27686Orientation.signs 18 0x7621768086b960a996b896a561a5a6858673857321738073a653984376929672635287a1)) = box27686_22_gram1253_run32 := by decide +kernel

private theorem box27686_22_gram1253_run : box27686_22_gram1252_left.bind (run row27686Orientation.signs 50 0x7621768086b960a996b896a561a5a6858673857321738073a653984376929672635287a195718571537195419731903184a092a03270a94091748193a9839783a27352738173a073807391439043a072607287a175a1a4715471a3716371537143717031) = box27686_22_gram1253_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x7621768086b960a996b896a561a5a6858673857321738073a653984376929672635287a195718571537195419731903184a092a03270a94091748193a9839783a27352738173a073807391439043a072607287a175a1a4715471a3716371537143717031 box27686_22_gram1253_run0_eq (box27686_22_gram1253_run32_eq)

def box27686_22_gram1253 : Tree 12 := .close 50 0x7621768086b960a996b896a561a5a6858673857321738073a653984376929672635287a195718571537195419731903184a092a03270a94091748193a9839783a27352738173a073807391439043a072607287a175a1a4715471a3716371537143717031
private theorem box27686_22_gram1253_checked : box27686_22_gram1253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1252_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1253_run (by decide +kernel)

private def box27686_22_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1252_right.bind (run row27686Orientation.signs 32 0x80538562867182618621762186b996b896a586a561a582732173a6539843635287a185715371954184a03270a9408193a9835273a07380739143a07275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_22_gram1254_run0 : Option (Grid 12) := box27686_22_gram1254_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1254_run0_eq : (box27686_22_gram1252_right.bind (run row27686Orientation.signs 32 0x80538562867182618621762186b996b896a586a561a582732173a6539843635287a185715371954184a03270a9408193a9835273a07380739143a07275a1a4715471a371537143717031)) = box27686_22_gram1254_run0 := by decide +kernel

private def box27686_22_gram1254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1254_run0.bind (run row27686Orientation.signs 5 0x80538562867182618621))).map Grid.toRows)
private def box27686_22_gram1254_run32 : Option (Grid 12) := box27686_22_gram1254_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1254_run32_eq : (box27686_22_gram1254_run0.bind (run row27686Orientation.signs 5 0x80538562867182618621)) = box27686_22_gram1254_run32 := by decide +kernel

private theorem box27686_22_gram1254_run : box27686_22_gram1252_right.bind (run row27686Orientation.signs 37 0x80538562867182618621762186b996b896a586a561a582732173a6539843635287a185715371954184a03270a9408193a9835273a07380739143a07275a1a4715471a371537143717031) = box27686_22_gram1254_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x80538562867182618621762186b996b896a586a561a582732173a6539843635287a185715371954184a03270a9408193a9835273a07380739143a07275a1a4715471a371537143717031 box27686_22_gram1254_run0_eq (box27686_22_gram1254_run32_eq)

def box27686_22_gram1254 : Tree 12 := .close 37 0x80538562867182618621762186b996b896a586a561a582732173a6539843635287a185715371954184a03270a9408193a9835273a07380739143a07275a1a4715471a371537143717031
private theorem box27686_22_gram1254_checked : box27686_22_gram1254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1252_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1254_run (by decide +kernel)

def box27686_22_gram1252 : Tree 12 := .split 34 0x819391749783637287a18193917497837653637287a181939174978387a181939174978387a181939174978387a198408193914340313270984043a78073a37143717031 1 7 (-42609135311018) box27686_22_gram1253 box27686_22_gram1254
private theorem box27686_22_gram1252_checked : box27686_22_gram1252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1251_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1252_run box27686_22_gram1252_left_eq box27686_22_gram1252_right_eq box27686_22_gram1253_checked box27686_22_gram1254_checked

private def box27686_22_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1251_right.bind (run row27686Orientation.signs 22 0x76536372b083765364726372b3989840a27321737653403184a084903270a07380736372a072537143717031))).map Grid.toRows)
private def box27686_22_gram1255_run0 : Option (Grid 12) := box27686_22_gram1255_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1255_run0_eq : (box27686_22_gram1251_right.bind (run row27686Orientation.signs 22 0x76536372b083765364726372b3989840a27321737653403184a084903270a07380736372a072537143717031)) = box27686_22_gram1255_run0 := by decide +kernel

private theorem box27686_22_gram1255_run : box27686_22_gram1251_right.bind (run row27686Orientation.signs 22 0x76536372b083765364726372b3989840a27321737653403184a084903270a07380736372a072537143717031) = box27686_22_gram1255_run0 :=
  box27686_22_gram1255_run0_eq

private def box27686_22_gram1255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1255_run0 0 0 1 7 (-42609135311018) false).map Grid.toRows)
private def box27686_22_gram1255_left : Option (Grid 12) := box27686_22_gram1255_leftRows.map Grid.ofRows
private theorem box27686_22_gram1255_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1255_run0 0 0 1 7 (-42609135311018) false = box27686_22_gram1255_left := by decide +kernel

private def box27686_22_gram1255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1255_run0 0 0 1 7 (-42609135311018) true).map Grid.toRows)
private def box27686_22_gram1255_right : Option (Grid 12) := box27686_22_gram1255_rightRows.map Grid.ofRows
private theorem box27686_22_gram1255_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1255_run0 0 0 1 7 (-42609135311018) true = box27686_22_gram1255_right := by decide +kernel

private def box27686_22_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1255_left.bind (run row27686Orientation.signs 32 0xb176b79561759783b7539843b792b562b162b28195718741762184a092a082a0b398b198b297b19761a591749783b183918382735273817321738073a6539843b792635287a1b781a27184a092a032a021a0b18063703270a940b740b398b098b18487a384938193a983978352738173a073807376539843974391439043a072607287a175a1a4718471a37153714371a27132717031))).map Grid.toRows)
private def box27686_22_gram1256_run0 : Option (Grid 12) := box27686_22_gram1256_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1256_run0_eq : (box27686_22_gram1255_left.bind (run row27686Orientation.signs 32 0xb176b79561759783b7539843b792b562b162b28195718741762184a092a082a0b398b198b297b19761a591749783b183918382735273817321738073a6539843b792635287a1b781a27184a092a032a021a0b18063703270a940b740b398b098b18487a384938193a983978352738173a073807376539843974391439043a072607287a175a1a4718471a37153714371a27132717031)) = box27686_22_gram1256_run0 := by decide +kernel

private def box27686_22_gram1256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1256_run0.bind (run row27686Orientation.signs 32 0xb176b79561759783b7539843b792b562b162b28195718741762184a092a082a0b398b198b297b19761a591749783b183918382735273817321738073a6539843b792635287a1b781a27184a092a032a021a0b1806370))).map Grid.toRows)
private def box27686_22_gram1256_run32 : Option (Grid 12) := box27686_22_gram1256_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1256_run32_eq : (box27686_22_gram1256_run0.bind (run row27686Orientation.signs 32 0xb176b79561759783b7539843b792b562b162b28195718741762184a092a082a0b398b198b297b19761a591749783b183918382735273817321738073a6539843b792635287a1b781a27184a092a032a021a0b1806370)) = box27686_22_gram1256_run32 := by decide +kernel

private def box27686_22_gram1256_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1256_run32.bind (run row27686Orientation.signs 11 0xb176b79561759783b7539843b792b562b162b2819571))).map Grid.toRows)
private def box27686_22_gram1256_run64 : Option (Grid 12) := box27686_22_gram1256_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1256_run64_eq : (box27686_22_gram1256_run32.bind (run row27686Orientation.signs 11 0xb176b79561759783b7539843b792b562b162b2819571)) = box27686_22_gram1256_run64 := by decide +kernel

private theorem box27686_22_gram1256_run : box27686_22_gram1255_left.bind (run row27686Orientation.signs 75 0xb176b79561759783b7539843b792b562b162b28195718741762184a092a082a0b398b198b297b19761a591749783b183918382735273817321738073a6539843b792635287a1b781a27184a092a032a021a0b18063703270a940b740b398b098b18487a384938193a983978352738173a073807376539843974391439043a072607287a175a1a4718471a37153714371a27132717031) = box27686_22_gram1256_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0xb176b79561759783b7539843b792b562b162b28195718741762184a092a082a0b398b198b297b19761a591749783b183918382735273817321738073a6539843b792635287a1b781a27184a092a032a021a0b18063703270a940b740b398b098b18487a384938193a983978352738173a073807376539843974391439043a072607287a175a1a4718471a37153714371a27132717031 box27686_22_gram1256_run0_eq (run_from_eq row27686Orientation.signs 32 11 0xb176b79561759783b7539843b792b562b162b28195718741762184a092a082a0b398b198b297b19761a591749783b183918382735273817321738073a6539843b792635287a1b781a27184a092a032a021a0b1806370 box27686_22_gram1256_run32_eq (box27686_22_gram1256_run64_eq))

def box27686_22_gram1256 : Tree 12 := .close 75 0xb176b79561759783b7539843b792b562b162b28195718741762184a092a082a0b398b198b297b19761a591749783b183918382735273817321738073a6539843b792635287a1b781a27184a092a032a021a0b18063703270a940b740b398b098b18487a384938193a983978352738173a073807376539843974391439043a072607287a175a1a4718471a37153714371a27132717031
private theorem box27686_22_gram1256_checked : box27686_22_gram1256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1255_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1256_run (by decide +kernel)

private def box27686_22_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1255_right.bind (run row27686Orientation.signs 32 0x81b6b176867561758173b7928571762192a086b996b8b19761a59783b18385732173a65398439043b7929672635287a1b7815371a2719731403184a092a0b1a021a063703270a940b7408640b398b09887a38493b1938193a9835273a073807376536453984391436372a072607275a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_22_gram1257_run0 : Option (Grid 12) := box27686_22_gram1257_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1257_run0_eq : (box27686_22_gram1255_right.bind (run row27686Orientation.signs 32 0x81b6b176867561758173b7928571762192a086b996b8b19761a59783b18385732173a65398439043b7929672635287a1b7815371a2719731403184a092a0b1a021a063703270a940b7408640b398b09887a38493b1938193a9835273a073807376536453984391436372a072607275a1a4715471a371637153714371a2717031)) = box27686_22_gram1257_run0 := by decide +kernel

private def box27686_22_gram1257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1257_run0.bind (run row27686Orientation.signs 32 0x81b6b176867561758173b7928571762192a086b996b8b19761a59783b18385732173a65398439043b7929672635287a1b7815371a2719731403184a092a0b1a0))).map Grid.toRows)
private def box27686_22_gram1257_run32 : Option (Grid 12) := box27686_22_gram1257_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1257_run32_eq : (box27686_22_gram1257_run0.bind (run row27686Orientation.signs 32 0x81b6b176867561758173b7928571762192a086b996b8b19761a59783b18385732173a65398439043b7929672635287a1b7815371a2719731403184a092a0b1a0)) = box27686_22_gram1257_run32 := by decide +kernel

private theorem box27686_22_gram1257_run : box27686_22_gram1255_right.bind (run row27686Orientation.signs 64 0x81b6b176867561758173b7928571762192a086b996b8b19761a59783b18385732173a65398439043b7929672635287a1b7815371a2719731403184a092a0b1a021a063703270a940b7408640b398b09887a38493b1938193a9835273a073807376536453984391436372a072607275a1a4715471a371637153714371a2717031) = box27686_22_gram1257_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x81b6b176867561758173b7928571762192a086b996b8b19761a59783b18385732173a65398439043b7929672635287a1b7815371a2719731403184a092a0b1a021a063703270a940b7408640b398b09887a38493b1938193a9835273a073807376536453984391436372a072607275a1a4715471a371637153714371a2717031 box27686_22_gram1257_run0_eq (box27686_22_gram1257_run32_eq)

def box27686_22_gram1257 : Tree 12 := .close 64 0x81b6b176867561758173b7928571762192a086b996b8b19761a59783b18385732173a65398439043b7929672635287a1b7815371a2719731403184a092a0b1a021a063703270a940b7408640b398b09887a38493b1938193a9835273a073807376536453984391436372a072607275a1a4715471a371637153714371a2717031
private theorem box27686_22_gram1257_checked : box27686_22_gram1257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1255_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1257_run (by decide +kernel)

def box27686_22_gram1255 : Tree 12 := .split 22 0x76536372b083765364726372b3989840a27321737653403184a084903270a07380736372a072537143717031 1 7 (-42609135311018) box27686_22_gram1256 box27686_22_gram1257
private theorem box27686_22_gram1255_checked : box27686_22_gram1255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1251_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1255_run box27686_22_gram1255_left_eq box27686_22_gram1255_right_eq box27686_22_gram1256_checked box27686_22_gram1257_checked

def box27686_22_gram1251 : Tree 12 := .split 8 0x84a0403143a7a073807387a175a1a471 3 7 (95453350801911) box27686_22_gram1252 box27686_22_gram1255
private theorem box27686_22_gram1251_checked : box27686_22_gram1251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1250_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1251_run box27686_22_gram1251_left_eq box27686_22_gram1251_right_eq box27686_22_gram1252_checked box27686_22_gram1255_checked

private def box27686_22_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1250_right.bind (run row27686Orientation.signs 14 0x984084a08073a051705150315341403143a7507387a175a154a1a471))).map Grid.toRows)
private def box27686_22_gram1258_run0 : Option (Grid 12) := box27686_22_gram1258_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1258_run0_eq : (box27686_22_gram1250_right.bind (run row27686Orientation.signs 14 0x984084a08073a051705150315341403143a7507387a175a154a1a471)) = box27686_22_gram1258_run0 := by decide +kernel

private theorem box27686_22_gram1258_run : box27686_22_gram1250_right.bind (run row27686Orientation.signs 14 0x984084a08073a051705150315341403143a7507387a175a154a1a471) = box27686_22_gram1258_run0 :=
  box27686_22_gram1258_run0_eq

private def box27686_22_gram1258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1258_run0 0 0 3 7 (95453350801911) false).map Grid.toRows)
private def box27686_22_gram1258_left : Option (Grid 12) := box27686_22_gram1258_leftRows.map Grid.ofRows
private theorem box27686_22_gram1258_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1258_run0 0 0 3 7 (95453350801911) false = box27686_22_gram1258_left := by decide +kernel

private def box27686_22_gram1258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1258_run0 0 0 3 7 (95453350801911) true).map Grid.toRows)
private def box27686_22_gram1258_right : Option (Grid 12) := box27686_22_gram1258_rightRows.map Grid.ofRows
private theorem box27686_22_gram1258_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1258_run0 0 0 3 7 (95453350801911) true = box27686_22_gram1258_right := by decide +kernel

private def box27686_22_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1258_left.bind (run row27686Orientation.signs 14 0x6372765363727653637240313270819321739143a072537143717031))).map Grid.toRows)
private def box27686_22_gram1259_run0 : Option (Grid 12) := box27686_22_gram1259_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1259_run0_eq : (box27686_22_gram1258_left.bind (run row27686Orientation.signs 14 0x6372765363727653637240313270819321739143a072537143717031)) = box27686_22_gram1259_run0 := by decide +kernel

private theorem box27686_22_gram1259_run : box27686_22_gram1258_left.bind (run row27686Orientation.signs 14 0x6372765363727653637240313270819321739143a072537143717031) = box27686_22_gram1259_run0 :=
  box27686_22_gram1259_run0_eq

private def box27686_22_gram1259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1259_run0 0 0 1 10 (111061794934695) false).map Grid.toRows)
private def box27686_22_gram1259_left : Option (Grid 12) := box27686_22_gram1259_leftRows.map Grid.ofRows
private theorem box27686_22_gram1259_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1259_run0 0 0 1 10 (111061794934695) false = box27686_22_gram1259_left := by decide +kernel

private def box27686_22_gram1259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1259_run0 0 0 1 10 (111061794934695) true).map Grid.toRows)
private def box27686_22_gram1259_right : Option (Grid 12) := box27686_22_gram1259_rightRows.map Grid.ofRows
private theorem box27686_22_gram1259_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1259_run0 0 0 1 10 (111061794934695) true = box27686_22_gram1259_right := by decide +kernel

private def box27686_22_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1259_left.bind (run row27686Orientation.signs 32 0x8621618086b960a996b896758675617597838573827380739753607287a186217621a940984061a584938193a653765391436352957153719541403184a082a021a0984043a7a675a9839783a2735273a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram1260_run0 : Option (Grid 12) := box27686_22_gram1260_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1260_run0_eq : (box27686_22_gram1259_left.bind (run row27686Orientation.signs 32 0x8621618086b960a996b896758675617597838573827380739753607287a186217621a940984061a584938193a653765391436352957153719541403184a082a021a0984043a7a675a9839783a2735273a073807387a175a154a1a471a371)) = box27686_22_gram1260_run0 := by decide +kernel

private def box27686_22_gram1260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1260_run0.bind (run row27686Orientation.signs 15 0x8621618086b960a996b896758675617597838573827380739753607287a1))).map Grid.toRows)
private def box27686_22_gram1260_run32 : Option (Grid 12) := box27686_22_gram1260_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1260_run32_eq : (box27686_22_gram1260_run0.bind (run row27686Orientation.signs 15 0x8621618086b960a996b896758675617597838573827380739753607287a1)) = box27686_22_gram1260_run32 := by decide +kernel

private theorem box27686_22_gram1260_run : box27686_22_gram1259_left.bind (run row27686Orientation.signs 47 0x8621618086b960a996b896758675617597838573827380739753607287a186217621a940984061a584938193a653765391436352957153719541403184a082a021a0984043a7a675a9839783a2735273a073807387a175a154a1a471a371) = box27686_22_gram1260_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x8621618086b960a996b896758675617597838573827380739753607287a186217621a940984061a584938193a653765391436352957153719541403184a082a021a0984043a7a675a9839783a2735273a073807387a175a154a1a471a371 box27686_22_gram1260_run0_eq (box27686_22_gram1260_run32_eq)

def box27686_22_gram1260 : Tree 12 := .close 47 0x8621618086b960a996b896758675617597838573827380739753607287a186217621a940984061a584938193a653765391436352957153719541403184a082a021a0984043a7a675a9839783a2735273a073807387a175a154a1a471a371
private theorem box27686_22_gram1260_checked : box27686_22_gram1260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1259_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1260_run (by decide +kernel)

private def box27686_22_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1259_right.bind (run row27686Orientation.signs 29 0x826186b996b896758675617597838621762121a0984061a58573a2738273a653765363525371954184a05273a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram1261_run0 : Option (Grid 12) := box27686_22_gram1261_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1261_run0_eq : (box27686_22_gram1259_right.bind (run row27686Orientation.signs 29 0x826186b996b896758675617597838621762121a0984061a58573a2738273a653765363525371954184a05273a073807387a175a154a1a471a371)) = box27686_22_gram1261_run0 := by decide +kernel

private theorem box27686_22_gram1261_run : box27686_22_gram1259_right.bind (run row27686Orientation.signs 29 0x826186b996b896758675617597838621762121a0984061a58573a2738273a653765363525371954184a05273a073807387a175a154a1a471a371) = box27686_22_gram1261_run0 :=
  box27686_22_gram1261_run0_eq

def box27686_22_gram1261 : Tree 12 := .close 29 0x826186b996b896758675617597838621762121a0984061a58573a2738273a653765363525371954184a05273a073807387a175a154a1a471a371
private theorem box27686_22_gram1261_checked : box27686_22_gram1261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1259_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1261_run (by decide +kernel)

def box27686_22_gram1259 : Tree 12 := .split 14 0x6372765363727653637240313270819321739143a072537143717031 1 10 (111061794934695) box27686_22_gram1260 box27686_22_gram1261
private theorem box27686_22_gram1259_checked : box27686_22_gram1259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1258_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1259_run box27686_22_gram1259_left_eq box27686_22_gram1259_right_eq box27686_22_gram1260_checked box27686_22_gram1261_checked

private def box27686_22_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1258_right.bind (run row27686Orientation.signs 12 0x6372765391436372327032a72173a072a371537143717031))).map Grid.toRows)
private def box27686_22_gram1262_run0 : Option (Grid 12) := box27686_22_gram1262_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1262_run0_eq : (box27686_22_gram1258_right.bind (run row27686Orientation.signs 12 0x6372765391436372327032a72173a072a371537143717031)) = box27686_22_gram1262_run0 := by decide +kernel

private theorem box27686_22_gram1262_run : box27686_22_gram1258_right.bind (run row27686Orientation.signs 12 0x6372765391436372327032a72173a072a371537143717031) = box27686_22_gram1262_run0 :=
  box27686_22_gram1262_run0_eq

private def box27686_22_gram1262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1262_run0 0 0 1 10 (111061794934695) false).map Grid.toRows)
private def box27686_22_gram1262_left : Option (Grid 12) := box27686_22_gram1262_leftRows.map Grid.ofRows
private theorem box27686_22_gram1262_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1262_run0 0 0 1 10 (111061794934695) false = box27686_22_gram1262_left := by decide +kernel

private def box27686_22_gram1262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1262_run0 0 0 1 10 (111061794934695) true).map Grid.toRows)
private def box27686_22_gram1262_right : Option (Grid 12) := box27686_22_gram1262_rightRows.map Grid.ofRows
private theorem box27686_22_gram1262_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1262_run0 0 0 1 10 (111061794934695) true = box27686_22_gram1262_right := by decide +kernel

private def box27686_22_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1262_left.bind (run row27686Orientation.signs 32 0x8621618086b960a996b896758675617560728621762182a021a0a940984061a5a653765363529571a0519541503184a0849381939783857382735273807397539143637253719541403143a7a67587a3a273a073765375a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram1263_run0 : Option (Grid 12) := box27686_22_gram1263_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1263_run0_eq : (box27686_22_gram1262_left.bind (run row27686Orientation.signs 32 0x8621618086b960a996b896758675617560728621762182a021a0a940984061a5a653765363529571a0519541503184a0849381939783857382735273807397539143637253719541403143a7a67587a3a273a073765375a154a1a471a371)) = box27686_22_gram1263_run0 := by decide +kernel

private def box27686_22_gram1263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1263_run0.bind (run row27686Orientation.signs 15 0x8621618086b960a996b896758675617560728621762182a021a0a9409840))).map Grid.toRows)
private def box27686_22_gram1263_run32 : Option (Grid 12) := box27686_22_gram1263_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1263_run32_eq : (box27686_22_gram1263_run0.bind (run row27686Orientation.signs 15 0x8621618086b960a996b896758675617560728621762182a021a0a9409840)) = box27686_22_gram1263_run32 := by decide +kernel

private theorem box27686_22_gram1263_run : box27686_22_gram1262_left.bind (run row27686Orientation.signs 47 0x8621618086b960a996b896758675617560728621762182a021a0a940984061a5a653765363529571a0519541503184a0849381939783857382735273807397539143637253719541403143a7a67587a3a273a073765375a154a1a471a371) = box27686_22_gram1263_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x8621618086b960a996b896758675617560728621762182a021a0a940984061a5a653765363529571a0519541503184a0849381939783857382735273807397539143637253719541403143a7a67587a3a273a073765375a154a1a471a371 box27686_22_gram1263_run0_eq (box27686_22_gram1263_run32_eq)

def box27686_22_gram1263 : Tree 12 := .close 47 0x8621618086b960a996b896758675617560728621762182a021a0a940984061a5a653765363529571a0519541503184a0849381939783857382735273807397539143637253719541403143a7a67587a3a273a073765375a154a1a471a371
private theorem box27686_22_gram1263_checked : box27686_22_gram1263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1262_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1263_run (by decide +kernel)

private def box27686_22_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1262_right.bind (run row27686Orientation.signs 32 0x862186b996b89675867561758621762182a0984061a5a6536352954184a084938193978385738273527380737653914353714031213043a732a787a3a07375a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram1264_run0 : Option (Grid 12) := box27686_22_gram1264_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1264_run0_eq : (box27686_22_gram1262_right.bind (run row27686Orientation.signs 32 0x862186b996b89675867561758621762182a0984061a5a6536352954184a084938193978385738273527380737653914353714031213043a732a787a3a07375a154a1a471a371)) = box27686_22_gram1264_run0 := by decide +kernel

private def box27686_22_gram1264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1264_run0.bind (run row27686Orientation.signs 3 0x862186b996b8))).map Grid.toRows)
private def box27686_22_gram1264_run32 : Option (Grid 12) := box27686_22_gram1264_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1264_run32_eq : (box27686_22_gram1264_run0.bind (run row27686Orientation.signs 3 0x862186b996b8)) = box27686_22_gram1264_run32 := by decide +kernel

private theorem box27686_22_gram1264_run : box27686_22_gram1262_right.bind (run row27686Orientation.signs 35 0x862186b996b89675867561758621762182a0984061a5a6536352954184a084938193978385738273527380737653914353714031213043a732a787a3a07375a154a1a471a371) = box27686_22_gram1264_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x862186b996b89675867561758621762182a0984061a5a6536352954184a084938193978385738273527380737653914353714031213043a732a787a3a07375a154a1a471a371 box27686_22_gram1264_run0_eq (box27686_22_gram1264_run32_eq)

def box27686_22_gram1264 : Tree 12 := .close 35 0x862186b996b89675867561758621762182a0984061a5a6536352954184a084938193978385738273527380737653914353714031213043a732a787a3a07375a154a1a471a371
private theorem box27686_22_gram1264_checked : box27686_22_gram1264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1262_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1264_run (by decide +kernel)

def box27686_22_gram1262 : Tree 12 := .split 12 0x6372765391436372327032a72173a072a371537143717031 1 10 (111061794934695) box27686_22_gram1263 box27686_22_gram1264
private theorem box27686_22_gram1262_checked : box27686_22_gram1262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1258_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1262_run box27686_22_gram1262_left_eq box27686_22_gram1262_right_eq box27686_22_gram1263_checked box27686_22_gram1264_checked

def box27686_22_gram1258 : Tree 12 := .split 14 0x984084a08073a051705150315341403143a7507387a175a154a1a471 3 7 (95453350801911) box27686_22_gram1259 box27686_22_gram1262
private theorem box27686_22_gram1258_checked : box27686_22_gram1258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1250_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1258_run box27686_22_gram1258_left_eq box27686_22_gram1258_right_eq box27686_22_gram1259_checked box27686_22_gram1262_checked

def box27686_22_gram1250 : Tree 12 := .split 4 0x84a787a3a471a371 1 10 (105357406632722) box27686_22_gram1251 box27686_22_gram1258
theorem box27686_22_gram1250_checked : box27686_22_gram1250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1249_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1250_run box27686_22_gram1250_left_eq box27686_22_gram1250_right_eq box27686_22_gram1251_checked box27686_22_gram1258_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
