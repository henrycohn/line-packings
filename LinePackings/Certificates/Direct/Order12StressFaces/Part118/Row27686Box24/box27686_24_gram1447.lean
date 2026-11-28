module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1446_left.bind (run row27686Orientation.signs 3 0x87a3a273a371))).map Grid.toRows)
private def box27686_24_gram1447_run0 : Option (Grid 12) := box27686_24_gram1447_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1447_run0_eq : (box27686_24_gram1446_left.bind (run row27686Orientation.signs 3 0x87a3a273a371)) = box27686_24_gram1447_run0 := by decide +kernel

private theorem box27686_24_gram1447_run : box27686_24_gram1446_left.bind (run row27686Orientation.signs 3 0x87a3a273a371) = box27686_24_gram1447_run0 :=
  box27686_24_gram1447_run0_eq

private def box27686_24_gram1447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1447_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram1447_left : Option (Grid 12) := box27686_24_gram1447_leftRows.map Grid.ofRows
private theorem box27686_24_gram1447_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1447_run0 0 0 1 10 (106133392324145) false = box27686_24_gram1447_left := by decide +kernel

private def box27686_24_gram1447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1447_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram1447_right : Option (Grid 12) := box27686_24_gram1447_rightRows.map Grid.ofRows
private theorem box27686_24_gram1447_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1447_run0 0 0 1 10 (106133392324145) true = box27686_24_gram1447_right := by decide +kernel

private def box27686_24_gram1448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1447_left.bind (run row27686Orientation.signs 7 0x4031983043a7807387a175a1a471))).map Grid.toRows)
private def box27686_24_gram1448_run0 : Option (Grid 12) := box27686_24_gram1448_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1448_run0_eq : (box27686_24_gram1447_left.bind (run row27686Orientation.signs 7 0x4031983043a7807387a175a1a471)) = box27686_24_gram1448_run0 := by decide +kernel

private theorem box27686_24_gram1448_run : box27686_24_gram1447_left.bind (run row27686Orientation.signs 7 0x4031983043a7807387a175a1a471) = box27686_24_gram1448_run0 :=
  box27686_24_gram1448_run0_eq

private def box27686_24_gram1448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1448_run0 0 0 3 7 (107923603365868) false).map Grid.toRows)
private def box27686_24_gram1448_left : Option (Grid 12) := box27686_24_gram1448_leftRows.map Grid.ofRows
private theorem box27686_24_gram1448_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1448_run0 0 0 3 7 (107923603365868) false = box27686_24_gram1448_left := by decide +kernel

private def box27686_24_gram1448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1448_run0 0 0 3 7 (107923603365868) true).map Grid.toRows)
private def box27686_24_gram1448_right : Option (Grid 12) := box27686_24_gram1448_rightRows.map Grid.ofRows
private theorem box27686_24_gram1448_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1448_run0 0 0 3 7 (107923603365868) true = box27686_24_gram1448_right := by decide +kernel

private def box27686_24_gram1449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1448_left.bind (run row27686Orientation.signs 24 0x76536372b398b08321a09840b398765398436372a271403184a021a0327084932173a0738073a072a371537143717031))).map Grid.toRows)
private def box27686_24_gram1449_run0 : Option (Grid 12) := box27686_24_gram1449_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1449_run0_eq : (box27686_24_gram1448_left.bind (run row27686Orientation.signs 24 0x76536372b398b08321a09840b398765398436372a271403184a021a0327084932173a0738073a072a371537143717031)) = box27686_24_gram1449_run0 := by decide +kernel

private theorem box27686_24_gram1449_run : box27686_24_gram1448_left.bind (run row27686Orientation.signs 24 0x76536372b398b08321a09840b398765398436372a271403184a021a0327084932173a0738073a072a371537143717031) = box27686_24_gram1449_run0 :=
  box27686_24_gram1449_run0_eq

private def box27686_24_gram1449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1449_run0 0 0 1 7 (-43633568092963) false).map Grid.toRows)
private def box27686_24_gram1449_left : Option (Grid 12) := box27686_24_gram1449_leftRows.map Grid.ofRows
private theorem box27686_24_gram1449_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1449_run0 0 0 1 7 (-43633568092963) false = box27686_24_gram1449_left := by decide +kernel

private def box27686_24_gram1449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1449_run0 0 0 1 7 (-43633568092963) true).map Grid.toRows)
private def box27686_24_gram1449_right : Option (Grid 12) := box27686_24_gram1449_rightRows.map Grid.ofRows
private theorem box27686_24_gram1449_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1449_run0 0 0 1 7 (-43633568092963) true = box27686_24_gram1449_right := by decide +kernel

private def box27686_24_gram1450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1449_left.bind (run row27686Orientation.signs 32 0x21b66175b265b562b2815271762182a021a0b198b597b19761a591749783b183827352738173a6539843b792635287a152a1b78195715371a271527195419731873184a092a021a0b18063703270a940b740b398b09887a3b1938193a98397838173a073807376539843914390436372a072607287a175a1a4715471a37153714371a27132717031))).map Grid.toRows)
private def box27686_24_gram1450_run0 : Option (Grid 12) := box27686_24_gram1450_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1450_run0_eq : (box27686_24_gram1449_left.bind (run row27686Orientation.signs 32 0x21b66175b265b562b2815271762182a021a0b198b597b19761a591749783b183827352738173a6539843b792635287a152a1b78195715371a271527195419731873184a092a021a0b18063703270a940b740b398b09887a3b1938193a98397838173a073807376539843914390436372a072607287a175a1a4715471a37153714371a27132717031)) = box27686_24_gram1450_run0 := by decide +kernel

private def box27686_24_gram1450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1450_run0.bind (run row27686Orientation.signs 32 0x21b66175b265b562b2815271762182a021a0b198b597b19761a591749783b183827352738173a6539843b792635287a152a1b78195715371a271527195419731873184a092a021a0))).map Grid.toRows)
private def box27686_24_gram1450_run32 : Option (Grid 12) := box27686_24_gram1450_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1450_run32_eq : (box27686_24_gram1450_run0.bind (run row27686Orientation.signs 32 0x21b66175b265b562b2815271762182a021a0b198b597b19761a591749783b183827352738173a6539843b792635287a152a1b78195715371a271527195419731873184a092a021a0)) = box27686_24_gram1450_run32 := by decide +kernel

private def box27686_24_gram1450_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1450_run32.bind (run row27686Orientation.signs 4 0x21b66175b265b562))).map Grid.toRows)
private def box27686_24_gram1450_run64 : Option (Grid 12) := box27686_24_gram1450_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1450_run64_eq : (box27686_24_gram1450_run32.bind (run row27686Orientation.signs 4 0x21b66175b265b562)) = box27686_24_gram1450_run64 := by decide +kernel

private theorem box27686_24_gram1450_run : box27686_24_gram1449_left.bind (run row27686Orientation.signs 68 0x21b66175b265b562b2815271762182a021a0b198b597b19761a591749783b183827352738173a6539843b792635287a152a1b78195715371a271527195419731873184a092a021a0b18063703270a940b740b398b09887a3b1938193a98397838173a073807376539843914390436372a072607287a175a1a4715471a37153714371a27132717031) = box27686_24_gram1450_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x21b66175b265b562b2815271762182a021a0b198b597b19761a591749783b183827352738173a6539843b792635287a152a1b78195715371a271527195419731873184a092a021a0b18063703270a940b740b398b09887a3b1938193a98397838173a073807376539843914390436372a072607287a175a1a4715471a37153714371a27132717031 box27686_24_gram1450_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x21b66175b265b562b2815271762182a021a0b198b597b19761a591749783b183827352738173a6539843b792635287a152a1b78195715371a271527195419731873184a092a021a0 box27686_24_gram1450_run32_eq (box27686_24_gram1450_run64_eq))

def box27686_24_gram1450 : Tree 12 := .close 68 0x21b66175b265b562b2815271762182a021a0b198b597b19761a591749783b183827352738173a6539843b792635287a152a1b78195715371a271527195419731873184a092a021a0b18063703270a940b740b398b09887a3b1938193a98397838173a073807376539843914390436372a072607287a175a1a4715471a37153714371a27132717031
private theorem box27686_24_gram1450_checked : box27686_24_gram1450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1449_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1450_run (by decide +kernel)

private def box27686_24_gram1451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1449_right.bind (run row27686Orientation.signs 32 0x64a06490a68096806480864086b960a996b896758675978380739753a6539843635287a18571647195418541762184a021a06370a940864081938173807364539143904376926472615287a152a154715371a271527142719731403192a042a021a03270a94043a732a7a67587a384938193a9838173a07391439043a072607275a1a471a37163714371a2717031))).map Grid.toRows)
private def box27686_24_gram1451_run0 : Option (Grid 12) := box27686_24_gram1451_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1451_run0_eq : (box27686_24_gram1449_right.bind (run row27686Orientation.signs 32 0x64a06490a68096806480864086b960a996b896758675978380739753a6539843635287a18571647195418541762184a021a06370a940864081938173807364539143904376926472615287a152a154715371a271527142719731403192a042a021a03270a94043a732a7a67587a384938193a9838173a07391439043a072607275a1a471a37163714371a2717031)) = box27686_24_gram1451_run0 := by decide +kernel

private def box27686_24_gram1451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1451_run0.bind (run row27686Orientation.signs 32 0x64a06490a68096806480864086b960a996b896758675978380739753a6539843635287a18571647195418541762184a021a06370a940864081938173807364539143904376926472615287a152a1))).map Grid.toRows)
private def box27686_24_gram1451_run32 : Option (Grid 12) := box27686_24_gram1451_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1451_run32_eq : (box27686_24_gram1451_run0.bind (run row27686Orientation.signs 32 0x64a06490a68096806480864086b960a996b896758675978380739753a6539843635287a18571647195418541762184a021a06370a940864081938173807364539143904376926472615287a152a1)) = box27686_24_gram1451_run32 := by decide +kernel

private def box27686_24_gram1451_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1451_run32.bind (run row27686Orientation.signs 7 0x64a06490a68096806480864086b9))).map Grid.toRows)
private def box27686_24_gram1451_run64 : Option (Grid 12) := box27686_24_gram1451_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1451_run64_eq : (box27686_24_gram1451_run32.bind (run row27686Orientation.signs 7 0x64a06490a68096806480864086b9)) = box27686_24_gram1451_run64 := by decide +kernel

private theorem box27686_24_gram1451_run : box27686_24_gram1449_right.bind (run row27686Orientation.signs 71 0x64a06490a68096806480864086b960a996b896758675978380739753a6539843635287a18571647195418541762184a021a06370a940864081938173807364539143904376926472615287a152a154715371a271527142719731403192a042a021a03270a94043a732a7a67587a384938193a9838173a07391439043a072607275a1a471a37163714371a2717031) = box27686_24_gram1451_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x64a06490a68096806480864086b960a996b896758675978380739753a6539843635287a18571647195418541762184a021a06370a940864081938173807364539143904376926472615287a152a154715371a271527142719731403192a042a021a03270a94043a732a7a67587a384938193a9838173a07391439043a072607275a1a471a37163714371a2717031 box27686_24_gram1451_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x64a06490a68096806480864086b960a996b896758675978380739753a6539843635287a18571647195418541762184a021a06370a940864081938173807364539143904376926472615287a152a1 box27686_24_gram1451_run32_eq (box27686_24_gram1451_run64_eq))

def box27686_24_gram1451 : Tree 12 := .close 71 0x64a06490a68096806480864086b960a996b896758675978380739753a6539843635287a18571647195418541762184a021a06370a940864081938173807364539143904376926472615287a152a154715371a271527142719731403192a042a021a03270a94043a732a7a67587a384938193a9838173a07391439043a072607275a1a471a37163714371a2717031
private theorem box27686_24_gram1451_checked : box27686_24_gram1451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1449_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1451_run (by decide +kernel)

def box27686_24_gram1449 : Tree 12 := .split 24 0x76536372b398b08321a09840b398765398436372a271403184a021a0327084932173a0738073a072a371537143717031 1 7 (-43633568092963) box27686_24_gram1450 box27686_24_gram1451
private theorem box27686_24_gram1449_checked : box27686_24_gram1449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1448_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1449_run box27686_24_gram1449_left_eq box27686_24_gram1449_right_eq box27686_24_gram1450_checked box27686_24_gram1451_checked

private def box27686_24_gram1452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1448_right.bind (run row27686Orientation.signs 24 0x76536472637284a042a021a07653637276536372a27140313270213043a7a073807376536372a072a371537132717031))).map Grid.toRows)
private def box27686_24_gram1452_run0 : Option (Grid 12) := box27686_24_gram1452_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1452_run0_eq : (box27686_24_gram1448_right.bind (run row27686Orientation.signs 24 0x76536472637284a042a021a07653637276536372a27140313270213043a7a073807376536372a072a371537132717031)) = box27686_24_gram1452_run0 := by decide +kernel

private theorem box27686_24_gram1452_run : box27686_24_gram1448_right.bind (run row27686Orientation.signs 24 0x76536472637284a042a021a07653637276536372a27140313270213043a7a073807376536372a072a371537132717031) = box27686_24_gram1452_run0 :=
  box27686_24_gram1452_run0_eq

private def box27686_24_gram1452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1452_run0 0 0 1 7 (-43633568092963) false).map Grid.toRows)
private def box27686_24_gram1452_left : Option (Grid 12) := box27686_24_gram1452_leftRows.map Grid.ofRows
private theorem box27686_24_gram1452_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1452_run0 0 0 1 7 (-43633568092963) false = box27686_24_gram1452_left := by decide +kernel

private def box27686_24_gram1452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1452_run0 0 0 1 7 (-43633568092963) true).map Grid.toRows)
private def box27686_24_gram1452_right : Option (Grid 12) := box27686_24_gram1452_rightRows.map Grid.ofRows
private theorem box27686_24_gram1452_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1452_run0 0 0 1 7 (-43633568092963) true = box27686_24_gram1452_right := by decide +kernel

private def box27686_24_gram1453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1452_left.bind (run row27686Orientation.signs 32 0x98b696758675978387a1957185719741954185418731762121a0984096b861a5849381938173a6539843864391439043635287a152a154715371a2715271403184a021a0327043a7a07380736453a07275a1a4715471a371637153714371a27132717031))).map Grid.toRows)
private def box27686_24_gram1453_run0 : Option (Grid 12) := box27686_24_gram1453_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1453_run0_eq : (box27686_24_gram1452_left.bind (run row27686Orientation.signs 32 0x98b696758675978387a1957185719741954185418731762121a0984096b861a5849381938173a6539843864391439043635287a152a154715371a2715271403184a021a0327043a7a07380736453a07275a1a4715471a371637153714371a27132717031)) = box27686_24_gram1453_run0 := by decide +kernel

private def box27686_24_gram1453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1453_run0.bind (run row27686Orientation.signs 18 0x98b696758675978387a1957185719741954185418731762121a0984096b861a584938193))).map Grid.toRows)
private def box27686_24_gram1453_run32 : Option (Grid 12) := box27686_24_gram1453_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1453_run32_eq : (box27686_24_gram1453_run0.bind (run row27686Orientation.signs 18 0x98b696758675978387a1957185719741954185418731762121a0984096b861a584938193)) = box27686_24_gram1453_run32 := by decide +kernel

private theorem box27686_24_gram1453_run : box27686_24_gram1452_left.bind (run row27686Orientation.signs 50 0x98b696758675978387a1957185719741954185418731762121a0984096b861a5849381938173a6539843864391439043635287a152a154715371a2715271403184a021a0327043a7a07380736453a07275a1a4715471a371637153714371a27132717031) = box27686_24_gram1453_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b696758675978387a1957185719741954185418731762121a0984096b861a5849381938173a6539843864391439043635287a152a154715371a2715271403184a021a0327043a7a07380736453a07275a1a4715471a371637153714371a27132717031 box27686_24_gram1453_run0_eq (box27686_24_gram1453_run32_eq)

def box27686_24_gram1453 : Tree 12 := .close 50 0x98b696758675978387a1957185719741954185418731762121a0984096b861a5849381938173a6539843864391439043635287a152a154715371a2715271403184a021a0327043a7a07380736453a07275a1a4715471a371637153714371a27132717031
private theorem box27686_24_gram1453_checked : box27686_24_gram1453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1452_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1453_run (by decide +kernel)

private def box27686_24_gram1454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1452_right.bind (run row27686Orientation.signs 32 0x98b69675867595718571974195418541762121a086b996b861a5849397838173a653984391439672635287a152a154715371a271527184a092a021a03270a940864043a732a787a38493a9838173a073807364536372a072607275a1a4715471a371637153714371a27197317031))).map Grid.toRows)
private def box27686_24_gram1454_run0 : Option (Grid 12) := box27686_24_gram1454_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1454_run0_eq : (box27686_24_gram1452_right.bind (run row27686Orientation.signs 32 0x98b69675867595718571974195418541762121a086b996b861a5849397838173a653984391439672635287a152a154715371a271527184a092a021a03270a940864043a732a787a38493a9838173a073807364536372a072607275a1a4715471a371637153714371a27197317031)) = box27686_24_gram1454_run0 := by decide +kernel

private def box27686_24_gram1454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1454_run0.bind (run row27686Orientation.signs 23 0x98b69675867595718571974195418541762121a086b996b861a5849397838173a653984391439672635287a152a1))).map Grid.toRows)
private def box27686_24_gram1454_run32 : Option (Grid 12) := box27686_24_gram1454_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1454_run32_eq : (box27686_24_gram1454_run0.bind (run row27686Orientation.signs 23 0x98b69675867595718571974195418541762121a086b996b861a5849397838173a653984391439672635287a152a1)) = box27686_24_gram1454_run32 := by decide +kernel

private theorem box27686_24_gram1454_run : box27686_24_gram1452_right.bind (run row27686Orientation.signs 55 0x98b69675867595718571974195418541762121a086b996b861a5849397838173a653984391439672635287a152a154715371a271527184a092a021a03270a940864043a732a787a38493a9838173a073807364536372a072607275a1a4715471a371637153714371a27197317031) = box27686_24_gram1454_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x98b69675867595718571974195418541762121a086b996b861a5849397838173a653984391439672635287a152a154715371a271527184a092a021a03270a940864043a732a787a38493a9838173a073807364536372a072607275a1a4715471a371637153714371a27197317031 box27686_24_gram1454_run0_eq (box27686_24_gram1454_run32_eq)

def box27686_24_gram1454 : Tree 12 := .close 55 0x98b69675867595718571974195418541762121a086b996b861a5849397838173a653984391439672635287a152a154715371a271527184a092a021a03270a940864043a732a787a38493a9838173a073807364536372a072607275a1a4715471a371637153714371a27197317031
private theorem box27686_24_gram1454_checked : box27686_24_gram1454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1452_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1454_run (by decide +kernel)

def box27686_24_gram1452 : Tree 12 := .split 24 0x76536472637284a042a021a07653637276536372a27140313270213043a7a073807376536372a072a371537132717031 1 7 (-43633568092963) box27686_24_gram1453 box27686_24_gram1454
private theorem box27686_24_gram1452_checked : box27686_24_gram1452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1448_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1452_run box27686_24_gram1452_left_eq box27686_24_gram1452_right_eq box27686_24_gram1453_checked box27686_24_gram1454_checked

def box27686_24_gram1448 : Tree 12 := .split 7 0x4031983043a7807387a175a1a471 3 7 (107923603365868) box27686_24_gram1449 box27686_24_gram1452
private theorem box27686_24_gram1448_checked : box27686_24_gram1448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1447_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1448_run box27686_24_gram1448_left_eq box27686_24_gram1448_right_eq box27686_24_gram1449_checked box27686_24_gram1452_checked

private def box27686_24_gram1455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1447_right.bind (run row27686Orientation.signs 7 0x403143a787a175a154a1a471a371))).map Grid.toRows)
private def box27686_24_gram1455_run0 : Option (Grid 12) := box27686_24_gram1455_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1455_run0_eq : (box27686_24_gram1447_right.bind (run row27686Orientation.signs 7 0x403143a787a175a154a1a471a371)) = box27686_24_gram1455_run0 := by decide +kernel

private theorem box27686_24_gram1455_run : box27686_24_gram1447_right.bind (run row27686Orientation.signs 7 0x403143a787a175a154a1a471a371) = box27686_24_gram1455_run0 :=
  box27686_24_gram1455_run0_eq

private def box27686_24_gram1455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1455_run0 0 0 3 7 (107923603365868) false).map Grid.toRows)
private def box27686_24_gram1455_left : Option (Grid 12) := box27686_24_gram1455_leftRows.map Grid.ofRows
private theorem box27686_24_gram1455_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1455_run0 0 0 3 7 (107923603365868) false = box27686_24_gram1455_left := by decide +kernel

private def box27686_24_gram1455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1455_run0 0 0 3 7 (107923603365868) true).map Grid.toRows)
private def box27686_24_gram1455_right : Option (Grid 12) := box27686_24_gram1455_rightRows.map Grid.ofRows
private theorem box27686_24_gram1455_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1455_run0 0 0 3 7 (107923603365868) true = box27686_24_gram1455_right := by decide +kernel

private def box27686_24_gram1456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1455_left.bind (run row27686Orientation.signs 10 0x76536372327032a776536372a371537170313270))).map Grid.toRows)
private def box27686_24_gram1456_run0 : Option (Grid 12) := box27686_24_gram1456_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1456_run0_eq : (box27686_24_gram1455_left.bind (run row27686Orientation.signs 10 0x76536372327032a776536372a371537170313270)) = box27686_24_gram1456_run0 := by decide +kernel

private theorem box27686_24_gram1456_run : box27686_24_gram1455_left.bind (run row27686Orientation.signs 10 0x76536372327032a776536372a371537170313270) = box27686_24_gram1456_run0 :=
  box27686_24_gram1456_run0_eq

private def box27686_24_gram1456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1456_run0 0 0 1 7 (-43633568092963) false).map Grid.toRows)
private def box27686_24_gram1456_left : Option (Grid 12) := box27686_24_gram1456_leftRows.map Grid.ofRows
private theorem box27686_24_gram1456_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1456_run0 0 0 1 7 (-43633568092963) false = box27686_24_gram1456_left := by decide +kernel

private def box27686_24_gram1456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1456_run0 0 0 1 7 (-43633568092963) true).map Grid.toRows)
private def box27686_24_gram1456_right : Option (Grid 12) := box27686_24_gram1456_rightRows.map Grid.ofRows
private theorem box27686_24_gram1456_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1456_run0 0 0 1 7 (-43633568092963) true = box27686_24_gram1456_right := by decide +kernel

private def box27686_24_gram1457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1456_left.bind (run row27686Orientation.signs 32 0x409898b69675867597838573984387a195718571974195418621762184a082a0213061a5849381938073a653914390436352547153715271403198a03270a940213043a732a787a35273a07380736372a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram1457_run0 : Option (Grid 12) := box27686_24_gram1457_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1457_run0_eq : (box27686_24_gram1456_left.bind (run row27686Orientation.signs 32 0x409898b69675867597838573984387a195718571974195418621762184a082a0213061a5849381938073a653914390436352547153715271403198a03270a940213043a732a787a35273a07380736372a07275a1a471a371537143717031)) = box27686_24_gram1457_run0 := by decide +kernel

private def box27686_24_gram1457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1457_run0.bind (run row27686Orientation.signs 15 0x409898b69675867597838573984387a195718571974195418621762184a0))).map Grid.toRows)
private def box27686_24_gram1457_run32 : Option (Grid 12) := box27686_24_gram1457_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1457_run32_eq : (box27686_24_gram1457_run0.bind (run row27686Orientation.signs 15 0x409898b69675867597838573984387a195718571974195418621762184a0)) = box27686_24_gram1457_run32 := by decide +kernel

private theorem box27686_24_gram1457_run : box27686_24_gram1456_left.bind (run row27686Orientation.signs 47 0x409898b69675867597838573984387a195718571974195418621762184a082a0213061a5849381938073a653914390436352547153715271403198a03270a940213043a732a787a35273a07380736372a07275a1a471a371537143717031) = box27686_24_gram1457_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x409898b69675867597838573984387a195718571974195418621762184a082a0213061a5849381938073a653914390436352547153715271403198a03270a940213043a732a787a35273a07380736372a07275a1a471a371537143717031 box27686_24_gram1457_run0_eq (box27686_24_gram1457_run32_eq)

def box27686_24_gram1457 : Tree 12 := .close 47 0x409898b69675867597838573984387a195718571974195418621762184a082a0213061a5849381938073a653914390436352547153715271403198a03270a940213043a732a787a35273a07380736372a07275a1a471a371537143717031
private theorem box27686_24_gram1457_checked : box27686_24_gram1457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1456_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1457_run (by decide +kernel)

private def box27686_24_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1456_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978398438621762184a0213021a761a5a653635252a185715371a271954198a082a03270a940213032a787a35273a073807391436372a07275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_24_gram1458_run0 : Option (Grid 12) := box27686_24_gram1458_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1458_run0_eq : (box27686_24_gram1456_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978398438621762184a0213021a761a5a653635252a185715371a271954198a082a03270a940213032a787a35273a073807391436372a07275a1a4715471a371537143717031)) = box27686_24_gram1458_run0 := by decide +kernel

private def box27686_24_gram1458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1458_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967586756375978398438621))).map Grid.toRows)
private def box27686_24_gram1458_run32 : Option (Grid 12) := box27686_24_gram1458_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1458_run32_eq : (box27686_24_gram1458_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967586756375978398438621)) = box27686_24_gram1458_run32 := by decide +kernel

private theorem box27686_24_gram1458_run : box27686_24_gram1456_right.bind (run row27686Orientation.signs 42 0x63b996b8b39898b6967586756375978398438621762184a0213021a761a5a653635252a185715371a271954198a082a03270a940213032a787a35273a073807391436372a07275a1a4715471a371537143717031) = box27686_24_gram1458_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b6967586756375978398438621762184a0213021a761a5a653635252a185715371a271954198a082a03270a940213032a787a35273a073807391436372a07275a1a4715471a371537143717031 box27686_24_gram1458_run0_eq (box27686_24_gram1458_run32_eq)

def box27686_24_gram1458 : Tree 12 := .close 42 0x63b996b8b39898b6967586756375978398438621762184a0213021a761a5a653635252a185715371a271954198a082a03270a940213032a787a35273a073807391436372a07275a1a4715471a371537143717031
private theorem box27686_24_gram1458_checked : box27686_24_gram1458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1456_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1458_run (by decide +kernel)

def box27686_24_gram1456 : Tree 12 := .split 10 0x76536372327032a776536372a371537170313270 1 7 (-43633568092963) box27686_24_gram1457 box27686_24_gram1458
private theorem box27686_24_gram1456_checked : box27686_24_gram1456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1455_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1456_run box27686_24_gram1456_left_eq box27686_24_gram1456_right_eq box27686_24_gram1457_checked box27686_24_gram1458_checked

private def box27686_24_gram1459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1455_right.bind (run row27686Orientation.signs 32 0x10a3a07370a2a382a082826186b996b8967561758621762161a5a62182a0984076a2615252a19571a271954184a0974021308493978352739843914390435431403198a084a084903270a94043a732a787a3a0738073a072a371537143717031))).map Grid.toRows)
private def box27686_24_gram1459_run0 : Option (Grid 12) := box27686_24_gram1459_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1459_run0_eq : (box27686_24_gram1455_right.bind (run row27686Orientation.signs 32 0x10a3a07370a2a382a082826186b996b8967561758621762161a5a62182a0984076a2615252a19571a271954184a0974021308493978352739843914390435431403198a084a084903270a94043a732a787a3a0738073a072a371537143717031)) = box27686_24_gram1459_run0 := by decide +kernel

private def box27686_24_gram1459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1459_run0.bind (run row27686Orientation.signs 16 0x10a3a07370a2a382a082826186b996b8967561758621762161a5a62182a09840))).map Grid.toRows)
private def box27686_24_gram1459_run32 : Option (Grid 12) := box27686_24_gram1459_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1459_run32_eq : (box27686_24_gram1459_run0.bind (run row27686Orientation.signs 16 0x10a3a07370a2a382a082826186b996b8967561758621762161a5a62182a09840)) = box27686_24_gram1459_run32 := by decide +kernel

private theorem box27686_24_gram1459_run : box27686_24_gram1455_right.bind (run row27686Orientation.signs 48 0x10a3a07370a2a382a082826186b996b8967561758621762161a5a62182a0984076a2615252a19571a271954184a0974021308493978352739843914390435431403198a084a084903270a94043a732a787a3a0738073a072a371537143717031) = box27686_24_gram1459_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x10a3a07370a2a382a082826186b996b8967561758621762161a5a62182a0984076a2615252a19571a271954184a0974021308493978352739843914390435431403198a084a084903270a94043a732a787a3a0738073a072a371537143717031 box27686_24_gram1459_run0_eq (box27686_24_gram1459_run32_eq)

def box27686_24_gram1459 : Tree 12 := .close 48 0x10a3a07370a2a382a082826186b996b8967561758621762161a5a62182a0984076a2615252a19571a271954184a0974021308493978352739843914390435431403198a084a084903270a94043a732a787a3a0738073a072a371537143717031
private theorem box27686_24_gram1459_checked : box27686_24_gram1459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1455_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1459_run (by decide +kernel)

def box27686_24_gram1455 : Tree 12 := .split 7 0x403143a787a175a154a1a471a371 3 7 (107923603365868) box27686_24_gram1456 box27686_24_gram1459
private theorem box27686_24_gram1455_checked : box27686_24_gram1455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1447_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1455_run box27686_24_gram1455_left_eq box27686_24_gram1455_right_eq box27686_24_gram1456_checked box27686_24_gram1459_checked

def box27686_24_gram1447 : Tree 12 := .split 3 0x87a3a273a371 1 10 (106133392324145) box27686_24_gram1448 box27686_24_gram1455
theorem box27686_24_gram1447_checked : box27686_24_gram1447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1446_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1447_run box27686_24_gram1447_left_eq box27686_24_gram1447_right_eq box27686_24_gram1448_checked box27686_24_gram1455_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
