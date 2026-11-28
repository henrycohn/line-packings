module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1550_left.bind (run row27686Orientation.signs 2 0xa273a371))).map Grid.toRows)
private def box27686_25_gram1551_run0 : Option (Grid 12) := box27686_25_gram1551_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1551_run0_eq : (box27686_25_gram1550_left.bind (run row27686Orientation.signs 2 0xa273a371)) = box27686_25_gram1551_run0 := by decide +kernel

private theorem box27686_25_gram1551_run : box27686_25_gram1550_left.bind (run row27686Orientation.signs 2 0xa273a371) = box27686_25_gram1551_run0 :=
  box27686_25_gram1551_run0_eq

private def box27686_25_gram1551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1551_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1551_left : Option (Grid 12) := box27686_25_gram1551_leftRows.map Grid.ofRows
private theorem box27686_25_gram1551_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1551_run0 0 0 1 10 (106521794291261) false = box27686_25_gram1551_left := by decide +kernel

private def box27686_25_gram1551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1551_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1551_right : Option (Grid 12) := box27686_25_gram1551_rightRows.map Grid.ofRows
private theorem box27686_25_gram1551_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1551_run0 0 0 1 10 (106521794291261) true = box27686_25_gram1551_right := by decide +kernel

private def box27686_25_gram1552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1551_left.bind (run row27686Orientation.signs 10 0x84a040318490983043a7a073807387a175a1a471))).map Grid.toRows)
private def box27686_25_gram1552_run0 : Option (Grid 12) := box27686_25_gram1552_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1552_run0_eq : (box27686_25_gram1551_left.bind (run row27686Orientation.signs 10 0x84a040318490983043a7a073807387a175a1a471)) = box27686_25_gram1552_run0 := by decide +kernel

private theorem box27686_25_gram1552_run : box27686_25_gram1551_left.bind (run row27686Orientation.signs 10 0x84a040318490983043a7a073807387a175a1a471) = box27686_25_gram1552_run0 :=
  box27686_25_gram1552_run0_eq

private def box27686_25_gram1552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1552_run0 0 0 3 7 (108234162929868) false).map Grid.toRows)
private def box27686_25_gram1552_left : Option (Grid 12) := box27686_25_gram1552_leftRows.map Grid.ofRows
private theorem box27686_25_gram1552_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1552_run0 0 0 3 7 (108234162929868) false = box27686_25_gram1552_left := by decide +kernel

private def box27686_25_gram1552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1552_run0 0 0 3 7 (108234162929868) true).map Grid.toRows)
private def box27686_25_gram1552_right : Option (Grid 12) := box27686_25_gram1552_rightRows.map Grid.ofRows
private theorem box27686_25_gram1552_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1552_run0 0 0 3 7 (108234162929868) true = box27686_25_gram1552_right := by decide +kernel

private def box27686_25_gram1553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1552_left.bind (run row27686Orientation.signs 18 0x21a076536372a27121a076536372a271403121a032702173a073a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram1553_run0 : Option (Grid 12) := box27686_25_gram1553_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1553_run0_eq : (box27686_25_gram1552_left.bind (run row27686Orientation.signs 18 0x21a076536372a27121a076536372a271403121a032702173a073a072a371537143717031)) = box27686_25_gram1553_run0 := by decide +kernel

private theorem box27686_25_gram1553_run : box27686_25_gram1552_left.bind (run row27686Orientation.signs 18 0x21a076536372a27121a076536372a271403121a032702173a073a072a371537143717031) = box27686_25_gram1553_run0 :=
  box27686_25_gram1553_run0_eq

private def box27686_25_gram1553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1553_run0 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram1553_left : Option (Grid 12) := box27686_25_gram1553_leftRows.map Grid.ofRows
private theorem box27686_25_gram1553_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1553_run0 0 0 1 7 (-44146443623975) false = box27686_25_gram1553_left := by decide +kernel

private def box27686_25_gram1553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1553_run0 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram1553_right : Option (Grid 12) := box27686_25_gram1553_rightRows.map Grid.ofRows
private theorem box27686_25_gram1553_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1553_run0 0 0 1 7 (-44146443623975) true = box27686_25_gram1553_right := by decide +kernel

private def box27686_25_gram1554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1553_left.bind (run row27686Orientation.signs 32 0x409898b696758675978387a19571857195418541762184a021a096b861a5867381738073a653984376929672635287a152a154715371a271527197318731403184a092a021a063703270a940607584938193a98397838173a073807350737653914390436372a072607287a175a1a471a371637153714371a27132717031))).map Grid.toRows)
private def box27686_25_gram1554_run0 : Option (Grid 12) := box27686_25_gram1554_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1554_run0_eq : (box27686_25_gram1553_left.bind (run row27686Orientation.signs 32 0x409898b696758675978387a19571857195418541762184a021a096b861a5867381738073a653984376929672635287a152a154715371a271527197318731403184a092a021a063703270a940607584938193a98397838173a073807350737653914390436372a072607287a175a1a471a371637153714371a27132717031)) = box27686_25_gram1554_run0 := by decide +kernel

private def box27686_25_gram1554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1554_run0.bind (run row27686Orientation.signs 31 0x409898b696758675978387a19571857195418541762184a021a096b861a5867381738073a653984376929672635287a152a154715371a271527197318731))).map Grid.toRows)
private def box27686_25_gram1554_run32 : Option (Grid 12) := box27686_25_gram1554_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1554_run32_eq : (box27686_25_gram1554_run0.bind (run row27686Orientation.signs 31 0x409898b696758675978387a19571857195418541762184a021a096b861a5867381738073a653984376929672635287a152a154715371a271527197318731)) = box27686_25_gram1554_run32 := by decide +kernel

private theorem box27686_25_gram1554_run : box27686_25_gram1553_left.bind (run row27686Orientation.signs 63 0x409898b696758675978387a19571857195418541762184a021a096b861a5867381738073a653984376929672635287a152a154715371a271527197318731403184a092a021a063703270a940607584938193a98397838173a073807350737653914390436372a072607287a175a1a471a371637153714371a27132717031) = box27686_25_gram1554_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x409898b696758675978387a19571857195418541762184a021a096b861a5867381738073a653984376929672635287a152a154715371a271527197318731403184a092a021a063703270a940607584938193a98397838173a073807350737653914390436372a072607287a175a1a471a371637153714371a27132717031 box27686_25_gram1554_run0_eq (box27686_25_gram1554_run32_eq)

def box27686_25_gram1554 : Tree 12 := .close 63 0x409898b696758675978387a19571857195418541762184a021a096b861a5867381738073a653984376929672635287a152a154715371a271527197318731403184a092a021a063703270a940607584938193a98397838173a073807350737653914390436372a072607287a175a1a471a371637153714371a27132717031
private theorem box27686_25_gram1554_checked : box27686_25_gram1554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1553_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1554_run (by decide +kernel)

private def box27686_25_gram1555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1553_right.bind (run row27686Orientation.signs 32 0x826186b996b8967561759783762182a021a086408493819364539843769264726372615252a15371a271527195419731403184a092a042a021a03270a940a983a073807391439043a072607275a1a4715471a37163714371a2717031))).map Grid.toRows)
private def box27686_25_gram1555_run0 : Option (Grid 12) := box27686_25_gram1555_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1555_run0_eq : (box27686_25_gram1553_right.bind (run row27686Orientation.signs 32 0x826186b996b8967561759783762182a021a086408493819364539843769264726372615252a15371a271527195419731403184a092a042a021a03270a940a983a073807391439043a072607275a1a4715471a37163714371a2717031)) = box27686_25_gram1555_run0 := by decide +kernel

private def box27686_25_gram1555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1555_run0.bind (run row27686Orientation.signs 14 0x826186b996b8967561759783762182a021a086408493819364539843))).map Grid.toRows)
private def box27686_25_gram1555_run32 : Option (Grid 12) := box27686_25_gram1555_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1555_run32_eq : (box27686_25_gram1555_run0.bind (run row27686Orientation.signs 14 0x826186b996b8967561759783762182a021a086408493819364539843)) = box27686_25_gram1555_run32 := by decide +kernel

private theorem box27686_25_gram1555_run : box27686_25_gram1553_right.bind (run row27686Orientation.signs 46 0x826186b996b8967561759783762182a021a086408493819364539843769264726372615252a15371a271527195419731403184a092a042a021a03270a940a983a073807391439043a072607275a1a4715471a37163714371a2717031) = box27686_25_gram1555_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x826186b996b8967561759783762182a021a086408493819364539843769264726372615252a15371a271527195419731403184a092a042a021a03270a940a983a073807391439043a072607275a1a4715471a37163714371a2717031 box27686_25_gram1555_run0_eq (box27686_25_gram1555_run32_eq)

def box27686_25_gram1555 : Tree 12 := .close 46 0x826186b996b8967561759783762182a021a086408493819364539843769264726372615252a15371a271527195419731403184a092a042a021a03270a940a983a073807391439043a072607275a1a4715471a37163714371a2717031
private theorem box27686_25_gram1555_checked : box27686_25_gram1555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1553_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1555_run (by decide +kernel)

def box27686_25_gram1553 : Tree 12 := .split 18 0x21a076536372a27121a076536372a271403121a032702173a073a072a371537143717031 1 7 (-44146443623975) box27686_25_gram1554 box27686_25_gram1555
private theorem box27686_25_gram1553_checked : box27686_25_gram1553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1552_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1553_run box27686_25_gram1553_left_eq box27686_25_gram1553_right_eq box27686_25_gram1554_checked box27686_25_gram1555_checked

private def box27686_25_gram1556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1552_right.bind (run row27686Orientation.signs 32 0x765321a0b0836372a27184a021a0b3988073765398436472637287a1a271403184a042a0849032709840213043a78173a073807376536372a072a3715371437132717031))).map Grid.toRows)
private def box27686_25_gram1556_run0 : Option (Grid 12) := box27686_25_gram1556_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1556_run0_eq : (box27686_25_gram1552_right.bind (run row27686Orientation.signs 32 0x765321a0b0836372a27184a021a0b3988073765398436472637287a1a271403184a042a0849032709840213043a78173a073807376536372a072a3715371437132717031)) = box27686_25_gram1556_run0 := by decide +kernel

private def box27686_25_gram1556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1556_run0.bind (run row27686Orientation.signs 2 0x765321a0))).map Grid.toRows)
private def box27686_25_gram1556_run32 : Option (Grid 12) := box27686_25_gram1556_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1556_run32_eq : (box27686_25_gram1556_run0.bind (run row27686Orientation.signs 2 0x765321a0)) = box27686_25_gram1556_run32 := by decide +kernel

private theorem box27686_25_gram1556_run : box27686_25_gram1552_right.bind (run row27686Orientation.signs 34 0x765321a0b0836372a27184a021a0b3988073765398436472637287a1a271403184a042a0849032709840213043a78173a073807376536372a072a3715371437132717031) = box27686_25_gram1556_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x765321a0b0836372a27184a021a0b3988073765398436472637287a1a271403184a042a0849032709840213043a78173a073807376536372a072a3715371437132717031 box27686_25_gram1556_run0_eq (box27686_25_gram1556_run32_eq)

private def box27686_25_gram1556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1556_run32 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram1556_left : Option (Grid 12) := box27686_25_gram1556_leftRows.map Grid.ofRows
private theorem box27686_25_gram1556_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1556_run32 0 0 1 7 (-44146443623975) false = box27686_25_gram1556_left := by decide +kernel

private def box27686_25_gram1556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1556_run32 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram1556_right : Option (Grid 12) := box27686_25_gram1556_rightRows.map Grid.ofRows
private theorem box27686_25_gram1556_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1556_run32 0 0 1 7 (-44146443623975) true = box27686_25_gram1556_right := by decide +kernel

private def box27686_25_gram1557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1556_left.bind (run row27686Orientation.signs 32 0x409898b696758675978387a1957185719741954185418731762184a0213096b861a5849381939783867381738073a6537653984391439043635287a152a1547153715271403184a021a0327043a7a0738073a07275a1a471a37163714371a27132717031))).map Grid.toRows)
private def box27686_25_gram1557_run0 : Option (Grid 12) := box27686_25_gram1557_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1557_run0_eq : (box27686_25_gram1556_left.bind (run row27686Orientation.signs 32 0x409898b696758675978387a1957185719741954185418731762184a0213096b861a5849381939783867381738073a6537653984391439043635287a152a1547153715271403184a021a0327043a7a0738073a07275a1a471a37163714371a27132717031)) = box27686_25_gram1557_run0 := by decide +kernel

private def box27686_25_gram1557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1557_run0.bind (run row27686Orientation.signs 18 0x409898b696758675978387a1957185719741954185418731762184a0213096b861a58493))).map Grid.toRows)
private def box27686_25_gram1557_run32 : Option (Grid 12) := box27686_25_gram1557_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1557_run32_eq : (box27686_25_gram1557_run0.bind (run row27686Orientation.signs 18 0x409898b696758675978387a1957185719741954185418731762184a0213096b861a58493)) = box27686_25_gram1557_run32 := by decide +kernel

private theorem box27686_25_gram1557_run : box27686_25_gram1556_left.bind (run row27686Orientation.signs 50 0x409898b696758675978387a1957185719741954185418731762184a0213096b861a5849381939783867381738073a6537653984391439043635287a152a1547153715271403184a021a0327043a7a0738073a07275a1a471a37163714371a27132717031) = box27686_25_gram1557_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x409898b696758675978387a1957185719741954185418731762184a0213096b861a5849381939783867381738073a6537653984391439043635287a152a1547153715271403184a021a0327043a7a0738073a07275a1a471a37163714371a27132717031 box27686_25_gram1557_run0_eq (box27686_25_gram1557_run32_eq)

def box27686_25_gram1557 : Tree 12 := .close 50 0x409898b696758675978387a1957185719741954185418731762184a0213096b861a5849381939783867381738073a6537653984391439043635287a152a1547153715271403184a021a0327043a7a0738073a07275a1a471a37163714371a27132717031
private theorem box27686_25_gram1557_checked : box27686_25_gram1557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1556_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1557_run (by decide +kernel)

private def box27686_25_gram1558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1556_right.bind (run row27686Orientation.signs 32 0x31b991b8b398b198b19798b6b1769675867561759783817397539843b79287a1b781b28195718571974195418541762184a092a082a021a0a94086b996b8b19761a584939783817380739753a653984391439043b7929672635287a152a1b78154715371a271527195419731403184a092a0b1a021a03270a940b7408640b09843a732a7b08487a38493b193a9838173a073807364539843914390436372a072607275a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_25_gram1558_run0 : Option (Grid 12) := box27686_25_gram1558_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1558_run0_eq : (box27686_25_gram1556_right.bind (run row27686Orientation.signs 32 0x31b991b8b398b198b19798b6b1769675867561759783817397539843b79287a1b781b28195718571974195418541762184a092a082a021a0a94086b996b8b19761a584939783817380739753a653984391439043b7929672635287a152a1b78154715371a271527195419731403184a092a0b1a021a03270a940b7408640b09843a732a7b08487a38493b193a9838173a073807364539843914390436372a072607275a1a4715471a371637153714371a2717031)) = box27686_25_gram1558_run0 := by decide +kernel

private def box27686_25_gram1558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1558_run0.bind (run row27686Orientation.signs 32 0x31b991b8b398b198b19798b6b1769675867561759783817397539843b79287a1b781b28195718571974195418541762184a092a082a021a0a94086b996b8b19761a584939783817380739753a653984391439043b7929672635287a152a1b78154715371a271527195419731403184a092a0b1a0))).map Grid.toRows)
private def box27686_25_gram1558_run32 : Option (Grid 12) := box27686_25_gram1558_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1558_run32_eq : (box27686_25_gram1558_run0.bind (run row27686Orientation.signs 32 0x31b991b8b398b198b19798b6b1769675867561759783817397539843b79287a1b781b28195718571974195418541762184a092a082a021a0a94086b996b8b19761a584939783817380739753a653984391439043b7929672635287a152a1b78154715371a271527195419731403184a092a0b1a0)) = box27686_25_gram1558_run32 := by decide +kernel

private def box27686_25_gram1558_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1558_run32.bind (run row27686Orientation.signs 26 0x31b991b8b398b198b19798b6b1769675867561759783817397539843b79287a1b781b28195718571974195418541762184a092a0))).map Grid.toRows)
private def box27686_25_gram1558_run64 : Option (Grid 12) := box27686_25_gram1558_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1558_run64_eq : (box27686_25_gram1558_run32.bind (run row27686Orientation.signs 26 0x31b991b8b398b198b19798b6b1769675867561759783817397539843b79287a1b781b28195718571974195418541762184a092a0)) = box27686_25_gram1558_run64 := by decide +kernel

private theorem box27686_25_gram1558_run : box27686_25_gram1556_right.bind (run row27686Orientation.signs 90 0x31b991b8b398b198b19798b6b1769675867561759783817397539843b79287a1b781b28195718571974195418541762184a092a082a021a0a94086b996b8b19761a584939783817380739753a653984391439043b7929672635287a152a1b78154715371a271527195419731403184a092a0b1a021a03270a940b7408640b09843a732a7b08487a38493b193a9838173a073807364539843914390436372a072607275a1a4715471a371637153714371a2717031) = box27686_25_gram1558_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x31b991b8b398b198b19798b6b1769675867561759783817397539843b79287a1b781b28195718571974195418541762184a092a082a021a0a94086b996b8b19761a584939783817380739753a653984391439043b7929672635287a152a1b78154715371a271527195419731403184a092a0b1a021a03270a940b7408640b09843a732a7b08487a38493b193a9838173a073807364539843914390436372a072607275a1a4715471a371637153714371a2717031 box27686_25_gram1558_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x31b991b8b398b198b19798b6b1769675867561759783817397539843b79287a1b781b28195718571974195418541762184a092a082a021a0a94086b996b8b19761a584939783817380739753a653984391439043b7929672635287a152a1b78154715371a271527195419731403184a092a0b1a0 box27686_25_gram1558_run32_eq (box27686_25_gram1558_run64_eq))

def box27686_25_gram1558 : Tree 12 := .close 90 0x31b991b8b398b198b19798b6b1769675867561759783817397539843b79287a1b781b28195718571974195418541762184a092a082a021a0a94086b996b8b19761a584939783817380739753a653984391439043b7929672635287a152a1b78154715371a271527195419731403184a092a0b1a021a03270a940b7408640b09843a732a7b08487a38493b193a9838173a073807364539843914390436372a072607275a1a4715471a371637153714371a2717031
private theorem box27686_25_gram1558_checked : box27686_25_gram1558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1556_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1558_run (by decide +kernel)

def box27686_25_gram1556 : Tree 12 := .split 34 0x765321a0b0836372a27184a021a0b3988073765398436472637287a1a271403184a042a0849032709840213043a78173a073807376536372a072a3715371437132717031 1 7 (-44146443623975) box27686_25_gram1557 box27686_25_gram1558
private theorem box27686_25_gram1556_checked : box27686_25_gram1556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1552_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1556_run box27686_25_gram1556_left_eq box27686_25_gram1556_right_eq box27686_25_gram1557_checked box27686_25_gram1558_checked

def box27686_25_gram1552 : Tree 12 := .split 10 0x84a040318490983043a7a073807387a175a1a471 3 7 (108234162929868) box27686_25_gram1553 box27686_25_gram1556
private theorem box27686_25_gram1552_checked : box27686_25_gram1552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1551_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1552_run box27686_25_gram1552_left_eq box27686_25_gram1552_right_eq box27686_25_gram1553_checked box27686_25_gram1556_checked

private def box27686_25_gram1559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1551_right.bind (run row27686Orientation.signs 4 0x403143a775a1a471))).map Grid.toRows)
private def box27686_25_gram1559_run0 : Option (Grid 12) := box27686_25_gram1559_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1559_run0_eq : (box27686_25_gram1551_right.bind (run row27686Orientation.signs 4 0x403143a775a1a471)) = box27686_25_gram1559_run0 := by decide +kernel

private theorem box27686_25_gram1559_run : box27686_25_gram1551_right.bind (run row27686Orientation.signs 4 0x403143a775a1a471) = box27686_25_gram1559_run0 :=
  box27686_25_gram1559_run0_eq

private def box27686_25_gram1559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1559_run0 0 0 3 7 (108234162929868) false).map Grid.toRows)
private def box27686_25_gram1559_left : Option (Grid 12) := box27686_25_gram1559_leftRows.map Grid.ofRows
private theorem box27686_25_gram1559_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1559_run0 0 0 3 7 (108234162929868) false = box27686_25_gram1559_left := by decide +kernel

private def box27686_25_gram1559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1559_run0 0 0 3 7 (108234162929868) true).map Grid.toRows)
private def box27686_25_gram1559_right : Option (Grid 12) := box27686_25_gram1559_rightRows.map Grid.ofRows
private theorem box27686_25_gram1559_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1559_run0 0 0 3 7 (108234162929868) true = box27686_25_gram1559_right := by decide +kernel

private def box27686_25_gram1560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1559_left.bind (run row27686Orientation.signs 22 0x76536372984084a02130849380737653403198a03270a94032a787a3a07380736372a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram1560_run0 : Option (Grid 12) := box27686_25_gram1560_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1560_run0_eq : (box27686_25_gram1559_left.bind (run row27686Orientation.signs 22 0x76536372984084a02130849380737653403198a03270a94032a787a3a07380736372a072a371537143717031)) = box27686_25_gram1560_run0 := by decide +kernel

private theorem box27686_25_gram1560_run : box27686_25_gram1559_left.bind (run row27686Orientation.signs 22 0x76536372984084a02130849380737653403198a03270a94032a787a3a07380736372a072a371537143717031) = box27686_25_gram1560_run0 :=
  box27686_25_gram1560_run0_eq

private def box27686_25_gram1560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1560_run0 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram1560_left : Option (Grid 12) := box27686_25_gram1560_leftRows.map Grid.ofRows
private theorem box27686_25_gram1560_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1560_run0 0 0 1 7 (-44146443623975) false = box27686_25_gram1560_left := by decide +kernel

private def box27686_25_gram1560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1560_run0 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram1560_right : Option (Grid 12) := box27686_25_gram1560_rightRows.map Grid.ofRows
private theorem box27686_25_gram1560_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1560_run0 0 0 1 7 (-44146443623975) true = box27686_25_gram1560_right := by decide +kernel

private def box27686_25_gram1561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1560_left.bind (run row27686Orientation.signs 32 0x81b991b8b198b19798b6b17696758675617581939843b792b781b28195718571974195418621762184a092a082a0b1a0a940b7402130b09861a5b19381939783b08385738073a653984391439043635252a154715371a2715271403184a021a03270b39843a732a787a3a07398436372a07275a1a471a3714371a2717031))).map Grid.toRows)
private def box27686_25_gram1561_run0 : Option (Grid 12) := box27686_25_gram1561_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1561_run0_eq : (box27686_25_gram1560_left.bind (run row27686Orientation.signs 32 0x81b991b8b198b19798b6b17696758675617581939843b792b781b28195718571974195418621762184a092a082a0b1a0a940b7402130b09861a5b19381939783b08385738073a653984391439043635252a154715371a2715271403184a021a03270b39843a732a787a3a07398436372a07275a1a471a3714371a2717031)) = box27686_25_gram1561_run0 := by decide +kernel

private def box27686_25_gram1561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1561_run0.bind (run row27686Orientation.signs 31 0x81b991b8b198b19798b6b17696758675617581939843b792b781b28195718571974195418621762184a092a082a0b1a0a940b7402130b09861a5b1938193))).map Grid.toRows)
private def box27686_25_gram1561_run32 : Option (Grid 12) := box27686_25_gram1561_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1561_run32_eq : (box27686_25_gram1561_run0.bind (run row27686Orientation.signs 31 0x81b991b8b198b19798b6b17696758675617581939843b792b781b28195718571974195418621762184a092a082a0b1a0a940b7402130b09861a5b1938193)) = box27686_25_gram1561_run32 := by decide +kernel

private theorem box27686_25_gram1561_run : box27686_25_gram1560_left.bind (run row27686Orientation.signs 63 0x81b991b8b198b19798b6b17696758675617581939843b792b781b28195718571974195418621762184a092a082a0b1a0a940b7402130b09861a5b19381939783b08385738073a653984391439043635252a154715371a2715271403184a021a03270b39843a732a787a3a07398436372a07275a1a471a3714371a2717031) = box27686_25_gram1561_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x81b991b8b198b19798b6b17696758675617581939843b792b781b28195718571974195418621762184a092a082a0b1a0a940b7402130b09861a5b19381939783b08385738073a653984391439043635252a154715371a2715271403184a021a03270b39843a732a787a3a07398436372a07275a1a471a3714371a2717031 box27686_25_gram1561_run0_eq (box27686_25_gram1561_run32_eq)

def box27686_25_gram1561 : Tree 12 := .close 63 0x81b991b8b198b19798b6b17696758675617581939843b792b781b28195718571974195418621762184a092a082a0b1a0a940b7402130b09861a5b19381939783b08385738073a653984391439043635252a154715371a2715271403184a021a03270b39843a732a787a3a07398436372a07275a1a471a3714371a2717031
private theorem box27686_25_gram1561_checked : box27686_25_gram1561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1560_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1561_run (by decide +kernel)

private def box27686_25_gram1562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1560_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759783984395418621762184a0213061a5857382738073a6539143635252a15471537152713270213043a732a787a36372a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_25_gram1562_run0 : Option (Grid 12) := box27686_25_gram1562_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1562_run0_eq : (box27686_25_gram1560_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759783984395418621762184a0213061a5857382738073a6539143635252a15471537152713270213043a732a787a36372a07275a1a471a37143717031)) = box27686_25_gram1562_run0 := by decide +kernel

private def box27686_25_gram1562_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1562_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675))).map Grid.toRows)
private def box27686_25_gram1562_run32 : Option (Grid 12) := box27686_25_gram1562_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1562_run32_eq : (box27686_25_gram1562_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675)) = box27686_25_gram1562_run32 := by decide +kernel

private theorem box27686_25_gram1562_run : box27686_25_gram1560_right.bind (run row27686Orientation.signs 37 0x63b996b8b39898b69675867563759783984395418621762184a0213061a5857382738073a6539143635252a15471537152713270213043a732a787a36372a07275a1a471a37143717031) = box27686_25_gram1562_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b69675867563759783984395418621762184a0213061a5857382738073a6539143635252a15471537152713270213043a732a787a36372a07275a1a471a37143717031 box27686_25_gram1562_run0_eq (box27686_25_gram1562_run32_eq)

def box27686_25_gram1562 : Tree 12 := .close 37 0x63b996b8b39898b69675867563759783984395418621762184a0213061a5857382738073a6539143635252a15471537152713270213043a732a787a36372a07275a1a471a37143717031
private theorem box27686_25_gram1562_checked : box27686_25_gram1562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1560_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1562_run (by decide +kernel)

def box27686_25_gram1560 : Tree 12 := .split 22 0x76536372984084a02130849380737653403198a03270a94032a787a3a07380736372a072a371537143717031 1 7 (-44146443623975) box27686_25_gram1561 box27686_25_gram1562
private theorem box27686_25_gram1560_checked : box27686_25_gram1560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1559_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1560_run box27686_25_gram1560_left_eq box27686_25_gram1560_right_eq box27686_25_gram1561_checked box27686_25_gram1562_checked

private def box27686_25_gram1563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1559_right.bind (run row27686Orientation.signs 32 0x409898b696718671762186b996b89675617595718621762161a5978376a2a62182a09840615252a1a27184a0213084935273807391439043403198a03270a94043a732a787a3a0738073a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram1563_run0 : Option (Grid 12) := box27686_25_gram1563_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1563_run0_eq : (box27686_25_gram1559_right.bind (run row27686Orientation.signs 32 0x409898b696718671762186b996b89675617595718621762161a5978376a2a62182a09840615252a1a27184a0213084935273807391439043403198a03270a94043a732a787a3a0738073a072a371537143717031)) = box27686_25_gram1563_run0 := by decide +kernel

private def box27686_25_gram1563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1563_run0.bind (run row27686Orientation.signs 10 0x409898b696718671762186b996b8967561759571))).map Grid.toRows)
private def box27686_25_gram1563_run32 : Option (Grid 12) := box27686_25_gram1563_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1563_run32_eq : (box27686_25_gram1563_run0.bind (run row27686Orientation.signs 10 0x409898b696718671762186b996b8967561759571)) = box27686_25_gram1563_run32 := by decide +kernel

private theorem box27686_25_gram1563_run : box27686_25_gram1559_right.bind (run row27686Orientation.signs 42 0x409898b696718671762186b996b89675617595718621762161a5978376a2a62182a09840615252a1a27184a0213084935273807391439043403198a03270a94043a732a787a3a0738073a072a371537143717031) = box27686_25_gram1563_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x409898b696718671762186b996b89675617595718621762161a5978376a2a62182a09840615252a1a27184a0213084935273807391439043403198a03270a94043a732a787a3a0738073a072a371537143717031 box27686_25_gram1563_run0_eq (box27686_25_gram1563_run32_eq)

def box27686_25_gram1563 : Tree 12 := .close 42 0x409898b696718671762186b996b89675617595718621762161a5978376a2a62182a09840615252a1a27184a0213084935273807391439043403198a03270a94043a732a787a3a0738073a072a371537143717031
private theorem box27686_25_gram1563_checked : box27686_25_gram1563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1559_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1563_run (by decide +kernel)

def box27686_25_gram1559 : Tree 12 := .split 4 0x403143a775a1a471 3 7 (108234162929868) box27686_25_gram1560 box27686_25_gram1563
private theorem box27686_25_gram1559_checked : box27686_25_gram1559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1551_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1559_run box27686_25_gram1559_left_eq box27686_25_gram1559_right_eq box27686_25_gram1560_checked box27686_25_gram1563_checked

def box27686_25_gram1551 : Tree 12 := .split 2 0xa273a371 1 10 (106521794291261) box27686_25_gram1552 box27686_25_gram1559
theorem box27686_25_gram1551_checked : box27686_25_gram1551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1550_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1551_run box27686_25_gram1551_left_eq box27686_25_gram1551_right_eq box27686_25_gram1552_checked box27686_25_gram1559_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
