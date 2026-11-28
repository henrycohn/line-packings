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
private def box27686_31_gram2178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2177_left.bind (run row27686Orientation.signs 9 0xa0814051a0738073507387a175a154a1a471))).map Grid.toRows)
private def box27686_31_gram2178_run0 : Option (Grid 12) := box27686_31_gram2178_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2178_run0_eq : (box27686_31_gram2177_left.bind (run row27686Orientation.signs 9 0xa0814051a0738073507387a175a154a1a471)) = box27686_31_gram2178_run0 := by decide +kernel

private theorem box27686_31_gram2178_run : box27686_31_gram2177_left.bind (run row27686Orientation.signs 9 0xa0814051a0738073507387a175a154a1a471) = box27686_31_gram2178_run0 :=
  box27686_31_gram2178_run0_eq

private def box27686_31_gram2178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2178_run0 0 0 3 7 (110109546295297) false).map Grid.toRows)
private def box27686_31_gram2178_left : Option (Grid 12) := box27686_31_gram2178_leftRows.map Grid.ofRows
private theorem box27686_31_gram2178_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2178_run0 0 0 3 7 (110109546295297) false = box27686_31_gram2178_left := by decide +kernel

private def box27686_31_gram2178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2178_run0 0 0 3 7 (110109546295297) true).map Grid.toRows)
private def box27686_31_gram2178_right : Option (Grid 12) := box27686_31_gram2178_rightRows.map Grid.ofRows
private theorem box27686_31_gram2178_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2178_run0 0 0 3 7 (110109546295297) true = box27686_31_gram2178_right := by decide +kernel

private def box27686_31_gram2179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2178_left.bind (run row27686Orientation.signs 13 0x76536372a081a27121a0a27121303270a0738073a37153717031))).map Grid.toRows)
private def box27686_31_gram2179_run0 : Option (Grid 12) := box27686_31_gram2179_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2179_run0_eq : (box27686_31_gram2178_left.bind (run row27686Orientation.signs 13 0x76536372a081a27121a0a27121303270a0738073a37153717031)) = box27686_31_gram2179_run0 := by decide +kernel

private theorem box27686_31_gram2179_run : box27686_31_gram2178_left.bind (run row27686Orientation.signs 13 0x76536372a081a27121a0a27121303270a0738073a37153717031) = box27686_31_gram2179_run0 :=
  box27686_31_gram2179_run0_eq

private def box27686_31_gram2179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2179_run0 0 0 1 10 (92051113150987) false).map Grid.toRows)
private def box27686_31_gram2179_left : Option (Grid 12) := box27686_31_gram2179_leftRows.map Grid.ofRows
private theorem box27686_31_gram2179_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2179_run0 0 0 1 10 (92051113150987) false = box27686_31_gram2179_left := by decide +kernel

private def box27686_31_gram2179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2179_run0 0 0 1 10 (92051113150987) true).map Grid.toRows)
private def box27686_31_gram2179_right : Option (Grid 12) := box27686_31_gram2179_rightRows.map Grid.ofRows
private theorem box27686_31_gram2179_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2179_run0 0 0 1 10 (92051113150987) true = box27686_31_gram2179_right := by decide +kernel

private def box27686_31_gram2180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2179_left.bind (run row27686Orientation.signs 32 0x826186b996b896758675617597838273975385a1954185418621762182a098406175762184a021a081738073765391436372615287a152a1a0815371a2715271403121a0849043a78173a0737653637275a184a154a1a081a471a371a27121a0))).map Grid.toRows)
private def box27686_31_gram2180_run0 : Option (Grid 12) := box27686_31_gram2180_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2180_run0_eq : (box27686_31_gram2179_left.bind (run row27686Orientation.signs 32 0x826186b996b896758675617597838273975385a1954185418621762182a098406175762184a021a081738073765391436372615287a152a1a0815371a2715271403121a0849043a78173a0737653637275a184a154a1a081a471a371a27121a0)) = box27686_31_gram2180_run0 := by decide +kernel

private def box27686_31_gram2180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2180_run0.bind (run row27686Orientation.signs 16 0x826186b996b896758675617597838273975385a1954185418621762182a09840))).map Grid.toRows)
private def box27686_31_gram2180_run32 : Option (Grid 12) := box27686_31_gram2180_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2180_run32_eq : (box27686_31_gram2180_run0.bind (run row27686Orientation.signs 16 0x826186b996b896758675617597838273975385a1954185418621762182a09840)) = box27686_31_gram2180_run32 := by decide +kernel

private theorem box27686_31_gram2180_run : box27686_31_gram2179_left.bind (run row27686Orientation.signs 48 0x826186b996b896758675617597838273975385a1954185418621762182a098406175762184a021a081738073765391436372615287a152a1a0815371a2715271403121a0849043a78173a0737653637275a184a154a1a081a471a371a27121a0) = box27686_31_gram2180_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x826186b996b896758675617597838273975385a1954185418621762182a098406175762184a021a081738073765391436372615287a152a1a0815371a2715271403121a0849043a78173a0737653637275a184a154a1a081a471a371a27121a0 box27686_31_gram2180_run0_eq (box27686_31_gram2180_run32_eq)

def box27686_31_gram2180 : Tree 12 := .close 48 0x826186b996b896758675617597838273975385a1954185418621762182a098406175762184a021a081738073765391436372615287a152a1a0815371a2715271403121a0849043a78173a0737653637275a184a154a1a081a471a371a27121a0
private theorem box27686_31_gram2180_checked : box27686_31_gram2180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2179_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2180_run (by decide +kernel)

private def box27686_31_gram2181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2179_right.bind (run row27686Orientation.signs 32 0x6372615252a1527121a076536372a27121a07653854184909840637285a1a0815371a2718541403184a021a0849043a761a5a6758173a0737653637287a175a154a1a471a371a27121a0))).map Grid.toRows)
private def box27686_31_gram2181_run0 : Option (Grid 12) := box27686_31_gram2181_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2181_run0_eq : (box27686_31_gram2179_right.bind (run row27686Orientation.signs 32 0x6372615252a1527121a076536372a27121a07653854184909840637285a1a0815371a2718541403184a021a0849043a761a5a6758173a0737653637287a175a154a1a471a371a27121a0)) = box27686_31_gram2181_run0 := by decide +kernel

private def box27686_31_gram2181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2181_run0.bind (run row27686Orientation.signs 5 0x6372615252a1527121a0))).map Grid.toRows)
private def box27686_31_gram2181_run32 : Option (Grid 12) := box27686_31_gram2181_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2181_run32_eq : (box27686_31_gram2181_run0.bind (run row27686Orientation.signs 5 0x6372615252a1527121a0)) = box27686_31_gram2181_run32 := by decide +kernel

private theorem box27686_31_gram2181_run : box27686_31_gram2179_right.bind (run row27686Orientation.signs 37 0x6372615252a1527121a076536372a27121a07653854184909840637285a1a0815371a2718541403184a021a0849043a761a5a6758173a0737653637287a175a154a1a471a371a27121a0) = box27686_31_gram2181_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x6372615252a1527121a076536372a27121a07653854184909840637285a1a0815371a2718541403184a021a0849043a761a5a6758173a0737653637287a175a154a1a471a371a27121a0 box27686_31_gram2181_run0_eq (box27686_31_gram2181_run32_eq)

private def box27686_31_gram2181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2181_run32 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2181_left : Option (Grid 12) := box27686_31_gram2181_leftRows.map Grid.ofRows
private theorem box27686_31_gram2181_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2181_run32 0 0 1 7 (-46737551794285) false = box27686_31_gram2181_left := by decide +kernel

private def box27686_31_gram2181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2181_run32 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2181_right : Option (Grid 12) := box27686_31_gram2181_rightRows.map Grid.ofRows
private theorem box27686_31_gram2181_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2181_run32 0 0 1 7 (-46737551794285) true = box27686_31_gram2181_right := by decide +kernel

private def box27686_31_gram2182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2181_left.bind (run row27686Orientation.signs 32 0x98b69675867597839753984387a185a195418541762184a021a096b861a5a675617591748493978386738173a073807398436352763287a175a184a154a1a4715471a371637153714371a2715271327197317031))).map Grid.toRows)
private def box27686_31_gram2182_run0 : Option (Grid 12) := box27686_31_gram2182_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2182_run0_eq : (box27686_31_gram2181_left.bind (run row27686Orientation.signs 32 0x98b69675867597839753984387a185a195418541762184a021a096b861a5a675617591748493978386738173a073807398436352763287a175a184a154a1a4715471a371637153714371a2715271327197317031)) = box27686_31_gram2182_run0 := by decide +kernel

private def box27686_31_gram2182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2182_run0.bind (run row27686Orientation.signs 10 0x98b69675867597839753984387a185a195418541))).map Grid.toRows)
private def box27686_31_gram2182_run32 : Option (Grid 12) := box27686_31_gram2182_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2182_run32_eq : (box27686_31_gram2182_run0.bind (run row27686Orientation.signs 10 0x98b69675867597839753984387a185a195418541)) = box27686_31_gram2182_run32 := by decide +kernel

private theorem box27686_31_gram2182_run : box27686_31_gram2181_left.bind (run row27686Orientation.signs 42 0x98b69675867597839753984387a185a195418541762184a021a096b861a5a675617591748493978386738173a073807398436352763287a175a184a154a1a4715471a371637153714371a2715271327197317031) = box27686_31_gram2182_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b69675867597839753984387a185a195418541762184a021a096b861a5a675617591748493978386738173a073807398436352763287a175a184a154a1a4715471a371637153714371a2715271327197317031 box27686_31_gram2182_run0_eq (box27686_31_gram2182_run32_eq)

def box27686_31_gram2182 : Tree 12 := .close 42 0x98b69675867597839753984387a185a195418541762184a021a096b861a5a675617591748493978386738173a073807398436352763287a175a184a154a1a4715471a371637153714371a2715271327197317031
private theorem box27686_31_gram2182_checked : box27686_31_gram2182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2181_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2182_run (by decide +kernel)

private def box27686_31_gram2183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2181_right.bind (run row27686Orientation.signs 29 0x98b6967586759783984395418541762184a021a096b88675617587a3849386738173a0739843914387a175a15471a37163714371a27170317621))).map Grid.toRows)
private def box27686_31_gram2183_run0 : Option (Grid 12) := box27686_31_gram2183_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2183_run0_eq : (box27686_31_gram2181_right.bind (run row27686Orientation.signs 29 0x98b6967586759783984395418541762184a021a096b88675617587a3849386738173a0739843914387a175a15471a37163714371a27170317621)) = box27686_31_gram2183_run0 := by decide +kernel

private theorem box27686_31_gram2183_run : box27686_31_gram2181_right.bind (run row27686Orientation.signs 29 0x98b6967586759783984395418541762184a021a096b88675617587a3849386738173a0739843914387a175a15471a37163714371a27170317621) = box27686_31_gram2183_run0 :=
  box27686_31_gram2183_run0_eq

def box27686_31_gram2183 : Tree 12 := .close 29 0x98b6967586759783984395418541762184a021a096b88675617587a3849386738173a0739843914387a175a15471a37163714371a27170317621
private theorem box27686_31_gram2183_checked : box27686_31_gram2183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2181_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2183_run (by decide +kernel)

def box27686_31_gram2181 : Tree 12 := .split 37 0x6372615252a1527121a076536372a27121a07653854184909840637285a1a0815371a2718541403184a021a0849043a761a5a6758173a0737653637287a175a154a1a471a371a27121a0 1 7 (-46737551794285) box27686_31_gram2182 box27686_31_gram2183
private theorem box27686_31_gram2181_checked : box27686_31_gram2181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2179_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2181_run box27686_31_gram2181_left_eq box27686_31_gram2181_right_eq box27686_31_gram2182_checked box27686_31_gram2183_checked

def box27686_31_gram2179 : Tree 12 := .split 13 0x76536372a081a27121a0a27121303270a0738073a37153717031 1 10 (92051113150987) box27686_31_gram2180 box27686_31_gram2181
private theorem box27686_31_gram2179_checked : box27686_31_gram2179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2178_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2179_run box27686_31_gram2179_left_eq box27686_31_gram2179_right_eq box27686_31_gram2180_checked box27686_31_gram2181_checked

private def box27686_31_gram2184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2178_right.bind (run row27686Orientation.signs 32 0xb19776536372b781b19776536372b781b183b398b793b193978381739840b398a271973184a084909840213080739143904387a1a081403184a084903270983043a78173a07380739043a3714371327187317031))).map Grid.toRows)
private def box27686_31_gram2184_run0 : Option (Grid 12) := box27686_31_gram2184_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2184_run0_eq : (box27686_31_gram2178_right.bind (run row27686Orientation.signs 32 0xb19776536372b781b19776536372b781b183b398b793b193978381739840b398a271973184a084909840213080739143904387a1a081403184a084903270983043a78173a07380739043a3714371327187317031)) = box27686_31_gram2184_run0 := by decide +kernel

private def box27686_31_gram2184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2184_run0.bind (run row27686Orientation.signs 10 0xb19776536372b781b19776536372b781b183b398))).map Grid.toRows)
private def box27686_31_gram2184_run32 : Option (Grid 12) := box27686_31_gram2184_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2184_run32_eq : (box27686_31_gram2184_run0.bind (run row27686Orientation.signs 10 0xb19776536372b781b19776536372b781b183b398)) = box27686_31_gram2184_run32 := by decide +kernel

private theorem box27686_31_gram2184_run : box27686_31_gram2178_right.bind (run row27686Orientation.signs 42 0xb19776536372b781b19776536372b781b183b398b793b193978381739840b398a271973184a084909840213080739143904387a1a081403184a084903270983043a78173a07380739043a3714371327187317031) = box27686_31_gram2184_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb19776536372b781b19776536372b781b183b398b793b193978381739840b398a271973184a084909840213080739143904387a1a081403184a084903270983043a78173a07380739043a3714371327187317031 box27686_31_gram2184_run0_eq (box27686_31_gram2184_run32_eq)

private def box27686_31_gram2184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2184_run32 0 0 1 10 (92051113150987) false).map Grid.toRows)
private def box27686_31_gram2184_left : Option (Grid 12) := box27686_31_gram2184_leftRows.map Grid.ofRows
private theorem box27686_31_gram2184_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2184_run32 0 0 1 10 (92051113150987) false = box27686_31_gram2184_left := by decide +kernel

private def box27686_31_gram2184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2184_run32 0 0 1 10 (92051113150987) true).map Grid.toRows)
private def box27686_31_gram2184_right : Option (Grid 12) := box27686_31_gram2184_rightRows.map Grid.ofRows
private theorem box27686_31_gram2184_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2184_run32 0 0 1 10 (92051113150987) true = box27686_31_gram2184_right := by decide +kernel

private def box27686_31_gram2185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2184_left.bind (run row27686Orientation.signs 32 0x97b69675b78195417621b197b1766175b792b781b28197319231762192a082a021a0a9809840b19761a5a6759783918382738173a073807376536372615287a175a184a154a152a1b781a081a471a371a27121a0))).map Grid.toRows)
private def box27686_31_gram2185_run0 : Option (Grid 12) := box27686_31_gram2185_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2185_run0_eq : (box27686_31_gram2184_left.bind (run row27686Orientation.signs 32 0x97b69675b78195417621b197b1766175b792b781b28197319231762192a082a021a0a9809840b19761a5a6759783918382738173a073807376536372615287a175a184a154a152a1b781a081a471a371a27121a0)) = box27686_31_gram2185_run0 := by decide +kernel

private def box27686_31_gram2185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2185_run0.bind (run row27686Orientation.signs 10 0x97b69675b78195417621b197b1766175b792b781))).map Grid.toRows)
private def box27686_31_gram2185_run32 : Option (Grid 12) := box27686_31_gram2185_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2185_run32_eq : (box27686_31_gram2185_run0.bind (run row27686Orientation.signs 10 0x97b69675b78195417621b197b1766175b792b781)) = box27686_31_gram2185_run32 := by decide +kernel

private theorem box27686_31_gram2185_run : box27686_31_gram2184_left.bind (run row27686Orientation.signs 42 0x97b69675b78195417621b197b1766175b792b781b28197319231762192a082a021a0a9809840b19761a5a6759783918382738173a073807376536372615287a175a184a154a152a1b781a081a471a371a27121a0) = box27686_31_gram2185_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x97b69675b78195417621b197b1766175b792b781b28197319231762192a082a021a0a9809840b19761a5a6759783918382738173a073807376536372615287a175a184a154a152a1b781a081a471a371a27121a0 box27686_31_gram2185_run0_eq (box27686_31_gram2185_run32_eq)

def box27686_31_gram2185 : Tree 12 := .close 42 0x97b69675b78195417621b197b1766175b792b781b28197319231762192a082a021a0a9809840b19761a5a6759783918382738173a073807376536372615287a175a184a154a152a1b781a081a471a371a27121a0
private theorem box27686_31_gram2185_checked : box27686_31_gram2185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2184_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2185_run (by decide +kernel)

private def box27686_31_gram2186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2184_right.bind (run row27686Orientation.signs 32 0x85628671826186b996b896758675617597838273975387a185a15271954185418621762182a021a08490984091439043615252a15371a271527184a021a043a761a5a6758173a0738073765387a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_31_gram2186_run0 : Option (Grid 12) := box27686_31_gram2186_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2186_run0_eq : (box27686_31_gram2184_right.bind (run row27686Orientation.signs 32 0x85628671826186b996b896758675617597838273975387a185a15271954185418621762182a021a08490984091439043615252a15371a271527184a021a043a761a5a6758173a0738073765387a175a154a1a471a371a271)) = box27686_31_gram2186_run0 := by decide +kernel

private def box27686_31_gram2186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2186_run0.bind (run row27686Orientation.signs 12 0x85628671826186b996b896758675617597838273975387a1))).map Grid.toRows)
private def box27686_31_gram2186_run32 : Option (Grid 12) := box27686_31_gram2186_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2186_run32_eq : (box27686_31_gram2186_run0.bind (run row27686Orientation.signs 12 0x85628671826186b996b896758675617597838273975387a1)) = box27686_31_gram2186_run32 := by decide +kernel

private theorem box27686_31_gram2186_run : box27686_31_gram2184_right.bind (run row27686Orientation.signs 44 0x85628671826186b996b896758675617597838273975387a185a15271954185418621762182a021a08490984091439043615252a15371a271527184a021a043a761a5a6758173a0738073765387a175a154a1a471a371a271) = box27686_31_gram2186_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x85628671826186b996b896758675617597838273975387a185a15271954185418621762182a021a08490984091439043615252a15371a271527184a021a043a761a5a6758173a0738073765387a175a154a1a471a371a271 box27686_31_gram2186_run0_eq (box27686_31_gram2186_run32_eq)

def box27686_31_gram2186 : Tree 12 := .close 44 0x85628671826186b996b896758675617597838273975387a185a15271954185418621762182a021a08490984091439043615252a15371a271527184a021a043a761a5a6758173a0738073765387a175a154a1a471a371a271
private theorem box27686_31_gram2186_checked : box27686_31_gram2186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2184_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2186_run (by decide +kernel)

def box27686_31_gram2184 : Tree 12 := .split 42 0xb19776536372b781b19776536372b781b183b398b793b193978381739840b398a271973184a084909840213080739143904387a1a081403184a084903270983043a78173a07380739043a3714371327187317031 1 10 (92051113150987) box27686_31_gram2185 box27686_31_gram2186
private theorem box27686_31_gram2184_checked : box27686_31_gram2184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2178_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2184_run box27686_31_gram2184_left_eq box27686_31_gram2184_right_eq box27686_31_gram2185_checked box27686_31_gram2186_checked

def box27686_31_gram2178 : Tree 12 := .split 9 0xa0814051a0738073507387a175a154a1a471 3 7 (110109546295297) box27686_31_gram2179 box27686_31_gram2184
theorem box27686_31_gram2178_checked : box27686_31_gram2178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2177_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2178_run box27686_31_gram2178_left_eq box27686_31_gram2178_right_eq box27686_31_gram2179_checked box27686_31_gram2184_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
