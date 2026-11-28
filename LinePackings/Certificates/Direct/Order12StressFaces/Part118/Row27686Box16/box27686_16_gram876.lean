module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram875_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031))).map Grid.toRows)
private def box27686_16_gram876_run0 : Option (Grid 12) := box27686_16_gram876_run0Rows.map Grid.ofRows
private theorem box27686_16_gram876_run0_eq : (box27686_16_gram875_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031)) = box27686_16_gram876_run0 := by decide +kernel

private theorem box27686_16_gram876_run : box27686_16_gram875_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031) = box27686_16_gram876_run0 :=
  box27686_16_gram876_run0_eq

private def box27686_16_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram876_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram876_left : Option (Grid 12) := box27686_16_gram876_leftRows.map Grid.ofRows
private theorem box27686_16_gram876_left_eq : splitChild? row27686Orientation.signs box27686_16_gram876_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram876_left := by decide +kernel

private def box27686_16_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram876_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram876_right : Option (Grid 12) := box27686_16_gram876_rightRows.map Grid.ofRows
private theorem box27686_16_gram876_right_eq : splitChild? row27686Orientation.signs box27686_16_gram876_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram876_right := by decide +kernel

private def box27686_16_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram876_left.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b781b2817081827187419031803184909840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a9809840b198b197917481939783b18387a1b781a08140818471973187319031b1809840b398b098b18491748193b78397839183b08381738073984387a140818471873184909840b3989174819397838173807387a184a1a27140319840917481939783a2738173217398439143b06287a184a14371403184a084903270983084a743a791748173a0738073607287a1a471a37143717031))).map Grid.toRows)
private def box27686_16_gram877_run0 : Option (Grid 12) := box27686_16_gram877_run0Rows.map Grid.ofRows
private theorem box27686_16_gram877_run0_eq : (box27686_16_gram876_left.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b781b2817081827187419031803184909840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a9809840b198b197917481939783b18387a1b781a08140818471973187319031b1809840b398b098b18491748193b78397839183b08381738073984387a140818471873184909840b3989174819397838173807387a184a1a27140319840917481939783a2738173217398439143b06287a184a14371403184a084903270983084a743a791748173a0738073607287a1a471a37143717031)) = box27686_16_gram877_run0 := by decide +kernel

private def box27686_16_gram877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram877_run0.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b781b2817081827187419031803184909840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a9809840b198b197917481939783b18387a1b781a08140818471973187319031b1809840b398b098b18491748193b78397839183b08381738073984387a140818471873184909840b3989174819397838173807387a184a1))).map Grid.toRows)
private def box27686_16_gram877_run32 : Option (Grid 12) := box27686_16_gram877_run32Rows.map Grid.ofRows
private theorem box27686_16_gram877_run32_eq : (box27686_16_gram877_run0.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b781b2817081827187419031803184909840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a9809840b198b197917481939783b18387a1b781a08140818471973187319031b1809840b398b098b18491748193b78397839183b08381738073984387a140818471873184909840b3989174819397838173807387a184a1)) = box27686_16_gram877_run32 := by decide +kernel

private def box27686_16_gram877_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram877_run32.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b781b2817081827187419031803184909840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a9809840b198b197917481939783b18387a1b781a0814081))).map Grid.toRows)
private def box27686_16_gram877_run64 : Option (Grid 12) := box27686_16_gram877_run64Rows.map Grid.ofRows
private theorem box27686_16_gram877_run64_eq : (box27686_16_gram877_run32.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b781b2817081827187419031803184909840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a9809840b198b197917481939783b18387a1b781a0814081)) = box27686_16_gram877_run64 := by decide +kernel

private def box27686_16_gram877_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram877_run64.bind (run row27686Orientation.signs 11 0x90b88073b07287a1b781b28170818271874190318031))).map Grid.toRows)
private def box27686_16_gram877_run96 : Option (Grid 12) := box27686_16_gram877_run96Rows.map Grid.ofRows
private theorem box27686_16_gram877_run96_eq : (box27686_16_gram877_run64.bind (run row27686Orientation.signs 11 0x90b88073b07287a1b781b28170818271874190318031)) = box27686_16_gram877_run96 := by decide +kernel

private theorem box27686_16_gram877_run : box27686_16_gram876_left.bind (run row27686Orientation.signs 107 0x90b88073b07287a1b781b2817081827187419031803184909840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a9809840b198b197917481939783b18387a1b781a08140818471973187319031b1809840b398b098b18491748193b78397839183b08381738073984387a140818471873184909840b3989174819397838173807387a184a1a27140319840917481939783a2738173217398439143b06287a184a14371403184a084903270983084a743a791748173a0738073607287a1a471a37143717031) = box27686_16_gram877_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0x90b88073b07287a1b781b2817081827187419031803184909840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a9809840b198b197917481939783b18387a1b781a08140818471973187319031b1809840b398b098b18491748193b78397839183b08381738073984387a140818471873184909840b3989174819397838173807387a184a1a27140319840917481939783a2738173217398439143b06287a184a14371403184a084903270983084a743a791748173a0738073607287a1a471a37143717031 box27686_16_gram877_run0_eq (run_from_eq row27686Orientation.signs 32 43 0x90b88073b07287a1b781b2817081827187419031803184909840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a9809840b198b197917481939783b18387a1b781a08140818471973187319031b1809840b398b098b18491748193b78397839183b08381738073984387a140818471873184909840b3989174819397838173807387a184a1 box27686_16_gram877_run32_eq (run_from_eq row27686Orientation.signs 32 11 0x90b88073b07287a1b781b2817081827187419031803184909840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a9809840b198b197917481939783b18387a1b781a0814081 box27686_16_gram877_run64_eq (box27686_16_gram877_run96_eq)))

def box27686_16_gram877 : Tree 12 := .close 107 0x90b88073b07287a1b781b2817081827187419031803184909840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a9809840b198b197917481939783b18387a1b781a08140818471973187319031b1809840b398b098b18491748193b78397839183b08381738073984387a140818471873184909840b3989174819397838173807387a184a1a27140319840917481939783a2738173217398439143b06287a184a14371403184a084903270983084a743a791748173a0738073607287a1a471a37143717031
private theorem box27686_16_gram877_checked : box27686_16_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram876_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram877_run (by decide +kernel)

private def box27686_16_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram876_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_16_gram878_run0 : Option (Grid 12) := box27686_16_gram878_run0Rows.map Grid.ofRows
private theorem box27686_16_gram878_run0_eq : (box27686_16_gram876_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_16_gram878_run0 := by decide +kernel

private theorem box27686_16_gram878_run : box27686_16_gram876_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_16_gram878_run0 :=
  box27686_16_gram878_run0_eq

private def box27686_16_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram878_run0 0 0 1 10 (79948863757263) false).map Grid.toRows)
private def box27686_16_gram878_left : Option (Grid 12) := box27686_16_gram878_leftRows.map Grid.ofRows
private theorem box27686_16_gram878_left_eq : splitChild? row27686Orientation.signs box27686_16_gram878_run0 0 0 1 10 (79948863757263) false = box27686_16_gram878_left := by decide +kernel

private def box27686_16_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram878_run0 0 0 1 10 (79948863757263) true).map Grid.toRows)
private def box27686_16_gram878_right : Option (Grid 12) := box27686_16_gram878_rightRows.map Grid.ofRows
private theorem box27686_16_gram878_right_eq : splitChild? row27686Orientation.signs box27686_16_gram878_run0 0 0 1 10 (79948863757263) true = box27686_16_gram878_right := by decide +kernel

private def box27686_16_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram878_left.bind (run row27686Orientation.signs 7 0x76536320607287a15471537175a1))).map Grid.toRows)
private def box27686_16_gram879_run0 : Option (Grid 12) := box27686_16_gram879_run0Rows.map Grid.ofRows
private theorem box27686_16_gram879_run0_eq : (box27686_16_gram878_left.bind (run row27686Orientation.signs 7 0x76536320607287a15471537175a1)) = box27686_16_gram879_run0 := by decide +kernel

private theorem box27686_16_gram879_run : box27686_16_gram878_left.bind (run row27686Orientation.signs 7 0x76536320607287a15471537175a1) = box27686_16_gram879_run0 :=
  box27686_16_gram879_run0_eq

private def box27686_16_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram879_run0 0 0 3 7 (93522188406797) false).map Grid.toRows)
private def box27686_16_gram879_left : Option (Grid 12) := box27686_16_gram879_leftRows.map Grid.ofRows
private theorem box27686_16_gram879_left_eq : splitChild? row27686Orientation.signs box27686_16_gram879_run0 0 0 3 7 (93522188406797) false = box27686_16_gram879_left := by decide +kernel

private def box27686_16_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram879_run0 0 0 3 7 (93522188406797) true).map Grid.toRows)
private def box27686_16_gram879_right : Option (Grid 12) := box27686_16_gram879_rightRows.map Grid.ofRows
private theorem box27686_16_gram879_right_eq : splitChild? row27686Orientation.signs box27686_16_gram879_run0 0 0 3 7 (93522188406797) true = box27686_16_gram879_right := by decide +kernel

private def box27686_16_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram879_left.bind (run row27686Orientation.signs 32 0x98b69675978386736352763287a196b863a85286a685637585a1a671867195417621617585738273917381737621983061a5978321738073a6537653635287a13270983063205273817380736072a371537170313270))).map Grid.toRows)
private def box27686_16_gram880_run0 : Option (Grid 12) := box27686_16_gram880_run0Rows.map Grid.ofRows
private theorem box27686_16_gram880_run0_eq : (box27686_16_gram879_left.bind (run row27686Orientation.signs 32 0x98b69675978386736352763287a196b863a85286a685637585a1a671867195417621617585738273917381737621983061a5978321738073a6537653635287a13270983063205273817380736072a371537170313270)) = box27686_16_gram880_run0 := by decide +kernel

private def box27686_16_gram880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram880_run0.bind (run row27686Orientation.signs 11 0x98b69675978386736352763287a196b863a85286a685))).map Grid.toRows)
private def box27686_16_gram880_run32 : Option (Grid 12) := box27686_16_gram880_run32Rows.map Grid.ofRows
private theorem box27686_16_gram880_run32_eq : (box27686_16_gram880_run0.bind (run row27686Orientation.signs 11 0x98b69675978386736352763287a196b863a85286a685)) = box27686_16_gram880_run32 := by decide +kernel

private theorem box27686_16_gram880_run : box27686_16_gram879_left.bind (run row27686Orientation.signs 43 0x98b69675978386736352763287a196b863a85286a685637585a1a671867195417621617585738273917381737621983061a5978321738073a6537653635287a13270983063205273817380736072a371537170313270) = box27686_16_gram880_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b69675978386736352763287a196b863a85286a685637585a1a671867195417621617585738273917381737621983061a5978321738073a6537653635287a13270983063205273817380736072a371537170313270 box27686_16_gram880_run0_eq (box27686_16_gram880_run32_eq)

def box27686_16_gram880 : Tree 12 := .close 43 0x98b69675978386736352763287a196b863a85286a685637585a1a671867195417621617585738273917381737621983061a5978321738073a6537653635287a13270983063205273817380736072a371537170313270
private theorem box27686_16_gram880_checked : box27686_16_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram879_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram880_run (by decide +kernel)

private def box27686_16_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram879_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762196b861759783918387a186717621983061758173807387a1762161a581732173a65376539143635287a16370327063205273817376536072a3715371437170313270))).map Grid.toRows)
private def box27686_16_gram881_run0 : Option (Grid 12) := box27686_16_gram881_run0Rows.map Grid.ofRows
private theorem box27686_16_gram881_run0_eq : (box27686_16_gram879_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762196b861759783918387a186717621983061758173807387a1762161a581732173a65376539143635287a16370327063205273817376536072a3715371437170313270)) = box27686_16_gram881_run0 := by decide +kernel

private def box27686_16_gram881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram881_run0.bind (run row27686Orientation.signs 7 0x86b996b898b696718671762196b8))).map Grid.toRows)
private def box27686_16_gram881_run32 : Option (Grid 12) := box27686_16_gram881_run32Rows.map Grid.ofRows
private theorem box27686_16_gram881_run32_eq : (box27686_16_gram881_run0.bind (run row27686Orientation.signs 7 0x86b996b898b696718671762196b8)) = box27686_16_gram881_run32 := by decide +kernel

private theorem box27686_16_gram881_run : box27686_16_gram879_right.bind (run row27686Orientation.signs 39 0x86b996b898b696718671762196b861759783918387a186717621983061758173807387a1762161a581732173a65376539143635287a16370327063205273817376536072a3715371437170313270) = box27686_16_gram881_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b696718671762196b861759783918387a186717621983061758173807387a1762161a581732173a65376539143635287a16370327063205273817376536072a3715371437170313270 box27686_16_gram881_run0_eq (box27686_16_gram881_run32_eq)

def box27686_16_gram881 : Tree 12 := .close 39 0x86b996b898b696718671762196b861759783918387a186717621983061758173807387a1762161a581732173a65376539143635287a16370327063205273817376536072a3715371437170313270
private theorem box27686_16_gram881_checked : box27686_16_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram879_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram881_run (by decide +kernel)

def box27686_16_gram879 : Tree 12 := .split 7 0x76536320607287a15471537175a1 3 7 (93522188406797) box27686_16_gram880 box27686_16_gram881
private theorem box27686_16_gram879_checked : box27686_16_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram878_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram879_run box27686_16_gram879_left_eq box27686_16_gram879_right_eq box27686_16_gram880_checked box27686_16_gram881_checked

private def box27686_16_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram878_right.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_16_gram882_run0 : Option (Grid 12) := box27686_16_gram882_run0Rows.map Grid.ofRows
private theorem box27686_16_gram882_run0_eq : (box27686_16_gram878_right.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_16_gram882_run0 := by decide +kernel

private theorem box27686_16_gram882_run : box27686_16_gram878_right.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_16_gram882_run0 :=
  box27686_16_gram882_run0_eq

private def box27686_16_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram882_run0 0 0 3 7 (93522188406797) false).map Grid.toRows)
private def box27686_16_gram882_left : Option (Grid 12) := box27686_16_gram882_leftRows.map Grid.ofRows
private theorem box27686_16_gram882_left_eq : splitChild? row27686Orientation.signs box27686_16_gram882_run0 0 0 3 7 (93522188406797) false = box27686_16_gram882_left := by decide +kernel

private def box27686_16_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram882_run0 0 0 3 7 (93522188406797) true).map Grid.toRows)
private def box27686_16_gram882_right : Option (Grid 12) := box27686_16_gram882_rightRows.map Grid.ofRows
private theorem box27686_16_gram882_right_eq : splitChild? row27686Orientation.signs box27686_16_gram882_run0 0 0 3 7 (93522188406797) true = box27686_16_gram882_right := by decide +kernel

private def box27686_16_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram882_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718671762196b88675617597838573817387a186717621983061a5817321738073a6537653635287a132706320527381736072a371537170313270))).map Grid.toRows)
private def box27686_16_gram883_run0 : Option (Grid 12) := box27686_16_gram883_run0Rows.map Grid.ofRows
private theorem box27686_16_gram883_run0_eq : (box27686_16_gram882_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718671762196b88675617597838573817387a186717621983061a5817321738073a6537653635287a132706320527381736072a371537170313270)) = box27686_16_gram883_run0 := by decide +kernel

private def box27686_16_gram883_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram883_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398))).map Grid.toRows)
private def box27686_16_gram883_run32 : Option (Grid 12) := box27686_16_gram883_run32Rows.map Grid.ofRows
private theorem box27686_16_gram883_run32_eq : (box27686_16_gram883_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398)) = box27686_16_gram883_run32 := by decide +kernel

private theorem box27686_16_gram883_run : box27686_16_gram882_left.bind (run row27686Orientation.signs 35 0x63b996b8b39898b6637596718671762196b88675617597838573817387a186717621983061a5817321738073a6537653635287a132706320527381736072a371537170313270) = box27686_16_gram883_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x63b996b8b39898b6637596718671762196b88675617597838573817387a186717621983061a5817321738073a6537653635287a132706320527381736072a371537170313270 box27686_16_gram883_run0_eq (box27686_16_gram883_run32_eq)

def box27686_16_gram883 : Tree 12 := .close 35 0x63b996b8b39898b6637596718671762196b88675617597838573817387a186717621983061a5817321738073a6537653635287a132706320527381736072a371537170313270
private theorem box27686_16_gram883_checked : box27686_16_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram882_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram883_run (by decide +kernel)

private def box27686_16_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram882_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621983096b886756175978385739173807387a186717621983061a5978381738073a6537653635287a1983063205273817321738073607287a1327081737653a371537170316320))).map Grid.toRows)
private def box27686_16_gram884_run0 : Option (Grid 12) := box27686_16_gram884_run0Rows.map Grid.ofRows
private theorem box27686_16_gram884_run0_eq : (box27686_16_gram882_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621983096b886756175978385739173807387a186717621983061a5978381738073a6537653635287a1983063205273817321738073607287a1327081737653a371537170316320)) = box27686_16_gram884_run0 := by decide +kernel

private def box27686_16_gram884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram884_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6967186717621983096b88675))).map Grid.toRows)
private def box27686_16_gram884_run32 : Option (Grid 12) := box27686_16_gram884_run32Rows.map Grid.ofRows
private theorem box27686_16_gram884_run32_eq : (box27686_16_gram884_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6967186717621983096b88675)) = box27686_16_gram884_run32 := by decide +kernel

private theorem box27686_16_gram884_run : box27686_16_gram882_right.bind (run row27686Orientation.signs 41 0x86b996b898b6967186717621983096b886756175978385739173807387a186717621983061a5978381738073a6537653635287a1983063205273817321738073607287a1327081737653a371537170316320) = box27686_16_gram884_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86b996b898b6967186717621983096b886756175978385739173807387a186717621983061a5978381738073a6537653635287a1983063205273817321738073607287a1327081737653a371537170316320 box27686_16_gram884_run0_eq (box27686_16_gram884_run32_eq)

def box27686_16_gram884 : Tree 12 := .close 41 0x86b996b898b6967186717621983096b886756175978385739173807387a186717621983061a5978381738073a6537653635287a1983063205273817321738073607287a1327081737653a371537170316320
private theorem box27686_16_gram884_checked : box27686_16_gram884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram882_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram884_run (by decide +kernel)

def box27686_16_gram882 : Tree 12 := .split 2 0x87a175a1 3 7 (93522188406797) box27686_16_gram883 box27686_16_gram884
private theorem box27686_16_gram882_checked : box27686_16_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram878_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram882_run box27686_16_gram882_left_eq box27686_16_gram882_right_eq box27686_16_gram883_checked box27686_16_gram884_checked

def box27686_16_gram878 : Tree 12 := .split 2 0x32707031 1 10 (79948863757263) box27686_16_gram879 box27686_16_gram882
private theorem box27686_16_gram878_checked : box27686_16_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram876_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram878_run box27686_16_gram878_left_eq box27686_16_gram878_right_eq box27686_16_gram879_checked box27686_16_gram882_checked

def box27686_16_gram876 : Tree 12 := .split 6 0x923097833270983080737031 1 7 (-33774600269927) box27686_16_gram877 box27686_16_gram878
theorem box27686_16_gram876_checked : box27686_16_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram875_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram876_run box27686_16_gram876_left_eq box27686_16_gram876_right_eq box27686_16_gram877_checked box27686_16_gram878_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
