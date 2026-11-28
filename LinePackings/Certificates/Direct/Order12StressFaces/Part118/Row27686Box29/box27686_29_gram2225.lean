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
private def box27686_29_gram2225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2207_right.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_29_gram2225_run0 : Option (Grid 12) := box27686_29_gram2225_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2225_run0_eq : (box27686_29_gram2207_right.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_29_gram2225_run0 := by decide +kernel

private theorem box27686_29_gram2225_run : box27686_29_gram2207_right.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_29_gram2225_run0 :=
  box27686_29_gram2225_run0_eq

private def box27686_29_gram2225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2225_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram2225_left : Option (Grid 12) := box27686_29_gram2225_leftRows.map Grid.ofRows
private theorem box27686_29_gram2225_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2225_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2225_left := by decide +kernel

private def box27686_29_gram2225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2225_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram2225_right : Option (Grid 12) := box27686_29_gram2225_rightRows.map Grid.ofRows
private theorem box27686_29_gram2225_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2225_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2225_right := by decide +kernel

private def box27686_29_gram2226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2225_left.bind (run row27686Orientation.signs 3 0x75a1a051a941))).map Grid.toRows)
private def box27686_29_gram2226_run0 : Option (Grid 12) := box27686_29_gram2226_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2226_run0_eq : (box27686_29_gram2225_left.bind (run row27686Orientation.signs 3 0x75a1a051a941)) = box27686_29_gram2226_run0 := by decide +kernel

private theorem box27686_29_gram2226_run : box27686_29_gram2225_left.bind (run row27686Orientation.signs 3 0x75a1a051a941) = box27686_29_gram2226_run0 :=
  box27686_29_gram2226_run0_eq

private def box27686_29_gram2226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2226_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2226_left : Option (Grid 12) := box27686_29_gram2226_leftRows.map Grid.ofRows
private theorem box27686_29_gram2226_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2226_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram2226_left := by decide +kernel

private def box27686_29_gram2226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2226_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2226_right : Option (Grid 12) := box27686_29_gram2226_rightRows.map Grid.ofRows
private theorem box27686_29_gram2226_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2226_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram2226_right := by decide +kernel

private def box27686_29_gram2227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2226_left.bind (run row27686Orientation.signs 32 0x9731719491749783917387a181939783917387a1917481939783917387a198a38193a983978398739173874198a0a94084a797a387a38493a983a073a34198a0a9409840974084a787a380a38493a0739853975395439143a4715471a371537143717031))).map Grid.toRows)
private def box27686_29_gram2227_run0 : Option (Grid 12) := box27686_29_gram2227_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2227_run0_eq : (box27686_29_gram2226_left.bind (run row27686Orientation.signs 32 0x9731719491749783917387a181939783917387a1917481939783917387a198a38193a983978398739173874198a0a94084a797a387a38493a983a073a34198a0a9409840974084a787a380a38493a0739853975395439143a4715471a371537143717031)) = box27686_29_gram2227_run0 := by decide +kernel

private def box27686_29_gram2227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2227_run0.bind (run row27686Orientation.signs 18 0x9731719491749783917387a181939783917387a1917481939783917387a198a38193a983))).map Grid.toRows)
private def box27686_29_gram2227_run32 : Option (Grid 12) := box27686_29_gram2227_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2227_run32_eq : (box27686_29_gram2227_run0.bind (run row27686Orientation.signs 18 0x9731719491749783917387a181939783917387a1917481939783917387a198a38193a983)) = box27686_29_gram2227_run32 := by decide +kernel

private theorem box27686_29_gram2227_run : box27686_29_gram2226_left.bind (run row27686Orientation.signs 50 0x9731719491749783917387a181939783917387a1917481939783917387a198a38193a983978398739173874198a0a94084a797a387a38493a983a073a34198a0a9409840974084a787a380a38493a0739853975395439143a4715471a371537143717031) = box27686_29_gram2227_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x9731719491749783917387a181939783917387a1917481939783917387a198a38193a983978398739173874198a0a94084a797a387a38493a983a073a34198a0a9409840974084a787a380a38493a0739853975395439143a4715471a371537143717031 box27686_29_gram2227_run0_eq (box27686_29_gram2227_run32_eq)

def box27686_29_gram2227 : Tree 12 := .close 50 0x9731719491749783917387a181939783917387a1917481939783917387a198a38193a983978398739173874198a0a94084a797a387a38493a983a073a34198a0a9409840974084a787a380a38493a0739853975395439143a4715471a371537143717031
private theorem box27686_29_gram2227_checked : box27686_29_gram2227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2226_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2227_run (by decide +kernel)

private def box27686_29_gram2228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2226_right.bind (run row27686Orientation.signs 31 0x80738471874187a181939840847184a084938193984084a787a384938073a341403198a0a940984084a787a380a3a073914375a184a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram2228_run0 : Option (Grid 12) := box27686_29_gram2228_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2228_run0_eq : (box27686_29_gram2226_right.bind (run row27686Orientation.signs 31 0x80738471874187a181939840847184a084938193984084a787a384938073a341403198a0a940984084a787a380a3a073914375a184a1a471a37143717031)) = box27686_29_gram2228_run0 := by decide +kernel

private theorem box27686_29_gram2228_run : box27686_29_gram2226_right.bind (run row27686Orientation.signs 31 0x80738471874187a181939840847184a084938193984084a787a384938073a341403198a0a940984084a787a380a3a073914375a184a1a471a37143717031) = box27686_29_gram2228_run0 :=
  box27686_29_gram2228_run0_eq

private def box27686_29_gram2228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2228_run0 0 0 3 7 (62495161038212) false).map Grid.toRows)
private def box27686_29_gram2228_left : Option (Grid 12) := box27686_29_gram2228_leftRows.map Grid.ofRows
private theorem box27686_29_gram2228_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2228_run0 0 0 3 7 (62495161038212) false = box27686_29_gram2228_left := by decide +kernel

private def box27686_29_gram2228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2228_run0 0 0 3 7 (62495161038212) true).map Grid.toRows)
private def box27686_29_gram2228_right : Option (Grid 12) := box27686_29_gram2228_rightRows.map Grid.ofRows
private theorem box27686_29_gram2228_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2228_run0 0 0 3 7 (62495161038212) true = box27686_29_gram2228_right := by decide +kernel

private def box27686_29_gram2229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2228_left.bind (run row27686Orientation.signs 32 0x7152753252b6b573b781b2818741b398b198b1849174b79381939783b18398738273917387a184a18741b398917481939783917387a184719740917481939783987352732173904387a140313270974084938193978391435371437170319840))).map Grid.toRows)
private def box27686_29_gram2229_run0 : Option (Grid 12) := box27686_29_gram2229_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2229_run0_eq : (box27686_29_gram2228_left.bind (run row27686Orientation.signs 32 0x7152753252b6b573b781b2818741b398b198b1849174b79381939783b18398738273917387a184a18741b398917481939783917387a184719740917481939783987352732173904387a140313270974084938193978391435371437170319840)) = box27686_29_gram2229_run0 := by decide +kernel

private def box27686_29_gram2229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2229_run0.bind (run row27686Orientation.signs 16 0x7152753252b6b573b781b2818741b398b198b1849174b79381939783b1839873))).map Grid.toRows)
private def box27686_29_gram2229_run32 : Option (Grid 12) := box27686_29_gram2229_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2229_run32_eq : (box27686_29_gram2229_run0.bind (run row27686Orientation.signs 16 0x7152753252b6b573b781b2818741b398b198b1849174b79381939783b1839873)) = box27686_29_gram2229_run32 := by decide +kernel

private theorem box27686_29_gram2229_run : box27686_29_gram2228_left.bind (run row27686Orientation.signs 48 0x7152753252b6b573b781b2818741b398b198b1849174b79381939783b18398738273917387a184a18741b398917481939783917387a184719740917481939783987352732173904387a140313270974084938193978391435371437170319840) = box27686_29_gram2229_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x7152753252b6b573b781b2818741b398b198b1849174b79381939783b18398738273917387a184a18741b398917481939783917387a184719740917481939783987352732173904387a140313270974084938193978391435371437170319840 box27686_29_gram2229_run0_eq (box27686_29_gram2229_run32_eq)

def box27686_29_gram2229 : Tree 12 := .close 48 0x7152753252b6b573b781b2818741b398b198b1849174b79381939783b18398738273917387a184a18741b398917481939783917387a184719740917481939783987352732173904387a140313270974084938193978391435371437170319840
private theorem box27686_29_gram2229_checked : box27686_29_gram2229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2228_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2229_run (by decide +kernel)

private def box27686_29_gram2230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2228_right.bind (run row27686Orientation.signs 32 0x7152753275a152b67194b5739173b781b2818271874184909840b398b198b1849174b7939783b18398738273807387a184a18741903184a09740b398819398739173903197409174978352732173807387a140313270819391434371327170319840))).map Grid.toRows)
private def box27686_29_gram2230_run0 : Option (Grid 12) := box27686_29_gram2230_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2230_run0_eq : (box27686_29_gram2228_right.bind (run row27686Orientation.signs 32 0x7152753275a152b67194b5739173b781b2818271874184909840b398b198b1849174b7939783b18398738273807387a184a18741903184a09740b398819398739173903197409174978352732173807387a140313270819391434371327170319840)) = box27686_29_gram2230_run0 := by decide +kernel

private def box27686_29_gram2230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2230_run0.bind (run row27686Orientation.signs 17 0x7152753275a152b67194b5739173b781b2818271874184909840b398b198b1849174))).map Grid.toRows)
private def box27686_29_gram2230_run32 : Option (Grid 12) := box27686_29_gram2230_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2230_run32_eq : (box27686_29_gram2230_run0.bind (run row27686Orientation.signs 17 0x7152753275a152b67194b5739173b781b2818271874184909840b398b198b1849174)) = box27686_29_gram2230_run32 := by decide +kernel

private theorem box27686_29_gram2230_run : box27686_29_gram2228_right.bind (run row27686Orientation.signs 49 0x7152753275a152b67194b5739173b781b2818271874184909840b398b198b1849174b7939783b18398738273807387a184a18741903184a09740b398819398739173903197409174978352732173807387a140313270819391434371327170319840) = box27686_29_gram2230_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x7152753275a152b67194b5739173b781b2818271874184909840b398b198b1849174b7939783b18398738273807387a184a18741903184a09740b398819398739173903197409174978352732173807387a140313270819391434371327170319840 box27686_29_gram2230_run0_eq (box27686_29_gram2230_run32_eq)

def box27686_29_gram2230 : Tree 12 := .close 49 0x7152753275a152b67194b5739173b781b2818271874184909840b398b198b1849174b7939783b18398738273807387a184a18741903184a09740b398819398739173903197409174978352732173807387a140313270819391434371327170319840
private theorem box27686_29_gram2230_checked : box27686_29_gram2230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2228_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2230_run (by decide +kernel)

def box27686_29_gram2228 : Tree 12 := .split 31 0x80738471874187a181939840847184a084938193984084a787a384938073a341403198a0a940984084a787a380a3a073914375a184a1a471a37143717031 3 7 (62495161038212) box27686_29_gram2229 box27686_29_gram2230
private theorem box27686_29_gram2228_checked : box27686_29_gram2228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2226_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2228_run box27686_29_gram2228_left_eq box27686_29_gram2228_right_eq box27686_29_gram2229_checked box27686_29_gram2230_checked

def box27686_29_gram2226 : Tree 12 := .split 3 0x75a1a051a941 1 7 (-84480856542188) box27686_29_gram2227 box27686_29_gram2228
private theorem box27686_29_gram2226_checked : box27686_29_gram2226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2225_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2226_run box27686_29_gram2226_left_eq box27686_29_gram2226_right_eq box27686_29_gram2227_checked box27686_29_gram2228_checked

private def box27686_29_gram2231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2225_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_29_gram2231_run0 : Option (Grid 12) := box27686_29_gram2231_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2231_run0_eq : (box27686_29_gram2225_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_29_gram2231_run0 := by decide +kernel

private theorem box27686_29_gram2231_run : box27686_29_gram2225_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_29_gram2231_run0 :=
  box27686_29_gram2231_run0_eq

private def box27686_29_gram2231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2231_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2231_left : Option (Grid 12) := box27686_29_gram2231_leftRows.map Grid.ofRows
private theorem box27686_29_gram2231_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2231_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram2231_left := by decide +kernel

private def box27686_29_gram2231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2231_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2231_right : Option (Grid 12) := box27686_29_gram2231_rightRows.map Grid.ofRows
private theorem box27686_29_gram2231_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2231_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram2231_right := by decide +kernel

private def box27686_29_gram2232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2231_left.bind (run row27686Orientation.signs 24 0x8793a05150319840974084a787a380a38493a3414031a07398539753954375a1a4715471a37163715371437132717031))).map Grid.toRows)
private def box27686_29_gram2232_run0 : Option (Grid 12) := box27686_29_gram2232_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2232_run0_eq : (box27686_29_gram2231_left.bind (run row27686Orientation.signs 24 0x8793a05150319840974084a787a380a38493a3414031a07398539753954375a1a4715471a37163715371437132717031)) = box27686_29_gram2232_run0 := by decide +kernel

private theorem box27686_29_gram2232_run : box27686_29_gram2231_left.bind (run row27686Orientation.signs 24 0x8793a05150319840974084a787a380a38493a3414031a07398539753954375a1a4715471a37163715371437132717031) = box27686_29_gram2232_run0 :=
  box27686_29_gram2232_run0_eq

private def box27686_29_gram2232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2232_run0 0 0 3 7 (62495161038212) false).map Grid.toRows)
private def box27686_29_gram2232_left : Option (Grid 12) := box27686_29_gram2232_leftRows.map Grid.ofRows
private theorem box27686_29_gram2232_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2232_run0 0 0 3 7 (62495161038212) false = box27686_29_gram2232_left := by decide +kernel

private def box27686_29_gram2232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2232_run0 0 0 3 7 (62495161038212) true).map Grid.toRows)
private def box27686_29_gram2232_right : Option (Grid 12) := box27686_29_gram2232_rightRows.map Grid.ofRows
private theorem box27686_29_gram2232_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2232_run0 0 0 3 7 (62495161038212) true = box27686_29_gram2232_right := by decide +kernel

private def box27686_29_gram2233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2232_left.bind (run row27686Orientation.signs 18 0x819398739173978387a321736372a34140313270a9408493987391439043537143717031))).map Grid.toRows)
private def box27686_29_gram2233_run0 : Option (Grid 12) := box27686_29_gram2233_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2233_run0_eq : (box27686_29_gram2232_left.bind (run row27686Orientation.signs 18 0x819398739173978387a321736372a34140313270a9408493987391439043537143717031)) = box27686_29_gram2233_run0 := by decide +kernel

private theorem box27686_29_gram2233_run : box27686_29_gram2232_left.bind (run row27686Orientation.signs 18 0x819398739173978387a321736372a34140313270a9408493987391439043537143717031) = box27686_29_gram2233_run0 :=
  box27686_29_gram2233_run0_eq

private def box27686_29_gram2233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2233_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2233_left : Option (Grid 12) := box27686_29_gram2233_leftRows.map Grid.ofRows
private theorem box27686_29_gram2233_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2233_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2233_left := by decide +kernel

private def box27686_29_gram2233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2233_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2233_right : Option (Grid 12) := box27686_29_gram2233_rightRows.map Grid.ofRows
private theorem box27686_29_gram2233_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2233_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2233_right := by decide +kernel

private def box27686_29_gram2234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2233_left.bind (run row27686Orientation.signs 32 0x21b661a5b162b2818261a62121a086b9b19861a5b184917498a396a38193a9839783b183a27382739173a073a65363525371a34184a0a940b398a675917498a387a390a3a98397835273a073807387a175a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2234_run0 : Option (Grid 12) := box27686_29_gram2234_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2234_run0_eq : (box27686_29_gram2233_left.bind (run row27686Orientation.signs 32 0x21b661a5b162b2818261a62121a086b9b19861a5b184917498a396a38193a9839783b183a27382739173a073a65363525371a34184a0a940b398a675917498a387a390a3a98397835273a073807387a175a1a471a051a341)) = box27686_29_gram2234_run0 := by decide +kernel

private def box27686_29_gram2234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2234_run0.bind (run row27686Orientation.signs 12 0x21b661a5b162b2818261a62121a086b9b19861a5b1849174))).map Grid.toRows)
private def box27686_29_gram2234_run32 : Option (Grid 12) := box27686_29_gram2234_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2234_run32_eq : (box27686_29_gram2234_run0.bind (run row27686Orientation.signs 12 0x21b661a5b162b2818261a62121a086b9b19861a5b1849174)) = box27686_29_gram2234_run32 := by decide +kernel

private theorem box27686_29_gram2234_run : box27686_29_gram2233_left.bind (run row27686Orientation.signs 44 0x21b661a5b162b2818261a62121a086b9b19861a5b184917498a396a38193a9839783b183a27382739173a073a65363525371a34184a0a940b398a675917498a387a390a3a98397835273a073807387a175a1a471a051a341) = box27686_29_gram2234_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x21b661a5b162b2818261a62121a086b9b19861a5b184917498a396a38193a9839783b183a27382739173a073a65363525371a34184a0a940b398a675917498a387a390a3a98397835273a073807387a175a1a471a051a341 box27686_29_gram2234_run0_eq (box27686_29_gram2234_run32_eq)

def box27686_29_gram2234 : Tree 12 := .close 44 0x21b661a5b162b2818261a62121a086b9b19861a5b184917498a396a38193a9839783b183a27382739173a073a65363525371a34184a0a940b398a675917498a387a390a3a98397835273a073807387a175a1a471a051a341
private theorem box27686_29_gram2234_checked : box27686_29_gram2234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2233_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2234_run (by decide +kernel)

private def box27686_29_gram2235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2233_right.bind (run row27686Orientation.signs 32 0x862186b996b861a598a396a3827363528261a621862121a03270a94086b961a598a387a396a390a3a983a27382735273a073a653635253717051a341a675527375a1a471a051))).map Grid.toRows)
private def box27686_29_gram2235_run0 : Option (Grid 12) := box27686_29_gram2235_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2235_run0_eq : (box27686_29_gram2233_right.bind (run row27686Orientation.signs 32 0x862186b996b861a598a396a3827363528261a621862121a03270a94086b961a598a387a396a390a3a983a27382735273a073a653635253717051a341a675527375a1a471a051)) = box27686_29_gram2235_run0 := by decide +kernel

private def box27686_29_gram2235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2235_run0.bind (run row27686Orientation.signs 3 0x862186b996b8))).map Grid.toRows)
private def box27686_29_gram2235_run32 : Option (Grid 12) := box27686_29_gram2235_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2235_run32_eq : (box27686_29_gram2235_run0.bind (run row27686Orientation.signs 3 0x862186b996b8)) = box27686_29_gram2235_run32 := by decide +kernel

private theorem box27686_29_gram2235_run : box27686_29_gram2233_right.bind (run row27686Orientation.signs 35 0x862186b996b861a598a396a3827363528261a621862121a03270a94086b961a598a387a396a390a3a983a27382735273a073a653635253717051a341a675527375a1a471a051) = box27686_29_gram2235_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x862186b996b861a598a396a3827363528261a621862121a03270a94086b961a598a387a396a390a3a983a27382735273a073a653635253717051a341a675527375a1a471a051 box27686_29_gram2235_run0_eq (box27686_29_gram2235_run32_eq)

def box27686_29_gram2235 : Tree 12 := .close 35 0x862186b996b861a598a396a3827363528261a621862121a03270a94086b961a598a387a396a390a3a983a27382735273a073a653635253717051a341a675527375a1a471a051
private theorem box27686_29_gram2235_checked : box27686_29_gram2235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2233_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2235_run (by decide +kernel)

def box27686_29_gram2233 : Tree 12 := .split 18 0x819398739173978387a321736372a34140313270a9408493987391439043537143717031 1 10 (136203488554297) box27686_29_gram2234 box27686_29_gram2235
private theorem box27686_29_gram2233_checked : box27686_29_gram2233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2232_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2233_run box27686_29_gram2233_left_eq box27686_29_gram2233_right_eq box27686_29_gram2234_checked box27686_29_gram2235_checked

private def box27686_29_gram2236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2232_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a62186217621984086b996b861a5967390738073a62186217621632186b961759673827376219840974061a596a3879390737632a62184a082a08073765363526152a9409740213087a3a983a2735273a07390736372a341403132709740a675879384938193987391436371537143713271705175317031))).map Grid.toRows)
private def box27686_29_gram2236_run0 : Option (Grid 12) := box27686_29_gram2236_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2236_run0_eq : (box27686_29_gram2232_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a62186217621984086b996b861a5967390738073a62186217621632186b961759673827376219840974061a596a3879390737632a62184a082a08073765363526152a9409740213087a3a983a2735273a07390736372a341403132709740a675879384938193987391436371537143713271705175317031)) = box27686_29_gram2236_run0 := by decide +kernel

private def box27686_29_gram2236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2236_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a62186217621984086b996b861a5967390738073a62186217621632186b961759673827376219840974061a596a3879390737632a62184a0))).map Grid.toRows)
private def box27686_29_gram2236_run32 : Option (Grid 12) := box27686_29_gram2236_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2236_run32_eq : (box27686_29_gram2236_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a62186217621984086b996b861a5967390738073a62186217621632186b961759673827376219840974061a596a3879390737632a62184a0)) = box27686_29_gram2236_run32 := by decide +kernel

private def box27686_29_gram2236_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2236_run32.bind (run row27686Orientation.signs 2 0x862186b9))).map Grid.toRows)
private def box27686_29_gram2236_run64 : Option (Grid 12) := box27686_29_gram2236_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2236_run64_eq : (box27686_29_gram2236_run32.bind (run row27686Orientation.signs 2 0x862186b9)) = box27686_29_gram2236_run64 := by decide +kernel

private theorem box27686_29_gram2236_run : box27686_29_gram2232_right.bind (run row27686Orientation.signs 66 0x862186b996b898b661a59671a62186217621984086b996b861a5967390738073a62186217621632186b961759673827376219840974061a596a3879390737632a62184a082a08073765363526152a9409740213087a3a983a2735273a07390736372a341403132709740a675879384938193987391436371537143713271705175317031) = box27686_29_gram2236_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x862186b996b898b661a59671a62186217621984086b996b861a5967390738073a62186217621632186b961759673827376219840974061a596a3879390737632a62184a082a08073765363526152a9409740213087a3a983a2735273a07390736372a341403132709740a675879384938193987391436371537143713271705175317031 box27686_29_gram2236_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x862186b996b898b661a59671a62186217621984086b996b861a5967390738073a62186217621632186b961759673827376219840974061a596a3879390737632a62184a0 box27686_29_gram2236_run32_eq (box27686_29_gram2236_run64_eq))

def box27686_29_gram2236 : Tree 12 := .close 66 0x862186b996b898b661a59671a62186217621984086b996b861a5967390738073a62186217621632186b961759673827376219840974061a596a3879390737632a62184a082a08073765363526152a9409740213087a3a983a2735273a07390736372a341403132709740a675879384938193987391436371537143713271705175317031
private theorem box27686_29_gram2236_checked : box27686_29_gram2236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2232_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2236_run (by decide +kernel)

def box27686_29_gram2232 : Tree 12 := .split 24 0x8793a05150319840974084a787a380a38493a3414031a07398539753954375a1a4715471a37163715371437132717031 3 7 (62495161038212) box27686_29_gram2233 box27686_29_gram2236
private theorem box27686_29_gram2232_checked : box27686_29_gram2232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2231_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2232_run box27686_29_gram2232_left_eq box27686_29_gram2232_right_eq box27686_29_gram2233_checked box27686_29_gram2236_checked

private def box27686_29_gram2237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2231_right.bind (run row27686Orientation.signs 16 0x4031984084a787a380a3a0739753954375a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram2237_run0 : Option (Grid 12) := box27686_29_gram2237_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2237_run0_eq : (box27686_29_gram2231_right.bind (run row27686Orientation.signs 16 0x4031984084a787a380a3a0739753954375a1a4715471a3716371537143717031)) = box27686_29_gram2237_run0 := by decide +kernel

private theorem box27686_29_gram2237_run : box27686_29_gram2231_right.bind (run row27686Orientation.signs 16 0x4031984084a787a380a3a0739753954375a1a4715471a3716371537143717031) = box27686_29_gram2237_run0 :=
  box27686_29_gram2237_run0_eq

private def box27686_29_gram2237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2237_run0 0 0 3 7 (62495161038212) false).map Grid.toRows)
private def box27686_29_gram2237_left : Option (Grid 12) := box27686_29_gram2237_leftRows.map Grid.ofRows
private theorem box27686_29_gram2237_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2237_run0 0 0 3 7 (62495161038212) false = box27686_29_gram2237_left := by decide +kernel

private def box27686_29_gram2237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2237_run0 0 0 3 7 (62495161038212) true).map Grid.toRows)
private def box27686_29_gram2237_right : Option (Grid 12) := box27686_29_gram2237_rightRows.map Grid.ofRows
private theorem box27686_29_gram2237_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2237_run0 0 0 3 7 (62495161038212) true = box27686_29_gram2237_right := by decide +kernel

private def box27686_29_gram2238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2237_left.bind (run row27686Orientation.signs 17 0x21735031403132709840974084a787a380a3849391436372a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2238_run0 : Option (Grid 12) := box27686_29_gram2238_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2238_run0_eq : (box27686_29_gram2237_left.bind (run row27686Orientation.signs 17 0x21735031403132709840974084a787a380a3849391436372a3715371437170313270)) = box27686_29_gram2238_run0 := by decide +kernel

private theorem box27686_29_gram2238_run : box27686_29_gram2237_left.bind (run row27686Orientation.signs 17 0x21735031403132709840974084a787a380a3849391436372a3715371437170313270) = box27686_29_gram2238_run0 :=
  box27686_29_gram2238_run0_eq

private def box27686_29_gram2238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2238_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2238_left : Option (Grid 12) := box27686_29_gram2238_leftRows.map Grid.ofRows
private theorem box27686_29_gram2238_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2238_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2238_left := by decide +kernel

private def box27686_29_gram2238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2238_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2238_right : Option (Grid 12) := box27686_29_gram2238_rightRows.map Grid.ofRows
private theorem box27686_29_gram2238_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2238_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2238_right := by decide +kernel

private def box27686_29_gram2239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2238_left.bind (run row27686Orientation.signs 32 0x716561827632826132a086b963a996b861a598a396a382736352a051a3415031a621862132a0a94086b943a761a598a387a396a390a38193a9839873a27382735273a65363525371a34132a0a940a67587a3527375a182a1a471a371a051a341))).map Grid.toRows)
private def box27686_29_gram2239_run0 : Option (Grid 12) := box27686_29_gram2239_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2239_run0_eq : (box27686_29_gram2238_left.bind (run row27686Orientation.signs 32 0x716561827632826132a086b963a996b861a598a396a382736352a051a3415031a621862132a0a94086b943a761a598a387a396a390a38193a9839873a27382735273a65363525371a34132a0a940a67587a3527375a182a1a471a371a051a341)) = box27686_29_gram2239_run0 := by decide +kernel

private def box27686_29_gram2239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2239_run0.bind (run row27686Orientation.signs 16 0x716561827632826132a086b963a996b861a598a396a382736352a051a3415031))).map Grid.toRows)
private def box27686_29_gram2239_run32 : Option (Grid 12) := box27686_29_gram2239_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2239_run32_eq : (box27686_29_gram2239_run0.bind (run row27686Orientation.signs 16 0x716561827632826132a086b963a996b861a598a396a382736352a051a3415031)) = box27686_29_gram2239_run32 := by decide +kernel

private theorem box27686_29_gram2239_run : box27686_29_gram2238_left.bind (run row27686Orientation.signs 48 0x716561827632826132a086b963a996b861a598a396a382736352a051a3415031a621862132a0a94086b943a761a598a387a396a390a38193a9839873a27382735273a65363525371a34132a0a940a67587a3527375a182a1a471a371a051a341) = box27686_29_gram2239_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x716561827632826132a086b963a996b861a598a396a382736352a051a3415031a621862132a0a94086b943a761a598a387a396a390a38193a9839873a27382735273a65363525371a34132a0a940a67587a3527375a182a1a471a371a051a341 box27686_29_gram2239_run0_eq (box27686_29_gram2239_run32_eq)

def box27686_29_gram2239 : Tree 12 := .close 48 0x716561827632826132a086b963a996b861a598a396a382736352a051a3415031a621862132a0a94086b943a761a598a387a396a390a38193a9839873a27382735273a65363525371a34132a0a940a67587a3527375a182a1a471a371a051a341
private theorem box27686_29_gram2239_checked : box27686_29_gram2239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2238_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2239_run (by decide +kernel)

private def box27686_29_gram2240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2238_right.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b996b861a587a396a3819397839873827391436352a3414031a6218621a940974086b943a761a587a396a38193a9839873a27382735273a65376539143904363525371a34132a0a94043a7a67587a3527375a182a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2240_run0 : Option (Grid 12) := box27686_29_gram2240_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2240_run0_eq : (box27686_29_gram2238_right.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b996b861a587a396a3819397839873827391436352a3414031a6218621a940974086b943a761a587a396a38193a9839873a27382735273a65376539143904363525371a34132a0a94043a7a67587a3527375a182a1a471a051a341)) = box27686_29_gram2240_run0 := by decide +kernel

private def box27686_29_gram2240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2240_run0.bind (run row27686Orientation.signs 20 0x98b69873967186217621974086b996b861a587a396a3819397839873827391436352a3414031a621))).map Grid.toRows)
private def box27686_29_gram2240_run32 : Option (Grid 12) := box27686_29_gram2240_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2240_run32_eq : (box27686_29_gram2240_run0.bind (run row27686Orientation.signs 20 0x98b69873967186217621974086b996b861a587a396a3819397839873827391436352a3414031a621)) = box27686_29_gram2240_run32 := by decide +kernel

private theorem box27686_29_gram2240_run : box27686_29_gram2238_right.bind (run row27686Orientation.signs 52 0x98b69873967186217621974086b996b861a587a396a3819397839873827391436352a3414031a6218621a940974086b943a761a587a396a38193a9839873a27382735273a65376539143904363525371a34132a0a94043a7a67587a3527375a182a1a471a051a341) = box27686_29_gram2240_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x98b69873967186217621974086b996b861a587a396a3819397839873827391436352a3414031a6218621a940974086b943a761a587a396a38193a9839873a27382735273a65376539143904363525371a34132a0a94043a7a67587a3527375a182a1a471a051a341 box27686_29_gram2240_run0_eq (box27686_29_gram2240_run32_eq)

def box27686_29_gram2240 : Tree 12 := .close 52 0x98b69873967186217621974086b996b861a587a396a3819397839873827391436352a3414031a6218621a940974086b943a761a587a396a38193a9839873a27382735273a65376539143904363525371a34132a0a94043a7a67587a3527375a182a1a471a051a341
private theorem box27686_29_gram2240_checked : box27686_29_gram2240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2238_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2240_run (by decide +kernel)

def box27686_29_gram2238 : Tree 12 := .split 17 0x21735031403132709840974084a787a380a3849391436372a3715371437170313270 1 10 (136203488554297) box27686_29_gram2239 box27686_29_gram2240
private theorem box27686_29_gram2238_checked : box27686_29_gram2238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2237_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2238_run box27686_29_gram2238_left_eq box27686_29_gram2238_right_eq box27686_29_gram2239_checked box27686_29_gram2240_checked

private def box27686_29_gram2241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2237_right.bind (run row27686Orientation.signs 21 0x81939873974021736372503140313270984084a787a38493807391439043a37163715371437132717031))).map Grid.toRows)
private def box27686_29_gram2241_run0 : Option (Grid 12) := box27686_29_gram2241_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2241_run0_eq : (box27686_29_gram2237_right.bind (run row27686Orientation.signs 21 0x81939873974021736372503140313270984084a787a38493807391439043a37163715371437132717031)) = box27686_29_gram2241_run0 := by decide +kernel

private theorem box27686_29_gram2241_run : box27686_29_gram2237_right.bind (run row27686Orientation.signs 21 0x81939873974021736372503140313270984084a787a38493807391439043a37163715371437132717031) = box27686_29_gram2241_run0 :=
  box27686_29_gram2241_run0_eq

private def box27686_29_gram2241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2241_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2241_left : Option (Grid 12) := box27686_29_gram2241_leftRows.map Grid.ofRows
private theorem box27686_29_gram2241_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2241_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2241_left := by decide +kernel

private def box27686_29_gram2241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2241_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2241_right : Option (Grid 12) := box27686_29_gram2241_rightRows.map Grid.ofRows
private theorem box27686_29_gram2241_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2241_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2241_right := by decide +kernel

private def box27686_29_gram2242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2241_left.bind (run row27686Orientation.signs 32 0x98b6967598a3978387a196719571a3418621762121a0a940974086b996b843a761a598a396a381938273765391439043635287a1a051a34150314031a6218621a94086b943a761a598a396a38193a9839873a27382735273a65391439043635287a15371a341a94043a7a67581939873527387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2242_run0 : Option (Grid 12) := box27686_29_gram2242_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2242_run0_eq : (box27686_29_gram2241_left.bind (run row27686Orientation.signs 32 0x98b6967598a3978387a196719571a3418621762121a0a940974086b996b843a761a598a396a381938273765391439043635287a1a051a34150314031a6218621a94086b943a761a598a396a38193a9839873a27382735273a65391439043635287a15371a341a94043a7a67581939873527387a175a182a1a471a371a051)) = box27686_29_gram2242_run0 := by decide +kernel

private def box27686_29_gram2242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2242_run0.bind (run row27686Orientation.signs 31 0x98b6967598a3978387a196719571a3418621762121a0a940974086b996b843a761a598a396a381938273765391439043635287a1a051a34150314031a621))).map Grid.toRows)
private def box27686_29_gram2242_run32 : Option (Grid 12) := box27686_29_gram2242_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2242_run32_eq : (box27686_29_gram2242_run0.bind (run row27686Orientation.signs 31 0x98b6967598a3978387a196719571a3418621762121a0a940974086b996b843a761a598a396a381938273765391439043635287a1a051a34150314031a621)) = box27686_29_gram2242_run32 := by decide +kernel

private theorem box27686_29_gram2242_run : box27686_29_gram2241_left.bind (run row27686Orientation.signs 63 0x98b6967598a3978387a196719571a3418621762121a0a940974086b996b843a761a598a396a381938273765391439043635287a1a051a34150314031a6218621a94086b943a761a598a396a38193a9839873a27382735273a65391439043635287a15371a341a94043a7a67581939873527387a175a182a1a471a371a051) = box27686_29_gram2242_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x98b6967598a3978387a196719571a3418621762121a0a940974086b996b843a761a598a396a381938273765391439043635287a1a051a34150314031a6218621a94086b943a761a598a396a38193a9839873a27382735273a65391439043635287a15371a341a94043a7a67581939873527387a175a182a1a471a371a051 box27686_29_gram2242_run0_eq (box27686_29_gram2242_run32_eq)

def box27686_29_gram2242 : Tree 12 := .close 63 0x98b6967598a3978387a196719571a3418621762121a0a940974086b996b843a761a598a396a381938273765391439043635287a1a051a34150314031a6218621a94086b943a761a598a396a38193a9839873a27382735273a65391439043635287a15371a341a94043a7a67581939873527387a175a182a1a471a371a051
private theorem box27686_29_gram2242_checked : box27686_29_gram2242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2241_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2242_run (by decide +kernel)

private def box27686_29_gram2243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2241_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a596759571a6218621762121a0974086b961a596a38193a9839873a2738273765391436352a051a34150314031a621a940974043a761a587a3a2735273a653904363525371a341403143a7a675527375a182a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2243_run0 : Option (Grid 12) := box27686_29_gram2243_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2243_run0_eq : (box27686_29_gram2241_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a596759571a6218621762121a0974086b961a596a38193a9839873a2738273765391436352a051a34150314031a621a940974043a761a587a3a2735273a653904363525371a341403143a7a675527375a182a1a471a371a051)) = box27686_29_gram2243_run0 := by decide +kernel

private def box27686_29_gram2243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2243_run0.bind (run row27686Orientation.signs 17 0x826186b996b898b661a596759571a6218621762121a0974086b961a596a38193a983))).map Grid.toRows)
private def box27686_29_gram2243_run32 : Option (Grid 12) := box27686_29_gram2243_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2243_run32_eq : (box27686_29_gram2243_run0.bind (run row27686Orientation.signs 17 0x826186b996b898b661a596759571a6218621762121a0974086b961a596a38193a983)) = box27686_29_gram2243_run32 := by decide +kernel

private theorem box27686_29_gram2243_run : box27686_29_gram2241_right.bind (run row27686Orientation.signs 49 0x826186b996b898b661a596759571a6218621762121a0974086b961a596a38193a9839873a2738273765391436352a051a34150314031a621a940974043a761a587a3a2735273a653904363525371a341403143a7a675527375a182a1a471a371a051) = box27686_29_gram2243_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x826186b996b898b661a596759571a6218621762121a0974086b961a596a38193a9839873a2738273765391436352a051a34150314031a621a940974043a761a587a3a2735273a653904363525371a341403143a7a675527375a182a1a471a371a051 box27686_29_gram2243_run0_eq (box27686_29_gram2243_run32_eq)

def box27686_29_gram2243 : Tree 12 := .close 49 0x826186b996b898b661a596759571a6218621762121a0974086b961a596a38193a9839873a2738273765391436352a051a34150314031a621a940974043a761a587a3a2735273a653904363525371a341403143a7a675527375a182a1a471a371a051
private theorem box27686_29_gram2243_checked : box27686_29_gram2243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2241_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2243_run (by decide +kernel)

def box27686_29_gram2241 : Tree 12 := .split 21 0x81939873974021736372503140313270984084a787a38493807391439043a37163715371437132717031 1 10 (136203488554297) box27686_29_gram2242 box27686_29_gram2243
private theorem box27686_29_gram2241_checked : box27686_29_gram2241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2237_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2241_run box27686_29_gram2241_left_eq box27686_29_gram2241_right_eq box27686_29_gram2242_checked box27686_29_gram2243_checked

def box27686_29_gram2237 : Tree 12 := .split 16 0x4031984084a787a380a3a0739753954375a1a4715471a3716371537143717031 3 7 (62495161038212) box27686_29_gram2238 box27686_29_gram2241
private theorem box27686_29_gram2237_checked : box27686_29_gram2237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2231_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2237_run box27686_29_gram2237_left_eq box27686_29_gram2237_right_eq box27686_29_gram2238_checked box27686_29_gram2241_checked

def box27686_29_gram2231 : Tree 12 := .split 1 0x75a1 1 7 (-84480856542188) box27686_29_gram2232 box27686_29_gram2237
private theorem box27686_29_gram2231_checked : box27686_29_gram2231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2225_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2231_run box27686_29_gram2231_left_eq box27686_29_gram2231_right_eq box27686_29_gram2232_checked box27686_29_gram2237_checked

def box27686_29_gram2225 : Tree 12 := .split 4 0x4031507343717031 1 10 (130578416770589) box27686_29_gram2226 box27686_29_gram2231
theorem box27686_29_gram2225_checked : box27686_29_gram2225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2207_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2225_run box27686_29_gram2225_left_eq box27686_29_gram2225_right_eq box27686_29_gram2226_checked box27686_29_gram2231_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
