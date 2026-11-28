module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram276_right.bind (run row27686Orientation.signs 3 0x9541a93175a3))).map Grid.toRows)
private def box27686_5_gram284_run0 : Option (Grid 12) := box27686_5_gram284_run0Rows.map Grid.ofRows
private theorem box27686_5_gram284_run0_eq : (box27686_5_gram276_right.bind (run row27686Orientation.signs 3 0x9541a93175a3)) = box27686_5_gram284_run0 := by decide +kernel

private theorem box27686_5_gram284_run : box27686_5_gram276_right.bind (run row27686Orientation.signs 3 0x9541a93175a3) = box27686_5_gram284_run0 :=
  box27686_5_gram284_run0_eq

private def box27686_5_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram284_run0 0 0 1 7 (-87017731008460) false).map Grid.toRows)
private def box27686_5_gram284_left : Option (Grid 12) := box27686_5_gram284_leftRows.map Grid.ofRows
private theorem box27686_5_gram284_left_eq : splitChild? row27686Orientation.signs box27686_5_gram284_run0 0 0 1 7 (-87017731008460) false = box27686_5_gram284_left := by decide +kernel

private def box27686_5_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram284_run0 0 0 1 7 (-87017731008460) true).map Grid.toRows)
private def box27686_5_gram284_right : Option (Grid 12) := box27686_5_gram284_rightRows.map Grid.ofRows
private theorem box27686_5_gram284_right_eq : splitChild? row27686Orientation.signs box27686_5_gram284_run0 0 0 1 7 (-87017731008460) true = box27686_5_gram284_right := by decide +kernel

private def box27686_5_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram284_left.bind (run row27686Orientation.signs 9 0x92305041a931a03140313270a17391434371))).map Grid.toRows)
private def box27686_5_gram285_run0 : Option (Grid 12) := box27686_5_gram285_run0Rows.map Grid.ofRows
private theorem box27686_5_gram285_run0_eq : (box27686_5_gram284_left.bind (run row27686Orientation.signs 9 0x92305041a931a03140313270a17391434371)) = box27686_5_gram285_run0 := by decide +kernel

private theorem box27686_5_gram285_run : box27686_5_gram284_left.bind (run row27686Orientation.signs 9 0x92305041a931a03140313270a17391434371) = box27686_5_gram285_run0 :=
  box27686_5_gram285_run0_eq

private def box27686_5_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram285_run0 0 0 1 10 (177749909001010) false).map Grid.toRows)
private def box27686_5_gram285_left : Option (Grid 12) := box27686_5_gram285_leftRows.map Grid.ofRows
private theorem box27686_5_gram285_left_eq : splitChild? row27686Orientation.signs box27686_5_gram285_run0 0 0 1 10 (177749909001010) false = box27686_5_gram285_left := by decide +kernel

private def box27686_5_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram285_run0 0 0 1 10 (177749909001010) true).map Grid.toRows)
private def box27686_5_gram285_right : Option (Grid 12) := box27686_5_gram285_rightRows.map Grid.ofRows
private theorem box27686_5_gram285_right_eq : splitChild? row27686Orientation.signs box27686_5_gram285_run0 0 0 1 10 (177749909001010) true = box27686_5_gram285_right := by decide +kernel

private def box27686_5_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram285_left.bind (run row27686Orientation.signs 8 0x849398a387a3a341a94087a1a471a051))).map Grid.toRows)
private def box27686_5_gram286_run0 : Option (Grid 12) := box27686_5_gram286_run0Rows.map Grid.ofRows
private theorem box27686_5_gram286_run0_eq : (box27686_5_gram285_left.bind (run row27686Orientation.signs 8 0x849398a387a3a341a94087a1a471a051)) = box27686_5_gram286_run0 := by decide +kernel

private theorem box27686_5_gram286_run : box27686_5_gram285_left.bind (run row27686Orientation.signs 8 0x849398a387a3a341a94087a1a471a051) = box27686_5_gram286_run0 :=
  box27686_5_gram286_run0_eq

private def box27686_5_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram286_run0 0 0 3 7 (-634304358320) false).map Grid.toRows)
private def box27686_5_gram286_left : Option (Grid 12) := box27686_5_gram286_leftRows.map Grid.ofRows
private theorem box27686_5_gram286_left_eq : splitChild? row27686Orientation.signs box27686_5_gram286_run0 0 0 3 7 (-634304358320) false = box27686_5_gram286_left := by decide +kernel

private def box27686_5_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram286_run0 0 0 3 7 (-634304358320) true).map Grid.toRows)
private def box27686_5_gram286_right : Option (Grid 12) := box27686_5_gram286_rightRows.map Grid.ofRows
private theorem box27686_5_gram286_right_eq : splitChild? row27686Orientation.signs box27686_5_gram286_run0 0 0 3 7 (-634304358320) true = box27686_5_gram286_right := by decide +kernel

private def box27686_5_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram286_left.bind (run row27686Orientation.signs 13 0x984080a3849384719741a0414031984084a787a3807343717031))).map Grid.toRows)
private def box27686_5_gram287_run0 : Option (Grid 12) := box27686_5_gram287_run0Rows.map Grid.ofRows
private theorem box27686_5_gram287_run0_eq : (box27686_5_gram286_left.bind (run row27686Orientation.signs 13 0x984080a3849384719741a0414031984084a787a3807343717031)) = box27686_5_gram287_run0 := by decide +kernel

private theorem box27686_5_gram287_run : box27686_5_gram286_left.bind (run row27686Orientation.signs 13 0x984080a3849384719741a0414031984084a787a3807343717031) = box27686_5_gram287_run0 :=
  box27686_5_gram287_run0_eq

private def box27686_5_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram287_run0 0 0 1 7 (-98805576993545) false).map Grid.toRows)
private def box27686_5_gram287_left : Option (Grid 12) := box27686_5_gram287_leftRows.map Grid.ofRows
private theorem box27686_5_gram287_left_eq : splitChild? row27686Orientation.signs box27686_5_gram287_run0 0 0 1 7 (-98805576993545) false = box27686_5_gram287_left := by decide +kernel

private def box27686_5_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram287_run0 0 0 1 7 (-98805576993545) true).map Grid.toRows)
private def box27686_5_gram287_right : Option (Grid 12) := box27686_5_gram287_rightRows.map Grid.ofRows
private theorem box27686_5_gram287_right_eq : splitChild? row27686Orientation.signs box27686_5_gram287_run0 0 0 1 7 (-98805576993545) true = box27686_5_gram287_right := by decide +kernel

private def box27686_5_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram287_left.bind (run row27686Orientation.signs 16 0x52b6b2a3b5735273b398b79475a3b78397839873a2733270974087a3a3717031))).map Grid.toRows)
private def box27686_5_gram288_run0 : Option (Grid 12) := box27686_5_gram288_run0Rows.map Grid.ofRows
private theorem box27686_5_gram288_run0_eq : (box27686_5_gram287_left.bind (run row27686Orientation.signs 16 0x52b6b2a3b5735273b398b79475a3b78397839873a2733270974087a3a3717031)) = box27686_5_gram288_run0 := by decide +kernel

private theorem box27686_5_gram288_run : box27686_5_gram287_left.bind (run row27686Orientation.signs 16 0x52b6b2a3b5735273b398b79475a3b78397839873a2733270974087a3a3717031) = box27686_5_gram288_run0 :=
  box27686_5_gram288_run0_eq

def box27686_5_gram288 : Tree 12 := .close 16 0x52b6b2a3b5735273b398b79475a3b78397839873a2733270974087a3a3717031
private theorem box27686_5_gram288_checked : box27686_5_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram287_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram288_run (by decide +kernel)

private def box27686_5_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram287_right.bind (run row27686Orientation.signs 32 0x75b3b793b783b3a2b562ba3252b6b265b2a3ba83b573a273527332a09740b398b79475a3b78397839873a27353718741a04140313270974087a375a390a38493a983a073a471a371537143717031))).map Grid.toRows)
private def box27686_5_gram289_run0 : Option (Grid 12) := box27686_5_gram289_run0Rows.map Grid.ofRows
private theorem box27686_5_gram289_run0_eq : (box27686_5_gram287_right.bind (run row27686Orientation.signs 32 0x75b3b793b783b3a2b562ba3252b6b265b2a3ba83b573a273527332a09740b398b79475a3b78397839873a27353718741a04140313270974087a375a390a38493a983a073a471a371537143717031)) = box27686_5_gram289_run0 := by decide +kernel

private def box27686_5_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram289_run0.bind (run row27686Orientation.signs 7 0x75b3b793b783b3a2b562ba3252b6))).map Grid.toRows)
private def box27686_5_gram289_run32 : Option (Grid 12) := box27686_5_gram289_run32Rows.map Grid.ofRows
private theorem box27686_5_gram289_run32_eq : (box27686_5_gram289_run0.bind (run row27686Orientation.signs 7 0x75b3b793b783b3a2b562ba3252b6)) = box27686_5_gram289_run32 := by decide +kernel

private theorem box27686_5_gram289_run : box27686_5_gram287_right.bind (run row27686Orientation.signs 39 0x75b3b793b783b3a2b562ba3252b6b265b2a3ba83b573a273527332a09740b398b79475a3b78397839873a27353718741a04140313270974087a375a390a38493a983a073a471a371537143717031) = box27686_5_gram289_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x75b3b793b783b3a2b562ba3252b6b265b2a3ba83b573a273527332a09740b398b79475a3b78397839873a27353718741a04140313270974087a375a390a38493a983a073a471a371537143717031 box27686_5_gram289_run0_eq (box27686_5_gram289_run32_eq)

def box27686_5_gram289 : Tree 12 := .close 39 0x75b3b793b783b3a2b562ba3252b6b265b2a3ba83b573a273527332a09740b398b79475a3b78397839873a27353718741a04140313270974087a375a390a38493a983a073a471a371537143717031
private theorem box27686_5_gram289_checked : box27686_5_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram287_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram289_run (by decide +kernel)

def box27686_5_gram287 : Tree 12 := .split 13 0x984080a3849384719741a0414031984084a787a3807343717031 1 7 (-98805576993545) box27686_5_gram288 box27686_5_gram289
private theorem box27686_5_gram287_checked : box27686_5_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram286_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram287_run box27686_5_gram287_left_eq box27686_5_gram287_right_eq box27686_5_gram288_checked box27686_5_gram289_checked

private def box27686_5_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram286_right.bind (run row27686Orientation.signs 11 0x984084939783984084938471984084a787a380737031))).map Grid.toRows)
private def box27686_5_gram290_run0 : Option (Grid 12) := box27686_5_gram290_run0Rows.map Grid.ofRows
private theorem box27686_5_gram290_run0_eq : (box27686_5_gram286_right.bind (run row27686Orientation.signs 11 0x984084939783984084938471984084a787a380737031)) = box27686_5_gram290_run0 := by decide +kernel

private theorem box27686_5_gram290_run : box27686_5_gram286_right.bind (run row27686Orientation.signs 11 0x984084939783984084938471984084a787a380737031) = box27686_5_gram290_run0 :=
  box27686_5_gram290_run0_eq

private def box27686_5_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram290_run0 0 0 1 7 (-98805576993545) false).map Grid.toRows)
private def box27686_5_gram290_left : Option (Grid 12) := box27686_5_gram290_leftRows.map Grid.ofRows
private theorem box27686_5_gram290_left_eq : splitChild? row27686Orientation.signs box27686_5_gram290_run0 0 0 1 7 (-98805576993545) false = box27686_5_gram290_left := by decide +kernel

private def box27686_5_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram290_run0 0 0 1 7 (-98805576993545) true).map Grid.toRows)
private def box27686_5_gram290_right : Option (Grid 12) := box27686_5_gram290_rightRows.map Grid.ofRows
private theorem box27686_5_gram290_right_eq : splitChild? row27686Orientation.signs box27686_5_gram290_run0 0 0 1 7 (-98805576993545) true = box27686_5_gram290_right := by decide +kernel

private def box27686_5_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram290_left.bind (run row27686Orientation.signs 32 0xb25353b2b562b352b532b2a8b39852b6b265b2a39873b5738273b792ba3292a0a9409740b39852b6b375b265b2a38793b7839873b57352739073a05150319740b398b79492a38793b78397839873a27390735371874140313270a940974087a375a38493a9835073a4718471a371437197317031))).map Grid.toRows)
private def box27686_5_gram291_run0 : Option (Grid 12) := box27686_5_gram291_run0Rows.map Grid.ofRows
private theorem box27686_5_gram291_run0_eq : (box27686_5_gram290_left.bind (run row27686Orientation.signs 32 0xb25353b2b562b352b532b2a8b39852b6b265b2a39873b5738273b792ba3292a0a9409740b39852b6b375b265b2a38793b7839873b57352739073a05150319740b398b79492a38793b78397839873a27390735371874140313270a940974087a375a38493a9835073a4718471a371437197317031)) = box27686_5_gram291_run0 := by decide +kernel

private def box27686_5_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram291_run0.bind (run row27686Orientation.signs 26 0xb25353b2b562b352b532b2a8b39852b6b265b2a39873b5738273b792ba3292a0a9409740b39852b6b375b265b2a38793b7839873))).map Grid.toRows)
private def box27686_5_gram291_run32 : Option (Grid 12) := box27686_5_gram291_run32Rows.map Grid.ofRows
private theorem box27686_5_gram291_run32_eq : (box27686_5_gram291_run0.bind (run row27686Orientation.signs 26 0xb25353b2b562b352b532b2a8b39852b6b265b2a39873b5738273b792ba3292a0a9409740b39852b6b375b265b2a38793b7839873)) = box27686_5_gram291_run32 := by decide +kernel

private theorem box27686_5_gram291_run : box27686_5_gram290_left.bind (run row27686Orientation.signs 58 0xb25353b2b562b352b532b2a8b39852b6b265b2a39873b5738273b792ba3292a0a9409740b39852b6b375b265b2a38793b7839873b57352739073a05150319740b398b79492a38793b78397839873a27390735371874140313270a940974087a375a38493a9835073a4718471a371437197317031) = box27686_5_gram291_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xb25353b2b562b352b532b2a8b39852b6b265b2a39873b5738273b792ba3292a0a9409740b39852b6b375b265b2a38793b7839873b57352739073a05150319740b398b79492a38793b78397839873a27390735371874140313270a940974087a375a38493a9835073a4718471a371437197317031 box27686_5_gram291_run0_eq (box27686_5_gram291_run32_eq)

def box27686_5_gram291 : Tree 12 := .close 58 0xb25353b2b562b352b532b2a8b39852b6b265b2a39873b5738273b792ba3292a0a9409740b39852b6b375b265b2a38793b7839873b57352739073a05150319740b398b79492a38793b78397839873a27390735371874140313270a940974087a375a38493a9835073a4718471a371437197317031
private theorem box27686_5_gram291_checked : box27686_5_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram290_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram291_run (by decide +kernel)

private def box27686_5_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram290_right.bind (run row27686Orientation.signs 32 0xa965a69396836372956276919681a651862186b996b861a592a39671a651a621862161a59573827376a2a62192a061a5879398732173a6536352a051503132a0a940974091409783a273527350736372537140313270a67587a375a3a0739143a471a37163715371437197417031))).map Grid.toRows)
private def box27686_5_gram292_run0 : Option (Grid 12) := box27686_5_gram292_run0Rows.map Grid.ofRows
private theorem box27686_5_gram292_run0_eq : (box27686_5_gram290_right.bind (run row27686Orientation.signs 32 0xa965a69396836372956276919681a651862186b996b861a592a39671a651a621862161a59573827376a2a62192a061a5879398732173a6536352a051503132a0a940974091409783a273527350736372537140313270a67587a375a3a0739143a471a37163715371437197417031)) = box27686_5_gram292_run0 := by decide +kernel

private def box27686_5_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram292_run0.bind (run row27686Orientation.signs 23 0xa965a69396836372956276919681a651862186b996b861a592a39671a651a621862161a59573827376a2a62192a0))).map Grid.toRows)
private def box27686_5_gram292_run32 : Option (Grid 12) := box27686_5_gram292_run32Rows.map Grid.ofRows
private theorem box27686_5_gram292_run32_eq : (box27686_5_gram292_run0.bind (run row27686Orientation.signs 23 0xa965a69396836372956276919681a651862186b996b861a592a39671a651a621862161a59573827376a2a62192a0)) = box27686_5_gram292_run32 := by decide +kernel

private theorem box27686_5_gram292_run : box27686_5_gram290_right.bind (run row27686Orientation.signs 55 0xa965a69396836372956276919681a651862186b996b861a592a39671a651a621862161a59573827376a2a62192a061a5879398732173a6536352a051503132a0a940974091409783a273527350736372537140313270a67587a375a3a0739143a471a37163715371437197417031) = box27686_5_gram292_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa965a69396836372956276919681a651862186b996b861a592a39671a651a621862161a59573827376a2a62192a061a5879398732173a6536352a051503132a0a940974091409783a273527350736372537140313270a67587a375a3a0739143a471a37163715371437197417031 box27686_5_gram292_run0_eq (box27686_5_gram292_run32_eq)

def box27686_5_gram292 : Tree 12 := .close 55 0xa965a69396836372956276919681a651862186b996b861a592a39671a651a621862161a59573827376a2a62192a061a5879398732173a6536352a051503132a0a940974091409783a273527350736372537140313270a67587a375a3a0739143a471a37163715371437197417031
private theorem box27686_5_gram292_checked : box27686_5_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram290_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram292_run (by decide +kernel)

def box27686_5_gram290 : Tree 12 := .split 11 0x984084939783984084938471984084a787a380737031 1 7 (-98805576993545) box27686_5_gram291 box27686_5_gram292
private theorem box27686_5_gram290_checked : box27686_5_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram286_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram290_run box27686_5_gram290_left_eq box27686_5_gram290_right_eq box27686_5_gram291_checked box27686_5_gram292_checked

def box27686_5_gram286 : Tree 12 := .split 8 0x849398a387a3a341a94087a1a471a051 3 7 (-634304358320) box27686_5_gram287 box27686_5_gram290
private theorem box27686_5_gram286_checked : box27686_5_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram285_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram286_run box27686_5_gram286_left_eq box27686_5_gram286_right_eq box27686_5_gram287_checked box27686_5_gram290_checked

private def box27686_5_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram285_right.bind (run row27686Orientation.signs 32 0x73b5b795b785b394b58475a3b793b4938493b7839573857384715471537143717341974043b9b485b375b79497a387a375a381a371a38493a983b783b573857387a185a173a184715471a371537143717031a9409840b7a884a781a787a375a371a380a3b783a17387a173a1a371a451a431a031))).map Grid.toRows)
private def box27686_5_gram293_run0 : Option (Grid 12) := box27686_5_gram293_run0Rows.map Grid.ofRows
private theorem box27686_5_gram293_run0_eq : (box27686_5_gram285_right.bind (run row27686Orientation.signs 32 0x73b5b795b785b394b58475a3b793b4938493b7839573857384715471537143717341974043b9b485b375b79497a387a375a381a371a38493a983b783b573857387a185a173a184715471a371537143717031a9409840b7a884a781a787a375a371a380a3b783a17387a173a1a371a451a431a031)) = box27686_5_gram293_run0 := by decide +kernel

private def box27686_5_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram293_run0.bind (run row27686Orientation.signs 26 0x73b5b795b785b394b58475a3b793b4938493b7839573857384715471537143717341974043b9b485b375b79497a387a375a381a3))).map Grid.toRows)
private def box27686_5_gram293_run32 : Option (Grid 12) := box27686_5_gram293_run32Rows.map Grid.ofRows
private theorem box27686_5_gram293_run32_eq : (box27686_5_gram293_run0.bind (run row27686Orientation.signs 26 0x73b5b795b785b394b58475a3b793b4938493b7839573857384715471537143717341974043b9b485b375b79497a387a375a381a3)) = box27686_5_gram293_run32 := by decide +kernel

private theorem box27686_5_gram293_run : box27686_5_gram285_right.bind (run row27686Orientation.signs 58 0x73b5b795b785b394b58475a3b793b4938493b7839573857384715471537143717341974043b9b485b375b79497a387a375a381a371a38493a983b783b573857387a185a173a184715471a371537143717031a9409840b7a884a781a787a375a371a380a3b783a17387a173a1a371a451a431a031) = box27686_5_gram293_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x73b5b795b785b394b58475a3b793b4938493b7839573857384715471537143717341974043b9b485b375b79497a387a375a381a371a38493a983b783b573857387a185a173a184715471a371537143717031a9409840b7a884a781a787a375a371a380a3b783a17387a173a1a371a451a431a031 box27686_5_gram293_run0_eq (box27686_5_gram293_run32_eq)

def box27686_5_gram293 : Tree 12 := .close 58 0x73b5b795b785b394b58475a3b793b4938493b7839573857384715471537143717341974043b9b485b375b79497a387a375a381a371a38493a983b783b573857387a185a173a184715471a371537143717031a9409840b7a884a781a787a375a371a380a3b783a17387a173a1a371a451a431a031
private theorem box27686_5_gram293_checked : box27686_5_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram285_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram293_run (by decide +kernel)

def box27686_5_gram285 : Tree 12 := .split 9 0x92305041a931a03140313270a17391434371 1 10 (177749909001010) box27686_5_gram286 box27686_5_gram293
private theorem box27686_5_gram285_checked : box27686_5_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram284_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram285_run box27686_5_gram285_left_eq box27686_5_gram285_right_eq box27686_5_gram286_checked box27686_5_gram293_checked

private def box27686_5_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram284_right.bind (run row27686Orientation.signs 32 0xa653635232105273217321303210217321303210213063203210a1732173605221303210527321735073503140313270923075a39143a471a371537143717031))).map Grid.toRows)
private def box27686_5_gram294_run0 : Option (Grid 12) := box27686_5_gram294_run0Rows.map Grid.ofRows
private theorem box27686_5_gram294_run0_eq : (box27686_5_gram284_right.bind (run row27686Orientation.signs 32 0xa653635232105273217321303210217321303210213063203210a1732173605221303210527321735073503140313270923075a39143a471a371537143717031)) = box27686_5_gram294_run0 := by decide +kernel

private theorem box27686_5_gram294_run : box27686_5_gram284_right.bind (run row27686Orientation.signs 32 0xa653635232105273217321303210217321303210213063203210a1732173605221303210527321735073503140313270923075a39143a471a371537143717031) = box27686_5_gram294_run0 :=
  box27686_5_gram294_run0_eq

private def box27686_5_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram294_run0 0 0 1 10 (171842056428148) false).map Grid.toRows)
private def box27686_5_gram294_left : Option (Grid 12) := box27686_5_gram294_leftRows.map Grid.ofRows
private theorem box27686_5_gram294_left_eq : splitChild? row27686Orientation.signs box27686_5_gram294_run0 0 0 1 10 (171842056428148) false = box27686_5_gram294_left := by decide +kernel

private def box27686_5_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram294_run0 0 0 1 10 (171842056428148) true).map Grid.toRows)
private def box27686_5_gram294_right : Option (Grid 12) := box27686_5_gram294_rightRows.map Grid.ofRows
private theorem box27686_5_gram294_right_eq : splitChild? row27686Orientation.signs box27686_5_gram294_run0 0 0 1 10 (171842056428148) true = box27686_5_gram294_right := by decide +kernel

private def box27686_5_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram294_left.bind (run row27686Orientation.signs 32 0xa651a94061a590a3a651a051a621321061a580a350a38493a27321738471a031a621a94098402130321061a5a67587a375a321738471a051a341a031a6212130321084a761a5a67587a380a350a3a2732173807387a1a471a051a341a0312130))).map Grid.toRows)
private def box27686_5_gram295_run0 : Option (Grid 12) := box27686_5_gram295_run0Rows.map Grid.ofRows
private theorem box27686_5_gram295_run0_eq : (box27686_5_gram294_left.bind (run row27686Orientation.signs 32 0xa651a94061a590a3a651a051a621321061a580a350a38493a27321738471a031a621a94098402130321061a5a67587a375a321738471a051a341a031a6212130321084a761a5a67587a380a350a3a2732173807387a1a471a051a341a0312130)) = box27686_5_gram295_run0 := by decide +kernel

private def box27686_5_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram295_run0.bind (run row27686Orientation.signs 16 0xa651a94061a590a3a651a051a621321061a580a350a38493a27321738471a031))).map Grid.toRows)
private def box27686_5_gram295_run32 : Option (Grid 12) := box27686_5_gram295_run32Rows.map Grid.ofRows
private theorem box27686_5_gram295_run32_eq : (box27686_5_gram295_run0.bind (run row27686Orientation.signs 16 0xa651a94061a590a3a651a051a621321061a580a350a38493a27321738471a031)) = box27686_5_gram295_run32 := by decide +kernel

private theorem box27686_5_gram295_run : box27686_5_gram294_left.bind (run row27686Orientation.signs 48 0xa651a94061a590a3a651a051a621321061a580a350a38493a27321738471a031a621a94098402130321061a5a67587a375a321738471a051a341a031a6212130321084a761a5a67587a380a350a3a2732173807387a1a471a051a341a0312130) = box27686_5_gram295_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xa651a94061a590a3a651a051a621321061a580a350a38493a27321738471a031a621a94098402130321061a5a67587a375a321738471a051a341a031a6212130321084a761a5a67587a380a350a3a2732173807387a1a471a051a341a0312130 box27686_5_gram295_run0_eq (box27686_5_gram295_run32_eq)

private def box27686_5_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram295_run32 0 0 3 7 (-634304358320) false).map Grid.toRows)
private def box27686_5_gram295_left : Option (Grid 12) := box27686_5_gram295_leftRows.map Grid.ofRows
private theorem box27686_5_gram295_left_eq : splitChild? row27686Orientation.signs box27686_5_gram295_run32 0 0 3 7 (-634304358320) false = box27686_5_gram295_left := by decide +kernel

private def box27686_5_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram295_run32 0 0 3 7 (-634304358320) true).map Grid.toRows)
private def box27686_5_gram295_right : Option (Grid 12) := box27686_5_gram295_rightRows.map Grid.ofRows
private theorem box27686_5_gram295_right_eq : splitChild? row27686Orientation.signs box27686_5_gram295_run32 0 0 3 7 (-634304358320) true = box27686_5_gram295_right := by decide +kernel

private def box27686_5_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram295_left.bind (run row27686Orientation.signs 32 0xa651a690619060a996b898b66052a65150318621a940984021309610321061a590a380a3827352732173605282a184715371a03150314031a62132a0a9402130321087a375a390a38493a27352732173a07380739143a371537143717031))).map Grid.toRows)
private def box27686_5_gram296_run0 : Option (Grid 12) := box27686_5_gram296_run0Rows.map Grid.ofRows
private theorem box27686_5_gram296_run0_eq : (box27686_5_gram295_left.bind (run row27686Orientation.signs 32 0xa651a690619060a996b898b66052a65150318621a940984021309610321061a590a380a3827352732173605282a184715371a03150314031a62132a0a9402130321087a375a390a38493a27352732173a07380739143a371537143717031)) = box27686_5_gram296_run0 := by decide +kernel

private def box27686_5_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram296_run0.bind (run row27686Orientation.signs 15 0xa651a690619060a996b898b66052a65150318621a9409840213096103210))).map Grid.toRows)
private def box27686_5_gram296_run32 : Option (Grid 12) := box27686_5_gram296_run32Rows.map Grid.ofRows
private theorem box27686_5_gram296_run32_eq : (box27686_5_gram296_run0.bind (run row27686Orientation.signs 15 0xa651a690619060a996b898b66052a65150318621a9409840213096103210)) = box27686_5_gram296_run32 := by decide +kernel

private theorem box27686_5_gram296_run : box27686_5_gram295_left.bind (run row27686Orientation.signs 47 0xa651a690619060a996b898b66052a65150318621a940984021309610321061a590a380a3827352732173605282a184715371a03150314031a62132a0a9402130321087a375a390a38493a27352732173a07380739143a371537143717031) = box27686_5_gram296_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa651a690619060a996b898b66052a65150318621a940984021309610321061a590a380a3827352732173605282a184715371a03150314031a62132a0a9402130321087a375a390a38493a27352732173a07380739143a371537143717031 box27686_5_gram296_run0_eq (box27686_5_gram296_run32_eq)

def box27686_5_gram296 : Tree 12 := .close 47 0xa651a690619060a996b898b66052a65150318621a940984021309610321061a590a380a3827352732173605282a184715371a03150314031a62132a0a9402130321087a375a390a38493a27352732173a07380739143a371537143717031
private theorem box27686_5_gram296_checked : box27686_5_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram295_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram296_run (by decide +kernel)

private def box27686_5_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram295_right.bind (run row27686Orientation.signs 32 0x9265957492a39683a27352739753a38295626371986182618621632192a032a0a94091402130961086b996b898b661a597a392a390a3a2738273527321736052763282a1a651a051862132a0a690a94098402130961086b996b861a590a380a38493a273827352732173507391436352605282a184715471a651a051a031a621862132a0a94098402130961043a761a587a375a390a380a38493a273827352732173a073507391436052703282a18471a341a62132a0a94098402130321043a787a375a390a3a27352732173a07380737031))).map Grid.toRows)
private def box27686_5_gram297_run0 : Option (Grid 12) := box27686_5_gram297_run0Rows.map Grid.ofRows
private theorem box27686_5_gram297_run0_eq : (box27686_5_gram295_right.bind (run row27686Orientation.signs 32 0x9265957492a39683a27352739753a38295626371986182618621632192a032a0a94091402130961086b996b898b661a597a392a390a3a2738273527321736052763282a1a651a051862132a0a690a94098402130961086b996b861a590a380a38493a273827352732173507391436352605282a184715471a651a051a031a621862132a0a94098402130961043a761a587a375a390a380a38493a273827352732173a073507391436052703282a18471a341a62132a0a94098402130321043a787a375a390a3a27352732173a07380737031)) = box27686_5_gram297_run0 := by decide +kernel

private def box27686_5_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram297_run0.bind (run row27686Orientation.signs 32 0x9265957492a39683a27352739753a38295626371986182618621632192a032a0a94091402130961086b996b898b661a597a392a390a3a2738273527321736052763282a1a651a051862132a0a690a94098402130961086b996b861a590a380a38493a273827352732173507391436352605282a184715471a651a051a031a621862132a0a94098402130961043a761a587a3))).map Grid.toRows)
private def box27686_5_gram297_run32 : Option (Grid 12) := box27686_5_gram297_run32Rows.map Grid.ofRows
private theorem box27686_5_gram297_run32_eq : (box27686_5_gram297_run0.bind (run row27686Orientation.signs 32 0x9265957492a39683a27352739753a38295626371986182618621632192a032a0a94091402130961086b996b898b661a597a392a390a3a2738273527321736052763282a1a651a051862132a0a690a94098402130961086b996b861a590a380a38493a273827352732173507391436352605282a184715471a651a051a031a621862132a0a94098402130961043a761a587a3)) = box27686_5_gram297_run32 := by decide +kernel

private def box27686_5_gram297_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram297_run32.bind (run row27686Orientation.signs 32 0x9265957492a39683a27352739753a38295626371986182618621632192a032a0a94091402130961086b996b898b661a597a392a390a3a2738273527321736052763282a1a651a051862132a0a690a9409840))).map Grid.toRows)
private def box27686_5_gram297_run64 : Option (Grid 12) := box27686_5_gram297_run64Rows.map Grid.ofRows
private theorem box27686_5_gram297_run64_eq : (box27686_5_gram297_run32.bind (run row27686Orientation.signs 32 0x9265957492a39683a27352739753a38295626371986182618621632192a032a0a94091402130961086b996b898b661a597a392a390a3a2738273527321736052763282a1a651a051862132a0a690a9409840)) = box27686_5_gram297_run64 := by decide +kernel

private def box27686_5_gram297_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram297_run64.bind (run row27686Orientation.signs 9 0x9265957492a39683a27352739753a3829562))).map Grid.toRows)
private def box27686_5_gram297_run96 : Option (Grid 12) := box27686_5_gram297_run96Rows.map Grid.ofRows
private theorem box27686_5_gram297_run96_eq : (box27686_5_gram297_run64.bind (run row27686Orientation.signs 9 0x9265957492a39683a27352739753a3829562)) = box27686_5_gram297_run96 := by decide +kernel

private theorem box27686_5_gram297_run : box27686_5_gram295_right.bind (run row27686Orientation.signs 105 0x9265957492a39683a27352739753a38295626371986182618621632192a032a0a94091402130961086b996b898b661a597a392a390a3a2738273527321736052763282a1a651a051862132a0a690a94098402130961086b996b861a590a380a38493a273827352732173507391436352605282a184715471a651a051a031a621862132a0a94098402130961043a761a587a375a390a380a38493a273827352732173a073507391436052703282a18471a341a62132a0a94098402130321043a787a375a390a3a27352732173a07380737031) = box27686_5_gram297_run96 :=
  run_from_eq row27686Orientation.signs 32 73 0x9265957492a39683a27352739753a38295626371986182618621632192a032a0a94091402130961086b996b898b661a597a392a390a3a2738273527321736052763282a1a651a051862132a0a690a94098402130961086b996b861a590a380a38493a273827352732173507391436352605282a184715471a651a051a031a621862132a0a94098402130961043a761a587a375a390a380a38493a273827352732173a073507391436052703282a18471a341a62132a0a94098402130321043a787a375a390a3a27352732173a07380737031 box27686_5_gram297_run0_eq (run_from_eq row27686Orientation.signs 32 41 0x9265957492a39683a27352739753a38295626371986182618621632192a032a0a94091402130961086b996b898b661a597a392a390a3a2738273527321736052763282a1a651a051862132a0a690a94098402130961086b996b861a590a380a38493a273827352732173507391436352605282a184715471a651a051a031a621862132a0a94098402130961043a761a587a3 box27686_5_gram297_run32_eq (run_from_eq row27686Orientation.signs 32 9 0x9265957492a39683a27352739753a38295626371986182618621632192a032a0a94091402130961086b996b898b661a597a392a390a3a2738273527321736052763282a1a651a051862132a0a690a9409840 box27686_5_gram297_run64_eq (box27686_5_gram297_run96_eq)))

def box27686_5_gram297 : Tree 12 := .close 105 0x9265957492a39683a27352739753a38295626371986182618621632192a032a0a94091402130961086b996b898b661a597a392a390a3a2738273527321736052763282a1a651a051862132a0a690a94098402130961086b996b861a590a380a38493a273827352732173507391436352605282a184715471a651a051a031a621862132a0a94098402130961043a761a587a375a390a380a38493a273827352732173a073507391436052703282a18471a341a62132a0a94098402130321043a787a375a390a3a27352732173a07380737031
private theorem box27686_5_gram297_checked : box27686_5_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram295_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram297_run (by decide +kernel)

def box27686_5_gram295 : Tree 12 := .split 48 0xa651a94061a590a3a651a051a621321061a580a350a38493a27321738471a031a621a94098402130321061a5a67587a375a321738471a051a341a031a6212130321084a761a5a67587a380a350a3a2732173807387a1a471a051a341a0312130 3 7 (-634304358320) box27686_5_gram296 box27686_5_gram297
private theorem box27686_5_gram295_checked : box27686_5_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram294_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram295_run box27686_5_gram295_left_eq box27686_5_gram295_right_eq box27686_5_gram296_checked box27686_5_gram297_checked

private def box27686_5_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram294_right.bind (run row27686Orientation.signs 32 0x926596a392a352a3a693a273a943954395626352a4715471a37163715371437196a092a0a940a67575a392a352a371a3a983a2735273a173a073605273a1a341a931a431a031))).map Grid.toRows)
private def box27686_5_gram298_run0 : Option (Grid 12) := box27686_5_gram298_run0Rows.map Grid.ofRows
private theorem box27686_5_gram298_run0_eq : (box27686_5_gram294_right.bind (run row27686Orientation.signs 32 0x926596a392a352a3a693a273a943954395626352a4715471a37163715371437196a092a0a940a67575a392a352a371a3a983a2735273a173a073605273a1a341a931a431a031)) = box27686_5_gram298_run0 := by decide +kernel

private def box27686_5_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram298_run0.bind (run row27686Orientation.signs 3 0x926596a392a3))).map Grid.toRows)
private def box27686_5_gram298_run32 : Option (Grid 12) := box27686_5_gram298_run32Rows.map Grid.ofRows
private theorem box27686_5_gram298_run32_eq : (box27686_5_gram298_run0.bind (run row27686Orientation.signs 3 0x926596a392a3)) = box27686_5_gram298_run32 := by decide +kernel

private theorem box27686_5_gram298_run : box27686_5_gram294_right.bind (run row27686Orientation.signs 35 0x926596a392a352a3a693a273a943954395626352a4715471a37163715371437196a092a0a940a67575a392a352a371a3a983a2735273a173a073605273a1a341a931a431a031) = box27686_5_gram298_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x926596a392a352a3a693a273a943954395626352a4715471a37163715371437196a092a0a940a67575a392a352a371a3a983a2735273a173a073605273a1a341a931a431a031 box27686_5_gram298_run0_eq (box27686_5_gram298_run32_eq)

def box27686_5_gram298 : Tree 12 := .close 35 0x926596a392a352a3a693a273a943954395626352a4715471a37163715371437196a092a0a940a67575a392a352a371a3a983a2735273a173a073605273a1a341a931a431a031
private theorem box27686_5_gram298_checked : box27686_5_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram294_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram298_run (by decide +kernel)

def box27686_5_gram294 : Tree 12 := .split 32 0xa653635232105273217321303210217321303210213063203210a1732173605221303210527321735073503140313270923075a39143a471a371537143717031 1 10 (171842056428148) box27686_5_gram295 box27686_5_gram298
private theorem box27686_5_gram294_checked : box27686_5_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram284_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram294_run box27686_5_gram294_left_eq box27686_5_gram294_right_eq box27686_5_gram295_checked box27686_5_gram298_checked

def box27686_5_gram284 : Tree 12 := .split 3 0x9541a93175a3 1 7 (-87017731008460) box27686_5_gram285 box27686_5_gram294
theorem box27686_5_gram284_checked : box27686_5_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram276_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram284_run box27686_5_gram284_left_eq box27686_5_gram284_right_eq box27686_5_gram285_checked box27686_5_gram294_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
