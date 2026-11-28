module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram722_left.bind (run row27686Orientation.signs 5 0x75a3a0313270a3717031))).map Grid.toRows)
private def box27686_27_gram723_run0 : Option (Grid 12) := box27686_27_gram723_run0Rows.map Grid.ofRows
private theorem box27686_27_gram723_run0_eq : (box27686_27_gram722_left.bind (run row27686Orientation.signs 5 0x75a3a0313270a3717031)) = box27686_27_gram723_run0 := by decide +kernel

private theorem box27686_27_gram723_run : box27686_27_gram722_left.bind (run row27686Orientation.signs 5 0x75a3a0313270a3717031) = box27686_27_gram723_run0 :=
  box27686_27_gram723_run0_eq

private def box27686_27_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram723_run0 0 0 1 7 (-84708178831133) false).map Grid.toRows)
private def box27686_27_gram723_left : Option (Grid 12) := box27686_27_gram723_leftRows.map Grid.ofRows
private theorem box27686_27_gram723_left_eq : splitChild? row27686Orientation.signs box27686_27_gram723_run0 0 0 1 7 (-84708178831133) false = box27686_27_gram723_left := by decide +kernel

private def box27686_27_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram723_run0 0 0 1 7 (-84708178831133) true).map Grid.toRows)
private def box27686_27_gram723_right : Option (Grid 12) := box27686_27_gram723_rightRows.map Grid.ofRows
private theorem box27686_27_gram723_right_eq : splitChild? row27686Orientation.signs box27686_27_gram723_run0 0 0 1 7 (-84708178831133) true = box27686_27_gram723_right := by decide +kernel

private def box27686_27_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram723_left.bind (run row27686Orientation.signs 28 0xa9409840632090a380a3a27352738073605287a18471a031503140313270a94087a384935273a173a073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_27_gram724_run0 : Option (Grid 12) := box27686_27_gram724_run0Rows.map Grid.ofRows
private theorem box27686_27_gram724_run0_eq : (box27686_27_gram723_left.bind (run row27686Orientation.signs 28 0xa9409840632090a380a3a27352738073605287a18471a031503140313270a94087a384935273a173a073914375a1a471a371537143717031)) = box27686_27_gram724_run0 := by decide +kernel

private theorem box27686_27_gram724_run : box27686_27_gram723_left.bind (run row27686Orientation.signs 28 0xa9409840632090a380a3a27352738073605287a18471a031503140313270a94087a384935273a173a073914375a1a471a371537143717031) = box27686_27_gram724_run0 :=
  box27686_27_gram724_run0_eq

private def box27686_27_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram724_run0 0 0 1 10 (151011810193315) false).map Grid.toRows)
private def box27686_27_gram724_left : Option (Grid 12) := box27686_27_gram724_leftRows.map Grid.ofRows
private theorem box27686_27_gram724_left_eq : splitChild? row27686Orientation.signs box27686_27_gram724_run0 0 0 1 10 (151011810193315) false = box27686_27_gram724_left := by decide +kernel

private def box27686_27_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram724_run0 0 0 1 10 (151011810193315) true).map Grid.toRows)
private def box27686_27_gram724_right : Option (Grid 12) := box27686_27_gram724_rightRows.map Grid.ofRows
private theorem box27686_27_gram724_right_eq : splitChild? row27686Orientation.signs box27686_27_gram724_run0 0 0 1 10 (151011810193315) true = box27686_27_gram724_right := by decide +kernel

private def box27686_27_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram724_left.bind (run row27686Orientation.signs 20 0xa67576329731a940961061a590a3a6536352605232a0a94090a3a273527332a0a94075a1a471a031))).map Grid.toRows)
private def box27686_27_gram725_run0 : Option (Grid 12) := box27686_27_gram725_run0Rows.map Grid.ofRows
private theorem box27686_27_gram725_run0_eq : (box27686_27_gram724_left.bind (run row27686Orientation.signs 20 0xa67576329731a940961061a590a3a6536352605232a0a94090a3a273527332a0a94075a1a471a031)) = box27686_27_gram725_run0 := by decide +kernel

private theorem box27686_27_gram725_run : box27686_27_gram724_left.bind (run row27686Orientation.signs 20 0xa67576329731a940961061a590a3a6536352605232a0a94090a3a273527332a0a94075a1a471a031) = box27686_27_gram725_run0 :=
  box27686_27_gram725_run0_eq

private def box27686_27_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram725_run0 0 0 3 7 (-20688045019044) false).map Grid.toRows)
private def box27686_27_gram725_left : Option (Grid 12) := box27686_27_gram725_leftRows.map Grid.ofRows
private theorem box27686_27_gram725_left_eq : splitChild? row27686Orientation.signs box27686_27_gram725_run0 0 0 3 7 (-20688045019044) false = box27686_27_gram725_left := by decide +kernel

private def box27686_27_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram725_run0 0 0 3 7 (-20688045019044) true).map Grid.toRows)
private def box27686_27_gram725_right : Option (Grid 12) := box27686_27_gram725_rightRows.map Grid.ofRows
private theorem box27686_27_gram725_right_eq : splitChild? row27686Orientation.signs box27686_27_gram725_run0 0 0 3 7 (-20688045019044) true = box27686_27_gram725_right := by decide +kernel

private def box27686_27_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram725_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b6a6759673769263527632862186b961a596a392a39873a2738273527381732173a6536352637132a0a9409740961087a375a390a3a2735273a0737632a37153717031))).map Grid.toRows)
private def box27686_27_gram726_run0 : Option (Grid 12) := box27686_27_gram726_run0Rows.map Grid.ofRows
private theorem box27686_27_gram726_run0_eq : (box27686_27_gram725_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b6a6759673769263527632862186b961a596a392a39873a2738273527381732173a6536352637132a0a9409740961087a375a390a3a2735273a0737632a37153717031)) = box27686_27_gram726_run0 := by decide +kernel

private def box27686_27_gram726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram726_run0.bind (run row27686Orientation.signs 6 0x63a996b863b8b39898b6a675))).map Grid.toRows)
private def box27686_27_gram726_run32 : Option (Grid 12) := box27686_27_gram726_run32Rows.map Grid.ofRows
private theorem box27686_27_gram726_run32_eq : (box27686_27_gram726_run0.bind (run row27686Orientation.signs 6 0x63a996b863b8b39898b6a675)) = box27686_27_gram726_run32 := by decide +kernel

private theorem box27686_27_gram726_run : box27686_27_gram725_left.bind (run row27686Orientation.signs 38 0x63a996b863b8b39898b6a6759673769263527632862186b961a596a392a39873a2738273527381732173a6536352637132a0a9409740961087a375a390a3a2735273a0737632a37153717031) = box27686_27_gram726_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63a996b863b8b39898b6a6759673769263527632862186b961a596a392a39873a2738273527381732173a6536352637132a0a9409740961087a375a390a3a2735273a0737632a37153717031 box27686_27_gram726_run0_eq (box27686_27_gram726_run32_eq)

def box27686_27_gram726 : Tree 12 := .close 38 0x63a996b863b8b39898b6a6759673769263527632862186b961a596a392a39873a2738273527381732173a6536352637132a0a9409740961087a375a390a3a2735273a0737632a37153717031
private theorem box27686_27_gram726_checked : box27686_27_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram725_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram726_run (by decide +kernel)

private def box27686_27_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram725_right.bind (run row27686Orientation.signs 32 0x926596739753769295626352637196b87632862192a086b961a596a392a398739573a2738273527381732173a653635287a132a0a940974087a390a3a2735273a073a37163717031))).map Grid.toRows)
private def box27686_27_gram727_run0 : Option (Grid 12) := box27686_27_gram727_run0Rows.map Grid.ofRows
private theorem box27686_27_gram727_run0_eq : (box27686_27_gram725_right.bind (run row27686Orientation.signs 32 0x926596739753769295626352637196b87632862192a086b961a596a392a398739573a2738273527381732173a653635287a132a0a940974087a390a3a2735273a073a37163717031)) = box27686_27_gram727_run0 := by decide +kernel

private def box27686_27_gram727_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram727_run0.bind (run row27686Orientation.signs 4 0x9265967397537692))).map Grid.toRows)
private def box27686_27_gram727_run32 : Option (Grid 12) := box27686_27_gram727_run32Rows.map Grid.ofRows
private theorem box27686_27_gram727_run32_eq : (box27686_27_gram727_run0.bind (run row27686Orientation.signs 4 0x9265967397537692)) = box27686_27_gram727_run32 := by decide +kernel

private theorem box27686_27_gram727_run : box27686_27_gram725_right.bind (run row27686Orientation.signs 36 0x926596739753769295626352637196b87632862192a086b961a596a392a398739573a2738273527381732173a653635287a132a0a940974087a390a3a2735273a073a37163717031) = box27686_27_gram727_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x926596739753769295626352637196b87632862192a086b961a596a392a398739573a2738273527381732173a653635287a132a0a940974087a390a3a2735273a073a37163717031 box27686_27_gram727_run0_eq (box27686_27_gram727_run32_eq)

def box27686_27_gram727 : Tree 12 := .close 36 0x926596739753769295626352637196b87632862192a086b961a596a392a398739573a2738273527381732173a653635287a132a0a940974087a390a3a2735273a073a37163717031
private theorem box27686_27_gram727_checked : box27686_27_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram725_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram727_run (by decide +kernel)

def box27686_27_gram725 : Tree 12 := .split 20 0xa67576329731a940961061a590a3a6536352605232a0a94090a3a273527332a0a94075a1a471a031 3 7 (-20688045019044) box27686_27_gram726 box27686_27_gram727
private theorem box27686_27_gram725_checked : box27686_27_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram724_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram725_run box27686_27_gram725_left_eq box27686_27_gram725_right_eq box27686_27_gram726_checked box27686_27_gram727_checked

private def box27686_27_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram724_right.bind (run row27686Orientation.signs 29 0x529696a3527395439562635275a15471a37163715371437196a092a032a0a940a67571a390a3a2735273a173605275a173a1a471a371a03132a0))).map Grid.toRows)
private def box27686_27_gram728_run0 : Option (Grid 12) := box27686_27_gram728_run0Rows.map Grid.ofRows
private theorem box27686_27_gram728_run0_eq : (box27686_27_gram724_right.bind (run row27686Orientation.signs 29 0x529696a3527395439562635275a15471a37163715371437196a092a032a0a940a67571a390a3a2735273a173605275a173a1a471a371a03132a0)) = box27686_27_gram728_run0 := by decide +kernel

private theorem box27686_27_gram728_run : box27686_27_gram724_right.bind (run row27686Orientation.signs 29 0x529696a3527395439562635275a15471a37163715371437196a092a032a0a940a67571a390a3a2735273a173605275a173a1a471a371a03132a0) = box27686_27_gram728_run0 :=
  box27686_27_gram728_run0_eq

def box27686_27_gram728 : Tree 12 := .close 29 0x529696a3527395439562635275a15471a37163715371437196a092a032a0a940a67571a390a3a2735273a173605275a173a1a471a371a03132a0
private theorem box27686_27_gram728_checked : box27686_27_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram724_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram728_run (by decide +kernel)

def box27686_27_gram724 : Tree 12 := .split 28 0xa9409840632090a380a3a27352738073605287a18471a031503140313270a94087a384935273a173a073914375a1a471a371537143717031 1 10 (151011810193315) box27686_27_gram725 box27686_27_gram728
private theorem box27686_27_gram724_checked : box27686_27_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram723_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram724_run box27686_27_gram724_left_eq box27686_27_gram724_right_eq box27686_27_gram725_checked box27686_27_gram728_checked

private def box27686_27_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram723_right.bind (run row27686Orientation.signs 32 0x5296957492a3a9539753956296529540961061a592a390a3a2735273a65363526052547192a032a0a940957497a390a350a3a2735273a0315031403132a0a9406320321075a3a273a1732173a0739143a4715471a3715371437170312130))).map Grid.toRows)
private def box27686_27_gram729_run0 : Option (Grid 12) := box27686_27_gram729_run0Rows.map Grid.ofRows
private theorem box27686_27_gram729_run0_eq : (box27686_27_gram723_right.bind (run row27686Orientation.signs 32 0x5296957492a3a9539753956296529540961061a592a390a3a2735273a65363526052547192a032a0a940957497a390a350a3a2735273a0315031403132a0a9406320321075a3a273a1732173a0739143a4715471a3715371437170312130)) = box27686_27_gram729_run0 := by decide +kernel

private def box27686_27_gram729_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram729_run0.bind (run row27686Orientation.signs 15 0x5296957492a3a9539753956296529540961061a592a390a3a2735273a653))).map Grid.toRows)
private def box27686_27_gram729_run32 : Option (Grid 12) := box27686_27_gram729_run32Rows.map Grid.ofRows
private theorem box27686_27_gram729_run32_eq : (box27686_27_gram729_run0.bind (run row27686Orientation.signs 15 0x5296957492a3a9539753956296529540961061a592a390a3a2735273a653)) = box27686_27_gram729_run32 := by decide +kernel

private theorem box27686_27_gram729_run : box27686_27_gram723_right.bind (run row27686Orientation.signs 47 0x5296957492a3a9539753956296529540961061a592a390a3a2735273a65363526052547192a032a0a940957497a390a350a3a2735273a0315031403132a0a9406320321075a3a273a1732173a0739143a4715471a3715371437170312130) = box27686_27_gram729_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x5296957492a3a9539753956296529540961061a592a390a3a2735273a65363526052547192a032a0a940957497a390a350a3a2735273a0315031403132a0a9406320321075a3a273a1732173a0739143a4715471a3715371437170312130 box27686_27_gram729_run0_eq (box27686_27_gram729_run32_eq)

def box27686_27_gram729 : Tree 12 := .close 47 0x5296957492a3a9539753956296529540961061a592a390a3a2735273a65363526052547192a032a0a940957497a390a350a3a2735273a0315031403132a0a9406320321075a3a273a1732173a0739143a4715471a3715371437170312130
private theorem box27686_27_gram729_checked : box27686_27_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram723_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram729_run (by decide +kernel)

def box27686_27_gram723 : Tree 12 := .split 5 0x75a3a0313270a3717031 1 7 (-84708178831133) box27686_27_gram724 box27686_27_gram729
theorem box27686_27_gram723_checked : box27686_27_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram722_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram723_run box27686_27_gram723_left_eq box27686_27_gram723_right_eq box27686_27_gram724_checked box27686_27_gram729_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
