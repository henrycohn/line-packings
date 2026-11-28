module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box13.Bounds

/-! # Gram checks for row 27758 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_13_gram42_run : box27758_13_gram41_left.bind (run row27758Orientation.signs 0 0x0) = box27758_13_gram41_left :=
  run_from_zero row27758Orientation.signs 0 box27758_13_gram41_left

private def box27758_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram41_left 0 0 1 9 (94360821425833) false).map Grid.toRows)
private def box27758_13_gram42_left : Option (Grid 12) := box27758_13_gram42_leftRows.map Grid.ofRows
private theorem box27758_13_gram42_left_eq : splitChild? row27758Orientation.signs box27758_13_gram41_left 0 0 1 9 (94360821425833) false = box27758_13_gram42_left := by decide +kernel

private def box27758_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram41_left 0 0 1 9 (94360821425833) true).map Grid.toRows)
private def box27758_13_gram42_right : Option (Grid 12) := box27758_13_gram42_rightRows.map Grid.ofRows
private theorem box27758_13_gram42_right_eq : splitChild? row27758Orientation.signs box27758_13_gram41_left 0 0 1 9 (94360821425833) true = box27758_13_gram42_right := by decide +kernel

private def box27758_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram42_left.bind (run row27758Orientation.signs 32 0x60949064905360725341403164904310409676946094705460724391509197416490756065409140762040967694609470549053607270627591509197819741534140319540769460947054819391539053759153914391509140919741))).map Grid.toRows)
private def box27758_13_gram43_run0 : Option (Grid 12) := box27758_13_gram43_run0Rows.map Grid.ofRows
private theorem box27758_13_gram43_run0_eq : (box27758_13_gram42_left.bind (run row27758Orientation.signs 32 0x60949064905360725341403164904310409676946094705460724391509197416490756065409140762040967694609470549053607270627591509197819741534140319540769460947054819391539053759153914391509140919741)) = box27758_13_gram43_run0 := by decide +kernel

private def box27758_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram43_run0.bind (run row27758Orientation.signs 15 0x609490649053607253414031649043104096769460947054607243915091))).map Grid.toRows)
private def box27758_13_gram43_run32 : Option (Grid 12) := box27758_13_gram43_run32Rows.map Grid.ofRows
private theorem box27758_13_gram43_run32_eq : (box27758_13_gram43_run0.bind (run row27758Orientation.signs 15 0x609490649053607253414031649043104096769460947054607243915091)) = box27758_13_gram43_run32 := by decide +kernel

private theorem box27758_13_gram43_run : box27758_13_gram42_left.bind (run row27758Orientation.signs 47 0x60949064905360725341403164904310409676946094705460724391509197416490756065409140762040967694609470549053607270627591509197819741534140319540769460947054819391539053759153914391509140919741) = box27758_13_gram43_run32 :=
  run_from_eq row27758Orientation.signs 32 15 0x60949064905360725341403164904310409676946094705460724391509197416490756065409140762040967694609470549053607270627591509197819741534140319540769460947054819391539053759153914391509140919741 box27758_13_gram43_run0_eq (box27758_13_gram43_run32_eq)

def box27758_13_gram43 : Tree 12 := .close 47 0x60949064905360725341403164904310409676946094705460724391509197416490756065409140762040967694609470549053607270627591509197819741534140319540769460947054819391539053759153914391509140919741
private theorem box27758_13_gram43_checked : box27758_13_gram43.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram43_run (by decide +kernel)

private def box27758_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram42_right.bind (run row27758Orientation.signs 3 0x403181934391))).map Grid.toRows)
private def box27758_13_gram44_run0 : Option (Grid 12) := box27758_13_gram44_run0Rows.map Grid.ofRows
private theorem box27758_13_gram44_run0_eq : (box27758_13_gram42_right.bind (run row27758Orientation.signs 3 0x403181934391)) = box27758_13_gram44_run0 := by decide +kernel

private theorem box27758_13_gram44_run : box27758_13_gram42_right.bind (run row27758Orientation.signs 3 0x403181934391) = box27758_13_gram44_run0 :=
  box27758_13_gram44_run0_eq

private def box27758_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram44_run0 0 0 4 6 (-98162346027133) false).map Grid.toRows)
private def box27758_13_gram44_left : Option (Grid 12) := box27758_13_gram44_leftRows.map Grid.ofRows
private theorem box27758_13_gram44_left_eq : splitChild? row27758Orientation.signs box27758_13_gram44_run0 0 0 4 6 (-98162346027133) false = box27758_13_gram44_left := by decide +kernel

private def box27758_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram44_run0 0 0 4 6 (-98162346027133) true).map Grid.toRows)
private def box27758_13_gram44_right : Option (Grid 12) := box27758_13_gram44_rightRows.map Grid.ofRows
private theorem box27758_13_gram44_right_eq : splitChild? row27758Orientation.signs box27758_13_gram44_run0 0 0 4 6 (-98162346027133) true = box27758_13_gram44_right := by decide +kernel

private theorem box27758_13_gram45_run : box27758_13_gram44_left.bind (run row27758Orientation.signs 0 0x0) = box27758_13_gram44_left :=
  run_from_zero row27758Orientation.signs 0 box27758_13_gram44_left

private def box27758_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram44_left 0 0 1 9 (113460682160789) false).map Grid.toRows)
private def box27758_13_gram45_left : Option (Grid 12) := box27758_13_gram45_leftRows.map Grid.ofRows
private theorem box27758_13_gram45_left_eq : splitChild? row27758Orientation.signs box27758_13_gram44_left 0 0 1 9 (113460682160789) false = box27758_13_gram45_left := by decide +kernel

private def box27758_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram44_left 0 0 1 9 (113460682160789) true).map Grid.toRows)
private def box27758_13_gram45_right : Option (Grid 12) := box27758_13_gram45_rightRows.map Grid.ofRows
private theorem box27758_13_gram45_right_eq : splitChild? row27758Orientation.signs box27758_13_gram44_left 0 0 1 9 (113460682160789) true = box27758_13_gram45_right := by decide +kernel

private def box27758_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram45_left.bind (run row27758Orientation.signs 15 0x914040966094905360725341403176947054759143915091978197419541))).map Grid.toRows)
private def box27758_13_gram46_run0 : Option (Grid 12) := box27758_13_gram46_run0Rows.map Grid.ofRows
private theorem box27758_13_gram46_run0_eq : (box27758_13_gram45_left.bind (run row27758Orientation.signs 15 0x914040966094905360725341403176947054759143915091978197419541)) = box27758_13_gram46_run0 := by decide +kernel

private theorem box27758_13_gram46_run : box27758_13_gram45_left.bind (run row27758Orientation.signs 15 0x914040966094905360725341403176947054759143915091978197419541) = box27758_13_gram46_run0 :=
  box27758_13_gram46_run0_eq

def box27758_13_gram46 : Tree 12 := .close 15 0x914040966094905360725341403176947054759143915091978197419541
private theorem box27758_13_gram46_checked : box27758_13_gram46.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram46_run (by decide +kernel)

private def box27758_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram45_right.bind (run row27758Orientation.signs 19 0x9764705476206094758470548593905375915341403161947094849343915091978195419031))).map Grid.toRows)
private def box27758_13_gram47_run0 : Option (Grid 12) := box27758_13_gram47_run0Rows.map Grid.ofRows
private theorem box27758_13_gram47_run0_eq : (box27758_13_gram45_right.bind (run row27758Orientation.signs 19 0x9764705476206094758470548593905375915341403161947094849343915091978195419031)) = box27758_13_gram47_run0 := by decide +kernel

private theorem box27758_13_gram47_run : box27758_13_gram45_right.bind (run row27758Orientation.signs 19 0x9764705476206094758470548593905375915341403161947094849343915091978195419031) = box27758_13_gram47_run0 :=
  box27758_13_gram47_run0_eq

private def box27758_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram47_run0 0 0 4 6 (-109242110007977) false).map Grid.toRows)
private def box27758_13_gram47_left : Option (Grid 12) := box27758_13_gram47_leftRows.map Grid.ofRows
private theorem box27758_13_gram47_left_eq : splitChild? row27758Orientation.signs box27758_13_gram47_run0 0 0 4 6 (-109242110007977) false = box27758_13_gram47_left := by decide +kernel

private def box27758_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram47_run0 0 0 4 6 (-109242110007977) true).map Grid.toRows)
private def box27758_13_gram47_right : Option (Grid 12) := box27758_13_gram47_rightRows.map Grid.ofRows
private theorem box27758_13_gram47_right_eq : splitChild? row27758Orientation.signs box27758_13_gram47_run0 0 0 4 6 (-109242110007977) true = box27758_13_gram47_right := by decide +kernel

private def box27758_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram47_left.bind (run row27758Orientation.signs 9 0x761060727062764176206194609470627641))).map Grid.toRows)
private def box27758_13_gram48_run0 : Option (Grid 12) := box27758_13_gram48_run0Rows.map Grid.ofRows
private theorem box27758_13_gram48_run0_eq : (box27758_13_gram47_left.bind (run row27758Orientation.signs 9 0x761060727062764176206194609470627641)) = box27758_13_gram48_run0 := by decide +kernel

private theorem box27758_13_gram48_run : box27758_13_gram47_left.bind (run row27758Orientation.signs 9 0x761060727062764176206194609470627641) = box27758_13_gram48_run0 :=
  box27758_13_gram48_run0_eq

def box27758_13_gram48 : Tree 12 := .close 9 0x761060727062764176206194609470627641
private theorem box27758_13_gram48_checked : box27758_13_gram48.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram48_run (by decide +kernel)

private def box27758_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram47_right.bind (run row27758Orientation.signs 10 0x7194976476206072706276416194609470547591))).map Grid.toRows)
private def box27758_13_gram49_run0 : Option (Grid 12) := box27758_13_gram49_run0Rows.map Grid.ofRows
private theorem box27758_13_gram49_run0_eq : (box27758_13_gram47_right.bind (run row27758Orientation.signs 10 0x7194976476206072706276416194609470547591)) = box27758_13_gram49_run0 := by decide +kernel

private theorem box27758_13_gram49_run : box27758_13_gram47_right.bind (run row27758Orientation.signs 10 0x7194976476206072706276416194609470547591) = box27758_13_gram49_run0 :=
  box27758_13_gram49_run0_eq

private def box27758_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram49_run0 0 0 1 9 (123010612528267) false).map Grid.toRows)
private def box27758_13_gram49_left : Option (Grid 12) := box27758_13_gram49_leftRows.map Grid.ofRows
private theorem box27758_13_gram49_left_eq : splitChild? row27758Orientation.signs box27758_13_gram49_run0 0 0 1 9 (123010612528267) false = box27758_13_gram49_left := by decide +kernel

private def box27758_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram49_run0 0 0 1 9 (123010612528267) true).map Grid.toRows)
private def box27758_13_gram49_right : Option (Grid 12) := box27758_13_gram49_rightRows.map Grid.ofRows
private theorem box27758_13_gram49_right_eq : splitChild? row27758Orientation.signs box27758_13_gram49_run0 0 0 1 9 (123010612528267) true = box27758_13_gram49_right := by decide +kernel

private def box27758_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram49_left.bind (run row27758Orientation.signs 7 0x6072769460947054509197419031))).map Grid.toRows)
private def box27758_13_gram50_run0 : Option (Grid 12) := box27758_13_gram50_run0Rows.map Grid.ofRows
private theorem box27758_13_gram50_run0_eq : (box27758_13_gram49_left.bind (run row27758Orientation.signs 7 0x6072769460947054509197419031)) = box27758_13_gram50_run0 := by decide +kernel

private theorem box27758_13_gram50_run : box27758_13_gram49_left.bind (run row27758Orientation.signs 7 0x6072769460947054509197419031) = box27758_13_gram50_run0 :=
  box27758_13_gram50_run0_eq

def box27758_13_gram50 : Tree 12 := .close 7 0x6072769460947054509197419031
private theorem box27758_13_gram50_checked : box27758_13_gram50.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram50_run (by decide +kernel)

private def box27758_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram49_right.bind (run row27758Orientation.signs 22 0x85b7b574879197418741b48097407540b073b072706280917641854140316194609473648493819343919031))).map Grid.toRows)
private def box27758_13_gram51_run0 : Option (Grid 12) := box27758_13_gram51_run0Rows.map Grid.ofRows
private theorem box27758_13_gram51_run0_eq : (box27758_13_gram49_right.bind (run row27758Orientation.signs 22 0x85b7b574879197418741b48097407540b073b072706280917641854140316194609473648493819343919031)) = box27758_13_gram51_run0 := by decide +kernel

private theorem box27758_13_gram51_run : box27758_13_gram49_right.bind (run row27758Orientation.signs 22 0x85b7b574879197418741b48097407540b073b072706280917641854140316194609473648493819343919031) = box27758_13_gram51_run0 :=
  box27758_13_gram51_run0_eq

def box27758_13_gram51 : Tree 12 := .close 22 0x85b7b574879197418741b48097407540b073b072706280917641854140316194609473648493819343919031
private theorem box27758_13_gram51_checked : box27758_13_gram51.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram51_run (by decide +kernel)

def box27758_13_gram49 : Tree 12 := .split 10 0x7194976476206072706276416194609470547591 1 9 (123010612528267) box27758_13_gram50 box27758_13_gram51
private theorem box27758_13_gram49_checked : box27758_13_gram49.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram49_run box27758_13_gram49_left_eq box27758_13_gram49_right_eq box27758_13_gram50_checked box27758_13_gram51_checked

def box27758_13_gram47 : Tree 12 := .split 19 0x9764705476206094758470548593905375915341403161947094849343915091978195419031 4 6 (-109242110007977) box27758_13_gram48 box27758_13_gram49
private theorem box27758_13_gram47_checked : box27758_13_gram47.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram45_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram47_run box27758_13_gram47_left_eq box27758_13_gram47_right_eq box27758_13_gram48_checked box27758_13_gram49_checked

def box27758_13_gram45 : Tree 12 := .split 0 0x0 1 9 (113460682160789) box27758_13_gram46 box27758_13_gram47
private theorem box27758_13_gram45_checked : box27758_13_gram45.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram45_run box27758_13_gram45_left_eq box27758_13_gram45_right_eq box27758_13_gram46_checked box27758_13_gram47_checked

private theorem box27758_13_gram52_run : box27758_13_gram44_right.bind (run row27758Orientation.signs 0 0x0) = box27758_13_gram44_right :=
  run_from_zero row27758Orientation.signs 0 box27758_13_gram44_right

private def box27758_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram44_right 0 0 1 9 (113460682160789) false).map Grid.toRows)
private def box27758_13_gram52_left : Option (Grid 12) := box27758_13_gram52_leftRows.map Grid.ofRows
private theorem box27758_13_gram52_left_eq : splitChild? row27758Orientation.signs box27758_13_gram44_right 0 0 1 9 (113460682160789) false = box27758_13_gram52_left := by decide +kernel

private def box27758_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram44_right 0 0 1 9 (113460682160789) true).map Grid.toRows)
private def box27758_13_gram52_right : Option (Grid 12) := box27758_13_gram52_rightRows.map Grid.ofRows
private theorem box27758_13_gram52_right_eq : splitChild? row27758Orientation.signs box27758_13_gram44_right 0 0 1 9 (113460682160789) true = box27758_13_gram52_right := by decide +kernel

private def box27758_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram52_left.bind (run row27758Orientation.signs 19 0x9053974195407194976476207094609470549053759197815341403181934391509197419541))).map Grid.toRows)
private def box27758_13_gram53_run0 : Option (Grid 12) := box27758_13_gram53_run0Rows.map Grid.ofRows
private theorem box27758_13_gram53_run0_eq : (box27758_13_gram52_left.bind (run row27758Orientation.signs 19 0x9053974195407194976476207094609470549053759197815341403181934391509197419541)) = box27758_13_gram53_run0 := by decide +kernel

private theorem box27758_13_gram53_run : box27758_13_gram52_left.bind (run row27758Orientation.signs 19 0x9053974195407194976476207094609470549053759197815341403181934391509197419541) = box27758_13_gram53_run0 :=
  box27758_13_gram53_run0_eq

private def box27758_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram53_run0 0 0 4 6 (-87082582046289) false).map Grid.toRows)
private def box27758_13_gram53_left : Option (Grid 12) := box27758_13_gram53_leftRows.map Grid.ofRows
private theorem box27758_13_gram53_left_eq : splitChild? row27758Orientation.signs box27758_13_gram53_run0 0 0 4 6 (-87082582046289) false = box27758_13_gram53_left := by decide +kernel

private def box27758_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram53_run0 0 0 4 6 (-87082582046289) true).map Grid.toRows)
private def box27758_13_gram53_right : Option (Grid 12) := box27758_13_gram53_rightRows.map Grid.ofRows
private theorem box27758_13_gram53_right_eq : splitChild? row27758Orientation.signs box27758_13_gram53_run0 0 0 4 6 (-87082582046289) true = box27758_13_gram53_right := by decide +kernel

private def box27758_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram53_left.bind (run row27758Orientation.signs 22 0x7610769461949174617497646072706297417620769471949764607270629741762076947194709460949764))).map Grid.toRows)
private def box27758_13_gram54_run0 : Option (Grid 12) := box27758_13_gram54_run0Rows.map Grid.ofRows
private theorem box27758_13_gram54_run0_eq : (box27758_13_gram53_left.bind (run row27758Orientation.signs 22 0x7610769461949174617497646072706297417620769471949764607270629741762076947194709460949764)) = box27758_13_gram54_run0 := by decide +kernel

private theorem box27758_13_gram54_run : box27758_13_gram53_left.bind (run row27758Orientation.signs 22 0x7610769461949174617497646072706297417620769471949764607270629741762076947194709460949764) = box27758_13_gram54_run0 :=
  box27758_13_gram54_run0_eq

def box27758_13_gram54 : Tree 12 := .close 22 0x7610769461949174617497646072706297417620769471949764607270629741762076947194709460949764
private theorem box27758_13_gram54_checked : box27758_13_gram54.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram54_run (by decide +kernel)

private def box27758_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram53_right.bind (run row27758Orientation.signs 4 0x7194976476206094))).map Grid.toRows)
private def box27758_13_gram55_run0 : Option (Grid 12) := box27758_13_gram55_run0Rows.map Grid.ofRows
private theorem box27758_13_gram55_run0_eq : (box27758_13_gram53_right.bind (run row27758Orientation.signs 4 0x7194976476206094)) = box27758_13_gram55_run0 := by decide +kernel

private theorem box27758_13_gram55_run : box27758_13_gram53_right.bind (run row27758Orientation.signs 4 0x7194976476206094) = box27758_13_gram55_run0 :=
  box27758_13_gram55_run0_eq

private def box27758_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram55_run0 0 0 1 9 (103910751793311) false).map Grid.toRows)
private def box27758_13_gram55_left : Option (Grid 12) := box27758_13_gram55_leftRows.map Grid.ofRows
private theorem box27758_13_gram55_left_eq : splitChild? row27758Orientation.signs box27758_13_gram55_run0 0 0 1 9 (103910751793311) false = box27758_13_gram55_left := by decide +kernel

private def box27758_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram55_run0 0 0 1 9 (103910751793311) true).map Grid.toRows)
private def box27758_13_gram55_right : Option (Grid 12) := box27758_13_gram55_rightRows.map Grid.ofRows
private theorem box27758_13_gram55_right_eq : splitChild? row27758Orientation.signs box27758_13_gram55_run0 0 0 1 9 (103910751793311) true = box27758_13_gram55_right := by decide +kernel

private def box27758_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram55_left.bind (run row27758Orientation.signs 28 0x7062709197419740409676947194609497647054905360727062974153414031762076947194609470549053539143915091409197419541))).map Grid.toRows)
private def box27758_13_gram56_run0 : Option (Grid 12) := box27758_13_gram56_run0Rows.map Grid.ofRows
private theorem box27758_13_gram56_run0_eq : (box27758_13_gram55_left.bind (run row27758Orientation.signs 28 0x7062709197419740409676947194609497647054905360727062974153414031762076947194609470549053539143915091409197419541)) = box27758_13_gram56_run0 := by decide +kernel

private theorem box27758_13_gram56_run : box27758_13_gram55_left.bind (run row27758Orientation.signs 28 0x7062709197419740409676947194609497647054905360727062974153414031762076947194609470549053539143915091409197419541) = box27758_13_gram56_run0 :=
  box27758_13_gram56_run0_eq

def box27758_13_gram56 : Tree 12 := .close 28 0x7062709197419740409676947194609497647054905360727062974153414031762076947194609470549053539143915091409197419541
private theorem box27758_13_gram56_checked : box27758_13_gram56.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram55_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram56_run (by decide +kernel)

private def box27758_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram55_right.bind (run row27758Orientation.signs 32 0x108686a580a560a58695a085a0656574859380915091a051a841a4507620a165769470946094657497649053a0625091a06165407620a16560946574a16470545341403165407620a49561946094705484938193905375915391439150914091974195419031))).map Grid.toRows)
private def box27758_13_gram57_run0 : Option (Grid 12) := box27758_13_gram57_run0Rows.map Grid.ofRows
private theorem box27758_13_gram57_run0_eq : (box27758_13_gram55_right.bind (run row27758Orientation.signs 32 0x108686a580a560a58695a085a0656574859380915091a051a841a4507620a165769470946094657497649053a0625091a06165407620a16560946574a16470545341403165407620a49561946094705484938193905375915391439150914091974195419031)) = box27758_13_gram57_run0 := by decide +kernel

private def box27758_13_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram57_run0.bind (run row27758Orientation.signs 19 0x108686a580a560a58695a085a0656574859380915091a051a841a4507620a165769470946094))).map Grid.toRows)
private def box27758_13_gram57_run32 : Option (Grid 12) := box27758_13_gram57_run32Rows.map Grid.ofRows
private theorem box27758_13_gram57_run32_eq : (box27758_13_gram57_run0.bind (run row27758Orientation.signs 19 0x108686a580a560a58695a085a0656574859380915091a051a841a4507620a165769470946094)) = box27758_13_gram57_run32 := by decide +kernel

private theorem box27758_13_gram57_run : box27758_13_gram55_right.bind (run row27758Orientation.signs 51 0x108686a580a560a58695a085a0656574859380915091a051a841a4507620a165769470946094657497649053a0625091a06165407620a16560946574a16470545341403165407620a49561946094705484938193905375915391439150914091974195419031) = box27758_13_gram57_run32 :=
  run_from_eq row27758Orientation.signs 32 19 0x108686a580a560a58695a085a0656574859380915091a051a841a4507620a165769470946094657497649053a0625091a06165407620a16560946574a16470545341403165407620a49561946094705484938193905375915391439150914091974195419031 box27758_13_gram57_run0_eq (box27758_13_gram57_run32_eq)

def box27758_13_gram57 : Tree 12 := .close 51 0x108686a580a560a58695a085a0656574859380915091a051a841a4507620a165769470946094657497649053a0625091a06165407620a16560946574a16470545341403165407620a49561946094705484938193905375915391439150914091974195419031
private theorem box27758_13_gram57_checked : box27758_13_gram57.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram55_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram57_run (by decide +kernel)

def box27758_13_gram55 : Tree 12 := .split 4 0x7194976476206094 1 9 (103910751793311) box27758_13_gram56 box27758_13_gram57
private theorem box27758_13_gram55_checked : box27758_13_gram55.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram55_run box27758_13_gram55_left_eq box27758_13_gram55_right_eq box27758_13_gram56_checked box27758_13_gram57_checked

def box27758_13_gram53 : Tree 12 := .split 19 0x9053974195407194976476207094609470549053759197815341403181934391509197419541 4 6 (-87082582046289) box27758_13_gram54 box27758_13_gram55
private theorem box27758_13_gram53_checked : box27758_13_gram53.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram53_run box27758_13_gram53_left_eq box27758_13_gram53_right_eq box27758_13_gram54_checked box27758_13_gram55_checked

private def box27758_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram52_right.bind (run row27758Orientation.signs 5 0x40314391509197819031))).map Grid.toRows)
private def box27758_13_gram58_run0 : Option (Grid 12) := box27758_13_gram58_run0Rows.map Grid.ofRows
private theorem box27758_13_gram58_run0_eq : (box27758_13_gram52_right.bind (run row27758Orientation.signs 5 0x40314391509197819031)) = box27758_13_gram58_run0 := by decide +kernel

private theorem box27758_13_gram58_run : box27758_13_gram52_right.bind (run row27758Orientation.signs 5 0x40314391509197819031) = box27758_13_gram58_run0 :=
  box27758_13_gram58_run0_eq

private def box27758_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram58_run0 0 0 4 6 (-87082582046289) false).map Grid.toRows)
private def box27758_13_gram58_left : Option (Grid 12) := box27758_13_gram58_leftRows.map Grid.ofRows
private theorem box27758_13_gram58_left_eq : splitChild? row27758Orientation.signs box27758_13_gram58_run0 0 0 4 6 (-87082582046289) false = box27758_13_gram58_left := by decide +kernel

private def box27758_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram58_run0 0 0 4 6 (-87082582046289) true).map Grid.toRows)
private def box27758_13_gram58_right : Option (Grid 12) := box27758_13_gram58_rightRows.map Grid.ofRows
private theorem box27758_13_gram58_right_eq : splitChild? row27758Orientation.signs box27758_13_gram58_run0 0 0 4 6 (-87082582046289) true = box27758_13_gram58_right := by decide +kernel

private def box27758_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram58_left.bind (run row27758Orientation.signs 10 0x7194976476207054759197647620705475916094))).map Grid.toRows)
private def box27758_13_gram59_run0 : Option (Grid 12) := box27758_13_gram59_run0Rows.map Grid.ofRows
private theorem box27758_13_gram59_run0_eq : (box27758_13_gram58_left.bind (run row27758Orientation.signs 10 0x7194976476207054759197647620705475916094)) = box27758_13_gram59_run0 := by decide +kernel

private theorem box27758_13_gram59_run : box27758_13_gram58_left.bind (run row27758Orientation.signs 10 0x7194976476207054759197647620705475916094) = box27758_13_gram59_run0 :=
  box27758_13_gram59_run0_eq

private def box27758_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram59_run0 0 0 1 9 (123010612528267) false).map Grid.toRows)
private def box27758_13_gram59_left : Option (Grid 12) := box27758_13_gram59_leftRows.map Grid.ofRows
private theorem box27758_13_gram59_left_eq : splitChild? row27758Orientation.signs box27758_13_gram59_run0 0 0 1 9 (123010612528267) false = box27758_13_gram59_left := by decide +kernel

private def box27758_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram59_run0 0 0 1 9 (123010612528267) true).map Grid.toRows)
private def box27758_13_gram59_right : Option (Grid 12) := box27758_13_gram59_rightRows.map Grid.ofRows
private theorem box27758_13_gram59_right_eq : splitChild? row27758Orientation.signs box27758_13_gram59_run0 0 0 1 9 (123010612528267) true = box27758_13_gram59_right := by decide +kernel

private def box27758_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram59_left.bind (run row27758Orientation.signs 32 0x85a686a56574a861a841759076208695a465a1656574607270626540762060947054859390537062759176415341403161946094819384914391509195419031))).map Grid.toRows)
private def box27758_13_gram60_run0 : Option (Grid 12) := box27758_13_gram60_run0Rows.map Grid.ofRows
private theorem box27758_13_gram60_run0_eq : (box27758_13_gram59_left.bind (run row27758Orientation.signs 32 0x85a686a56574a861a841759076208695a465a1656574607270626540762060947054859390537062759176415341403161946094819384914391509195419031)) = box27758_13_gram60_run0 := by decide +kernel

private theorem box27758_13_gram60_run : box27758_13_gram59_left.bind (run row27758Orientation.signs 32 0x85a686a56574a861a841759076208695a465a1656574607270626540762060947054859390537062759176415341403161946094819384914391509195419031) = box27758_13_gram60_run0 :=
  box27758_13_gram60_run0_eq

def box27758_13_gram60 : Tree 12 := .close 32 0x85a686a56574a861a841759076208695a465a1656574607270626540762060947054859390537062759176415341403161946094819384914391509195419031
private theorem box27758_13_gram60_checked : box27758_13_gram60.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram60_run (by decide +kernel)

private def box27758_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram59_right.bind (run row27758Orientation.signs 32 0x918491549581845185baa841a450a1656574a461a0617620a165709465749764a06497417620719470946094b5849764a16470548593534140317620659461946094705484938193759143915091974195419031))).map Grid.toRows)
private def box27758_13_gram61_run0 : Option (Grid 12) := box27758_13_gram61_run0Rows.map Grid.ofRows
private theorem box27758_13_gram61_run0_eq : (box27758_13_gram59_right.bind (run row27758Orientation.signs 32 0x918491549581845185baa841a450a1656574a461a0617620a165709465749764a06497417620719470946094b5849764a16470548593534140317620659461946094705484938193759143915091974195419031)) = box27758_13_gram61_run0 := by decide +kernel

private def box27758_13_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram61_run0.bind (run row27758Orientation.signs 10 0x918491549581845185baa841a450a1656574a461))).map Grid.toRows)
private def box27758_13_gram61_run32 : Option (Grid 12) := box27758_13_gram61_run32Rows.map Grid.ofRows
private theorem box27758_13_gram61_run32_eq : (box27758_13_gram61_run0.bind (run row27758Orientation.signs 10 0x918491549581845185baa841a450a1656574a461)) = box27758_13_gram61_run32 := by decide +kernel

private theorem box27758_13_gram61_run : box27758_13_gram59_right.bind (run row27758Orientation.signs 42 0x918491549581845185baa841a450a1656574a461a0617620a165709465749764a06497417620719470946094b5849764a16470548593534140317620659461946094705484938193759143915091974195419031) = box27758_13_gram61_run32 :=
  run_from_eq row27758Orientation.signs 32 10 0x918491549581845185baa841a450a1656574a461a0617620a165709465749764a06497417620719470946094b5849764a16470548593534140317620659461946094705484938193759143915091974195419031 box27758_13_gram61_run0_eq (box27758_13_gram61_run32_eq)

def box27758_13_gram61 : Tree 12 := .close 42 0x918491549581845185baa841a450a1656574a461a0617620a165709465749764a06497417620719470946094b5849764a16470548593534140317620659461946094705484938193759143915091974195419031
private theorem box27758_13_gram61_checked : box27758_13_gram61.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram61_run (by decide +kernel)

def box27758_13_gram59 : Tree 12 := .split 10 0x7194976476207054759197647620705475916094 1 9 (123010612528267) box27758_13_gram60 box27758_13_gram61
private theorem box27758_13_gram59_checked : box27758_13_gram59.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram59_run box27758_13_gram59_left_eq box27758_13_gram59_right_eq box27758_13_gram60_checked box27758_13_gram61_checked

private def box27758_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram58_right.bind (run row27758Orientation.signs 7 0x9764762070547591976470946094))).map Grid.toRows)
private def box27758_13_gram62_run0 : Option (Grid 12) := box27758_13_gram62_run0Rows.map Grid.ofRows
private theorem box27758_13_gram62_run0_eq : (box27758_13_gram58_right.bind (run row27758Orientation.signs 7 0x9764762070547591976470946094)) = box27758_13_gram62_run0 := by decide +kernel

private theorem box27758_13_gram62_run : box27758_13_gram58_right.bind (run row27758Orientation.signs 7 0x9764762070547591976470946094) = box27758_13_gram62_run0 :=
  box27758_13_gram62_run0_eq

private def box27758_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram62_run0 0 0 1 9 (123010612528267) false).map Grid.toRows)
private def box27758_13_gram62_left : Option (Grid 12) := box27758_13_gram62_leftRows.map Grid.ofRows
private theorem box27758_13_gram62_left_eq : splitChild? row27758Orientation.signs box27758_13_gram62_run0 0 0 1 9 (123010612528267) false = box27758_13_gram62_left := by decide +kernel

private def box27758_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram62_run0 0 0 1 9 (123010612528267) true).map Grid.toRows)
private def box27758_13_gram62_right : Option (Grid 12) := box27758_13_gram62_rightRows.map Grid.ofRows
private theorem box27758_13_gram62_right_eq : splitChild? row27758Orientation.signs box27758_13_gram62_run0 0 0 1 9 (123010612528267) true = box27758_13_gram62_right := by decide +kernel

private def box27758_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram62_left.bind (run row27758Orientation.signs 32 0xa154a4818451a841a460a160a45085ba60a5a085a1656574a861a061a841a4507620a1657094657497647054a062759180915091a0616540762070946094b5849764a164a154705485939053534140317620a4958694619470946094705484938193759143915091974195419031))).map Grid.toRows)
private def box27758_13_gram63_run0 : Option (Grid 12) := box27758_13_gram63_run0Rows.map Grid.ofRows
private theorem box27758_13_gram63_run0_eq : (box27758_13_gram62_left.bind (run row27758Orientation.signs 32 0xa154a4818451a841a460a160a45085ba60a5a085a1656574a861a061a841a4507620a1657094657497647054a062759180915091a0616540762070946094b5849764a164a154705485939053534140317620a4958694619470946094705484938193759143915091974195419031)) = box27758_13_gram63_run0 := by decide +kernel

private def box27758_13_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram63_run0.bind (run row27758Orientation.signs 23 0xa154a4818451a841a460a160a45085ba60a5a085a1656574a861a061a841a4507620a1657094657497647054a062))).map Grid.toRows)
private def box27758_13_gram63_run32 : Option (Grid 12) := box27758_13_gram63_run32Rows.map Grid.ofRows
private theorem box27758_13_gram63_run32_eq : (box27758_13_gram63_run0.bind (run row27758Orientation.signs 23 0xa154a4818451a841a460a160a45085ba60a5a085a1656574a861a061a841a4507620a1657094657497647054a062)) = box27758_13_gram63_run32 := by decide +kernel

private theorem box27758_13_gram63_run : box27758_13_gram62_left.bind (run row27758Orientation.signs 55 0xa154a4818451a841a460a160a45085ba60a5a085a1656574a861a061a841a4507620a1657094657497647054a062759180915091a0616540762070946094b5849764a164a154705485939053534140317620a4958694619470946094705484938193759143915091974195419031) = box27758_13_gram63_run32 :=
  run_from_eq row27758Orientation.signs 32 23 0xa154a4818451a841a460a160a45085ba60a5a085a1656574a861a061a841a4507620a1657094657497647054a062759180915091a0616540762070946094b5849764a164a154705485939053534140317620a4958694619470946094705484938193759143915091974195419031 box27758_13_gram63_run0_eq (box27758_13_gram63_run32_eq)

def box27758_13_gram63 : Tree 12 := .close 55 0xa154a4818451a841a460a160a45085ba60a5a085a1656574a861a061a841a4507620a1657094657497647054a062759180915091a0616540762070946094b5849764a164a154705485939053534140317620a4958694619470946094705484938193759143915091974195419031
private theorem box27758_13_gram63_checked : box27758_13_gram63.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram62_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram63_run (by decide +kernel)

private def box27758_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram62_right.bind (run row27758Orientation.signs 29 0x918491549581845185baa861a841a450a165a062a0616540a1656094b5848593654153414031a495869465946194849381934391509195419031))).map Grid.toRows)
private def box27758_13_gram64_run0 : Option (Grid 12) := box27758_13_gram64_run0Rows.map Grid.ofRows
private theorem box27758_13_gram64_run0_eq : (box27758_13_gram62_right.bind (run row27758Orientation.signs 29 0x918491549581845185baa861a841a450a165a062a0616540a1656094b5848593654153414031a495869465946194849381934391509195419031)) = box27758_13_gram64_run0 := by decide +kernel

private theorem box27758_13_gram64_run : box27758_13_gram62_right.bind (run row27758Orientation.signs 29 0x918491549581845185baa861a841a450a165a062a0616540a1656094b5848593654153414031a495869465946194849381934391509195419031) = box27758_13_gram64_run0 :=
  box27758_13_gram64_run0_eq

def box27758_13_gram64 : Tree 12 := .close 29 0x918491549581845185baa861a841a450a165a062a0616540a1656094b5848593654153414031a495869465946194849381934391509195419031
private theorem box27758_13_gram64_checked : box27758_13_gram64.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram64_run (by decide +kernel)

def box27758_13_gram62 : Tree 12 := .split 7 0x9764762070547591976470946094 1 9 (123010612528267) box27758_13_gram63 box27758_13_gram64
private theorem box27758_13_gram62_checked : box27758_13_gram62.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram62_run box27758_13_gram62_left_eq box27758_13_gram62_right_eq box27758_13_gram63_checked box27758_13_gram64_checked

def box27758_13_gram58 : Tree 12 := .split 5 0x40314391509197819031 4 6 (-87082582046289) box27758_13_gram59 box27758_13_gram62
private theorem box27758_13_gram58_checked : box27758_13_gram58.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram58_run box27758_13_gram58_left_eq box27758_13_gram58_right_eq box27758_13_gram59_checked box27758_13_gram62_checked

def box27758_13_gram52 : Tree 12 := .split 0 0x0 1 9 (113460682160789) box27758_13_gram53 box27758_13_gram58
private theorem box27758_13_gram52_checked : box27758_13_gram52.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram52_run box27758_13_gram52_left_eq box27758_13_gram52_right_eq box27758_13_gram53_checked box27758_13_gram58_checked

def box27758_13_gram44 : Tree 12 := .split 3 0x403181934391 4 6 (-98162346027133) box27758_13_gram45 box27758_13_gram52
private theorem box27758_13_gram44_checked : box27758_13_gram44.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram44_run box27758_13_gram44_left_eq box27758_13_gram44_right_eq box27758_13_gram45_checked box27758_13_gram52_checked

def box27758_13_gram42 : Tree 12 := .split 0 0x0 1 9 (94360821425833) box27758_13_gram43 box27758_13_gram44
theorem box27758_13_gram42_checked : box27758_13_gram42.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram42_run box27758_13_gram42_left_eq box27758_13_gram42_right_eq box27758_13_gram43_checked box27758_13_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
