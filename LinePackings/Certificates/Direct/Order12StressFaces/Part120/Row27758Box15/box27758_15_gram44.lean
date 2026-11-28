module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.Bounds

/-! # Gram checks for row 27758 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_15_gram44_run : box27758_15_gram43_left.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram43_left :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram43_left

private def box27758_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram43_left 0 0 1 9 (95917200064975) false).map Grid.toRows)
private def box27758_15_gram44_left : Option (Grid 12) := box27758_15_gram44_leftRows.map Grid.ofRows
private theorem box27758_15_gram44_left_eq : splitChild? row27758Orientation.signs box27758_15_gram43_left 0 0 1 9 (95917200064975) false = box27758_15_gram44_left := by decide +kernel

private def box27758_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram43_left 0 0 1 9 (95917200064975) true).map Grid.toRows)
private def box27758_15_gram44_right : Option (Grid 12) := box27758_15_gram44_rightRows.map Grid.ofRows
private theorem box27758_15_gram44_right_eq : splitChild? row27758Orientation.signs box27758_15_gram43_left 0 0 1 9 (95917200064975) true = box27758_15_gram44_right := by decide +kernel

private def box27758_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram44_left.bind (run row27758Orientation.signs 32 0x40966094905360727091974153414031649097409140431040967694607270624391974176947194609497647054509197417590649076207194609497649153607240316490762076946094705490536072706275914391978197415341403195407694609470548193915390537591539143915091409197419531))).map Grid.toRows)
private def box27758_15_gram45_run0 : Option (Grid 12) := box27758_15_gram45_run0Rows.map Grid.ofRows
private theorem box27758_15_gram45_run0_eq : (box27758_15_gram44_left.bind (run row27758Orientation.signs 32 0x40966094905360727091974153414031649097409140431040967694607270624391974176947194609497647054509197417590649076207194609497649153607240316490762076946094705490536072706275914391978197415341403195407694609470548193915390537591539143915091409197419531)) = box27758_15_gram45_run0 := by decide +kernel

private def box27758_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram45_run0.bind (run row27758Orientation.signs 30 0x409660949053607270919741534140316490974091404310409676946072706243919741769471946094976470545091974175906490762071946094))).map Grid.toRows)
private def box27758_15_gram45_run32 : Option (Grid 12) := box27758_15_gram45_run32Rows.map Grid.ofRows
private theorem box27758_15_gram45_run32_eq : (box27758_15_gram45_run0.bind (run row27758Orientation.signs 30 0x409660949053607270919741534140316490974091404310409676946072706243919741769471946094976470545091974175906490762071946094)) = box27758_15_gram45_run32 := by decide +kernel

private theorem box27758_15_gram45_run : box27758_15_gram44_left.bind (run row27758Orientation.signs 62 0x40966094905360727091974153414031649097409140431040967694607270624391974176947194609497647054509197417590649076207194609497649153607240316490762076946094705490536072706275914391978197415341403195407694609470548193915390537591539143915091409197419531) = box27758_15_gram45_run32 :=
  run_from_eq row27758Orientation.signs 32 30 0x40966094905360727091974153414031649097409140431040967694607270624391974176947194609497647054509197417590649076207194609497649153607240316490762076946094705490536072706275914391978197415341403195407694609470548193915390537591539143915091409197419531 box27758_15_gram45_run0_eq (box27758_15_gram45_run32_eq)

def box27758_15_gram45 : Tree 12 := .close 62 0x40966094905360727091974153414031649097409140431040967694607270624391974176947194609497647054509197417590649076207194609497649153607240316490762076946094705490536072706275914391978197415341403195407694609470548193915390537591539143915091409197419531
private theorem box27758_15_gram45_checked : box27758_15_gram45.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram45_run (by decide +kernel)

private theorem box27758_15_gram46_run : box27758_15_gram44_right.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram44_right :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram44_right

private def box27758_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram44_right 0 0 4 6 (-99733248854098) false).map Grid.toRows)
private def box27758_15_gram46_left : Option (Grid 12) := box27758_15_gram46_leftRows.map Grid.ofRows
private theorem box27758_15_gram46_left_eq : splitChild? row27758Orientation.signs box27758_15_gram44_right 0 0 4 6 (-99733248854098) false = box27758_15_gram46_left := by decide +kernel

private def box27758_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram44_right 0 0 4 6 (-99733248854098) true).map Grid.toRows)
private def box27758_15_gram46_right : Option (Grid 12) := box27758_15_gram46_rightRows.map Grid.ofRows
private theorem box27758_15_gram46_right_eq : splitChild? row27758Orientation.signs box27758_15_gram44_right 0 0 4 6 (-99733248854098) true = box27758_15_gram46_right := by decide +kernel

private theorem box27758_15_gram47_run : box27758_15_gram46_left.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram46_left :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram46_left

private def box27758_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram46_left 0 0 1 9 (114880809662385) false).map Grid.toRows)
private def box27758_15_gram47_left : Option (Grid 12) := box27758_15_gram47_leftRows.map Grid.ofRows
private theorem box27758_15_gram47_left_eq : splitChild? row27758Orientation.signs box27758_15_gram46_left 0 0 1 9 (114880809662385) false = box27758_15_gram47_left := by decide +kernel

private def box27758_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram46_left 0 0 1 9 (114880809662385) true).map Grid.toRows)
private def box27758_15_gram47_right : Option (Grid 12) := box27758_15_gram47_rightRows.map Grid.ofRows
private theorem box27758_15_gram47_right_eq : splitChild? row27758Orientation.signs box27758_15_gram46_left 0 0 1 9 (114880809662385) true = box27758_15_gram47_right := by decide +kernel

private def box27758_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram47_left.bind (run row27758Orientation.signs 15 0x409660949053607295407054759197815341403176948193439150919741))).map Grid.toRows)
private def box27758_15_gram48_run0 : Option (Grid 12) := box27758_15_gram48_run0Rows.map Grid.ofRows
private theorem box27758_15_gram48_run0_eq : (box27758_15_gram47_left.bind (run row27758Orientation.signs 15 0x409660949053607295407054759197815341403176948193439150919741)) = box27758_15_gram48_run0 := by decide +kernel

private theorem box27758_15_gram48_run : box27758_15_gram47_left.bind (run row27758Orientation.signs 15 0x409660949053607295407054759197815341403176948193439150919741) = box27758_15_gram48_run0 :=
  box27758_15_gram48_run0_eq

def box27758_15_gram48 : Tree 12 := .close 15 0x409660949053607295407054759197815341403176948193439150919741
private theorem box27758_15_gram48_checked : box27758_15_gram48.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram48_run (by decide +kernel)

private def box27758_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram47_right.bind (run row27758Orientation.signs 23 0x70547591976476207054759197647620705475848593905353414031619470946094439150914091974195419031))).map Grid.toRows)
private def box27758_15_gram49_run0 : Option (Grid 12) := box27758_15_gram49_run0Rows.map Grid.ofRows
private theorem box27758_15_gram49_run0_eq : (box27758_15_gram47_right.bind (run row27758Orientation.signs 23 0x70547591976476207054759197647620705475848593905353414031619470946094439150914091974195419031)) = box27758_15_gram49_run0 := by decide +kernel

private theorem box27758_15_gram49_run : box27758_15_gram47_right.bind (run row27758Orientation.signs 23 0x70547591976476207054759197647620705475848593905353414031619470946094439150914091974195419031) = box27758_15_gram49_run0 :=
  box27758_15_gram49_run0_eq

private def box27758_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram49_run0 0 0 4 6 (-110729809733632) false).map Grid.toRows)
private def box27758_15_gram49_left : Option (Grid 12) := box27758_15_gram49_leftRows.map Grid.ofRows
private theorem box27758_15_gram49_left_eq : splitChild? row27758Orientation.signs box27758_15_gram49_run0 0 0 4 6 (-110729809733632) false = box27758_15_gram49_left := by decide +kernel

private def box27758_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram49_run0 0 0 4 6 (-110729809733632) true).map Grid.toRows)
private def box27758_15_gram49_right : Option (Grid 12) := box27758_15_gram49_rightRows.map Grid.ofRows
private theorem box27758_15_gram49_right_eq : splitChild? row27758Orientation.signs box27758_15_gram49_run0 0 0 4 6 (-110729809733632) true = box27758_15_gram49_right := by decide +kernel

private def box27758_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram49_left.bind (run row27758Orientation.signs 27 0x706270919071974176419710719461949174617470627641617076209710976460727062764176207194619460949764607270627641))).map Grid.toRows)
private def box27758_15_gram50_run0 : Option (Grid 12) := box27758_15_gram50_run0Rows.map Grid.ofRows
private theorem box27758_15_gram50_run0_eq : (box27758_15_gram49_left.bind (run row27758Orientation.signs 27 0x706270919071974176419710719461949174617470627641617076209710976460727062764176207194619460949764607270627641)) = box27758_15_gram50_run0 := by decide +kernel

private theorem box27758_15_gram50_run : box27758_15_gram49_left.bind (run row27758Orientation.signs 27 0x706270919071974176419710719461949174617470627641617076209710976460727062764176207194619460949764607270627641) = box27758_15_gram50_run0 :=
  box27758_15_gram50_run0_eq

def box27758_15_gram50 : Tree 12 := .close 27 0x706270919071974176419710719461949174617470627641617076209710976460727062764176207194619460949764607270627641
private theorem box27758_15_gram50_checked : box27758_15_gram50.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram50_run (by decide +kernel)

private theorem box27758_15_gram51_run : box27758_15_gram49_right.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram49_right :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram49_right

private def box27758_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram49_right 0 0 1 9 (124362614461090) false).map Grid.toRows)
private def box27758_15_gram51_left : Option (Grid 12) := box27758_15_gram51_leftRows.map Grid.ofRows
private theorem box27758_15_gram51_left_eq : splitChild? row27758Orientation.signs box27758_15_gram49_right 0 0 1 9 (124362614461090) false = box27758_15_gram51_left := by decide +kernel

private def box27758_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram49_right 0 0 1 9 (124362614461090) true).map Grid.toRows)
private def box27758_15_gram51_right : Option (Grid 12) := box27758_15_gram51_rightRows.map Grid.ofRows
private theorem box27758_15_gram51_right_eq : splitChild? row27758Orientation.signs box27758_15_gram49_right 0 0 1 9 (124362614461090) true = box27758_15_gram51_right := by decide +kernel

private def box27758_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram51_left.bind (run row27758Orientation.signs 11 0x40966094905360727641534140316194705443915091))).map Grid.toRows)
private def box27758_15_gram52_run0 : Option (Grid 12) := box27758_15_gram52_run0Rows.map Grid.ofRows
private theorem box27758_15_gram52_run0_eq : (box27758_15_gram51_left.bind (run row27758Orientation.signs 11 0x40966094905360727641534140316194705443915091)) = box27758_15_gram52_run0 := by decide +kernel

private theorem box27758_15_gram52_run : box27758_15_gram51_left.bind (run row27758Orientation.signs 11 0x40966094905360727641534140316194705443915091) = box27758_15_gram52_run0 :=
  box27758_15_gram52_run0_eq

def box27758_15_gram52 : Tree 12 := .close 11 0x40966094905360727641534140316194705443915091
private theorem box27758_15_gram52_checked : box27758_15_gram52.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram52_run (by decide +kernel)

private def box27758_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram51_right.bind (run row27758Orientation.signs 32 0x85b7b5638791b67187417541b1a5a16571946574976475307620b3986094b984b5847364a16470546072706276418541534140317620b4956594639461946094849381934391509195419031))).map Grid.toRows)
private def box27758_15_gram53_run0 : Option (Grid 12) := box27758_15_gram53_run0Rows.map Grid.ofRows
private theorem box27758_15_gram53_run0_eq : (box27758_15_gram51_right.bind (run row27758Orientation.signs 32 0x85b7b5638791b67187417541b1a5a16571946574976475307620b3986094b984b5847364a16470546072706276418541534140317620b4956594639461946094849381934391509195419031)) = box27758_15_gram53_run0 := by decide +kernel

private def box27758_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram53_run0.bind (run row27758Orientation.signs 6 0x85b7b5638791b67187417541))).map Grid.toRows)
private def box27758_15_gram53_run32 : Option (Grid 12) := box27758_15_gram53_run32Rows.map Grid.ofRows
private theorem box27758_15_gram53_run32_eq : (box27758_15_gram53_run0.bind (run row27758Orientation.signs 6 0x85b7b5638791b67187417541)) = box27758_15_gram53_run32 := by decide +kernel

private theorem box27758_15_gram53_run : box27758_15_gram51_right.bind (run row27758Orientation.signs 38 0x85b7b5638791b67187417541b1a5a16571946574976475307620b3986094b984b5847364a16470546072706276418541534140317620b4956594639461946094849381934391509195419031) = box27758_15_gram53_run32 :=
  run_from_eq row27758Orientation.signs 32 6 0x85b7b5638791b67187417541b1a5a16571946574976475307620b3986094b984b5847364a16470546072706276418541534140317620b4956594639461946094849381934391509195419031 box27758_15_gram53_run0_eq (box27758_15_gram53_run32_eq)

def box27758_15_gram53 : Tree 12 := .close 38 0x85b7b5638791b67187417541b1a5a16571946574976475307620b3986094b984b5847364a16470546072706276418541534140317620b4956594639461946094849381934391509195419031
private theorem box27758_15_gram53_checked : box27758_15_gram53.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram53_run (by decide +kernel)

def box27758_15_gram51 : Tree 12 := .split 0 0x0 1 9 (124362614461090) box27758_15_gram52 box27758_15_gram53
private theorem box27758_15_gram51_checked : box27758_15_gram51.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram51_run box27758_15_gram51_left_eq box27758_15_gram51_right_eq box27758_15_gram52_checked box27758_15_gram53_checked

def box27758_15_gram49 : Tree 12 := .split 23 0x70547591976476207054759197647620705475848593905353414031619470946094439150914091974195419031 4 6 (-110729809733632) box27758_15_gram50 box27758_15_gram51
private theorem box27758_15_gram49_checked : box27758_15_gram49.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram49_run box27758_15_gram49_left_eq box27758_15_gram49_right_eq box27758_15_gram50_checked box27758_15_gram51_checked

def box27758_15_gram47 : Tree 12 := .split 0 0x0 1 9 (114880809662385) box27758_15_gram48 box27758_15_gram49
private theorem box27758_15_gram47_checked : box27758_15_gram47.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram47_run box27758_15_gram47_left_eq box27758_15_gram47_right_eq box27758_15_gram48_checked box27758_15_gram49_checked

private theorem box27758_15_gram54_run : box27758_15_gram46_right.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram46_right :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram46_right

private def box27758_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram46_right 0 0 1 9 (114880809662385) false).map Grid.toRows)
private def box27758_15_gram54_left : Option (Grid 12) := box27758_15_gram54_leftRows.map Grid.ofRows
private theorem box27758_15_gram54_left_eq : splitChild? row27758Orientation.signs box27758_15_gram46_right 0 0 1 9 (114880809662385) false = box27758_15_gram54_left := by decide +kernel

private def box27758_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram46_right 0 0 1 9 (114880809662385) true).map Grid.toRows)
private def box27758_15_gram54_right : Option (Grid 12) := box27758_15_gram54_rightRows.map Grid.ofRows
private theorem box27758_15_gram54_right_eq : splitChild? row27758Orientation.signs box27758_15_gram46_right 0 0 1 9 (114880809662385) true = box27758_15_gram54_right := by decide +kernel

private def box27758_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram54_left.bind (run row27758Orientation.signs 15 0x974171949764762060947054905375919781534140318193439150919541))).map Grid.toRows)
private def box27758_15_gram55_run0 : Option (Grid 12) := box27758_15_gram55_run0Rows.map Grid.ofRows
private theorem box27758_15_gram55_run0_eq : (box27758_15_gram54_left.bind (run row27758Orientation.signs 15 0x974171949764762060947054905375919781534140318193439150919541)) = box27758_15_gram55_run0 := by decide +kernel

private theorem box27758_15_gram55_run : box27758_15_gram54_left.bind (run row27758Orientation.signs 15 0x974171949764762060947054905375919781534140318193439150919541) = box27758_15_gram55_run0 :=
  box27758_15_gram55_run0_eq

private def box27758_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram55_run0 0 0 4 6 (-88736687974564) false).map Grid.toRows)
private def box27758_15_gram55_left : Option (Grid 12) := box27758_15_gram55_leftRows.map Grid.ofRows
private theorem box27758_15_gram55_left_eq : splitChild? row27758Orientation.signs box27758_15_gram55_run0 0 0 4 6 (-88736687974564) false = box27758_15_gram55_left := by decide +kernel

private def box27758_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram55_run0 0 0 4 6 (-88736687974564) true).map Grid.toRows)
private def box27758_15_gram55_right : Option (Grid 12) := box27758_15_gram55_rightRows.map Grid.ofRows
private theorem box27758_15_gram55_right_eq : splitChild? row27758Orientation.signs box27758_15_gram55_run0 0 0 4 6 (-88736687974564) true = box27758_15_gram55_right := by decide +kernel

private def box27758_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram55_left.bind (run row27758Orientation.signs 23 0x97107194917497647062762076946072706297417694719497649741762071949764607270627620769470946094))).map Grid.toRows)
private def box27758_15_gram56_run0 : Option (Grid 12) := box27758_15_gram56_run0Rows.map Grid.ofRows
private theorem box27758_15_gram56_run0_eq : (box27758_15_gram55_left.bind (run row27758Orientation.signs 23 0x97107194917497647062762076946072706297417694719497649741762071949764607270627620769470946094)) = box27758_15_gram56_run0 := by decide +kernel

private theorem box27758_15_gram56_run : box27758_15_gram55_left.bind (run row27758Orientation.signs 23 0x97107194917497647062762076946072706297417694719497649741762071949764607270627620769470946094) = box27758_15_gram56_run0 :=
  box27758_15_gram56_run0_eq

def box27758_15_gram56 : Tree 12 := .close 23 0x97107194917497647062762076946072706297417694719497649741762071949764607270627620769470946094
private theorem box27758_15_gram56_checked : box27758_15_gram56.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram56_run (by decide +kernel)

private def box27758_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram55_right.bind (run row27758Orientation.signs 5 0x71949764762070946094))).map Grid.toRows)
private def box27758_15_gram57_run0 : Option (Grid 12) := box27758_15_gram57_run0Rows.map Grid.ofRows
private theorem box27758_15_gram57_run0_eq : (box27758_15_gram55_right.bind (run row27758Orientation.signs 5 0x71949764762070946094)) = box27758_15_gram57_run0 := by decide +kernel

private theorem box27758_15_gram57_run : box27758_15_gram55_right.bind (run row27758Orientation.signs 5 0x71949764762070946094) = box27758_15_gram57_run0 :=
  box27758_15_gram57_run0_eq

private def box27758_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram57_run0 0 0 1 9 (105399004863680) false).map Grid.toRows)
private def box27758_15_gram57_left : Option (Grid 12) := box27758_15_gram57_leftRows.map Grid.ofRows
private theorem box27758_15_gram57_left_eq : splitChild? row27758Orientation.signs box27758_15_gram57_run0 0 0 1 9 (105399004863680) false = box27758_15_gram57_left := by decide +kernel

private def box27758_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram57_run0 0 0 1 9 (105399004863680) true).map Grid.toRows)
private def box27758_15_gram57_right : Option (Grid 12) := box27758_15_gram57_rightRows.map Grid.ofRows
private theorem box27758_15_gram57_right_eq : splitChild? row27758Orientation.signs box27758_15_gram57_run0 0 0 1 9 (105399004863680) true = box27758_15_gram57_right := by decide +kernel

private def box27758_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram57_left.bind (run row27758Orientation.signs 32 0x87a18791a781a761a8418741a450a16576947194657461749764a051974165407620719460949764a164a064a1547054905360727062534140317620a4957694619460947054849381939053539143915091409197419541))).map Grid.toRows)
private def box27758_15_gram58_run0 : Option (Grid 12) := box27758_15_gram58_run0Rows.map Grid.ofRows
private theorem box27758_15_gram58_run0_eq : (box27758_15_gram57_left.bind (run row27758Orientation.signs 32 0x87a18791a781a761a8418741a450a16576947194657461749764a051974165407620719460949764a164a064a1547054905360727062534140317620a4957694619460947054849381939053539143915091409197419541)) = box27758_15_gram58_run0 := by decide +kernel

private def box27758_15_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram58_run0.bind (run row27758Orientation.signs 12 0x87a18791a781a761a8418741a450a1657694719465746174))).map Grid.toRows)
private def box27758_15_gram58_run32 : Option (Grid 12) := box27758_15_gram58_run32Rows.map Grid.ofRows
private theorem box27758_15_gram58_run32_eq : (box27758_15_gram58_run0.bind (run row27758Orientation.signs 12 0x87a18791a781a761a8418741a450a1657694719465746174)) = box27758_15_gram58_run32 := by decide +kernel

private theorem box27758_15_gram58_run : box27758_15_gram57_left.bind (run row27758Orientation.signs 44 0x87a18791a781a761a8418741a450a16576947194657461749764a051974165407620719460949764a164a064a1547054905360727062534140317620a4957694619460947054849381939053539143915091409197419541) = box27758_15_gram58_run32 :=
  run_from_eq row27758Orientation.signs 32 12 0x87a18791a781a761a8418741a450a16576947194657461749764a051974165407620719460949764a164a064a1547054905360727062534140317620a4957694619460947054849381939053539143915091409197419541 box27758_15_gram58_run0_eq (box27758_15_gram58_run32_eq)

def box27758_15_gram58 : Tree 12 := .close 44 0x87a18791a781a761a8418741a450a16576947194657461749764a051974165407620719460949764a164a064a1547054905360727062534140317620a4957694619460947054849381939053539143915091409197419541
private theorem box27758_15_gram58_checked : box27758_15_gram58.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram58_run (by decide +kernel)

private def box27758_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram57_right.bind (run row27758Orientation.signs 32 0xa084a06484938053a4818451a841534150418490a450a150431085ba40a5a085a1656574763280915091a061a841a4503250a16565747364a0645273a061325065407620529752a670946094b5846574976473649264a164a15470548593925390538491526153414231403132704260216065407620a495639461946094705481939053759173915391439150914091974195419031))).map Grid.toRows)
private def box27758_15_gram59_run0 : Option (Grid 12) := box27758_15_gram59_run0Rows.map Grid.ofRows
private theorem box27758_15_gram59_run0_eq : (box27758_15_gram57_right.bind (run row27758Orientation.signs 32 0xa084a06484938053a4818451a841534150418490a450a150431085ba40a5a085a1656574763280915091a061a841a4503250a16565747364a0645273a061325065407620529752a670946094b5846574976473649264a164a15470548593925390538491526153414231403132704260216065407620a495639461946094705481939053759173915391439150914091974195419031)) = box27758_15_gram59_run0 := by decide +kernel

private def box27758_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram59_run0.bind (run row27758Orientation.signs 32 0xa084a06484938053a4818451a841534150418490a450a150431085ba40a5a085a1656574763280915091a061a841a4503250a16565747364a0645273a061325065407620529752a670946094b5846574976473649264))).map Grid.toRows)
private def box27758_15_gram59_run32 : Option (Grid 12) := box27758_15_gram59_run32Rows.map Grid.ofRows
private theorem box27758_15_gram59_run32_eq : (box27758_15_gram59_run0.bind (run row27758Orientation.signs 32 0xa084a06484938053a4818451a841534150418490a450a150431085ba40a5a085a1656574763280915091a061a841a4503250a16565747364a0645273a061325065407620529752a670946094b5846574976473649264)) = box27758_15_gram59_run32 := by decide +kernel

private def box27758_15_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram59_run32.bind (run row27758Orientation.signs 11 0xa084a06484938053a4818451a841534150418490a450))).map Grid.toRows)
private def box27758_15_gram59_run64 : Option (Grid 12) := box27758_15_gram59_run64Rows.map Grid.ofRows
private theorem box27758_15_gram59_run64_eq : (box27758_15_gram59_run32.bind (run row27758Orientation.signs 11 0xa084a06484938053a4818451a841534150418490a450)) = box27758_15_gram59_run64 := by decide +kernel

private theorem box27758_15_gram59_run : box27758_15_gram57_right.bind (run row27758Orientation.signs 75 0xa084a06484938053a4818451a841534150418490a450a150431085ba40a5a085a1656574763280915091a061a841a4503250a16565747364a0645273a061325065407620529752a670946094b5846574976473649264a164a15470548593925390538491526153414231403132704260216065407620a495639461946094705481939053759173915391439150914091974195419031) = box27758_15_gram59_run64 :=
  run_from_eq row27758Orientation.signs 32 43 0xa084a06484938053a4818451a841534150418490a450a150431085ba40a5a085a1656574763280915091a061a841a4503250a16565747364a0645273a061325065407620529752a670946094b5846574976473649264a164a15470548593925390538491526153414231403132704260216065407620a495639461946094705481939053759173915391439150914091974195419031 box27758_15_gram59_run0_eq (run_from_eq row27758Orientation.signs 32 11 0xa084a06484938053a4818451a841534150418490a450a150431085ba40a5a085a1656574763280915091a061a841a4503250a16565747364a0645273a061325065407620529752a670946094b5846574976473649264 box27758_15_gram59_run32_eq (box27758_15_gram59_run64_eq))

def box27758_15_gram59 : Tree 12 := .close 75 0xa084a06484938053a4818451a841534150418490a450a150431085ba40a5a085a1656574763280915091a061a841a4503250a16565747364a0645273a061325065407620529752a670946094b5846574976473649264a164a15470548593925390538491526153414231403132704260216065407620a495639461946094705481939053759173915391439150914091974195419031
private theorem box27758_15_gram59_checked : box27758_15_gram59.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram59_run (by decide +kernel)

def box27758_15_gram57 : Tree 12 := .split 5 0x71949764762070946094 1 9 (105399004863680) box27758_15_gram58 box27758_15_gram59
private theorem box27758_15_gram57_checked : box27758_15_gram57.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram55_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram57_run box27758_15_gram57_left_eq box27758_15_gram57_right_eq box27758_15_gram58_checked box27758_15_gram59_checked

def box27758_15_gram55 : Tree 12 := .split 15 0x974171949764762060947054905375919781534140318193439150919541 4 6 (-88736687974564) box27758_15_gram56 box27758_15_gram57
private theorem box27758_15_gram55_checked : box27758_15_gram55.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram55_run box27758_15_gram55_left_eq box27758_15_gram55_right_eq box27758_15_gram56_checked box27758_15_gram57_checked

private def box27758_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram54_right.bind (run row27758Orientation.signs 4 0x4031439150919031))).map Grid.toRows)
private def box27758_15_gram60_run0 : Option (Grid 12) := box27758_15_gram60_run0Rows.map Grid.ofRows
private theorem box27758_15_gram60_run0_eq : (box27758_15_gram54_right.bind (run row27758Orientation.signs 4 0x4031439150919031)) = box27758_15_gram60_run0 := by decide +kernel

private theorem box27758_15_gram60_run : box27758_15_gram54_right.bind (run row27758Orientation.signs 4 0x4031439150919031) = box27758_15_gram60_run0 :=
  box27758_15_gram60_run0_eq

private def box27758_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram60_run0 0 0 4 6 (-88736687974564) false).map Grid.toRows)
private def box27758_15_gram60_left : Option (Grid 12) := box27758_15_gram60_leftRows.map Grid.ofRows
private theorem box27758_15_gram60_left_eq : splitChild? row27758Orientation.signs box27758_15_gram60_run0 0 0 4 6 (-88736687974564) false = box27758_15_gram60_left := by decide +kernel

private def box27758_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram60_run0 0 0 4 6 (-88736687974564) true).map Grid.toRows)
private def box27758_15_gram60_right : Option (Grid 12) := box27758_15_gram60_rightRows.map Grid.ofRows
private theorem box27758_15_gram60_right_eq : splitChild? row27758Orientation.signs box27758_15_gram60_run0 0 0 4 6 (-88736687974564) true = box27758_15_gram60_right := by decide +kernel

private def box27758_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram60_left.bind (run row27758Orientation.signs 16 0x9764762070547591976476207054759197419764762070547591709460949764))).map Grid.toRows)
private def box27758_15_gram61_run0 : Option (Grid 12) := box27758_15_gram61_run0Rows.map Grid.ofRows
private theorem box27758_15_gram61_run0_eq : (box27758_15_gram60_left.bind (run row27758Orientation.signs 16 0x9764762070547591976476207054759197419764762070547591709460949764)) = box27758_15_gram61_run0 := by decide +kernel

private theorem box27758_15_gram61_run : box27758_15_gram60_left.bind (run row27758Orientation.signs 16 0x9764762070547591976476207054759197419764762070547591709460949764) = box27758_15_gram61_run0 :=
  box27758_15_gram61_run0_eq

private def box27758_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram61_run0 0 0 1 9 (124362614461090) false).map Grid.toRows)
private def box27758_15_gram61_left : Option (Grid 12) := box27758_15_gram61_leftRows.map Grid.ofRows
private theorem box27758_15_gram61_left_eq : splitChild? row27758Orientation.signs box27758_15_gram61_run0 0 0 1 9 (124362614461090) false = box27758_15_gram61_left := by decide +kernel

private def box27758_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram61_run0 0 0 1 9 (124362614461090) true).map Grid.toRows)
private def box27758_15_gram61_right : Option (Grid 12) := box27758_15_gram61_rightRows.map Grid.ofRows
private theorem box27758_15_gram61_right_eq : splitChild? row27758Orientation.signs box27758_15_gram61_run0 0 0 1 9 (124362614461090) true = box27758_15_gram61_right := by decide +kernel

private def box27758_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram61_left.bind (run row27758Orientation.signs 29 0x41a5a185a184a841a450a051a1656574654076206094a164a0647054859390537062759176415341403161946094849381934391509195419031))).map Grid.toRows)
private def box27758_15_gram62_run0 : Option (Grid 12) := box27758_15_gram62_run0Rows.map Grid.ofRows
private theorem box27758_15_gram62_run0_eq : (box27758_15_gram61_left.bind (run row27758Orientation.signs 29 0x41a5a185a184a841a450a051a1656574654076206094a164a0647054859390537062759176415341403161946094849381934391509195419031)) = box27758_15_gram62_run0 := by decide +kernel

private theorem box27758_15_gram62_run : box27758_15_gram61_left.bind (run row27758Orientation.signs 29 0x41a5a185a184a841a450a051a1656574654076206094a164a0647054859390537062759176415341403161946094849381934391509195419031) = box27758_15_gram62_run0 :=
  box27758_15_gram62_run0_eq

def box27758_15_gram62 : Tree 12 := .close 29 0x41a5a185a184a841a450a051a1656574654076206094a164a0647054859390537062759176415341403161946094849381934391509195419031
private theorem box27758_15_gram62_checked : box27758_15_gram62.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram62_run (by decide +kernel)

private def box27758_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram61_right.bind (run row27758Orientation.signs 32 0x938585baa841a450a184a154a061a160a450a085a084a154a061a841a450a154a061a450a154a061a450a154a061a450a1656574a0617620a165709465749764a0647620759470946094b5849764a164705485938091534140317620a4956594619470946094705484938193759143915091974195419031))).map Grid.toRows)
private def box27758_15_gram63_run0 : Option (Grid 12) := box27758_15_gram63_run0Rows.map Grid.ofRows
private theorem box27758_15_gram63_run0_eq : (box27758_15_gram61_right.bind (run row27758Orientation.signs 32 0x938585baa841a450a184a154a061a160a450a085a084a154a061a841a450a154a061a450a154a061a450a154a061a450a1656574a0617620a165709465749764a0647620759470946094b5849764a164705485938091534140317620a4956594619470946094705484938193759143915091974195419031)) = box27758_15_gram63_run0 := by decide +kernel

private def box27758_15_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram63_run0.bind (run row27758Orientation.signs 28 0x938585baa841a450a184a154a061a160a450a085a084a154a061a841a450a154a061a450a154a061a450a154a061a450a1656574a0617620))).map Grid.toRows)
private def box27758_15_gram63_run32 : Option (Grid 12) := box27758_15_gram63_run32Rows.map Grid.ofRows
private theorem box27758_15_gram63_run32_eq : (box27758_15_gram63_run0.bind (run row27758Orientation.signs 28 0x938585baa841a450a184a154a061a160a450a085a084a154a061a841a450a154a061a450a154a061a450a154a061a450a1656574a0617620)) = box27758_15_gram63_run32 := by decide +kernel

private theorem box27758_15_gram63_run : box27758_15_gram61_right.bind (run row27758Orientation.signs 60 0x938585baa841a450a184a154a061a160a450a085a084a154a061a841a450a154a061a450a154a061a450a154a061a450a1656574a0617620a165709465749764a0647620759470946094b5849764a164705485938091534140317620a4956594619470946094705484938193759143915091974195419031) = box27758_15_gram63_run32 :=
  run_from_eq row27758Orientation.signs 32 28 0x938585baa841a450a184a154a061a160a450a085a084a154a061a841a450a154a061a450a154a061a450a154a061a450a1656574a0617620a165709465749764a0647620759470946094b5849764a164705485938091534140317620a4956594619470946094705484938193759143915091974195419031 box27758_15_gram63_run0_eq (box27758_15_gram63_run32_eq)

def box27758_15_gram63 : Tree 12 := .close 60 0x938585baa841a450a184a154a061a160a450a085a084a154a061a841a450a154a061a450a154a061a450a154a061a450a1656574a0617620a165709465749764a0647620759470946094b5849764a164705485938091534140317620a4956594619470946094705484938193759143915091974195419031
private theorem box27758_15_gram63_checked : box27758_15_gram63.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram61_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram63_run (by decide +kernel)

def box27758_15_gram61 : Tree 12 := .split 16 0x9764762070547591976476207054759197419764762070547591709460949764 1 9 (124362614461090) box27758_15_gram62 box27758_15_gram63
private theorem box27758_15_gram61_checked : box27758_15_gram61.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram61_run box27758_15_gram61_left_eq box27758_15_gram61_right_eq box27758_15_gram62_checked box27758_15_gram63_checked

private theorem box27758_15_gram64_run : box27758_15_gram60_right.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram60_right :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram60_right

private def box27758_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram60_right 0 0 1 9 (124362614461090) false).map Grid.toRows)
private def box27758_15_gram64_left : Option (Grid 12) := box27758_15_gram64_leftRows.map Grid.ofRows
private theorem box27758_15_gram64_left_eq : splitChild? row27758Orientation.signs box27758_15_gram60_right 0 0 1 9 (124362614461090) false = box27758_15_gram64_left := by decide +kernel

private def box27758_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram60_right 0 0 1 9 (124362614461090) true).map Grid.toRows)
private def box27758_15_gram64_right : Option (Grid 12) := box27758_15_gram64_rightRows.map Grid.ofRows
private theorem box27758_15_gram64_right_eq : splitChild? row27758Orientation.signs box27758_15_gram60_right 0 0 1 9 (124362614461090) true = box27758_15_gram64_right := by decide +kernel

private def box27758_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram64_left.bind (run row27758Orientation.signs 32 0x41a5a185a184a841a45085baa085a184a084a154a841a450a061a1656574a0646540762070946094b58470548593905375918091978153414031a49561948493819343915091974195419031))).map Grid.toRows)
private def box27758_15_gram65_run0 : Option (Grid 12) := box27758_15_gram65_run0Rows.map Grid.ofRows
private theorem box27758_15_gram65_run0_eq : (box27758_15_gram64_left.bind (run row27758Orientation.signs 32 0x41a5a185a184a841a45085baa085a184a084a154a841a450a061a1656574a0646540762070946094b58470548593905375918091978153414031a49561948493819343915091974195419031)) = box27758_15_gram65_run0 := by decide +kernel

private def box27758_15_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram65_run0.bind (run row27758Orientation.signs 6 0x41a5a185a184a841a45085ba))).map Grid.toRows)
private def box27758_15_gram65_run32 : Option (Grid 12) := box27758_15_gram65_run32Rows.map Grid.ofRows
private theorem box27758_15_gram65_run32_eq : (box27758_15_gram65_run0.bind (run row27758Orientation.signs 6 0x41a5a185a184a841a45085ba)) = box27758_15_gram65_run32 := by decide +kernel

private theorem box27758_15_gram65_run : box27758_15_gram64_left.bind (run row27758Orientation.signs 38 0x41a5a185a184a841a45085baa085a184a084a154a841a450a061a1656574a0646540762070946094b58470548593905375918091978153414031a49561948493819343915091974195419031) = box27758_15_gram65_run32 :=
  run_from_eq row27758Orientation.signs 32 6 0x41a5a185a184a841a45085baa085a184a084a154a841a450a061a1656574a0646540762070946094b58470548593905375918091978153414031a49561948493819343915091974195419031 box27758_15_gram65_run0_eq (box27758_15_gram65_run32_eq)

def box27758_15_gram65 : Tree 12 := .close 38 0x41a5a185a184a841a45085baa085a184a084a154a841a450a061a1656574a0646540762070946094b58470548593905375918091978153414031a49561948493819343915091974195419031
private theorem box27758_15_gram65_checked : box27758_15_gram65.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram64_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram65_run (by decide +kernel)

private def box27758_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram64_right.bind (run row27758Orientation.signs 32 0xa185a184a154a460a45085baa085a061a841a160a45085baa896a085a084a154a841a950a450a061a16565406094b584a0648593809153414031a4958694659461946094849381934391509195419031))).map Grid.toRows)
private def box27758_15_gram66_run0 : Option (Grid 12) := box27758_15_gram66_run0Rows.map Grid.ofRows
private theorem box27758_15_gram66_run0_eq : (box27758_15_gram64_right.bind (run row27758Orientation.signs 32 0xa185a184a154a460a45085baa085a061a841a160a45085baa896a085a084a154a841a950a450a061a16565406094b584a0648593809153414031a4958694659461946094849381934391509195419031)) = box27758_15_gram66_run0 := by decide +kernel

private def box27758_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram66_run0.bind (run row27758Orientation.signs 8 0xa185a184a154a460a45085baa085a061))).map Grid.toRows)
private def box27758_15_gram66_run32 : Option (Grid 12) := box27758_15_gram66_run32Rows.map Grid.ofRows
private theorem box27758_15_gram66_run32_eq : (box27758_15_gram66_run0.bind (run row27758Orientation.signs 8 0xa185a184a154a460a45085baa085a061)) = box27758_15_gram66_run32 := by decide +kernel

private theorem box27758_15_gram66_run : box27758_15_gram64_right.bind (run row27758Orientation.signs 40 0xa185a184a154a460a45085baa085a061a841a160a45085baa896a085a084a154a841a950a450a061a16565406094b584a0648593809153414031a4958694659461946094849381934391509195419031) = box27758_15_gram66_run32 :=
  run_from_eq row27758Orientation.signs 32 8 0xa185a184a154a460a45085baa085a061a841a160a45085baa896a085a084a154a841a950a450a061a16565406094b584a0648593809153414031a4958694659461946094849381934391509195419031 box27758_15_gram66_run0_eq (box27758_15_gram66_run32_eq)

def box27758_15_gram66 : Tree 12 := .close 40 0xa185a184a154a460a45085baa085a061a841a160a45085baa896a085a084a154a841a950a450a061a16565406094b584a0648593809153414031a4958694659461946094849381934391509195419031
private theorem box27758_15_gram66_checked : box27758_15_gram66.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram66_run (by decide +kernel)

def box27758_15_gram64 : Tree 12 := .split 0 0x0 1 9 (124362614461090) box27758_15_gram65 box27758_15_gram66
private theorem box27758_15_gram64_checked : box27758_15_gram64.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram64_run box27758_15_gram64_left_eq box27758_15_gram64_right_eq box27758_15_gram65_checked box27758_15_gram66_checked

def box27758_15_gram60 : Tree 12 := .split 4 0x4031439150919031 4 6 (-88736687974564) box27758_15_gram61 box27758_15_gram64
private theorem box27758_15_gram60_checked : box27758_15_gram60.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram60_run box27758_15_gram60_left_eq box27758_15_gram60_right_eq box27758_15_gram61_checked box27758_15_gram64_checked

def box27758_15_gram54 : Tree 12 := .split 0 0x0 1 9 (114880809662385) box27758_15_gram55 box27758_15_gram60
private theorem box27758_15_gram54_checked : box27758_15_gram54.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram54_run box27758_15_gram54_left_eq box27758_15_gram54_right_eq box27758_15_gram55_checked box27758_15_gram60_checked

def box27758_15_gram46 : Tree 12 := .split 0 0x0 4 6 (-99733248854098) box27758_15_gram47 box27758_15_gram54
private theorem box27758_15_gram46_checked : box27758_15_gram46.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram46_run box27758_15_gram46_left_eq box27758_15_gram46_right_eq box27758_15_gram47_checked box27758_15_gram54_checked

def box27758_15_gram44 : Tree 12 := .split 0 0x0 1 9 (95917200064975) box27758_15_gram45 box27758_15_gram46
theorem box27758_15_gram44_checked : box27758_15_gram44.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram44_run box27758_15_gram44_left_eq box27758_15_gram44_right_eq box27758_15_gram45_checked box27758_15_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
