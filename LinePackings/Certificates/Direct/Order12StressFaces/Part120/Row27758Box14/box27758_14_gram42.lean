module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.Bounds

/-! # Gram checks for row 27758 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_14_gram42_run : box27758_14_gram41_left.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram41_left :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram41_left

private def box27758_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram41_left 0 0 1 9 (95138355226631) false).map Grid.toRows)
private def box27758_14_gram42_left : Option (Grid 12) := box27758_14_gram42_leftRows.map Grid.ofRows
private theorem box27758_14_gram42_left_eq : splitChild? row27758Orientation.signs box27758_14_gram41_left 0 0 1 9 (95138355226631) false = box27758_14_gram42_left := by decide +kernel

private def box27758_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram41_left 0 0 1 9 (95138355226631) true).map Grid.toRows)
private def box27758_14_gram42_right : Option (Grid 12) := box27758_14_gram42_rightRows.map Grid.ofRows
private theorem box27758_14_gram42_right_eq : splitChild? row27758Orientation.signs box27758_14_gram41_left 0 0 1 9 (95138355226631) true = box27758_14_gram42_right := by decide +kernel

private def box27758_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram42_left.bind (run row27758Orientation.signs 32 0x40966094905360726490769470546072509197417541534140317194917497644391649076207694609470549153905360727062759197819741534140319540769460947054819391539053759153914391509140919741))).map Grid.toRows)
private def box27758_14_gram43_run0 : Option (Grid 12) := box27758_14_gram43_run0Rows.map Grid.ofRows
private theorem box27758_14_gram43_run0_eq : (box27758_14_gram42_left.bind (run row27758Orientation.signs 32 0x40966094905360726490769470546072509197417541534140317194917497644391649076207694609470549153905360727062759197819741534140319540769460947054819391539053759153914391509140919741)) = box27758_14_gram43_run0 := by decide +kernel

private def box27758_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram43_run0.bind (run row27758Orientation.signs 12 0x409660949053607264907694705460725091974175415341))).map Grid.toRows)
private def box27758_14_gram43_run32 : Option (Grid 12) := box27758_14_gram43_run32Rows.map Grid.ofRows
private theorem box27758_14_gram43_run32_eq : (box27758_14_gram43_run0.bind (run row27758Orientation.signs 12 0x409660949053607264907694705460725091974175415341)) = box27758_14_gram43_run32 := by decide +kernel

private theorem box27758_14_gram43_run : box27758_14_gram42_left.bind (run row27758Orientation.signs 44 0x40966094905360726490769470546072509197417541534140317194917497644391649076207694609470549153905360727062759197819741534140319540769460947054819391539053759153914391509140919741) = box27758_14_gram43_run32 :=
  run_from_eq row27758Orientation.signs 32 12 0x40966094905360726490769470546072509197417541534140317194917497644391649076207694609470549153905360727062759197819741534140319540769460947054819391539053759153914391509140919741 box27758_14_gram43_run0_eq (box27758_14_gram43_run32_eq)

def box27758_14_gram43 : Tree 12 := .close 44 0x40966094905360726490769470546072509197417541534140317194917497644391649076207694609470549153905360727062759197819741534140319540769460947054819391539053759153914391509140919741
private theorem box27758_14_gram43_checked : box27758_14_gram43.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram43_run (by decide +kernel)

private def box27758_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram42_right.bind (run row27758Orientation.signs 1 0x8193))).map Grid.toRows)
private def box27758_14_gram44_run0 : Option (Grid 12) := box27758_14_gram44_run0Rows.map Grid.ofRows
private theorem box27758_14_gram44_run0_eq : (box27758_14_gram42_right.bind (run row27758Orientation.signs 1 0x8193)) = box27758_14_gram44_run0 := by decide +kernel

private theorem box27758_14_gram44_run : box27758_14_gram42_right.bind (run row27758Orientation.signs 1 0x8193) = box27758_14_gram44_run0 :=
  box27758_14_gram44_run0_eq

private def box27758_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram44_run0 0 0 4 6 (-98946982422611) false).map Grid.toRows)
private def box27758_14_gram44_left : Option (Grid 12) := box27758_14_gram44_leftRows.map Grid.ofRows
private theorem box27758_14_gram44_left_eq : splitChild? row27758Orientation.signs box27758_14_gram44_run0 0 0 4 6 (-98946982422611) false = box27758_14_gram44_left := by decide +kernel

private def box27758_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram44_run0 0 0 4 6 (-98946982422611) true).map Grid.toRows)
private def box27758_14_gram44_right : Option (Grid 12) := box27758_14_gram44_rightRows.map Grid.ofRows
private theorem box27758_14_gram44_right_eq : splitChild? row27758Orientation.signs box27758_14_gram44_run0 0 0 4 6 (-98946982422611) true = box27758_14_gram44_right := by decide +kernel

private theorem box27758_14_gram45_run : box27758_14_gram44_left.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram44_left :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram44_left

private def box27758_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram44_left 0 0 1 9 (114170199645943) false).map Grid.toRows)
private def box27758_14_gram45_left : Option (Grid 12) := box27758_14_gram45_leftRows.map Grid.ofRows
private theorem box27758_14_gram45_left_eq : splitChild? row27758Orientation.signs box27758_14_gram44_left 0 0 1 9 (114170199645943) false = box27758_14_gram45_left := by decide +kernel

private def box27758_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram44_left 0 0 1 9 (114170199645943) true).map Grid.toRows)
private def box27758_14_gram45_right : Option (Grid 12) := box27758_14_gram45_rightRows.map Grid.ofRows
private theorem box27758_14_gram45_right_eq : splitChild? row27758Orientation.signs box27758_14_gram44_left 0 0 1 9 (114170199645943) true = box27758_14_gram45_right := by decide +kernel

private def box27758_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram45_left.bind (run row27758Orientation.signs 32 0x907550749764905370627590649097409540762040966094976470549053607270627591978153414031762076946094705481937591439150919781974195419031))).map Grid.toRows)
private def box27758_14_gram46_run0 : Option (Grid 12) := box27758_14_gram46_run0Rows.map Grid.ofRows
private theorem box27758_14_gram46_run0_eq : (box27758_14_gram45_left.bind (run row27758Orientation.signs 32 0x907550749764905370627590649097409540762040966094976470549053607270627591978153414031762076946094705481937591439150919781974195419031)) = box27758_14_gram46_run0 := by decide +kernel

private def box27758_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram46_run0.bind (run row27758Orientation.signs 1 0x9075))).map Grid.toRows)
private def box27758_14_gram46_run32 : Option (Grid 12) := box27758_14_gram46_run32Rows.map Grid.ofRows
private theorem box27758_14_gram46_run32_eq : (box27758_14_gram46_run0.bind (run row27758Orientation.signs 1 0x9075)) = box27758_14_gram46_run32 := by decide +kernel

private theorem box27758_14_gram46_run : box27758_14_gram45_left.bind (run row27758Orientation.signs 33 0x907550749764905370627590649097409540762040966094976470549053607270627591978153414031762076946094705481937591439150919781974195419031) = box27758_14_gram46_run32 :=
  run_from_eq row27758Orientation.signs 32 1 0x907550749764905370627590649097409540762040966094976470549053607270627591978153414031762076946094705481937591439150919781974195419031 box27758_14_gram46_run0_eq (box27758_14_gram46_run32_eq)

def box27758_14_gram46 : Tree 12 := .close 33 0x907550749764905370627590649097409540762040966094976470549053607270627591978153414031762076946094705481937591439150919781974195419031
private theorem box27758_14_gram46_checked : box27758_14_gram46.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram46_run (by decide +kernel)

private def box27758_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram45_right.bind (run row27758Orientation.signs 17 0x97647054762070946094758470548593534140317591439150919781974195419031))).map Grid.toRows)
private def box27758_14_gram47_run0 : Option (Grid 12) := box27758_14_gram47_run0Rows.map Grid.ofRows
private theorem box27758_14_gram47_run0_eq : (box27758_14_gram45_right.bind (run row27758Orientation.signs 17 0x97647054762070946094758470548593534140317591439150919781974195419031)) = box27758_14_gram47_run0 := by decide +kernel

private theorem box27758_14_gram47_run : box27758_14_gram45_right.bind (run row27758Orientation.signs 17 0x97647054762070946094758470548593534140317591439150919781974195419031) = box27758_14_gram47_run0 :=
  box27758_14_gram47_run0_eq

private def box27758_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram47_run0 0 0 4 6 (-109985226354601) false).map Grid.toRows)
private def box27758_14_gram47_left : Option (Grid 12) := box27758_14_gram47_leftRows.map Grid.ofRows
private theorem box27758_14_gram47_left_eq : splitChild? row27758Orientation.signs box27758_14_gram47_run0 0 0 4 6 (-109985226354601) false = box27758_14_gram47_left := by decide +kernel

private def box27758_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram47_run0 0 0 4 6 (-109985226354601) true).map Grid.toRows)
private def box27758_14_gram47_right : Option (Grid 12) := box27758_14_gram47_rightRows.map Grid.ofRows
private theorem box27758_14_gram47_right_eq : splitChild? row27758Orientation.signs box27758_14_gram47_run0 0 0 4 6 (-109985226354601) true = box27758_14_gram47_right := by decide +kernel

private def box27758_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram47_left.bind (run row27758Orientation.signs 12 0x974171309710731071949764736470627641762061946094))).map Grid.toRows)
private def box27758_14_gram48_run0 : Option (Grid 12) := box27758_14_gram48_run0Rows.map Grid.ofRows
private theorem box27758_14_gram48_run0_eq : (box27758_14_gram47_left.bind (run row27758Orientation.signs 12 0x974171309710731071949764736470627641762061946094)) = box27758_14_gram48_run0 := by decide +kernel

private theorem box27758_14_gram48_run : box27758_14_gram47_left.bind (run row27758Orientation.signs 12 0x974171309710731071949764736470627641762061946094) = box27758_14_gram48_run0 :=
  box27758_14_gram48_run0_eq

def box27758_14_gram48 : Tree 12 := .close 12 0x974171309710731071949764736470627641762061946094
private theorem box27758_14_gram48_checked : box27758_14_gram48.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram48_run (by decide +kernel)

private def box27758_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram47_right.bind (run row27758Orientation.signs 8 0x65747620706276416194609470547591))).map Grid.toRows)
private def box27758_14_gram49_run0 : Option (Grid 12) := box27758_14_gram49_run0Rows.map Grid.ofRows
private theorem box27758_14_gram49_run0_eq : (box27758_14_gram47_right.bind (run row27758Orientation.signs 8 0x65747620706276416194609470547591)) = box27758_14_gram49_run0 := by decide +kernel

private theorem box27758_14_gram49_run : box27758_14_gram47_right.bind (run row27758Orientation.signs 8 0x65747620706276416194609470547591) = box27758_14_gram49_run0 :=
  box27758_14_gram49_run0_eq

private def box27758_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram49_run0 0 0 1 9 (123686121855599) false).map Grid.toRows)
private def box27758_14_gram49_left : Option (Grid 12) := box27758_14_gram49_leftRows.map Grid.ofRows
private theorem box27758_14_gram49_left_eq : splitChild? row27758Orientation.signs box27758_14_gram49_run0 0 0 1 9 (123686121855599) false = box27758_14_gram49_left := by decide +kernel

private def box27758_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram49_run0 0 0 1 9 (123686121855599) true).map Grid.toRows)
private def box27758_14_gram49_right : Option (Grid 12) := box27758_14_gram49_rightRows.map Grid.ofRows
private theorem box27758_14_gram49_right_eq : splitChild? row27758Orientation.signs box27758_14_gram49_run0 0 0 1 9 (123686121855599) true = box27758_14_gram49_right := by decide +kernel

private def box27758_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram49_left.bind (run row27758Orientation.signs 11 0x60949053607276415341403161947054439150919541))).map Grid.toRows)
private def box27758_14_gram50_run0 : Option (Grid 12) := box27758_14_gram50_run0Rows.map Grid.ofRows
private theorem box27758_14_gram50_run0_eq : (box27758_14_gram49_left.bind (run row27758Orientation.signs 11 0x60949053607276415341403161947054439150919541)) = box27758_14_gram50_run0 := by decide +kernel

private theorem box27758_14_gram50_run : box27758_14_gram49_left.bind (run row27758Orientation.signs 11 0x60949053607276415341403161947054439150919541) = box27758_14_gram50_run0 :=
  box27758_14_gram50_run0_eq

def box27758_14_gram50 : Tree 12 := .close 11 0x60949053607276415341403161947054439150919541
private theorem box27758_14_gram50_checked : box27758_14_gram50.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram50_run (by decide +kernel)

private def box27758_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram49_right.bind (run row27758Orientation.signs 32 0x84a1a481a451a160a085a165657461747164a0646072a061a8417620a1657594609465749764a1647054607270628091a4617641854140317620a1656594619460947054849381934391509195419031))).map Grid.toRows)
private def box27758_14_gram51_run0 : Option (Grid 12) := box27758_14_gram51_run0Rows.map Grid.ofRows
private theorem box27758_14_gram51_run0_eq : (box27758_14_gram49_right.bind (run row27758Orientation.signs 32 0x84a1a481a451a160a085a165657461747164a0646072a061a8417620a1657594609465749764a1647054607270628091a4617641854140317620a1656594619460947054849381934391509195419031)) = box27758_14_gram51_run0 := by decide +kernel

private def box27758_14_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram51_run0.bind (run row27758Orientation.signs 8 0x84a1a481a451a160a085a16565746174))).map Grid.toRows)
private def box27758_14_gram51_run32 : Option (Grid 12) := box27758_14_gram51_run32Rows.map Grid.ofRows
private theorem box27758_14_gram51_run32_eq : (box27758_14_gram51_run0.bind (run row27758Orientation.signs 8 0x84a1a481a451a160a085a16565746174)) = box27758_14_gram51_run32 := by decide +kernel

private theorem box27758_14_gram51_run : box27758_14_gram49_right.bind (run row27758Orientation.signs 40 0x84a1a481a451a160a085a165657461747164a0646072a061a8417620a1657594609465749764a1647054607270628091a4617641854140317620a1656594619460947054849381934391509195419031) = box27758_14_gram51_run32 :=
  run_from_eq row27758Orientation.signs 32 8 0x84a1a481a451a160a085a165657461747164a0646072a061a8417620a1657594609465749764a1647054607270628091a4617641854140317620a1656594619460947054849381934391509195419031 box27758_14_gram51_run0_eq (box27758_14_gram51_run32_eq)

def box27758_14_gram51 : Tree 12 := .close 40 0x84a1a481a451a160a085a165657461747164a0646072a061a8417620a1657594609465749764a1647054607270628091a4617641854140317620a1656594619460947054849381934391509195419031
private theorem box27758_14_gram51_checked : box27758_14_gram51.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram49_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram51_run (by decide +kernel)

def box27758_14_gram49 : Tree 12 := .split 8 0x65747620706276416194609470547591 1 9 (123686121855599) box27758_14_gram50 box27758_14_gram51
private theorem box27758_14_gram49_checked : box27758_14_gram49.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram49_run box27758_14_gram49_left_eq box27758_14_gram49_right_eq box27758_14_gram50_checked box27758_14_gram51_checked

def box27758_14_gram47 : Tree 12 := .split 17 0x97647054762070946094758470548593534140317591439150919781974195419031 4 6 (-109985226354601) box27758_14_gram48 box27758_14_gram49
private theorem box27758_14_gram47_checked : box27758_14_gram47.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram47_run box27758_14_gram47_left_eq box27758_14_gram47_right_eq box27758_14_gram48_checked box27758_14_gram49_checked

def box27758_14_gram45 : Tree 12 := .split 0 0x0 1 9 (114170199645943) box27758_14_gram46 box27758_14_gram47
private theorem box27758_14_gram45_checked : box27758_14_gram45.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram45_run box27758_14_gram45_left_eq box27758_14_gram45_right_eq box27758_14_gram46_checked box27758_14_gram47_checked

private theorem box27758_14_gram52_run : box27758_14_gram44_right.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram44_right :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram44_right

private def box27758_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram44_right 0 0 1 9 (114170199645943) false).map Grid.toRows)
private def box27758_14_gram52_left : Option (Grid 12) := box27758_14_gram52_leftRows.map Grid.ofRows
private theorem box27758_14_gram52_left_eq : splitChild? row27758Orientation.signs box27758_14_gram44_right 0 0 1 9 (114170199645943) false = box27758_14_gram52_left := by decide +kernel

private def box27758_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram44_right 0 0 1 9 (114170199645943) true).map Grid.toRows)
private def box27758_14_gram52_right : Option (Grid 12) := box27758_14_gram52_rightRows.map Grid.ofRows
private theorem box27758_14_gram52_right_eq : splitChild? row27758Orientation.signs box27758_14_gram44_right 0 0 1 9 (114170199645943) true = box27758_14_gram52_right := by decide +kernel

private def box27758_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram52_left.bind (run row27758Orientation.signs 17 0x71949764905395407620709460947054905353414031759143915091978197419541))).map Grid.toRows)
private def box27758_14_gram53_run0 : Option (Grid 12) := box27758_14_gram53_run0Rows.map Grid.ofRows
private theorem box27758_14_gram53_run0_eq : (box27758_14_gram52_left.bind (run row27758Orientation.signs 17 0x71949764905395407620709460947054905353414031759143915091978197419541)) = box27758_14_gram53_run0 := by decide +kernel

private theorem box27758_14_gram53_run : box27758_14_gram52_left.bind (run row27758Orientation.signs 17 0x71949764905395407620709460947054905353414031759143915091978197419541) = box27758_14_gram53_run0 :=
  box27758_14_gram53_run0_eq

private def box27758_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram53_run0 0 0 4 6 (-87908738490622) false).map Grid.toRows)
private def box27758_14_gram53_left : Option (Grid 12) := box27758_14_gram53_leftRows.map Grid.ofRows
private theorem box27758_14_gram53_left_eq : splitChild? row27758Orientation.signs box27758_14_gram53_run0 0 0 4 6 (-87908738490622) false = box27758_14_gram53_left := by decide +kernel

private def box27758_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram53_run0 0 0 4 6 (-87908738490622) true).map Grid.toRows)
private def box27758_14_gram53_right : Option (Grid 12) := box27758_14_gram53_rightRows.map Grid.ofRows
private theorem box27758_14_gram53_right_eq : splitChild? row27758Orientation.signs box27758_14_gram53_run0 0 0 4 6 (-87908738490622) true = box27758_14_gram53_right := by decide +kernel

private def box27758_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram53_left.bind (run row27758Orientation.signs 32 0x761070957694617497646072706270919741759076207095769471946194917497646072706297417590762076947194976460727062974176207694719460949764705475919741))).map Grid.toRows)
private def box27758_14_gram54_run0 : Option (Grid 12) := box27758_14_gram54_run0Rows.map Grid.ofRows
private theorem box27758_14_gram54_run0_eq : (box27758_14_gram53_left.bind (run row27758Orientation.signs 32 0x761070957694617497646072706270919741759076207095769471946194917497646072706297417590762076947194976460727062974176207694719460949764705475919741)) = box27758_14_gram54_run0 := by decide +kernel

private def box27758_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram54_run0.bind (run row27758Orientation.signs 4 0x7610709576946174))).map Grid.toRows)
private def box27758_14_gram54_run32 : Option (Grid 12) := box27758_14_gram54_run32Rows.map Grid.ofRows
private theorem box27758_14_gram54_run32_eq : (box27758_14_gram54_run0.bind (run row27758Orientation.signs 4 0x7610709576946174)) = box27758_14_gram54_run32 := by decide +kernel

private theorem box27758_14_gram54_run : box27758_14_gram53_left.bind (run row27758Orientation.signs 36 0x761070957694617497646072706270919741759076207095769471946194917497646072706297417590762076947194976460727062974176207694719460949764705475919741) = box27758_14_gram54_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0x761070957694617497646072706270919741759076207095769471946194917497646072706297417590762076947194976460727062974176207694719460949764705475919741 box27758_14_gram54_run0_eq (box27758_14_gram54_run32_eq)

def box27758_14_gram54 : Tree 12 := .close 36 0x761070957694617497646072706270919741759076207095769471946194917497646072706297417590762076947194976460727062974176207694719460949764705475919741
private theorem box27758_14_gram54_checked : box27758_14_gram54.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram54_run (by decide +kernel)

private def box27758_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram53_right.bind (run row27758Orientation.signs 8 0x71949764526121606540762061946094))).map Grid.toRows)
private def box27758_14_gram55_run0 : Option (Grid 12) := box27758_14_gram55_run0Rows.map Grid.ofRows
private theorem box27758_14_gram55_run0_eq : (box27758_14_gram53_right.bind (run row27758Orientation.signs 8 0x71949764526121606540762061946094)) = box27758_14_gram55_run0 := by decide +kernel

private theorem box27758_14_gram55_run : box27758_14_gram53_right.bind (run row27758Orientation.signs 8 0x71949764526121606540762061946094) = box27758_14_gram55_run0 :=
  box27758_14_gram55_run0_eq

private def box27758_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram55_run0 0 0 1 9 (104654277436287) false).map Grid.toRows)
private def box27758_14_gram55_left : Option (Grid 12) := box27758_14_gram55_leftRows.map Grid.ofRows
private theorem box27758_14_gram55_left_eq : splitChild? row27758Orientation.signs box27758_14_gram55_run0 0 0 1 9 (104654277436287) false = box27758_14_gram55_left := by decide +kernel

private def box27758_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram55_run0 0 0 1 9 (104654277436287) true).map Grid.toRows)
private def box27758_14_gram55_right : Option (Grid 12) := box27758_14_gram55_rightRows.map Grid.ofRows
private theorem box27758_14_gram55_right_eq : splitChild? row27758Orientation.signs box27758_14_gram55_run0 0 0 1 9 (104654277436287) true = box27758_14_gram55_right := by decide +kernel

private def box27758_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram55_left.bind (run row27758Orientation.signs 32 0x109880b7b0a57095a085a065b58465749174507497648764a06270628091a061a8418741854186907590a450954065407620a165869476947194609465749764a164a06470549053607270628491a05197415341403165407620a49576947194619470946094705481939053759153914391809150914091974195419031))).map Grid.toRows)
private def box27758_14_gram56_run0 : Option (Grid 12) := box27758_14_gram56_run0Rows.map Grid.ofRows
private theorem box27758_14_gram56_run0_eq : (box27758_14_gram55_left.bind (run row27758Orientation.signs 32 0x109880b7b0a57095a085a065b58465749174507497648764a06270628091a061a8418741854186907590a450954065407620a165869476947194609465749764a164a06470549053607270628491a05197415341403165407620a49576947194619470946094705481939053759153914391809150914091974195419031)) = box27758_14_gram56_run0 := by decide +kernel

private def box27758_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram56_run0.bind (run row27758Orientation.signs 31 0x109880b7b0a57095a085a065b58465749174507497648764a06270628091a061a8418741854186907590a450954065407620a16586947694719460946574))).map Grid.toRows)
private def box27758_14_gram56_run32 : Option (Grid 12) := box27758_14_gram56_run32Rows.map Grid.ofRows
private theorem box27758_14_gram56_run32_eq : (box27758_14_gram56_run0.bind (run row27758Orientation.signs 31 0x109880b7b0a57095a085a065b58465749174507497648764a06270628091a061a8418741854186907590a450954065407620a16586947694719460946574)) = box27758_14_gram56_run32 := by decide +kernel

private theorem box27758_14_gram56_run : box27758_14_gram55_left.bind (run row27758Orientation.signs 63 0x109880b7b0a57095a085a065b58465749174507497648764a06270628091a061a8418741854186907590a450954065407620a165869476947194609465749764a164a06470549053607270628491a05197415341403165407620a49576947194619470946094705481939053759153914391809150914091974195419031) = box27758_14_gram56_run32 :=
  run_from_eq row27758Orientation.signs 32 31 0x109880b7b0a57095a085a065b58465749174507497648764a06270628091a061a8418741854186907590a450954065407620a165869476947194609465749764a164a06470549053607270628491a05197415341403165407620a49576947194619470946094705481939053759153914391809150914091974195419031 box27758_14_gram56_run0_eq (box27758_14_gram56_run32_eq)

def box27758_14_gram56 : Tree 12 := .close 63 0x109880b7b0a57095a085a065b58465749174507497648764a06270628091a061a8418741854186907590a450954065407620a165869476947194609465749764a164a06470549053607270628491a05197415341403165407620a49576947194619470946094705481939053759153914391809150914091974195419031
private theorem box27758_14_gram56_checked : box27758_14_gram56.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram56_run (by decide +kernel)

private def box27758_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram55_right.bind (run row27758Orientation.signs 32 0x409660a540a5a085a0656574a0648593763280915091a051a841a4503250a1657694657473645273a05197413250954065407620529752a6719470946094657497647364a064a15470549253905353414031327052607620a495639461946094736470548193905375915391439150914091974195419031))).map Grid.toRows)
private def box27758_14_gram57_run0 : Option (Grid 12) := box27758_14_gram57_run0Rows.map Grid.ofRows
private theorem box27758_14_gram57_run0_eq : (box27758_14_gram55_right.bind (run row27758Orientation.signs 32 0x409660a540a5a085a0656574a0648593763280915091a051a841a4503250a1657694657473645273a05197413250954065407620529752a6719470946094657497647364a064a15470549253905353414031327052607620a495639461946094736470548193905375915391439150914091974195419031)) = box27758_14_gram57_run0 := by decide +kernel

private def box27758_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram57_run0.bind (run row27758Orientation.signs 28 0x409660a540a5a085a0656574a0648593763280915091a051a841a4503250a1657694657473645273a05197413250954065407620529752a6))).map Grid.toRows)
private def box27758_14_gram57_run32 : Option (Grid 12) := box27758_14_gram57_run32Rows.map Grid.ofRows
private theorem box27758_14_gram57_run32_eq : (box27758_14_gram57_run0.bind (run row27758Orientation.signs 28 0x409660a540a5a085a0656574a0648593763280915091a051a841a4503250a1657694657473645273a05197413250954065407620529752a6)) = box27758_14_gram57_run32 := by decide +kernel

private theorem box27758_14_gram57_run : box27758_14_gram55_right.bind (run row27758Orientation.signs 60 0x409660a540a5a085a0656574a0648593763280915091a051a841a4503250a1657694657473645273a05197413250954065407620529752a6719470946094657497647364a064a15470549253905353414031327052607620a495639461946094736470548193905375915391439150914091974195419031) = box27758_14_gram57_run32 :=
  run_from_eq row27758Orientation.signs 32 28 0x409660a540a5a085a0656574a0648593763280915091a051a841a4503250a1657694657473645273a05197413250954065407620529752a6719470946094657497647364a064a15470549253905353414031327052607620a495639461946094736470548193905375915391439150914091974195419031 box27758_14_gram57_run0_eq (box27758_14_gram57_run32_eq)

def box27758_14_gram57 : Tree 12 := .close 60 0x409660a540a5a085a0656574a0648593763280915091a051a841a4503250a1657694657473645273a05197413250954065407620529752a6719470946094657497647364a064a15470549253905353414031327052607620a495639461946094736470548193905375915391439150914091974195419031
private theorem box27758_14_gram57_checked : box27758_14_gram57.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram57_run (by decide +kernel)

def box27758_14_gram55 : Tree 12 := .split 8 0x71949764526121606540762061946094 1 9 (104654277436287) box27758_14_gram56 box27758_14_gram57
private theorem box27758_14_gram55_checked : box27758_14_gram55.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram53_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram55_run box27758_14_gram55_left_eq box27758_14_gram55_right_eq box27758_14_gram56_checked box27758_14_gram57_checked

def box27758_14_gram53 : Tree 12 := .split 17 0x71949764905395407620709460947054905353414031759143915091978197419541 4 6 (-87908738490622) box27758_14_gram54 box27758_14_gram55
private theorem box27758_14_gram53_checked : box27758_14_gram53.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram52_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram53_run box27758_14_gram53_left_eq box27758_14_gram53_right_eq box27758_14_gram54_checked box27758_14_gram55_checked

private def box27758_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram52_right.bind (run row27758Orientation.signs 9 0x705475848593534140314391509195419031))).map Grid.toRows)
private def box27758_14_gram58_run0 : Option (Grid 12) := box27758_14_gram58_run0Rows.map Grid.ofRows
private theorem box27758_14_gram58_run0_eq : (box27758_14_gram52_right.bind (run row27758Orientation.signs 9 0x705475848593534140314391509195419031)) = box27758_14_gram58_run0 := by decide +kernel

private theorem box27758_14_gram58_run : box27758_14_gram52_right.bind (run row27758Orientation.signs 9 0x705475848593534140314391509195419031) = box27758_14_gram58_run0 :=
  box27758_14_gram58_run0_eq

private def box27758_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram58_run0 0 0 4 6 (-87908738490622) false).map Grid.toRows)
private def box27758_14_gram58_left : Option (Grid 12) := box27758_14_gram58_leftRows.map Grid.ofRows
private theorem box27758_14_gram58_left_eq : splitChild? row27758Orientation.signs box27758_14_gram58_run0 0 0 4 6 (-87908738490622) false = box27758_14_gram58_left := by decide +kernel

private def box27758_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram58_run0 0 0 4 6 (-87908738490622) true).map Grid.toRows)
private def box27758_14_gram58_right : Option (Grid 12) := box27758_14_gram58_rightRows.map Grid.ofRows
private theorem box27758_14_gram58_right_eq : splitChild? row27758Orientation.signs box27758_14_gram58_run0 0 0 4 6 (-87908738490622) true = box27758_14_gram58_right := by decide +kernel

private def box27758_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram58_left.bind (run row27758Orientation.signs 9 0x719497647620709470547591976476206094))).map Grid.toRows)
private def box27758_14_gram59_run0 : Option (Grid 12) := box27758_14_gram59_run0Rows.map Grid.ofRows
private theorem box27758_14_gram59_run0_eq : (box27758_14_gram58_left.bind (run row27758Orientation.signs 9 0x719497647620709470547591976476206094)) = box27758_14_gram59_run0 := by decide +kernel

private theorem box27758_14_gram59_run : box27758_14_gram58_left.bind (run row27758Orientation.signs 9 0x719497647620709470547591976476206094) = box27758_14_gram59_run0 :=
  box27758_14_gram59_run0_eq

private def box27758_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram59_run0 0 0 1 9 (123686121855599) false).map Grid.toRows)
private def box27758_14_gram59_left : Option (Grid 12) := box27758_14_gram59_leftRows.map Grid.ofRows
private theorem box27758_14_gram59_left_eq : splitChild? row27758Orientation.signs box27758_14_gram59_run0 0 0 1 9 (123686121855599) false = box27758_14_gram59_left := by decide +kernel

private def box27758_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram59_run0 0 0 1 9 (123686121855599) true).map Grid.toRows)
private def box27758_14_gram59_right : Option (Grid 12) := box27758_14_gram59_rightRows.map Grid.ofRows
private theorem box27758_14_gram59_right_eq : splitChild? row27758Orientation.signs box27758_14_gram59_run0 0 0 1 9 (123686121855599) true = box27758_14_gram59_right := by decide +kernel

private def box27758_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram59_left.bind (run row27758Orientation.signs 32 0x84a1a4818451a45085baa165a1846574b532a861a461a051a841526032507620b398b2878695a465a16565748764a064527370628271874121603250b9406540762052977594719460945274976473649264a1647054859392539053b0727062826152619741764153414231403132704260216065407620869463947194619460947364705484938193759143915091974195419031))).map Grid.toRows)
private def box27758_14_gram60_run0 : Option (Grid 12) := box27758_14_gram60_run0Rows.map Grid.ofRows
private theorem box27758_14_gram60_run0_eq : (box27758_14_gram59_left.bind (run row27758Orientation.signs 32 0x84a1a4818451a45085baa165a1846574b532a861a461a051a841526032507620b398b2878695a465a16565748764a064527370628271874121603250b9406540762052977594719460945274976473649264a1647054859392539053b0727062826152619741764153414231403132704260216065407620869463947194619460947364705484938193759143915091974195419031)) = box27758_14_gram60_run0 := by decide +kernel

private def box27758_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram60_run0.bind (run row27758Orientation.signs 32 0x84a1a4818451a45085baa165a1846574b532a861a461a051a841526032507620b398b2878695a465a16565748764a064527370628271874121603250b9406540762052977594719460945274976473649264a1647054))).map Grid.toRows)
private def box27758_14_gram60_run32 : Option (Grid 12) := box27758_14_gram60_run32Rows.map Grid.ofRows
private theorem box27758_14_gram60_run32_eq : (box27758_14_gram60_run0.bind (run row27758Orientation.signs 32 0x84a1a4818451a45085baa165a1846574b532a861a461a051a841526032507620b398b2878695a465a16565748764a064527370628271874121603250b9406540762052977594719460945274976473649264a1647054)) = box27758_14_gram60_run32 := by decide +kernel

private def box27758_14_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram60_run32.bind (run row27758Orientation.signs 11 0x84a1a4818451a45085baa165a1846574b532a861a461))).map Grid.toRows)
private def box27758_14_gram60_run64 : Option (Grid 12) := box27758_14_gram60_run64Rows.map Grid.ofRows
private theorem box27758_14_gram60_run64_eq : (box27758_14_gram60_run32.bind (run row27758Orientation.signs 11 0x84a1a4818451a45085baa165a1846574b532a861a461)) = box27758_14_gram60_run64 := by decide +kernel

private theorem box27758_14_gram60_run : box27758_14_gram59_left.bind (run row27758Orientation.signs 75 0x84a1a4818451a45085baa165a1846574b532a861a461a051a841526032507620b398b2878695a465a16565748764a064527370628271874121603250b9406540762052977594719460945274976473649264a1647054859392539053b0727062826152619741764153414231403132704260216065407620869463947194619460947364705484938193759143915091974195419031) = box27758_14_gram60_run64 :=
  run_from_eq row27758Orientation.signs 32 43 0x84a1a4818451a45085baa165a1846574b532a861a461a051a841526032507620b398b2878695a465a16565748764a064527370628271874121603250b9406540762052977594719460945274976473649264a1647054859392539053b0727062826152619741764153414231403132704260216065407620869463947194619460947364705484938193759143915091974195419031 box27758_14_gram60_run0_eq (run_from_eq row27758Orientation.signs 32 11 0x84a1a4818451a45085baa165a1846574b532a861a461a051a841526032507620b398b2878695a465a16565748764a064527370628271874121603250b9406540762052977594719460945274976473649264a1647054 box27758_14_gram60_run32_eq (box27758_14_gram60_run64_eq))

def box27758_14_gram60 : Tree 12 := .close 75 0x84a1a4818451a45085baa165a1846574b532a861a461a051a841526032507620b398b2878695a465a16565748764a064527370628271874121603250b9406540762052977594719460945274976473649264a1647054859392539053b0727062826152619741764153414231403132704260216065407620869463947194619460947364705484938193759143915091974195419031
private theorem box27758_14_gram60_checked : box27758_14_gram60.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram60_run (by decide +kernel)

private def box27758_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram59_right.bind (run row27758Orientation.signs 32 0x41a5a185a184a451a84185baa184a154a841a450a085a084a061a841a450a165a0846574a450762070547591a0619741a165719465749764a064762070946094b5849764a164705480919741854140317620a49565946194609470548493819375914391509195419031))).map Grid.toRows)
private def box27758_14_gram61_run0 : Option (Grid 12) := box27758_14_gram61_run0Rows.map Grid.ofRows
private theorem box27758_14_gram61_run0_eq : (box27758_14_gram59_right.bind (run row27758Orientation.signs 32 0x41a5a185a184a451a84185baa184a154a841a450a085a084a061a841a450a165a0846574a450762070547591a0619741a165719465749764a064762070946094b5849764a164705480919741854140317620a49565946194609470548493819375914391509195419031)) = box27758_14_gram61_run0 := by decide +kernel

private def box27758_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram61_run0.bind (run row27758Orientation.signs 21 0x41a5a185a184a451a84185baa184a154a841a450a085a084a061a841a450a165a0846574a45076207054))).map Grid.toRows)
private def box27758_14_gram61_run32 : Option (Grid 12) := box27758_14_gram61_run32Rows.map Grid.ofRows
private theorem box27758_14_gram61_run32_eq : (box27758_14_gram61_run0.bind (run row27758Orientation.signs 21 0x41a5a185a184a451a84185baa184a154a841a450a085a084a061a841a450a165a0846574a45076207054)) = box27758_14_gram61_run32 := by decide +kernel

private theorem box27758_14_gram61_run : box27758_14_gram59_right.bind (run row27758Orientation.signs 53 0x41a5a185a184a451a84185baa184a154a841a450a085a084a061a841a450a165a0846574a450762070547591a0619741a165719465749764a064762070946094b5849764a164705480919741854140317620a49565946194609470548493819375914391509195419031) = box27758_14_gram61_run32 :=
  run_from_eq row27758Orientation.signs 32 21 0x41a5a185a184a451a84185baa184a154a841a450a085a084a061a841a450a165a0846574a450762070547591a0619741a165719465749764a064762070946094b5849764a164705480919741854140317620a49565946194609470548493819375914391509195419031 box27758_14_gram61_run0_eq (box27758_14_gram61_run32_eq)

def box27758_14_gram61 : Tree 12 := .close 53 0x41a5a185a184a451a84185baa184a154a841a450a085a084a061a841a450a165a0846574a450762070547591a0619741a165719465749764a064762070946094b5849764a164705480919741854140317620a49565946194609470548493819375914391509195419031
private theorem box27758_14_gram61_checked : box27758_14_gram61.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram61_run (by decide +kernel)

def box27758_14_gram59 : Tree 12 := .split 9 0x719497647620709470547591976476206094 1 9 (123686121855599) box27758_14_gram60 box27758_14_gram61
private theorem box27758_14_gram59_checked : box27758_14_gram59.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram59_run box27758_14_gram59_left_eq box27758_14_gram59_right_eq box27758_14_gram60_checked box27758_14_gram61_checked

private def box27758_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram58_right.bind (run row27758Orientation.signs 3 0x976476206094))).map Grid.toRows)
private def box27758_14_gram62_run0 : Option (Grid 12) := box27758_14_gram62_run0Rows.map Grid.ofRows
private theorem box27758_14_gram62_run0_eq : (box27758_14_gram58_right.bind (run row27758Orientation.signs 3 0x976476206094)) = box27758_14_gram62_run0 := by decide +kernel

private theorem box27758_14_gram62_run : box27758_14_gram58_right.bind (run row27758Orientation.signs 3 0x976476206094) = box27758_14_gram62_run0 :=
  box27758_14_gram62_run0_eq

private def box27758_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram62_run0 0 0 1 9 (123686121855599) false).map Grid.toRows)
private def box27758_14_gram62_left : Option (Grid 12) := box27758_14_gram62_leftRows.map Grid.ofRows
private theorem box27758_14_gram62_left_eq : splitChild? row27758Orientation.signs box27758_14_gram62_run0 0 0 1 9 (123686121855599) false = box27758_14_gram62_left := by decide +kernel

private def box27758_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram62_run0 0 0 1 9 (123686121855599) true).map Grid.toRows)
private def box27758_14_gram62_right : Option (Grid 12) := box27758_14_gram62_rightRows.map Grid.ofRows
private theorem box27758_14_gram62_right_eq : splitChild? row27758Orientation.signs box27758_14_gram62_run0 0 0 1 9 (123686121855599) true = box27758_14_gram62_right := by decide +kernel

private def box27758_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram62_left.bind (run row27758Orientation.signs 32 0xa184a1548451a460a45085ba60a5a0856574a861a061a841a4507620a165709465749764a062759180915091a0616540762070946094b5849764a164a154705485939053534140317620a49586946194709484938193759143915091974195419031))).map Grid.toRows)
private def box27758_14_gram63_run0 : Option (Grid 12) := box27758_14_gram63_run0Rows.map Grid.ofRows
private theorem box27758_14_gram63_run0_eq : (box27758_14_gram62_left.bind (run row27758Orientation.signs 32 0xa184a1548451a460a45085ba60a5a0856574a861a061a841a4507620a165709465749764a062759180915091a0616540762070946094b5849764a164a154705485939053534140317620a49586946194709484938193759143915091974195419031)) = box27758_14_gram63_run0 := by decide +kernel

private def box27758_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram63_run0.bind (run row27758Orientation.signs 17 0xa184a1548451a460a45085ba60a5a0856574a861a061a841a4507620a16570946574))).map Grid.toRows)
private def box27758_14_gram63_run32 : Option (Grid 12) := box27758_14_gram63_run32Rows.map Grid.ofRows
private theorem box27758_14_gram63_run32_eq : (box27758_14_gram63_run0.bind (run row27758Orientation.signs 17 0xa184a1548451a460a45085ba60a5a0856574a861a061a841a4507620a16570946574)) = box27758_14_gram63_run32 := by decide +kernel

private theorem box27758_14_gram63_run : box27758_14_gram62_left.bind (run row27758Orientation.signs 49 0xa184a1548451a460a45085ba60a5a0856574a861a061a841a4507620a165709465749764a062759180915091a0616540762070946094b5849764a164a154705485939053534140317620a49586946194709484938193759143915091974195419031) = box27758_14_gram63_run32 :=
  run_from_eq row27758Orientation.signs 32 17 0xa184a1548451a460a45085ba60a5a0856574a861a061a841a4507620a165709465749764a062759180915091a0616540762070946094b5849764a164a154705485939053534140317620a49586946194709484938193759143915091974195419031 box27758_14_gram63_run0_eq (box27758_14_gram63_run32_eq)

def box27758_14_gram63 : Tree 12 := .close 49 0xa184a1548451a460a45085ba60a5a0856574a861a061a841a4507620a165709465749764a062759180915091a0616540762070946094b5849764a164a154705485939053534140317620a49586946194709484938193759143915091974195419031
private theorem box27758_14_gram63_checked : box27758_14_gram63.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram62_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram63_run (by decide +kernel)

private def box27758_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram62_right.bind (run row27758Orientation.signs 29 0x41a5a184a460a450a085a084a061a841a450a165a062a0616540a165609485938091654153414031a49565946194849381934391509195419031))).map Grid.toRows)
private def box27758_14_gram64_run0 : Option (Grid 12) := box27758_14_gram64_run0Rows.map Grid.ofRows
private theorem box27758_14_gram64_run0_eq : (box27758_14_gram62_right.bind (run row27758Orientation.signs 29 0x41a5a184a460a450a085a084a061a841a450a165a062a0616540a165609485938091654153414031a49565946194849381934391509195419031)) = box27758_14_gram64_run0 := by decide +kernel

private theorem box27758_14_gram64_run : box27758_14_gram62_right.bind (run row27758Orientation.signs 29 0x41a5a184a460a450a085a084a061a841a450a165a062a0616540a165609485938091654153414031a49565946194849381934391509195419031) = box27758_14_gram64_run0 :=
  box27758_14_gram64_run0_eq

def box27758_14_gram64 : Tree 12 := .close 29 0x41a5a184a460a450a085a084a061a841a450a165a062a0616540a165609485938091654153414031a49565946194849381934391509195419031
private theorem box27758_14_gram64_checked : box27758_14_gram64.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram64_run (by decide +kernel)

def box27758_14_gram62 : Tree 12 := .split 3 0x976476206094 1 9 (123686121855599) box27758_14_gram63 box27758_14_gram64
private theorem box27758_14_gram62_checked : box27758_14_gram62.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram62_run box27758_14_gram62_left_eq box27758_14_gram62_right_eq box27758_14_gram63_checked box27758_14_gram64_checked

def box27758_14_gram58 : Tree 12 := .split 9 0x705475848593534140314391509195419031 4 6 (-87908738490622) box27758_14_gram59 box27758_14_gram62
private theorem box27758_14_gram58_checked : box27758_14_gram58.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram52_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram58_run box27758_14_gram58_left_eq box27758_14_gram58_right_eq box27758_14_gram59_checked box27758_14_gram62_checked

def box27758_14_gram52 : Tree 12 := .split 0 0x0 1 9 (114170199645943) box27758_14_gram53 box27758_14_gram58
private theorem box27758_14_gram52_checked : box27758_14_gram52.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram52_run box27758_14_gram52_left_eq box27758_14_gram52_right_eq box27758_14_gram53_checked box27758_14_gram58_checked

def box27758_14_gram44 : Tree 12 := .split 1 0x8193 4 6 (-98946982422611) box27758_14_gram45 box27758_14_gram52
private theorem box27758_14_gram44_checked : box27758_14_gram44.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram44_run box27758_14_gram44_left_eq box27758_14_gram44_right_eq box27758_14_gram45_checked box27758_14_gram52_checked

def box27758_14_gram42 : Tree 12 := .split 0 0x0 1 9 (95138355226631) box27758_14_gram43 box27758_14_gram44
theorem box27758_14_gram42_checked : box27758_14_gram42.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram42_run box27758_14_gram42_left_eq box27758_14_gram42_right_eq box27758_14_gram43_checked box27758_14_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
