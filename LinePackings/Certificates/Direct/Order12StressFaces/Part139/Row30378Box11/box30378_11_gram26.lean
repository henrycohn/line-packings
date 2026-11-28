module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box11.Bounds

/-! # Gram checks for row 30378 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30378_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram10_right.bind (run row30378Orientation.signs 3 0x98b7978398b7))).map Grid.toRows)
private def box30378_11_gram26_run0 : Option (Grid 12) := box30378_11_gram26_run0Rows.map Grid.ofRows
private theorem box30378_11_gram26_run0_eq : (box30378_11_gram10_right.bind (run row30378Orientation.signs 3 0x98b7978398b7)) = box30378_11_gram26_run0 := by decide +kernel

private theorem box30378_11_gram26_run : box30378_11_gram10_right.bind (run row30378Orientation.signs 3 0x98b7978398b7) = box30378_11_gram26_run0 :=
  box30378_11_gram26_run0_eq

private def box30378_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram26_run0 0 0 7 8 (184841349000385) false).map Grid.toRows)
private def box30378_11_gram26_left : Option (Grid 12) := box30378_11_gram26_leftRows.map Grid.ofRows
private theorem box30378_11_gram26_left_eq : splitChild? row30378Orientation.signs box30378_11_gram26_run0 0 0 7 8 (184841349000385) false = box30378_11_gram26_left := by decide +kernel

private def box30378_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram26_run0 0 0 7 8 (184841349000385) true).map Grid.toRows)
private def box30378_11_gram26_right : Option (Grid 12) := box30378_11_gram26_rightRows.map Grid.ofRows
private theorem box30378_11_gram26_right_eq : splitChild? row30378Orientation.signs box30378_11_gram26_run0 0 0 7 8 (184841349000385) true = box30378_11_gram26_right := by decide +kernel

private def box30378_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram26_left.bind (run row30378Orientation.signs 32 0x74ba75b853b875a8b3a8b39896b786b798a7ba97b4977086b076b0938093b7839783708321536082326074baa5b8b3a8b39886b798a7ba97b49771868093b7839783608274bab3a8b39886b798a7ba97b4978093b7839783613074bab3a8b39898a7b4979086978386b798a7ba97975375b853b831b8b7a875a8b3a8a598b39898a763a7ba97a687a38763879783))).map Grid.toRows)
private def box30378_11_gram27_run0 : Option (Grid 12) := box30378_11_gram27_run0Rows.map Grid.ofRows
private theorem box30378_11_gram27_run0_eq : (box30378_11_gram26_left.bind (run row30378Orientation.signs 32 0x74ba75b853b875a8b3a8b39896b786b798a7ba97b4977086b076b0938093b7839783708321536082326074baa5b8b3a8b39886b798a7ba97b49771868093b7839783608274bab3a8b39886b798a7ba97b4978093b7839783613074bab3a8b39898a7b4979086978386b798a7ba97975375b853b831b8b7a875a8b3a8a598b39898a763a7ba97a687a38763879783)) = box30378_11_gram27_run0 := by decide +kernel

private def box30378_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram27_run0.bind (run row30378Orientation.signs 32 0x74ba75b853b875a8b3a8b39896b786b798a7ba97b4977086b076b0938093b7839783708321536082326074baa5b8b3a8b39886b798a7ba97b49771868093b7839783608274bab3a8b39886b798a7))).map Grid.toRows)
private def box30378_11_gram27_run32 : Option (Grid 12) := box30378_11_gram27_run32Rows.map Grid.ofRows
private theorem box30378_11_gram27_run32_eq : (box30378_11_gram27_run0.bind (run row30378Orientation.signs 32 0x74ba75b853b875a8b3a8b39896b786b798a7ba97b4977086b076b0938093b7839783708321536082326074baa5b8b3a8b39886b798a7ba97b49771868093b7839783608274bab3a8b39886b798a7)) = box30378_11_gram27_run32 := by decide +kernel

private def box30378_11_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram27_run32.bind (run row30378Orientation.signs 7 0x74ba75b853b875a8b3a8b39896b7))).map Grid.toRows)
private def box30378_11_gram27_run64 : Option (Grid 12) := box30378_11_gram27_run64Rows.map Grid.ofRows
private theorem box30378_11_gram27_run64_eq : (box30378_11_gram27_run32.bind (run row30378Orientation.signs 7 0x74ba75b853b875a8b3a8b39896b7)) = box30378_11_gram27_run64 := by decide +kernel

private theorem box30378_11_gram27_run : box30378_11_gram26_left.bind (run row30378Orientation.signs 71 0x74ba75b853b875a8b3a8b39896b786b798a7ba97b4977086b076b0938093b7839783708321536082326074baa5b8b3a8b39886b798a7ba97b49771868093b7839783608274bab3a8b39886b798a7ba97b4978093b7839783613074bab3a8b39898a7b4979086978386b798a7ba97975375b853b831b8b7a875a8b3a8a598b39898a763a7ba97a687a38763879783) = box30378_11_gram27_run64 :=
  run_from_eq row30378Orientation.signs 32 39 0x74ba75b853b875a8b3a8b39896b786b798a7ba97b4977086b076b0938093b7839783708321536082326074baa5b8b3a8b39886b798a7ba97b49771868093b7839783608274bab3a8b39886b798a7ba97b4978093b7839783613074bab3a8b39898a7b4979086978386b798a7ba97975375b853b831b8b7a875a8b3a8a598b39898a763a7ba97a687a38763879783 box30378_11_gram27_run0_eq (run_from_eq row30378Orientation.signs 32 7 0x74ba75b853b875a8b3a8b39896b786b798a7ba97b4977086b076b0938093b7839783708321536082326074baa5b8b3a8b39886b798a7ba97b49771868093b7839783608274bab3a8b39886b798a7 box30378_11_gram27_run32_eq (box30378_11_gram27_run64_eq))

private def box30378_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram27_run64 0 0 7 11 (42105215044696) false).map Grid.toRows)
private def box30378_11_gram27_left : Option (Grid 12) := box30378_11_gram27_leftRows.map Grid.ofRows
private theorem box30378_11_gram27_left_eq : splitChild? row30378Orientation.signs box30378_11_gram27_run64 0 0 7 11 (42105215044696) false = box30378_11_gram27_left := by decide +kernel

private def box30378_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_11_gram27_run64 0 0 7 11 (42105215044696) true).map Grid.toRows)
private def box30378_11_gram27_right : Option (Grid 12) := box30378_11_gram27_rightRows.map Grid.ofRows
private theorem box30378_11_gram27_right_eq : splitChild? row30378Orientation.signs box30378_11_gram27_run64 0 0 7 11 (42105215044696) true = box30378_11_gram27_right := by decide +kernel

private def box30378_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram27_left.bind (run row30378Orientation.signs 32 0xb750751071ba70b850b870a8a1b780b7b087b076b17580736082a0b17051a1b071b071ba50b875a8a1b7b087a0867086b0768073a0636082a0b1705171b071baa5b8a1b7ba97b0877086b0765093978380736082a051705171b071ba95b853b875a8b39895b7a1b798a79086708671a4b093809350939783608271b074ba74a9a5b895b875b853b8b3a8b398a9b7a6b796b786b795b7a1b798a7ba97b497ba8790867086b093809397837153608271b03120))).map Grid.toRows)
private def box30378_11_gram28_run0 : Option (Grid 12) := box30378_11_gram28_run0Rows.map Grid.ofRows
private theorem box30378_11_gram28_run0_eq : (box30378_11_gram27_left.bind (run row30378Orientation.signs 32 0xb750751071ba70b850b870a8a1b780b7b087b076b17580736082a0b17051a1b071b071ba50b875a8a1b7b087a0867086b0768073a0636082a0b1705171b071baa5b8a1b7ba97b0877086b0765093978380736082a051705171b071ba95b853b875a8b39895b7a1b798a79086708671a4b093809350939783608271b074ba74a9a5b895b875b853b8b3a8b398a9b7a6b796b786b795b7a1b798a7ba97b497ba8790867086b093809397837153608271b03120)) = box30378_11_gram28_run0 := by decide +kernel

private def box30378_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram28_run0.bind (run row30378Orientation.signs 32 0xb750751071ba70b850b870a8a1b780b7b087b076b17580736082a0b17051a1b071b071ba50b875a8a1b7b087a0867086b0768073a0636082a0b1705171b071baa5b8a1b7ba97b0877086b0765093978380736082a051705171b071ba95b853b875a8b39895b7a1b798a79086708671a4b093))).map Grid.toRows)
private def box30378_11_gram28_run32 : Option (Grid 12) := box30378_11_gram28_run32Rows.map Grid.ofRows
private theorem box30378_11_gram28_run32_eq : (box30378_11_gram28_run0.bind (run row30378Orientation.signs 32 0xb750751071ba70b850b870a8a1b780b7b087b076b17580736082a0b17051a1b071b071ba50b875a8a1b7b087a0867086b0768073a0636082a0b1705171b071baa5b8a1b7ba97b0877086b0765093978380736082a051705171b071ba95b853b875a8b39895b7a1b798a79086708671a4b093)) = box30378_11_gram28_run32 := by decide +kernel

private def box30378_11_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram28_run32.bind (run row30378Orientation.signs 25 0xb750751071ba70b850b870a8a1b780b7b087b076b17580736082a0b17051a1b071b071ba50b875a8a1b7b087a0867086b076))).map Grid.toRows)
private def box30378_11_gram28_run64 : Option (Grid 12) := box30378_11_gram28_run64Rows.map Grid.ofRows
private theorem box30378_11_gram28_run64_eq : (box30378_11_gram28_run32.bind (run row30378Orientation.signs 25 0xb750751071ba70b850b870a8a1b780b7b087b076b17580736082a0b17051a1b071b071ba50b875a8a1b7b087a0867086b076)) = box30378_11_gram28_run64 := by decide +kernel

private theorem box30378_11_gram28_run : box30378_11_gram27_left.bind (run row30378Orientation.signs 89 0xb750751071ba70b850b870a8a1b780b7b087b076b17580736082a0b17051a1b071b071ba50b875a8a1b7b087a0867086b0768073a0636082a0b1705171b071baa5b8a1b7ba97b0877086b0765093978380736082a051705171b071ba95b853b875a8b39895b7a1b798a79086708671a4b093809350939783608271b074ba74a9a5b895b875b853b8b3a8b398a9b7a6b796b786b795b7a1b798a7ba97b497ba8790867086b093809397837153608271b03120) = box30378_11_gram28_run64 :=
  run_from_eq row30378Orientation.signs 32 57 0xb750751071ba70b850b870a8a1b780b7b087b076b17580736082a0b17051a1b071b071ba50b875a8a1b7b087a0867086b0768073a0636082a0b1705171b071baa5b8a1b7ba97b0877086b0765093978380736082a051705171b071ba95b853b875a8b39895b7a1b798a79086708671a4b093809350939783608271b074ba74a9a5b895b875b853b8b3a8b398a9b7a6b796b786b795b7a1b798a7ba97b497ba8790867086b093809397837153608271b03120 box30378_11_gram28_run0_eq (run_from_eq row30378Orientation.signs 32 25 0xb750751071ba70b850b870a8a1b780b7b087b076b17580736082a0b17051a1b071b071ba50b875a8a1b7b087a0867086b0768073a0636082a0b1705171b071baa5b8a1b7ba97b0877086b0765093978380736082a051705171b071ba95b853b875a8b39895b7a1b798a79086708671a4b093 box30378_11_gram28_run32_eq (box30378_11_gram28_run64_eq))

def box30378_11_gram28 : Tree 12 := .close 89 0xb750751071ba70b850b870a8a1b780b7b087b076b17580736082a0b17051a1b071b071ba50b875a8a1b7b087a0867086b0768073a0636082a0b1705171b071baa5b8a1b7ba97b0877086b0765093978380736082a051705171b071ba95b853b875a8b39895b7a1b798a79086708671a4b093809350939783608271b074ba74a9a5b895b875b853b8b3a8b398a9b7a6b796b786b795b7a1b798a7ba97b497ba8790867086b093809397837153608271b03120
private theorem box30378_11_gram28_checked : box30378_11_gram28.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box30378_11_gram28_run (by decide +kernel)

private def box30378_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram27_right.bind (run row30378Orientation.signs 1 0xb087))).map Grid.toRows)
private def box30378_11_gram29_run0 : Option (Grid 12) := box30378_11_gram29_run0Rows.map Grid.ofRows
private theorem box30378_11_gram29_run0_eq : (box30378_11_gram27_right.bind (run row30378Orientation.signs 1 0xb087)) = box30378_11_gram29_run0 := by decide +kernel

private theorem box30378_11_gram29_run : box30378_11_gram27_right.bind (run row30378Orientation.signs 1 0xb087) = box30378_11_gram29_run0 :=
  box30378_11_gram29_run0_eq

def box30378_11_gram29 : Tree 12 := .close 1 0xb087
private theorem box30378_11_gram29_checked : box30378_11_gram29.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box30378_11_gram29_run (by decide +kernel)

def box30378_11_gram27 : Tree 12 := .split 71 0x74ba75b853b875a8b3a8b39896b786b798a7ba97b4977086b076b0938093b7839783708321536082326074baa5b8b3a8b39886b798a7ba97b49771868093b7839783608274bab3a8b39886b798a7ba97b4978093b7839783613074bab3a8b39898a7b4979086978386b798a7ba97975375b853b831b8b7a875a8b3a8a598b39898a763a7ba97a687a38763879783 7 11 (42105215044696) box30378_11_gram28 box30378_11_gram29
private theorem box30378_11_gram27_checked : box30378_11_gram27.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box30378_11_gram27_run box30378_11_gram27_left_eq box30378_11_gram27_right_eq box30378_11_gram28_checked box30378_11_gram29_checked

private def box30378_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram26_right.bind (run row30378Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30378_11_gram30_run0 : Option (Grid 12) := box30378_11_gram30_run0Rows.map Grid.ofRows
private theorem box30378_11_gram30_run0_eq : (box30378_11_gram26_right.bind (run row30378Orientation.signs 1 0x8076)) = box30378_11_gram30_run0 := by decide +kernel

private theorem box30378_11_gram30_run : box30378_11_gram26_right.bind (run row30378Orientation.signs 1 0x8076) = box30378_11_gram30_run0 :=
  box30378_11_gram30_run0_eq

def box30378_11_gram30 : Tree 12 := .close 1 0x8076
private theorem box30378_11_gram30_checked : box30378_11_gram30.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box30378_11_gram30_run (by decide +kernel)

def box30378_11_gram26 : Tree 12 := .split 3 0x98b7978398b7 7 8 (184841349000385) box30378_11_gram27 box30378_11_gram30
theorem box30378_11_gram26_checked : box30378_11_gram26.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box30378_11_gram26_run box30378_11_gram26_left_eq box30378_11_gram26_right_eq box30378_11_gram27_checked box30378_11_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
