module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram571_left.bind (run row27686Orientation.signs 5 0x9230a9419541a4714371))).map Grid.toRows)
private def box27686_4_gram572_run0 : Option (Grid 12) := box27686_4_gram572_run0Rows.map Grid.ofRows
private theorem box27686_4_gram572_run0_eq : (box27686_4_gram571_left.bind (run row27686Orientation.signs 5 0x9230a9419541a4714371)) = box27686_4_gram572_run0 := by decide +kernel

private theorem box27686_4_gram572_run : box27686_4_gram571_left.bind (run row27686Orientation.signs 5 0x9230a9419541a4714371) = box27686_4_gram572_run0 :=
  box27686_4_gram572_run0_eq

private def box27686_4_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram572_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram572_left : Option (Grid 12) := box27686_4_gram572_leftRows.map Grid.ofRows
private theorem box27686_4_gram572_left_eq : splitChild? row27686Orientation.signs box27686_4_gram572_run0 0 0 1 10 (133852244287610) false = box27686_4_gram572_left := by decide +kernel

private def box27686_4_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram572_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram572_right : Option (Grid 12) := box27686_4_gram572_rightRows.map Grid.ofRows
private theorem box27686_4_gram572_right_eq : splitChild? row27686Orientation.signs box27686_4_gram572_run0 0 0 1 10 (133852244287610) true = box27686_4_gram572_right := by decide +kernel

private def box27686_4_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram572_left.bind (run row27686Orientation.signs 4 0xa34175a154a1a471))).map Grid.toRows)
private def box27686_4_gram573_run0 : Option (Grid 12) := box27686_4_gram573_run0Rows.map Grid.ofRows
private theorem box27686_4_gram573_run0_eq : (box27686_4_gram572_left.bind (run row27686Orientation.signs 4 0xa34175a154a1a471)) = box27686_4_gram573_run0 := by decide +kernel

private theorem box27686_4_gram573_run : box27686_4_gram572_left.bind (run row27686Orientation.signs 4 0xa34175a154a1a471) = box27686_4_gram573_run0 :=
  box27686_4_gram573_run0_eq

private def box27686_4_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram573_run0 0 0 3 7 (23158956529644) false).map Grid.toRows)
private def box27686_4_gram573_left : Option (Grid 12) := box27686_4_gram573_leftRows.map Grid.ofRows
private theorem box27686_4_gram573_left_eq : splitChild? row27686Orientation.signs box27686_4_gram573_run0 0 0 3 7 (23158956529644) false = box27686_4_gram573_left := by decide +kernel

private def box27686_4_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram573_run0 0 0 3 7 (23158956529644) true).map Grid.toRows)
private def box27686_4_gram573_right : Option (Grid 12) := box27686_4_gram573_rightRows.map Grid.ofRows
private theorem box27686_4_gram573_right_eq : splitChild? row27686Orientation.signs box27686_4_gram573_run0 0 0 3 7 (23158956529644) true = box27686_4_gram573_right := by decide +kernel

private theorem box27686_4_gram574_run : box27686_4_gram573_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram573_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram573_left

private def box27686_4_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram573_left 0 0 1 7 (-98422629978494) false).map Grid.toRows)
private def box27686_4_gram574_left : Option (Grid 12) := box27686_4_gram574_leftRows.map Grid.ofRows
private theorem box27686_4_gram574_left_eq : splitChild? row27686Orientation.signs box27686_4_gram573_left 0 0 1 7 (-98422629978494) false = box27686_4_gram574_left := by decide +kernel

private def box27686_4_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram573_left 0 0 1 7 (-98422629978494) true).map Grid.toRows)
private def box27686_4_gram574_right : Option (Grid 12) := box27686_4_gram574_rightRows.map Grid.ofRows
private theorem box27686_4_gram574_right_eq : splitChild? row27686Orientation.signs box27686_4_gram573_left 0 0 1 7 (-98422629978494) true = box27686_4_gram574_right := by decide +kernel

private def box27686_4_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram574_left.bind (run row27686Orientation.signs 13 0xa094a0848493a9838091981080a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_4_gram575_run0 : Option (Grid 12) := box27686_4_gram575_run0Rows.map Grid.ofRows
private theorem box27686_4_gram575_run0_eq : (box27686_4_gram574_left.bind (run row27686Orientation.signs 13 0xa094a0848493a9838091981080a3a0739143a471a37143717031)) = box27686_4_gram575_run0 := by decide +kernel

private theorem box27686_4_gram575_run : box27686_4_gram574_left.bind (run row27686Orientation.signs 13 0xa094a0848493a9838091981080a3a0739143a471a37143717031) = box27686_4_gram575_run0 :=
  box27686_4_gram575_run0_eq

def box27686_4_gram575 : Tree 12 := .close 13 0xa094a0848493a9838091981080a3a0739143a471a37143717031
private theorem box27686_4_gram575_checked : box27686_4_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram574_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram575_run (by decide +kernel)

private def box27686_4_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram574_right.bind (run row27686Orientation.signs 18 0x80a4a0948493a9839873a073807380919871a3419731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_4_gram576_run0 : Option (Grid 12) := box27686_4_gram576_run0Rows.map Grid.ofRows
private theorem box27686_4_gram576_run0_eq : (box27686_4_gram574_right.bind (run row27686Orientation.signs 18 0x80a4a0948493a9839873a073807380919871a3419731403187a39143a471a37143717031)) = box27686_4_gram576_run0 := by decide +kernel

private theorem box27686_4_gram576_run : box27686_4_gram574_right.bind (run row27686Orientation.signs 18 0x80a4a0948493a9839873a073807380919871a3419731403187a39143a471a37143717031) = box27686_4_gram576_run0 :=
  box27686_4_gram576_run0_eq

def box27686_4_gram576 : Tree 12 := .close 18 0x80a4a0948493a9839873a073807380919871a3419731403187a39143a471a37143717031
private theorem box27686_4_gram576_checked : box27686_4_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram574_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram576_run (by decide +kernel)

def box27686_4_gram574 : Tree 12 := .split 0 0x0 1 7 (-98422629978494) box27686_4_gram575 box27686_4_gram576
private theorem box27686_4_gram574_checked : box27686_4_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram573_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram574_run box27686_4_gram574_left_eq box27686_4_gram574_right_eq box27686_4_gram575_checked box27686_4_gram576_checked

private def box27686_4_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram573_right.bind (run row27686Orientation.signs 32 0x8031819081a771949174879397839173807387a1809197319174819397839873917387a197409810917497a387a3a9839741a341a490917497a3a98398a098408493a9838073a94098409140981084a587a38573a0738073a051a341403187a3849350739143a37143717031))).map Grid.toRows)
private def box27686_4_gram577_run0 : Option (Grid 12) := box27686_4_gram577_run0Rows.map Grid.ofRows
private theorem box27686_4_gram577_run0_eq : (box27686_4_gram573_right.bind (run row27686Orientation.signs 32 0x8031819081a771949174879397839173807387a1809197319174819397839873917387a197409810917497a387a3a9839741a341a490917497a3a98398a098408493a9838073a94098409140981084a587a38573a0738073a051a341403187a3849350739143a37143717031)) = box27686_4_gram577_run0 := by decide +kernel

private def box27686_4_gram577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram577_run0.bind (run row27686Orientation.signs 22 0x8031819081a771949174879397839173807387a1809197319174819397839873917387a197409810917497a3))).map Grid.toRows)
private def box27686_4_gram577_run32 : Option (Grid 12) := box27686_4_gram577_run32Rows.map Grid.ofRows
private theorem box27686_4_gram577_run32_eq : (box27686_4_gram577_run0.bind (run row27686Orientation.signs 22 0x8031819081a771949174879397839173807387a1809197319174819397839873917387a197409810917497a3)) = box27686_4_gram577_run32 := by decide +kernel

private theorem box27686_4_gram577_run : box27686_4_gram573_right.bind (run row27686Orientation.signs 54 0x8031819081a771949174879397839173807387a1809197319174819397839873917387a197409810917497a387a3a9839741a341a490917497a3a98398a098408493a9838073a94098409140981084a587a38573a0738073a051a341403187a3849350739143a37143717031) = box27686_4_gram577_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x8031819081a771949174879397839173807387a1809197319174819397839873917387a197409810917497a387a3a9839741a341a490917497a3a98398a098408493a9838073a94098409140981084a587a38573a0738073a051a341403187a3849350739143a37143717031 box27686_4_gram577_run0_eq (box27686_4_gram577_run32_eq)

def box27686_4_gram577 : Tree 12 := .close 54 0x8031819081a771949174879397839173807387a1809197319174819397839873917387a197409810917497a387a3a9839741a341a490917497a3a98398a098408493a9838073a94098409140981084a587a38573a0738073a051a341403187a3849350739143a37143717031
private theorem box27686_4_gram577_checked : box27686_4_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram573_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram577_run (by decide +kernel)

def box27686_4_gram573 : Tree 12 := .split 4 0xa34175a154a1a471 3 7 (23158956529644) box27686_4_gram574 box27686_4_gram577
private theorem box27686_4_gram573_checked : box27686_4_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram572_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram573_run box27686_4_gram573_left_eq box27686_4_gram573_right_eq box27686_4_gram574_checked box27686_4_gram577_checked

private theorem box27686_4_gram578_run : box27686_4_gram572_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram572_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram572_right

private def box27686_4_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram572_right 0 0 3 7 (23158956529644) false).map Grid.toRows)
private def box27686_4_gram578_left : Option (Grid 12) := box27686_4_gram578_leftRows.map Grid.ofRows
private theorem box27686_4_gram578_left_eq : splitChild? row27686Orientation.signs box27686_4_gram572_right 0 0 3 7 (23158956529644) false = box27686_4_gram578_left := by decide +kernel

private def box27686_4_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram572_right 0 0 3 7 (23158956529644) true).map Grid.toRows)
private def box27686_4_gram578_right : Option (Grid 12) := box27686_4_gram578_rightRows.map Grid.ofRows
private theorem box27686_4_gram578_right_eq : splitChild? row27686Orientation.signs box27686_4_gram572_right 0 0 3 7 (23158956529644) true = box27686_4_gram578_right := by decide +kernel

private def box27686_4_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram578_left.bind (run row27686Orientation.signs 1 0x9143))).map Grid.toRows)
private def box27686_4_gram579_run0 : Option (Grid 12) := box27686_4_gram579_run0Rows.map Grid.ofRows
private theorem box27686_4_gram579_run0_eq : (box27686_4_gram578_left.bind (run row27686Orientation.signs 1 0x9143)) = box27686_4_gram579_run0 := by decide +kernel

private theorem box27686_4_gram579_run : box27686_4_gram578_left.bind (run row27686Orientation.signs 1 0x9143) = box27686_4_gram579_run0 :=
  box27686_4_gram579_run0_eq

private def box27686_4_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram579_run0 0 0 1 7 (-98422629978494) false).map Grid.toRows)
private def box27686_4_gram579_left : Option (Grid 12) := box27686_4_gram579_leftRows.map Grid.ofRows
private theorem box27686_4_gram579_left_eq : splitChild? row27686Orientation.signs box27686_4_gram579_run0 0 0 1 7 (-98422629978494) false = box27686_4_gram579_left := by decide +kernel

private def box27686_4_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram579_run0 0 0 1 7 (-98422629978494) true).map Grid.toRows)
private def box27686_4_gram579_right : Option (Grid 12) := box27686_4_gram579_rightRows.map Grid.ofRows
private theorem box27686_4_gram579_right_eq : splitChild? row27686Orientation.signs box27686_4_gram579_run0 0 0 1 7 (-98422629978494) true = box27686_4_gram579_right := by decide +kernel

private def box27686_4_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram579_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b3a9b398b79497a3a983b7839873a94087939073a05150319840974084a787a38793849352739073807398715371a34140313270974087a35073914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_4_gram580_run0 : Option (Grid 12) := box27686_4_gram580_run0Rows.map Grid.ofRows
private theorem box27686_4_gram580_run0_eq : (box27686_4_gram579_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b3a9b398b79497a3a983b7839873a94087939073a05150319840974084a787a38793849352739073807398715371a34140313270974087a35073914375a1a471a371437197417031)) = box27686_4_gram580_run0 := by decide +kernel

private def box27686_4_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram580_run0.bind (run row27686Orientation.signs 8 0x52b6b2a3b573a273b3a9b398b79497a3))).map Grid.toRows)
private def box27686_4_gram580_run32 : Option (Grid 12) := box27686_4_gram580_run32Rows.map Grid.ofRows
private theorem box27686_4_gram580_run32_eq : (box27686_4_gram580_run0.bind (run row27686Orientation.signs 8 0x52b6b2a3b573a273b3a9b398b79497a3)) = box27686_4_gram580_run32 := by decide +kernel

private theorem box27686_4_gram580_run : box27686_4_gram579_left.bind (run row27686Orientation.signs 40 0x52b6b2a3b573a273b3a9b398b79497a3a983b7839873a94087939073a05150319840974084a787a38793849352739073807398715371a34140313270974087a35073914375a1a471a371437197417031) = box27686_4_gram580_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b2a3b573a273b3a9b398b79497a3a983b7839873a94087939073a05150319840974084a787a38793849352739073807398715371a34140313270974087a35073914375a1a471a371437197417031 box27686_4_gram580_run0_eq (box27686_4_gram580_run32_eq)

def box27686_4_gram580 : Tree 12 := .close 40 0x52b6b2a3b573a273b3a9b398b79497a3a983b7839873a94087939073a05150319840974084a787a38793849352739073807398715371a34140313270974087a35073914375a1a471a371437197417031
private theorem box27686_4_gram580_checked : box27686_4_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram579_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram580_run (by decide +kernel)

private def box27686_4_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram579_right.bind (run row27686Orientation.signs 22 0x87938493984084a78793849380739871a940974087a32173a07350739731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_4_gram581_run0 : Option (Grid 12) := box27686_4_gram581_run0Rows.map Grid.ofRows
private theorem box27686_4_gram581_run0_eq : (box27686_4_gram579_right.bind (run row27686Orientation.signs 22 0x87938493984084a78793849380739871a940974087a32173a07350739731403132709143a471a37143717031)) = box27686_4_gram581_run0 := by decide +kernel

private theorem box27686_4_gram581_run : box27686_4_gram579_right.bind (run row27686Orientation.signs 22 0x87938493984084a78793849380739871a940974087a32173a07350739731403132709143a471a37143717031) = box27686_4_gram581_run0 :=
  box27686_4_gram581_run0_eq

private def box27686_4_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram581_run0 0 0 1 10 (145662115723982) false).map Grid.toRows)
private def box27686_4_gram581_left : Option (Grid 12) := box27686_4_gram581_leftRows.map Grid.ofRows
private theorem box27686_4_gram581_left_eq : splitChild? row27686Orientation.signs box27686_4_gram581_run0 0 0 1 10 (145662115723982) false = box27686_4_gram581_left := by decide +kernel

private def box27686_4_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram581_run0 0 0 1 10 (145662115723982) true).map Grid.toRows)
private def box27686_4_gram581_right : Option (Grid 12) := box27686_4_gram581_rightRows.map Grid.ofRows
private theorem box27686_4_gram581_right_eq : splitChild? row27686Orientation.signs box27686_4_gram581_run0 0 0 1 10 (145662115723982) true = box27686_4_gram581_right := by decide +kernel

private def box27686_4_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram581_left.bind (run row27686Orientation.signs 11 0xa41040a880a7a09490a380a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_4_gram582_run0 : Option (Grid 12) := box27686_4_gram582_run0Rows.map Grid.ofRows
private theorem box27686_4_gram582_run0_eq : (box27686_4_gram581_left.bind (run row27686Orientation.signs 11 0xa41040a880a7a09490a380a3a983a073a471a371a341)) = box27686_4_gram582_run0 := by decide +kernel

private theorem box27686_4_gram582_run : box27686_4_gram581_left.bind (run row27686Orientation.signs 11 0xa41040a880a7a09490a380a3a983a073a471a371a341) = box27686_4_gram582_run0 :=
  box27686_4_gram582_run0_eq

def box27686_4_gram582 : Tree 12 := .close 11 0xa41040a880a7a09490a380a3a983a073a471a371a341
private theorem box27686_4_gram582_checked : box27686_4_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram581_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram582_run (by decide +kernel)

private def box27686_4_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram581_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b696a561a5987395739671a6218621a940914061a597a390a3a983a2738273a073769296725371a051a341a62192a0a94061a5a67597a387a392a390a3a983a273a073507375a1a471a051a341))).map Grid.toRows)
private def box27686_4_gram583_run0 : Option (Grid 12) := box27686_4_gram583_run0Rows.map Grid.ofRows
private theorem box27686_4_gram583_run0_eq : (box27686_4_gram581_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b696a561a5987395739671a6218621a940914061a597a390a3a983a2738273a073769296725371a051a341a62192a0a94061a5a67597a387a392a390a3a983a273a073507375a1a471a051a341)) = box27686_4_gram583_run0 := by decide +kernel

private def box27686_4_gram583_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram583_run0.bind (run row27686Orientation.signs 11 0x8691862186b996b898b696a561a5987395739671a621))).map Grid.toRows)
private def box27686_4_gram583_run32 : Option (Grid 12) := box27686_4_gram583_run32Rows.map Grid.ofRows
private theorem box27686_4_gram583_run32_eq : (box27686_4_gram583_run0.bind (run row27686Orientation.signs 11 0x8691862186b996b898b696a561a5987395739671a621)) = box27686_4_gram583_run32 := by decide +kernel

private theorem box27686_4_gram583_run : box27686_4_gram581_right.bind (run row27686Orientation.signs 43 0x8691862186b996b898b696a561a5987395739671a6218621a940914061a597a390a3a983a2738273a073769296725371a051a341a62192a0a94061a5a67597a387a392a390a3a983a273a073507375a1a471a051a341) = box27686_4_gram583_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x8691862186b996b898b696a561a5987395739671a6218621a940914061a597a390a3a983a2738273a073769296725371a051a341a62192a0a94061a5a67597a387a392a390a3a983a273a073507375a1a471a051a341 box27686_4_gram583_run0_eq (box27686_4_gram583_run32_eq)

def box27686_4_gram583 : Tree 12 := .close 43 0x8691862186b996b898b696a561a5987395739671a6218621a940914061a597a390a3a983a2738273a073769296725371a051a341a62192a0a94061a5a67597a387a392a390a3a983a273a073507375a1a471a051a341
private theorem box27686_4_gram583_checked : box27686_4_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram581_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram583_run (by decide +kernel)

def box27686_4_gram581 : Tree 12 := .split 22 0x87938493984084a78793849380739871a940974087a32173a07350739731403132709143a471a37143717031 1 10 (145662115723982) box27686_4_gram582 box27686_4_gram583
private theorem box27686_4_gram581_checked : box27686_4_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram579_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram581_run box27686_4_gram581_left_eq box27686_4_gram581_right_eq box27686_4_gram582_checked box27686_4_gram583_checked

def box27686_4_gram579 : Tree 12 := .split 1 0x9143 1 7 (-98422629978494) box27686_4_gram580 box27686_4_gram581
private theorem box27686_4_gram579_checked : box27686_4_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram578_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram579_run box27686_4_gram579_left_eq box27686_4_gram579_right_eq box27686_4_gram580_checked box27686_4_gram581_checked

private def box27686_4_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram578_right.bind (run row27686Orientation.signs 4 0x4031917391434371))).map Grid.toRows)
private def box27686_4_gram584_run0 : Option (Grid 12) := box27686_4_gram584_run0Rows.map Grid.ofRows
private theorem box27686_4_gram584_run0_eq : (box27686_4_gram578_right.bind (run row27686Orientation.signs 4 0x4031917391434371)) = box27686_4_gram584_run0 := by decide +kernel

private theorem box27686_4_gram584_run : box27686_4_gram578_right.bind (run row27686Orientation.signs 4 0x4031917391434371) = box27686_4_gram584_run0 :=
  box27686_4_gram584_run0_eq

private def box27686_4_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram584_run0 0 0 1 7 (-98422629978494) false).map Grid.toRows)
private def box27686_4_gram584_left : Option (Grid 12) := box27686_4_gram584_leftRows.map Grid.ofRows
private theorem box27686_4_gram584_left_eq : splitChild? row27686Orientation.signs box27686_4_gram584_run0 0 0 1 7 (-98422629978494) false = box27686_4_gram584_left := by decide +kernel

private def box27686_4_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram584_run0 0 0 1 7 (-98422629978494) true).map Grid.toRows)
private def box27686_4_gram584_right : Option (Grid 12) := box27686_4_gram584_rightRows.map Grid.ofRows
private theorem box27686_4_gram584_right_eq : splitChild? row27686Orientation.signs box27686_4_gram584_run0 0 0 1 7 (-98422629978494) true = box27686_4_gram584_right := by decide +kernel

private def box27686_4_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram584_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b781b3a9b398b79497a38793b1938193a98398739173a94098409740914084a7879384935273a073907380739871a34140313270974087a375a1a471a371437197417031))).map Grid.toRows)
private def box27686_4_gram585_run0 : Option (Grid 12) := box27686_4_gram585_run0Rows.map Grid.ofRows
private theorem box27686_4_gram585_run0_eq : (box27686_4_gram584_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b781b3a9b398b79497a38793b1938193a98398739173a94098409740914084a7879384935273a073907380739871a34140313270974087a375a1a471a371437197417031)) = box27686_4_gram585_run0 := by decide +kernel

private def box27686_4_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram585_run0.bind (run row27686Orientation.signs 6 0x52b6b2a3b573a273b781b3a9))).map Grid.toRows)
private def box27686_4_gram585_run32 : Option (Grid 12) := box27686_4_gram585_run32Rows.map Grid.ofRows
private theorem box27686_4_gram585_run32_eq : (box27686_4_gram585_run0.bind (run row27686Orientation.signs 6 0x52b6b2a3b573a273b781b3a9)) = box27686_4_gram585_run32 := by decide +kernel

private theorem box27686_4_gram585_run : box27686_4_gram584_left.bind (run row27686Orientation.signs 38 0x52b6b2a3b573a273b781b3a9b398b79497a38793b1938193a98398739173a94098409740914084a7879384935273a073907380739871a34140313270974087a375a1a471a371437197417031) = box27686_4_gram585_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b2a3b573a273b781b3a9b398b79497a38793b1938193a98398739173a94098409740914084a7879384935273a073907380739871a34140313270974087a375a1a471a371437197417031 box27686_4_gram585_run0_eq (box27686_4_gram585_run32_eq)

def box27686_4_gram585 : Tree 12 := .close 38 0x52b6b2a3b573a273b781b3a9b398b79497a38793b1938193a98398739173a94098409740914084a7879384935273a073907380739871a34140313270974087a375a1a471a371437197417031
private theorem box27686_4_gram585_checked : box27686_4_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram584_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram585_run (by decide +kernel)

private def box27686_4_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram584_right.bind (run row27686Orientation.signs 25 0xb3989873a9409840974084a787a387938493a0738073507363729871a34140313270974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_4_gram586_run0 : Option (Grid 12) := box27686_4_gram586_run0Rows.map Grid.ofRows
private theorem box27686_4_gram586_run0_eq : (box27686_4_gram584_right.bind (run row27686Orientation.signs 25 0xb3989873a9409840974084a787a387938493a0738073507363729871a34140313270974087a39143a471a371437197417031)) = box27686_4_gram586_run0 := by decide +kernel

private theorem box27686_4_gram586_run : box27686_4_gram584_right.bind (run row27686Orientation.signs 25 0xb3989873a9409840974084a787a387938493a0738073507363729871a34140313270974087a39143a471a371437197417031) = box27686_4_gram586_run0 :=
  box27686_4_gram586_run0_eq

private def box27686_4_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram586_run0 0 0 1 10 (145662115723982) false).map Grid.toRows)
private def box27686_4_gram586_left : Option (Grid 12) := box27686_4_gram586_leftRows.map Grid.ofRows
private theorem box27686_4_gram586_left_eq : splitChild? row27686Orientation.signs box27686_4_gram586_run0 0 0 1 10 (145662115723982) false = box27686_4_gram586_left := by decide +kernel

private def box27686_4_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram586_run0 0 0 1 10 (145662115723982) true).map Grid.toRows)
private def box27686_4_gram586_right : Option (Grid 12) := box27686_4_gram586_rightRows.map Grid.ofRows
private theorem box27686_4_gram586_right_eq : splitChild? row27686Orientation.signs box27686_4_gram586_run0 0 0 1 10 (145662115723982) true = box27686_4_gram586_right := by decide +kernel

private def box27686_4_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram586_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371))).map Grid.toRows)
private def box27686_4_gram587_run0 : Option (Grid 12) := box27686_4_gram587_run0Rows.map Grid.ofRows
private theorem box27686_4_gram587_run0_eq : (box27686_4_gram586_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371)) = box27686_4_gram587_run0 := by decide +kernel

private theorem box27686_4_gram587_run : box27686_4_gram586_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371) = box27686_4_gram587_run0 :=
  box27686_4_gram587_run0_eq

def box27686_4_gram587 : Tree 12 := .close 5 0xa094a983a073a471a371
private theorem box27686_4_gram587_checked : box27686_4_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram586_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram587_run (by decide +kernel)

private def box27686_4_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram586_right.bind (run row27686Orientation.signs 32 0x75b3b763b7926352763292a032a063b9b3a9b398b265b79497a390a3a9839873b573a2735273b79276925371a34192a032a0a490a9409740b79497a390a3a983a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_4_gram588_run0 : Option (Grid 12) := box27686_4_gram588_run0Rows.map Grid.ofRows
private theorem box27686_4_gram588_run0_eq : (box27686_4_gram586_right.bind (run row27686Orientation.signs 32 0x75b3b763b7926352763292a032a063b9b3a9b398b265b79497a390a3a9839873b573a2735273b79276925371a34192a032a0a490a9409740b79497a390a3a983a273a07375a1a471a051a341)) = box27686_4_gram588_run0 := by decide +kernel

private def box27686_4_gram588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram588_run0.bind (run row27686Orientation.signs 6 0x75b3b763b7926352763292a0))).map Grid.toRows)
private def box27686_4_gram588_run32 : Option (Grid 12) := box27686_4_gram588_run32Rows.map Grid.ofRows
private theorem box27686_4_gram588_run32_eq : (box27686_4_gram588_run0.bind (run row27686Orientation.signs 6 0x75b3b763b7926352763292a0)) = box27686_4_gram588_run32 := by decide +kernel

private theorem box27686_4_gram588_run : box27686_4_gram586_right.bind (run row27686Orientation.signs 38 0x75b3b763b7926352763292a032a063b9b3a9b398b265b79497a390a3a9839873b573a2735273b79276925371a34192a032a0a490a9409740b79497a390a3a983a273a07375a1a471a051a341) = box27686_4_gram588_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x75b3b763b7926352763292a032a063b9b3a9b398b265b79497a390a3a9839873b573a2735273b79276925371a34192a032a0a490a9409740b79497a390a3a983a273a07375a1a471a051a341 box27686_4_gram588_run0_eq (box27686_4_gram588_run32_eq)

def box27686_4_gram588 : Tree 12 := .close 38 0x75b3b763b7926352763292a032a063b9b3a9b398b265b79497a390a3a9839873b573a2735273b79276925371a34192a032a0a490a9409740b79497a390a3a983a273a07375a1a471a051a341
private theorem box27686_4_gram588_checked : box27686_4_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram586_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram588_run (by decide +kernel)

def box27686_4_gram586 : Tree 12 := .split 25 0xb3989873a9409840974084a787a387938493a0738073507363729871a34140313270974087a39143a471a371437197417031 1 10 (145662115723982) box27686_4_gram587 box27686_4_gram588
private theorem box27686_4_gram586_checked : box27686_4_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram584_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram586_run box27686_4_gram586_left_eq box27686_4_gram586_right_eq box27686_4_gram587_checked box27686_4_gram588_checked

def box27686_4_gram584 : Tree 12 := .split 4 0x4031917391434371 1 7 (-98422629978494) box27686_4_gram585 box27686_4_gram586
private theorem box27686_4_gram584_checked : box27686_4_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram578_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram584_run box27686_4_gram584_left_eq box27686_4_gram584_right_eq box27686_4_gram585_checked box27686_4_gram586_checked

def box27686_4_gram578 : Tree 12 := .split 0 0x0 3 7 (23158956529644) box27686_4_gram579 box27686_4_gram584
private theorem box27686_4_gram578_checked : box27686_4_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram572_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram578_run box27686_4_gram578_left_eq box27686_4_gram578_right_eq box27686_4_gram579_checked box27686_4_gram584_checked

def box27686_4_gram572 : Tree 12 := .split 5 0x9230a9419541a4714371 1 10 (133852244287610) box27686_4_gram573 box27686_4_gram578
theorem box27686_4_gram572_checked : box27686_4_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram571_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram572_run box27686_4_gram572_left_eq box27686_4_gram572_right_eq box27686_4_gram573_checked box27686_4_gram578_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
