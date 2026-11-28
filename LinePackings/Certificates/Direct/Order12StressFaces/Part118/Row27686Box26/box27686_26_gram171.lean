module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram170_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_26_gram171_run0 : Option (Grid 12) := box27686_26_gram171_run0Rows.map Grid.ofRows
private theorem box27686_26_gram171_run0_eq : (box27686_26_gram170_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_26_gram171_run0 := by decide +kernel

private theorem box27686_26_gram171_run : box27686_26_gram170_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_26_gram171_run0 :=
  box27686_26_gram171_run0_eq

private def box27686_26_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram171_run0 0 0 1 7 (-139544374338108) false).map Grid.toRows)
private def box27686_26_gram171_left : Option (Grid 12) := box27686_26_gram171_leftRows.map Grid.ofRows
private theorem box27686_26_gram171_left_eq : splitChild? row27686Orientation.signs box27686_26_gram171_run0 0 0 1 7 (-139544374338108) false = box27686_26_gram171_left := by decide +kernel

private def box27686_26_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram171_run0 0 0 1 7 (-139544374338108) true).map Grid.toRows)
private def box27686_26_gram171_right : Option (Grid 12) := box27686_26_gram171_rightRows.map Grid.ofRows
private theorem box27686_26_gram171_right_eq : splitChild? row27686Orientation.signs box27686_26_gram171_run0 0 0 1 7 (-139544374338108) true = box27686_26_gram171_right := by decide +kernel

private def box27686_26_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram171_left.bind (run row27686Orientation.signs 6 0x40319740a471437197417031))).map Grid.toRows)
private def box27686_26_gram172_run0 : Option (Grid 12) := box27686_26_gram172_run0Rows.map Grid.ofRows
private theorem box27686_26_gram172_run0_eq : (box27686_26_gram171_left.bind (run row27686Orientation.signs 6 0x40319740a471437197417031)) = box27686_26_gram172_run0 := by decide +kernel

private theorem box27686_26_gram172_run : box27686_26_gram171_left.bind (run row27686Orientation.signs 6 0x40319740a471437197417031) = box27686_26_gram172_run0 :=
  box27686_26_gram172_run0_eq

private def box27686_26_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram172_run0 0 0 3 7 (-15268202445207) false).map Grid.toRows)
private def box27686_26_gram172_left : Option (Grid 12) := box27686_26_gram172_leftRows.map Grid.ofRows
private theorem box27686_26_gram172_left_eq : splitChild? row27686Orientation.signs box27686_26_gram172_run0 0 0 3 7 (-15268202445207) false = box27686_26_gram172_left := by decide +kernel

private def box27686_26_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram172_run0 0 0 3 7 (-15268202445207) true).map Grid.toRows)
private def box27686_26_gram172_right : Option (Grid 12) := box27686_26_gram172_rightRows.map Grid.ofRows
private theorem box27686_26_gram172_right_eq : splitChild? row27686Orientation.signs box27686_26_gram172_run0 0 0 3 7 (-15268202445207) true = box27686_26_gram172_right := by decide +kernel

private def box27686_26_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram172_left.bind (run row27686Orientation.signs 8 0x9740a041403190738073507343717031))).map Grid.toRows)
private def box27686_26_gram173_run0 : Option (Grid 12) := box27686_26_gram173_run0Rows.map Grid.ofRows
private theorem box27686_26_gram173_run0_eq : (box27686_26_gram172_left.bind (run row27686Orientation.signs 8 0x9740a041403190738073507343717031)) = box27686_26_gram173_run0 := by decide +kernel

private theorem box27686_26_gram173_run : box27686_26_gram172_left.bind (run row27686Orientation.signs 8 0x9740a041403190738073507343717031) = box27686_26_gram173_run0 :=
  box27686_26_gram173_run0_eq

private def box27686_26_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram173_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram173_left : Option (Grid 12) := box27686_26_gram173_leftRows.map Grid.ofRows
private theorem box27686_26_gram173_left_eq : splitChild? row27686Orientation.signs box27686_26_gram173_run0 0 0 1 10 (129547090978453) false = box27686_26_gram173_left := by decide +kernel

private def box27686_26_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram173_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram173_right : Option (Grid 12) := box27686_26_gram173_rightRows.map Grid.ofRows
private theorem box27686_26_gram173_right_eq : splitChild? row27686Orientation.signs box27686_26_gram173_run0 0 0 1 10 (129547090978453) true = box27686_26_gram173_right := by decide +kernel

private def box27686_26_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram173_left.bind (run row27686Orientation.signs 8 0x73a88793a341987087a380a3a471a341))).map Grid.toRows)
private def box27686_26_gram174_run0 : Option (Grid 12) := box27686_26_gram174_run0Rows.map Grid.ofRows
private theorem box27686_26_gram174_run0_eq : (box27686_26_gram173_left.bind (run row27686Orientation.signs 8 0x73a88793a341987087a380a3a471a341)) = box27686_26_gram174_run0 := by decide +kernel

private theorem box27686_26_gram174_run : box27686_26_gram173_left.bind (run row27686Orientation.signs 8 0x73a88793a341987087a380a3a471a341) = box27686_26_gram174_run0 :=
  box27686_26_gram174_run0_eq

def box27686_26_gram174 : Tree 12 := .close 8 0x73a88793a341987087a380a3a471a341
private theorem box27686_26_gram174_checked : box27686_26_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram173_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram174_run (by decide +kernel)

private def box27686_26_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram173_right.bind (run row27686Orientation.signs 10 0x987080738793987087a380a3a341a041a471a051))).map Grid.toRows)
private def box27686_26_gram175_run0 : Option (Grid 12) := box27686_26_gram175_run0Rows.map Grid.ofRows
private theorem box27686_26_gram175_run0_eq : (box27686_26_gram173_right.bind (run row27686Orientation.signs 10 0x987080738793987087a380a3a341a041a471a051)) = box27686_26_gram175_run0 := by decide +kernel

private theorem box27686_26_gram175_run : box27686_26_gram173_right.bind (run row27686Orientation.signs 10 0x987080738793987087a380a3a341a041a471a051) = box27686_26_gram175_run0 :=
  box27686_26_gram175_run0_eq

private def box27686_26_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram175_run0 0 0 1 7 (-150202171511054) false).map Grid.toRows)
private def box27686_26_gram175_left : Option (Grid 12) := box27686_26_gram175_leftRows.map Grid.ofRows
private theorem box27686_26_gram175_left_eq : splitChild? row27686Orientation.signs box27686_26_gram175_run0 0 0 1 7 (-150202171511054) false = box27686_26_gram175_left := by decide +kernel

private def box27686_26_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram175_run0 0 0 1 7 (-150202171511054) true).map Grid.toRows)
private def box27686_26_gram175_right : Option (Grid 12) := box27686_26_gram175_rightRows.map Grid.ofRows
private theorem box27686_26_gram175_right_eq : splitChild? row27686Orientation.signs box27686_26_gram175_run0 0 0 1 7 (-150202171511054) true = box27686_26_gram175_right := by decide +kernel

private def box27686_26_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram175_left.bind (run row27686Orientation.signs 7 0xa09790a4a094a983a471a3717031))).map Grid.toRows)
private def box27686_26_gram176_run0 : Option (Grid 12) := box27686_26_gram176_run0Rows.map Grid.ofRows
private theorem box27686_26_gram176_run0_eq : (box27686_26_gram175_left.bind (run row27686Orientation.signs 7 0xa09790a4a094a983a471a3717031)) = box27686_26_gram176_run0 := by decide +kernel

private theorem box27686_26_gram176_run : box27686_26_gram175_left.bind (run row27686Orientation.signs 7 0xa09790a4a094a983a471a3717031) = box27686_26_gram176_run0 :=
  box27686_26_gram176_run0_eq

def box27686_26_gram176 : Tree 12 := .close 7 0xa09790a4a094a983a471a3717031
private theorem box27686_26_gram176_checked : box27686_26_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram175_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram176_run (by decide +kernel)

private def box27686_26_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram175_right.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_26_gram177_run0 : Option (Grid 12) := box27686_26_gram177_run0Rows.map Grid.ofRows
private theorem box27686_26_gram177_run0_eq : (box27686_26_gram175_right.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_26_gram177_run0 := by decide +kernel

private theorem box27686_26_gram177_run : box27686_26_gram175_right.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_26_gram177_run0 :=
  box27686_26_gram177_run0_eq

def box27686_26_gram177 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_26_gram177_checked : box27686_26_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram175_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram177_run (by decide +kernel)

def box27686_26_gram175 : Tree 12 := .split 10 0x987080738793987087a380a3a341a041a471a051 1 7 (-150202171511054) box27686_26_gram176 box27686_26_gram177
private theorem box27686_26_gram175_checked : box27686_26_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram173_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram175_run box27686_26_gram175_left_eq box27686_26_gram175_right_eq box27686_26_gram176_checked box27686_26_gram177_checked

def box27686_26_gram173 : Tree 12 := .split 8 0x9740a041403190738073507343717031 1 10 (129547090978453) box27686_26_gram174 box27686_26_gram175
private theorem box27686_26_gram173_checked : box27686_26_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram172_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram173_run box27686_26_gram173_left_eq box27686_26_gram173_right_eq box27686_26_gram174_checked box27686_26_gram175_checked

private def box27686_26_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram172_right.bind (run row27686Orientation.signs 5 0x90739740907350737031))).map Grid.toRows)
private def box27686_26_gram178_run0 : Option (Grid 12) := box27686_26_gram178_run0Rows.map Grid.ofRows
private theorem box27686_26_gram178_run0_eq : (box27686_26_gram172_right.bind (run row27686Orientation.signs 5 0x90739740907350737031)) = box27686_26_gram178_run0 := by decide +kernel

private theorem box27686_26_gram178_run : box27686_26_gram172_right.bind (run row27686Orientation.signs 5 0x90739740907350737031) = box27686_26_gram178_run0 :=
  box27686_26_gram178_run0_eq

private def box27686_26_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram178_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram178_left : Option (Grid 12) := box27686_26_gram178_leftRows.map Grid.ofRows
private theorem box27686_26_gram178_left_eq : splitChild? row27686Orientation.signs box27686_26_gram178_run0 0 0 1 10 (129547090978453) false = box27686_26_gram178_left := by decide +kernel

private def box27686_26_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram178_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram178_right : Option (Grid 12) := box27686_26_gram178_rightRows.map Grid.ofRows
private theorem box27686_26_gram178_right_eq : splitChild? row27686Orientation.signs box27686_26_gram178_run0 0 0 1 10 (129547090978453) true = box27686_26_gram178_right := by decide +kernel

private def box27686_26_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram178_left.bind (run row27686Orientation.signs 15 0xa094a983a341a4909870a9838073a341a041987087a380a3a471a051a341))).map Grid.toRows)
private def box27686_26_gram179_run0 : Option (Grid 12) := box27686_26_gram179_run0Rows.map Grid.ofRows
private theorem box27686_26_gram179_run0_eq : (box27686_26_gram178_left.bind (run row27686Orientation.signs 15 0xa094a983a341a4909870a9838073a341a041987087a380a3a471a051a341)) = box27686_26_gram179_run0 := by decide +kernel

private theorem box27686_26_gram179_run : box27686_26_gram178_left.bind (run row27686Orientation.signs 15 0xa094a983a341a4909870a9838073a341a041987087a380a3a471a051a341) = box27686_26_gram179_run0 :=
  box27686_26_gram179_run0_eq

def box27686_26_gram179 : Tree 12 := .close 15 0xa094a983a341a4909870a9838073a341a041987087a380a3a471a051a341
private theorem box27686_26_gram179_checked : box27686_26_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram178_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram179_run (by decide +kernel)

private def box27686_26_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram178_right.bind (run row27686Orientation.signs 14 0x807387939870807387a38793a341987087a380a3a471a051a341a041))).map Grid.toRows)
private def box27686_26_gram180_run0 : Option (Grid 12) := box27686_26_gram180_run0Rows.map Grid.ofRows
private theorem box27686_26_gram180_run0_eq : (box27686_26_gram178_right.bind (run row27686Orientation.signs 14 0x807387939870807387a38793a341987087a380a3a471a051a341a041)) = box27686_26_gram180_run0 := by decide +kernel

private theorem box27686_26_gram180_run : box27686_26_gram178_right.bind (run row27686Orientation.signs 14 0x807387939870807387a38793a341987087a380a3a471a051a341a041) = box27686_26_gram180_run0 :=
  box27686_26_gram180_run0_eq

private def box27686_26_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram180_run0 0 0 1 7 (-150202171511054) false).map Grid.toRows)
private def box27686_26_gram180_left : Option (Grid 12) := box27686_26_gram180_leftRows.map Grid.ofRows
private theorem box27686_26_gram180_left_eq : splitChild? row27686Orientation.signs box27686_26_gram180_run0 0 0 1 7 (-150202171511054) false = box27686_26_gram180_left := by decide +kernel

private def box27686_26_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram180_run0 0 0 1 7 (-150202171511054) true).map Grid.toRows)
private def box27686_26_gram180_right : Option (Grid 12) := box27686_26_gram180_rightRows.map Grid.ofRows
private theorem box27686_26_gram180_right_eq : splitChild? row27686Orientation.signs box27686_26_gram180_run0 0 0 1 7 (-150202171511054) true = box27686_26_gram180_right := by decide +kernel

private def box27686_26_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram180_left.bind (run row27686Orientation.signs 10 0xa983a341a4909870a940a983a471a37143717031))).map Grid.toRows)
private def box27686_26_gram181_run0 : Option (Grid 12) := box27686_26_gram181_run0Rows.map Grid.ofRows
private theorem box27686_26_gram181_run0_eq : (box27686_26_gram180_left.bind (run row27686Orientation.signs 10 0xa983a341a4909870a940a983a471a37143717031)) = box27686_26_gram181_run0 := by decide +kernel

private theorem box27686_26_gram181_run : box27686_26_gram180_left.bind (run row27686Orientation.signs 10 0xa983a341a4909870a940a983a471a37143717031) = box27686_26_gram181_run0 :=
  box27686_26_gram181_run0_eq

def box27686_26_gram181 : Tree 12 := .close 10 0xa983a341a4909870a940a983a471a37143717031
private theorem box27686_26_gram181_checked : box27686_26_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram180_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram181_run (by decide +kernel)

private def box27686_26_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram180_right.bind (run row27686Orientation.signs 4 0x73a88793a3719870))).map Grid.toRows)
private def box27686_26_gram182_run0 : Option (Grid 12) := box27686_26_gram182_run0Rows.map Grid.ofRows
private theorem box27686_26_gram182_run0_eq : (box27686_26_gram180_right.bind (run row27686Orientation.signs 4 0x73a88793a3719870)) = box27686_26_gram182_run0 := by decide +kernel

private theorem box27686_26_gram182_run : box27686_26_gram180_right.bind (run row27686Orientation.signs 4 0x73a88793a3719870) = box27686_26_gram182_run0 :=
  box27686_26_gram182_run0_eq

def box27686_26_gram182 : Tree 12 := .close 4 0x73a88793a3719870
private theorem box27686_26_gram182_checked : box27686_26_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram180_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram182_run (by decide +kernel)

def box27686_26_gram180 : Tree 12 := .split 14 0x807387939870807387a38793a341987087a380a3a471a051a341a041 1 7 (-150202171511054) box27686_26_gram181 box27686_26_gram182
private theorem box27686_26_gram180_checked : box27686_26_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram178_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram180_run box27686_26_gram180_left_eq box27686_26_gram180_right_eq box27686_26_gram181_checked box27686_26_gram182_checked

def box27686_26_gram178 : Tree 12 := .split 5 0x90739740907350737031 1 10 (129547090978453) box27686_26_gram179 box27686_26_gram180
private theorem box27686_26_gram178_checked : box27686_26_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram172_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram178_run box27686_26_gram178_left_eq box27686_26_gram178_right_eq box27686_26_gram179_checked box27686_26_gram180_checked

def box27686_26_gram172 : Tree 12 := .split 6 0x40319740a471437197417031 3 7 (-15268202445207) box27686_26_gram173 box27686_26_gram178
private theorem box27686_26_gram172_checked : box27686_26_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram171_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram172_run box27686_26_gram172_left_eq box27686_26_gram172_right_eq box27686_26_gram173_checked box27686_26_gram178_checked

private def box27686_26_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram171_right.bind (run row27686Orientation.signs 6 0x97414031914375a1a4714371))).map Grid.toRows)
private def box27686_26_gram183_run0 : Option (Grid 12) := box27686_26_gram183_run0Rows.map Grid.ofRows
private theorem box27686_26_gram183_run0_eq : (box27686_26_gram171_right.bind (run row27686Orientation.signs 6 0x97414031914375a1a4714371)) = box27686_26_gram183_run0 := by decide +kernel

private theorem box27686_26_gram183_run : box27686_26_gram171_right.bind (run row27686Orientation.signs 6 0x97414031914375a1a4714371) = box27686_26_gram183_run0 :=
  box27686_26_gram183_run0_eq

private def box27686_26_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram183_run0 0 0 3 7 (-15268202445207) false).map Grid.toRows)
private def box27686_26_gram183_left : Option (Grid 12) := box27686_26_gram183_leftRows.map Grid.ofRows
private theorem box27686_26_gram183_left_eq : splitChild? row27686Orientation.signs box27686_26_gram183_run0 0 0 3 7 (-15268202445207) false = box27686_26_gram183_left := by decide +kernel

private def box27686_26_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram183_run0 0 0 3 7 (-15268202445207) true).map Grid.toRows)
private def box27686_26_gram183_right : Option (Grid 12) := box27686_26_gram183_rightRows.map Grid.ofRows
private theorem box27686_26_gram183_right_eq : splitChild? row27686Orientation.signs box27686_26_gram183_run0 0 0 3 7 (-15268202445207) true = box27686_26_gram183_right := by decide +kernel

private def box27686_26_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram183_left.bind (run row27686Orientation.signs 8 0x97409140917390734031974043717031))).map Grid.toRows)
private def box27686_26_gram184_run0 : Option (Grid 12) := box27686_26_gram184_run0Rows.map Grid.ofRows
private theorem box27686_26_gram184_run0_eq : (box27686_26_gram183_left.bind (run row27686Orientation.signs 8 0x97409140917390734031974043717031)) = box27686_26_gram184_run0 := by decide +kernel

private theorem box27686_26_gram184_run : box27686_26_gram183_left.bind (run row27686Orientation.signs 8 0x97409140917390734031974043717031) = box27686_26_gram184_run0 :=
  box27686_26_gram184_run0_eq

private def box27686_26_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram184_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram184_left : Option (Grid 12) := box27686_26_gram184_leftRows.map Grid.ofRows
private theorem box27686_26_gram184_left_eq : splitChild? row27686Orientation.signs box27686_26_gram184_run0 0 0 1 10 (129547090978453) false = box27686_26_gram184_left := by decide +kernel

private def box27686_26_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram184_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram184_right : Option (Grid 12) := box27686_26_gram184_rightRows.map Grid.ofRows
private theorem box27686_26_gram184_right_eq : splitChild? row27686Orientation.signs box27686_26_gram184_run0 0 0 1 10 (129547090978453) true = box27686_26_gram184_right := by decide +kernel

private def box27686_26_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram184_left.bind (run row27686Orientation.signs 32 0x73a88793a341a4909840974073a89073a0918091a341a49097a387938493a98391739073984097a38493a9838471a940984084a787a380a38793849380919871a341a04187a3a471a051a341))).map Grid.toRows)
private def box27686_26_gram185_run0 : Option (Grid 12) := box27686_26_gram185_run0Rows.map Grid.ofRows
private theorem box27686_26_gram185_run0_eq : (box27686_26_gram184_left.bind (run row27686Orientation.signs 32 0x73a88793a341a4909840974073a89073a0918091a341a49097a387938493a98391739073984097a38493a9838471a940984084a787a380a38793849380919871a341a04187a3a471a051a341)) = box27686_26_gram185_run0 := by decide +kernel

private def box27686_26_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram185_run0.bind (run row27686Orientation.signs 6 0x73a88793a341a49098409740))).map Grid.toRows)
private def box27686_26_gram185_run32 : Option (Grid 12) := box27686_26_gram185_run32Rows.map Grid.ofRows
private theorem box27686_26_gram185_run32_eq : (box27686_26_gram185_run0.bind (run row27686Orientation.signs 6 0x73a88793a341a49098409740)) = box27686_26_gram185_run32 := by decide +kernel

private theorem box27686_26_gram185_run : box27686_26_gram184_left.bind (run row27686Orientation.signs 38 0x73a88793a341a4909840974073a89073a0918091a341a49097a387938493a98391739073984097a38493a9838471a940984084a787a380a38793849380919871a341a04187a3a471a051a341) = box27686_26_gram185_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x73a88793a341a4909840974073a89073a0918091a341a49097a387938493a98391739073984097a38493a9838471a940984084a787a380a38793849380919871a341a04187a3a471a051a341 box27686_26_gram185_run0_eq (box27686_26_gram185_run32_eq)

def box27686_26_gram185 : Tree 12 := .close 38 0x73a88793a341a4909840974073a89073a0918091a341a49097a387938493a98391739073984097a38493a9838471a940984084a787a380a38793849380919871a341a04187a3a471a051a341
private theorem box27686_26_gram185_checked : box27686_26_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram184_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram185_run (by decide +kernel)

private def box27686_26_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram184_right.bind (run row27686Orientation.signs 15 0xb7838793984084a787a380a38793849380919871a341a04187a3a471a341))).map Grid.toRows)
private def box27686_26_gram186_run0 : Option (Grid 12) := box27686_26_gram186_run0Rows.map Grid.ofRows
private theorem box27686_26_gram186_run0_eq : (box27686_26_gram184_right.bind (run row27686Orientation.signs 15 0xb7838793984084a787a380a38793849380919871a341a04187a3a471a341)) = box27686_26_gram186_run0 := by decide +kernel

private theorem box27686_26_gram186_run : box27686_26_gram184_right.bind (run row27686Orientation.signs 15 0xb7838793984084a787a380a38793849380919871a341a04187a3a471a341) = box27686_26_gram186_run0 :=
  box27686_26_gram186_run0_eq

private def box27686_26_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram186_run0 0 0 1 7 (-128886577165163) false).map Grid.toRows)
private def box27686_26_gram186_left : Option (Grid 12) := box27686_26_gram186_leftRows.map Grid.ofRows
private theorem box27686_26_gram186_left_eq : splitChild? row27686Orientation.signs box27686_26_gram186_run0 0 0 1 7 (-128886577165163) false = box27686_26_gram186_left := by decide +kernel

private def box27686_26_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram186_run0 0 0 1 7 (-128886577165163) true).map Grid.toRows)
private def box27686_26_gram186_right : Option (Grid 12) := box27686_26_gram186_rightRows.map Grid.ofRows
private theorem box27686_26_gram186_right_eq : splitChild? row27686Orientation.signs box27686_26_gram186_run0 0 0 1 7 (-128886577165163) true = box27686_26_gram186_right := by decide +kernel

private def box27686_26_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram186_left.bind (run row27686Orientation.signs 8 0x73a88793a34198409740a47184717031))).map Grid.toRows)
private def box27686_26_gram187_run0 : Option (Grid 12) := box27686_26_gram187_run0Rows.map Grid.ofRows
private theorem box27686_26_gram187_run0_eq : (box27686_26_gram186_left.bind (run row27686Orientation.signs 8 0x73a88793a34198409740a47184717031)) = box27686_26_gram187_run0 := by decide +kernel

private theorem box27686_26_gram187_run : box27686_26_gram186_left.bind (run row27686Orientation.signs 8 0x73a88793a34198409740a47184717031) = box27686_26_gram187_run0 :=
  box27686_26_gram187_run0_eq

def box27686_26_gram187 : Tree 12 := .close 8 0x73a88793a34198409740a47184717031
private theorem box27686_26_gram187_checked : box27686_26_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram186_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram187_run (by decide +kernel)

private def box27686_26_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram186_right.bind (run row27686Orientation.signs 32 0x71b5b175b574b17475b3b793b493b75354a1a490b3a9a9b8b7a8b375b79497a3ba93b793a9839873b573ba81a341a490a940b3a9b198b37587a3b193b783b5739073a05150415031a9409740b3a9b398b79497a38793a9839873907354715371a341a0414031a9409840974087a380a3a073907375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_26_gram188_run0 : Option (Grid 12) := box27686_26_gram188_run0Rows.map Grid.ofRows
private theorem box27686_26_gram188_run0_eq : (box27686_26_gram186_right.bind (run row27686Orientation.signs 32 0x71b5b175b574b17475b3b793b493b75354a1a490b3a9a9b8b7a8b375b79497a3ba93b793a9839873b573ba81a341a490a940b3a9b198b37587a3b193b783b5739073a05150415031a9409740b3a9b398b79497a38793a9839873907354715371a341a0414031a9409840974087a380a3a073907375a1a4718471a37143717031)) = box27686_26_gram188_run0 := by decide +kernel

private def box27686_26_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram188_run0.bind (run row27686Orientation.signs 32 0x71b5b175b574b17475b3b793b493b75354a1a490b3a9a9b8b7a8b375b79497a3ba93b793a9839873b573ba81a341a490a940b3a9b198b37587a3b193b783b573))).map Grid.toRows)
private def box27686_26_gram188_run32 : Option (Grid 12) := box27686_26_gram188_run32Rows.map Grid.ofRows
private theorem box27686_26_gram188_run32_eq : (box27686_26_gram188_run0.bind (run row27686Orientation.signs 32 0x71b5b175b574b17475b3b793b493b75354a1a490b3a9a9b8b7a8b375b79497a3ba93b793a9839873b573ba81a341a490a940b3a9b198b37587a3b193b783b573)) = box27686_26_gram188_run32 := by decide +kernel

private theorem box27686_26_gram188_run : box27686_26_gram186_right.bind (run row27686Orientation.signs 64 0x71b5b175b574b17475b3b793b493b75354a1a490b3a9a9b8b7a8b375b79497a3ba93b793a9839873b573ba81a341a490a940b3a9b198b37587a3b193b783b5739073a05150415031a9409740b3a9b398b79497a38793a9839873907354715371a341a0414031a9409840974087a380a3a073907375a1a4718471a37143717031) = box27686_26_gram188_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x71b5b175b574b17475b3b793b493b75354a1a490b3a9a9b8b7a8b375b79497a3ba93b793a9839873b573ba81a341a490a940b3a9b198b37587a3b193b783b5739073a05150415031a9409740b3a9b398b79497a38793a9839873907354715371a341a0414031a9409840974087a380a3a073907375a1a4718471a37143717031 box27686_26_gram188_run0_eq (box27686_26_gram188_run32_eq)

def box27686_26_gram188 : Tree 12 := .close 64 0x71b5b175b574b17475b3b793b493b75354a1a490b3a9a9b8b7a8b375b79497a3ba93b793a9839873b573ba81a341a490a940b3a9b198b37587a3b193b783b5739073a05150415031a9409740b3a9b398b79497a38793a9839873907354715371a341a0414031a9409840974087a380a3a073907375a1a4718471a37143717031
private theorem box27686_26_gram188_checked : box27686_26_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram186_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram188_run (by decide +kernel)

def box27686_26_gram186 : Tree 12 := .split 15 0xb7838793984084a787a380a38793849380919871a341a04187a3a471a341 1 7 (-128886577165163) box27686_26_gram187 box27686_26_gram188
private theorem box27686_26_gram186_checked : box27686_26_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram184_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram186_run box27686_26_gram186_left_eq box27686_26_gram186_right_eq box27686_26_gram187_checked box27686_26_gram188_checked

def box27686_26_gram184 : Tree 12 := .split 8 0x97409140917390734031974043717031 1 10 (129547090978453) box27686_26_gram185 box27686_26_gram186
private theorem box27686_26_gram184_checked : box27686_26_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram183_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram184_run box27686_26_gram184_left_eq box27686_26_gram184_right_eq box27686_26_gram185_checked box27686_26_gram186_checked

private def box27686_26_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram183_right.bind (run row27686Orientation.signs 7 0x8091974091739073974050737031))).map Grid.toRows)
private def box27686_26_gram189_run0 : Option (Grid 12) := box27686_26_gram189_run0Rows.map Grid.ofRows
private theorem box27686_26_gram189_run0_eq : (box27686_26_gram183_right.bind (run row27686Orientation.signs 7 0x8091974091739073974050737031)) = box27686_26_gram189_run0 := by decide +kernel

private theorem box27686_26_gram189_run : box27686_26_gram183_right.bind (run row27686Orientation.signs 7 0x8091974091739073974050737031) = box27686_26_gram189_run0 :=
  box27686_26_gram189_run0_eq

private def box27686_26_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram189_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram189_left : Option (Grid 12) := box27686_26_gram189_leftRows.map Grid.ofRows
private theorem box27686_26_gram189_left_eq : splitChild? row27686Orientation.signs box27686_26_gram189_run0 0 0 1 10 (129547090978453) false = box27686_26_gram189_left := by decide +kernel

private def box27686_26_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram189_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram189_right : Option (Grid 12) := box27686_26_gram189_rightRows.map Grid.ofRows
private theorem box27686_26_gram189_right_eq : splitChild? row27686Orientation.signs box27686_26_gram189_run0 0 0 1 10 (129547090978453) true = box27686_26_gram189_right := by decide +kernel

private def box27686_26_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram189_left.bind (run row27686Orientation.signs 32 0xa194a9839173a34197a0a49073a890a4a0948793a9839873a341a49098408493a983907380738471a341a490984084a797a387a387938493a98390738073a341a490984097a387938493a983984084938471984084a787938493984084a787938493984084a78793849398708073a94087a3a341a041a471a051))).map Grid.toRows)
private def box27686_26_gram190_run0 : Option (Grid 12) := box27686_26_gram190_run0Rows.map Grid.ofRows
private theorem box27686_26_gram190_run0_eq : (box27686_26_gram189_left.bind (run row27686Orientation.signs 32 0xa194a9839173a34197a0a49073a890a4a0948793a9839873a341a49098408493a983907380738471a341a490984084a797a387a387938493a98390738073a341a490984097a387938493a983984084938471984084a787938493984084a787938493984084a78793849398708073a94087a3a341a041a471a051)) = box27686_26_gram190_run0 := by decide +kernel

private def box27686_26_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram190_run0.bind (run row27686Orientation.signs 29 0xa194a9839173a34197a0a49073a890a4a0948793a9839873a341a49098408493a983907380738471a341a490984084a797a387a387938493a983))).map Grid.toRows)
private def box27686_26_gram190_run32 : Option (Grid 12) := box27686_26_gram190_run32Rows.map Grid.ofRows
private theorem box27686_26_gram190_run32_eq : (box27686_26_gram190_run0.bind (run row27686Orientation.signs 29 0xa194a9839173a34197a0a49073a890a4a0948793a9839873a341a49098408493a983907380738471a341a490984084a797a387a387938493a983)) = box27686_26_gram190_run32 := by decide +kernel

private theorem box27686_26_gram190_run : box27686_26_gram189_left.bind (run row27686Orientation.signs 61 0xa194a9839173a34197a0a49073a890a4a0948793a9839873a341a49098408493a983907380738471a341a490984084a797a387a387938493a98390738073a341a490984097a387938493a983984084938471984084a787938493984084a787938493984084a78793849398708073a94087a3a341a041a471a051) = box27686_26_gram190_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xa194a9839173a34197a0a49073a890a4a0948793a9839873a341a49098408493a983907380738471a341a490984084a797a387a387938493a98390738073a341a490984097a387938493a983984084938471984084a787938493984084a787938493984084a78793849398708073a94087a3a341a041a471a051 box27686_26_gram190_run0_eq (box27686_26_gram190_run32_eq)

def box27686_26_gram190 : Tree 12 := .close 61 0xa194a9839173a34197a0a49073a890a4a0948793a9839873a341a49098408493a983907380738471a341a490984084a797a387a387938493a98390738073a341a490984097a387938493a983984084938471984084a787938493984084a787938493984084a78793849398708073a94087a3a341a041a471a051
private theorem box27686_26_gram190_checked : box27686_26_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram189_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram190_run (by decide +kernel)

private def box27686_26_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram189_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051))).map Grid.toRows)
private def box27686_26_gram191_run0 : Option (Grid 12) := box27686_26_gram191_run0Rows.map Grid.ofRows
private theorem box27686_26_gram191_run0_eq : (box27686_26_gram189_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051)) = box27686_26_gram191_run0 := by decide +kernel

private theorem box27686_26_gram191_run : box27686_26_gram189_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051) = box27686_26_gram191_run0 :=
  box27686_26_gram191_run0_eq

private def box27686_26_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram191_run0 0 0 1 7 (-128886577165163) false).map Grid.toRows)
private def box27686_26_gram191_left : Option (Grid 12) := box27686_26_gram191_leftRows.map Grid.ofRows
private theorem box27686_26_gram191_left_eq : splitChild? row27686Orientation.signs box27686_26_gram191_run0 0 0 1 7 (-128886577165163) false = box27686_26_gram191_left := by decide +kernel

private def box27686_26_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram191_run0 0 0 1 7 (-128886577165163) true).map Grid.toRows)
private def box27686_26_gram191_right : Option (Grid 12) := box27686_26_gram191_rightRows.map Grid.ofRows
private theorem box27686_26_gram191_right_eq : splitChild? row27686Orientation.signs box27686_26_gram191_run0 0 0 1 7 (-128886577165163) true = box27686_26_gram191_right := by decide +kernel

private def box27686_26_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram191_left.bind (run row27686Orientation.signs 13 0x73a887939873a3419870974087a390738073a471a37143717031))).map Grid.toRows)
private def box27686_26_gram192_run0 : Option (Grid 12) := box27686_26_gram192_run0Rows.map Grid.ofRows
private theorem box27686_26_gram192_run0_eq : (box27686_26_gram191_left.bind (run row27686Orientation.signs 13 0x73a887939873a3419870974087a390738073a471a37143717031)) = box27686_26_gram192_run0 := by decide +kernel

private theorem box27686_26_gram192_run : box27686_26_gram191_left.bind (run row27686Orientation.signs 13 0x73a887939873a3419870974087a390738073a471a37143717031) = box27686_26_gram192_run0 :=
  box27686_26_gram192_run0_eq

def box27686_26_gram192 : Tree 12 := .close 13 0x73a887939873a3419870974087a390738073a471a37143717031
private theorem box27686_26_gram192_checked : box27686_26_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram191_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram192_run (by decide +kernel)

private def box27686_26_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram191_right.bind (run row27686Orientation.signs 32 0xb562b23132a0b3a9a3b8ba9852b6b1a5b375b265a094ba93b793b573b273a273b173b732a341a490b3a9a9b8b7a852b6b375b265ba73b573b732b7a852b6b375b265ba73b573b73252b6b265b7a3ba73b573b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a0515031a9409840974084a787a387938493527321739073807398715371a341a04140313270974075a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram193_run0 : Option (Grid 12) := box27686_26_gram193_run0Rows.map Grid.ofRows
private theorem box27686_26_gram193_run0_eq : (box27686_26_gram191_right.bind (run row27686Orientation.signs 32 0xb562b23132a0b3a9a3b8ba9852b6b1a5b375b265a094ba93b793b573b273a273b173b732a341a490b3a9a9b8b7a852b6b375b265ba73b573b732b7a852b6b375b265ba73b573b73252b6b265b7a3ba73b573b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a0515031a9409840974084a787a387938493527321739073807398715371a341a04140313270974075a1a471a37143717031)) = box27686_26_gram193_run0 := by decide +kernel

private def box27686_26_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram193_run0.bind (run row27686Orientation.signs 32 0xb562b23132a0b3a9a3b8ba9852b6b1a5b375b265a094ba93b793b573b273a273b173b732a341a490b3a9a9b8b7a852b6b375b265ba73b573b732b7a852b6b375b265ba73b573b73252b6b265b7a3ba73b573b3a9b7a8b783ba81a940b3a9b198b193917381739073a940))).map Grid.toRows)
private def box27686_26_gram193_run32 : Option (Grid 12) := box27686_26_gram193_run32Rows.map Grid.ofRows
private theorem box27686_26_gram193_run32_eq : (box27686_26_gram193_run0.bind (run row27686Orientation.signs 32 0xb562b23132a0b3a9a3b8ba9852b6b1a5b375b265a094ba93b793b573b273a273b173b732a341a490b3a9a9b8b7a852b6b375b265ba73b573b732b7a852b6b375b265ba73b573b73252b6b265b7a3ba73b573b3a9b7a8b783ba81a940b3a9b198b193917381739073a940)) = box27686_26_gram193_run32 := by decide +kernel

private def box27686_26_gram193_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram193_run32.bind (run row27686Orientation.signs 21 0xb562b23132a0b3a9a3b8ba9852b6b1a5b375b265a094ba93b793b573b273a273b173b732a341a490b3a9))).map Grid.toRows)
private def box27686_26_gram193_run64 : Option (Grid 12) := box27686_26_gram193_run64Rows.map Grid.ofRows
private theorem box27686_26_gram193_run64_eq : (box27686_26_gram193_run32.bind (run row27686Orientation.signs 21 0xb562b23132a0b3a9a3b8ba9852b6b1a5b375b265a094ba93b793b573b273a273b173b732a341a490b3a9)) = box27686_26_gram193_run64 := by decide +kernel

private theorem box27686_26_gram193_run : box27686_26_gram191_right.bind (run row27686Orientation.signs 85 0xb562b23132a0b3a9a3b8ba9852b6b1a5b375b265a094ba93b793b573b273a273b173b732a341a490b3a9a9b8b7a852b6b375b265ba73b573b732b7a852b6b375b265ba73b573b73252b6b265b7a3ba73b573b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a0515031a9409840974084a787a387938493527321739073807398715371a341a04140313270974075a1a471a37143717031) = box27686_26_gram193_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0xb562b23132a0b3a9a3b8ba9852b6b1a5b375b265a094ba93b793b573b273a273b173b732a341a490b3a9a9b8b7a852b6b375b265ba73b573b732b7a852b6b375b265ba73b573b73252b6b265b7a3ba73b573b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a0515031a9409840974084a787a387938493527321739073807398715371a341a04140313270974075a1a471a37143717031 box27686_26_gram193_run0_eq (run_from_eq row27686Orientation.signs 32 21 0xb562b23132a0b3a9a3b8ba9852b6b1a5b375b265a094ba93b793b573b273a273b173b732a341a490b3a9a9b8b7a852b6b375b265ba73b573b732b7a852b6b375b265ba73b573b73252b6b265b7a3ba73b573b3a9b7a8b783ba81a940b3a9b198b193917381739073a940 box27686_26_gram193_run32_eq (box27686_26_gram193_run64_eq))

def box27686_26_gram193 : Tree 12 := .close 85 0xb562b23132a0b3a9a3b8ba9852b6b1a5b375b265a094ba93b793b573b273a273b173b732a341a490b3a9a9b8b7a852b6b375b265ba73b573b732b7a852b6b375b265ba73b573b73252b6b265b7a3ba73b573b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a0515031a9409840974084a787a387938493527321739073807398715371a341a04140313270974075a1a471a37143717031
private theorem box27686_26_gram193_checked : box27686_26_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram191_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram193_run (by decide +kernel)

def box27686_26_gram191 : Tree 12 := .split 4 0x87a3a341a471a051 1 7 (-128886577165163) box27686_26_gram192 box27686_26_gram193
private theorem box27686_26_gram191_checked : box27686_26_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram189_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram191_run box27686_26_gram191_left_eq box27686_26_gram191_right_eq box27686_26_gram192_checked box27686_26_gram193_checked

def box27686_26_gram189 : Tree 12 := .split 7 0x8091974091739073974050737031 1 10 (129547090978453) box27686_26_gram190 box27686_26_gram191
private theorem box27686_26_gram189_checked : box27686_26_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram183_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram189_run box27686_26_gram189_left_eq box27686_26_gram189_right_eq box27686_26_gram190_checked box27686_26_gram191_checked

def box27686_26_gram183 : Tree 12 := .split 6 0x97414031914375a1a4714371 3 7 (-15268202445207) box27686_26_gram184 box27686_26_gram189
private theorem box27686_26_gram183_checked : box27686_26_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram171_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram183_run box27686_26_gram183_left_eq box27686_26_gram183_right_eq box27686_26_gram184_checked box27686_26_gram189_checked

def box27686_26_gram171 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139544374338108) box27686_26_gram172 box27686_26_gram183
theorem box27686_26_gram171_checked : box27686_26_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram170_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram171_run box27686_26_gram171_left_eq box27686_26_gram171_right_eq box27686_26_gram172_checked box27686_26_gram183_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
