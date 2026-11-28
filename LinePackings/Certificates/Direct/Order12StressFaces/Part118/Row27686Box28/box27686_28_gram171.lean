module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram170_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_28_gram171_run0 : Option (Grid 12) := box27686_28_gram171_run0Rows.map Grid.ofRows
private theorem box27686_28_gram171_run0_eq : (box27686_28_gram170_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_28_gram171_run0 := by decide +kernel

private theorem box27686_28_gram171_run : box27686_28_gram170_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_28_gram171_run0 :=
  box27686_28_gram171_run0_eq

private def box27686_28_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram171_run0 0 0 1 7 (-139528464493802) false).map Grid.toRows)
private def box27686_28_gram171_left : Option (Grid 12) := box27686_28_gram171_leftRows.map Grid.ofRows
private theorem box27686_28_gram171_left_eq : splitChild? row27686Orientation.signs box27686_28_gram171_run0 0 0 1 7 (-139528464493802) false = box27686_28_gram171_left := by decide +kernel

private def box27686_28_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram171_run0 0 0 1 7 (-139528464493802) true).map Grid.toRows)
private def box27686_28_gram171_right : Option (Grid 12) := box27686_28_gram171_rightRows.map Grid.ofRows
private theorem box27686_28_gram171_right_eq : splitChild? row27686Orientation.signs box27686_28_gram171_run0 0 0 1 7 (-139528464493802) true = box27686_28_gram171_right := by decide +kernel

private def box27686_28_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram171_left.bind (run row27686Orientation.signs 7 0xa34140319740a471437197417031))).map Grid.toRows)
private def box27686_28_gram172_run0 : Option (Grid 12) := box27686_28_gram172_run0Rows.map Grid.ofRows
private theorem box27686_28_gram172_run0_eq : (box27686_28_gram171_left.bind (run row27686Orientation.signs 7 0xa34140319740a471437197417031)) = box27686_28_gram172_run0 := by decide +kernel

private theorem box27686_28_gram172_run : box27686_28_gram171_left.bind (run row27686Orientation.signs 7 0xa34140319740a471437197417031) = box27686_28_gram172_run0 :=
  box27686_28_gram172_run0_eq

private def box27686_28_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram172_run0 0 0 3 7 (-14329785043531) false).map Grid.toRows)
private def box27686_28_gram172_left : Option (Grid 12) := box27686_28_gram172_leftRows.map Grid.ofRows
private theorem box27686_28_gram172_left_eq : splitChild? row27686Orientation.signs box27686_28_gram172_run0 0 0 3 7 (-14329785043531) false = box27686_28_gram172_left := by decide +kernel

private def box27686_28_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram172_run0 0 0 3 7 (-14329785043531) true).map Grid.toRows)
private def box27686_28_gram172_right : Option (Grid 12) := box27686_28_gram172_rightRows.map Grid.ofRows
private theorem box27686_28_gram172_right_eq : splitChild? row27686Orientation.signs box27686_28_gram172_run0 0 0 3 7 (-14329785043531) true = box27686_28_gram172_right := by decide +kernel

private def box27686_28_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram172_left.bind (run row27686Orientation.signs 17 0x87939870879398708091974087a380a391739073a341a04140319740507343717031))).map Grid.toRows)
private def box27686_28_gram173_run0 : Option (Grid 12) := box27686_28_gram173_run0Rows.map Grid.ofRows
private theorem box27686_28_gram173_run0_eq : (box27686_28_gram172_left.bind (run row27686Orientation.signs 17 0x87939870879398708091974087a380a391739073a341a04140319740507343717031)) = box27686_28_gram173_run0 := by decide +kernel

private theorem box27686_28_gram173_run : box27686_28_gram172_left.bind (run row27686Orientation.signs 17 0x87939870879398708091974087a380a391739073a341a04140319740507343717031) = box27686_28_gram173_run0 :=
  box27686_28_gram173_run0_eq

private def box27686_28_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram173_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram173_left : Option (Grid 12) := box27686_28_gram173_leftRows.map Grid.ofRows
private theorem box27686_28_gram173_left_eq : splitChild? row27686Orientation.signs box27686_28_gram173_run0 0 0 1 10 (130234429369519) false = box27686_28_gram173_left := by decide +kernel

private def box27686_28_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram173_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram173_right : Option (Grid 12) := box27686_28_gram173_rightRows.map Grid.ofRows
private theorem box27686_28_gram173_right_eq : splitChild? row27686Orientation.signs box27686_28_gram173_run0 0 0 1 10 (130234429369519) true = box27686_28_gram173_right := by decide +kernel

private def box27686_28_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram173_left.bind (run row27686Orientation.signs 12 0x73a88793a341a4909870a94087a380a3a983a471a051a341))).map Grid.toRows)
private def box27686_28_gram174_run0 : Option (Grid 12) := box27686_28_gram174_run0Rows.map Grid.ofRows
private theorem box27686_28_gram174_run0_eq : (box27686_28_gram173_left.bind (run row27686Orientation.signs 12 0x73a88793a341a4909870a94087a380a3a983a471a051a341)) = box27686_28_gram174_run0 := by decide +kernel

private theorem box27686_28_gram174_run : box27686_28_gram173_left.bind (run row27686Orientation.signs 12 0x73a88793a341a4909870a94087a380a3a983a471a051a341) = box27686_28_gram174_run0 :=
  box27686_28_gram174_run0_eq

def box27686_28_gram174 : Tree 12 := .close 12 0x73a88793a341a4909870a94087a380a3a983a471a051a341
private theorem box27686_28_gram174_checked : box27686_28_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram173_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram174_run (by decide +kernel)

private def box27686_28_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram173_right.bind (run row27686Orientation.signs 15 0x87939870807387a380a38793a341a041987087a380a3a471a051a341a041))).map Grid.toRows)
private def box27686_28_gram175_run0 : Option (Grid 12) := box27686_28_gram175_run0Rows.map Grid.ofRows
private theorem box27686_28_gram175_run0_eq : (box27686_28_gram173_right.bind (run row27686Orientation.signs 15 0x87939870807387a380a38793a341a041987087a380a3a471a051a341a041)) = box27686_28_gram175_run0 := by decide +kernel

private theorem box27686_28_gram175_run : box27686_28_gram173_right.bind (run row27686Orientation.signs 15 0x87939870807387a380a38793a341a041987087a380a3a471a051a341a041) = box27686_28_gram175_run0 :=
  box27686_28_gram175_run0_eq

private def box27686_28_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram175_run0 0 0 1 7 (-149811930228766) false).map Grid.toRows)
private def box27686_28_gram175_left : Option (Grid 12) := box27686_28_gram175_leftRows.map Grid.ofRows
private theorem box27686_28_gram175_left_eq : splitChild? row27686Orientation.signs box27686_28_gram175_run0 0 0 1 7 (-149811930228766) false = box27686_28_gram175_left := by decide +kernel

private def box27686_28_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram175_run0 0 0 1 7 (-149811930228766) true).map Grid.toRows)
private def box27686_28_gram175_right : Option (Grid 12) := box27686_28_gram175_rightRows.map Grid.ofRows
private theorem box27686_28_gram175_right_eq : splitChild? row27686Orientation.signs box27686_28_gram175_run0 0 0 1 7 (-149811930228766) true = box27686_28_gram175_right := by decide +kernel

private def box27686_28_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram175_left.bind (run row27686Orientation.signs 10 0x87a0873073a880a7a094a9839073a471a3717031))).map Grid.toRows)
private def box27686_28_gram176_run0 : Option (Grid 12) := box27686_28_gram176_run0Rows.map Grid.ofRows
private theorem box27686_28_gram176_run0_eq : (box27686_28_gram175_left.bind (run row27686Orientation.signs 10 0x87a0873073a880a7a094a9839073a471a3717031)) = box27686_28_gram176_run0 := by decide +kernel

private theorem box27686_28_gram176_run : box27686_28_gram175_left.bind (run row27686Orientation.signs 10 0x87a0873073a880a7a094a9839073a471a3717031) = box27686_28_gram176_run0 :=
  box27686_28_gram176_run0_eq

def box27686_28_gram176 : Tree 12 := .close 10 0x87a0873073a880a7a094a9839073a471a3717031
private theorem box27686_28_gram176_checked : box27686_28_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram175_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram176_run (by decide +kernel)

private def box27686_28_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram175_right.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_28_gram177_run0 : Option (Grid 12) := box27686_28_gram177_run0Rows.map Grid.ofRows
private theorem box27686_28_gram177_run0_eq : (box27686_28_gram175_right.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_28_gram177_run0 := by decide +kernel

private theorem box27686_28_gram177_run : box27686_28_gram175_right.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_28_gram177_run0 :=
  box27686_28_gram177_run0_eq

def box27686_28_gram177 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_28_gram177_checked : box27686_28_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram175_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram177_run (by decide +kernel)

def box27686_28_gram175 : Tree 12 := .split 15 0x87939870807387a380a38793a341a041987087a380a3a471a051a341a041 1 7 (-149811930228766) box27686_28_gram176 box27686_28_gram177
private theorem box27686_28_gram175_checked : box27686_28_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram173_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram175_run box27686_28_gram175_left_eq box27686_28_gram175_right_eq box27686_28_gram176_checked box27686_28_gram177_checked

def box27686_28_gram173 : Tree 12 := .split 17 0x87939870879398708091974087a380a391739073a341a04140319740507343717031 1 10 (130234429369519) box27686_28_gram174 box27686_28_gram175
private theorem box27686_28_gram173_checked : box27686_28_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram172_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram173_run box27686_28_gram173_left_eq box27686_28_gram173_right_eq box27686_28_gram174_checked box27686_28_gram175_checked

private def box27686_28_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram172_right.bind (run row27686Orientation.signs 7 0x90738073974087a3907350737031))).map Grid.toRows)
private def box27686_28_gram178_run0 : Option (Grid 12) := box27686_28_gram178_run0Rows.map Grid.ofRows
private theorem box27686_28_gram178_run0_eq : (box27686_28_gram172_right.bind (run row27686Orientation.signs 7 0x90738073974087a3907350737031)) = box27686_28_gram178_run0 := by decide +kernel

private theorem box27686_28_gram178_run : box27686_28_gram172_right.bind (run row27686Orientation.signs 7 0x90738073974087a3907350737031) = box27686_28_gram178_run0 :=
  box27686_28_gram178_run0_eq

private def box27686_28_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram178_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram178_left : Option (Grid 12) := box27686_28_gram178_leftRows.map Grid.ofRows
private theorem box27686_28_gram178_left_eq : splitChild? row27686Orientation.signs box27686_28_gram178_run0 0 0 1 10 (130234429369519) false = box27686_28_gram178_left := by decide +kernel

private def box27686_28_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram178_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram178_right : Option (Grid 12) := box27686_28_gram178_rightRows.map Grid.ofRows
private theorem box27686_28_gram178_right_eq : splitChild? row27686Orientation.signs box27686_28_gram178_run0 0 0 1 10 (130234429369519) true = box27686_28_gram178_right := by decide +kernel

private def box27686_28_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram178_left.bind (run row27686Orientation.signs 18 0xa094a983a341a49098708793a9838073a341a0419870a94087a38793a471a051a3419870))).map Grid.toRows)
private def box27686_28_gram179_run0 : Option (Grid 12) := box27686_28_gram179_run0Rows.map Grid.ofRows
private theorem box27686_28_gram179_run0_eq : (box27686_28_gram178_left.bind (run row27686Orientation.signs 18 0xa094a983a341a49098708793a9838073a341a0419870a94087a38793a471a051a3419870)) = box27686_28_gram179_run0 := by decide +kernel

private theorem box27686_28_gram179_run : box27686_28_gram178_left.bind (run row27686Orientation.signs 18 0xa094a983a341a49098708793a9838073a341a0419870a94087a38793a471a051a3419870) = box27686_28_gram179_run0 :=
  box27686_28_gram179_run0_eq

def box27686_28_gram179 : Tree 12 := .close 18 0xa094a983a341a49098708793a9838073a341a0419870a94087a38793a471a051a3419870
private theorem box27686_28_gram179_checked : box27686_28_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram178_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram179_run (by decide +kernel)

private def box27686_28_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram178_right.bind (run row27686Orientation.signs 13 0x87938073987087938073987087938073987087a3a341a471a051))).map Grid.toRows)
private def box27686_28_gram180_run0 : Option (Grid 12) := box27686_28_gram180_run0Rows.map Grid.ofRows
private theorem box27686_28_gram180_run0_eq : (box27686_28_gram178_right.bind (run row27686Orientation.signs 13 0x87938073987087938073987087938073987087a3a341a471a051)) = box27686_28_gram180_run0 := by decide +kernel

private theorem box27686_28_gram180_run : box27686_28_gram178_right.bind (run row27686Orientation.signs 13 0x87938073987087938073987087938073987087a3a341a471a051) = box27686_28_gram180_run0 :=
  box27686_28_gram180_run0_eq

private def box27686_28_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram180_run0 0 0 1 7 (-149811930228766) false).map Grid.toRows)
private def box27686_28_gram180_left : Option (Grid 12) := box27686_28_gram180_leftRows.map Grid.ofRows
private theorem box27686_28_gram180_left_eq : splitChild? row27686Orientation.signs box27686_28_gram180_run0 0 0 1 7 (-149811930228766) false = box27686_28_gram180_left := by decide +kernel

private def box27686_28_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram180_run0 0 0 1 7 (-149811930228766) true).map Grid.toRows)
private def box27686_28_gram180_right : Option (Grid 12) := box27686_28_gram180_rightRows.map Grid.ofRows
private theorem box27686_28_gram180_right_eq : splitChild? row27686Orientation.signs box27686_28_gram180_run0 0 0 1 7 (-149811930228766) true = box27686_28_gram180_right := by decide +kernel

private def box27686_28_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram180_left.bind (run row27686Orientation.signs 13 0xa983a341a4909870a940a983a0739073a471a371437170319870))).map Grid.toRows)
private def box27686_28_gram181_run0 : Option (Grid 12) := box27686_28_gram181_run0Rows.map Grid.ofRows
private theorem box27686_28_gram181_run0_eq : (box27686_28_gram180_left.bind (run row27686Orientation.signs 13 0xa983a341a4909870a940a983a0739073a471a371437170319870)) = box27686_28_gram181_run0 := by decide +kernel

private theorem box27686_28_gram181_run : box27686_28_gram180_left.bind (run row27686Orientation.signs 13 0xa983a341a4909870a940a983a0739073a471a371437170319870) = box27686_28_gram181_run0 :=
  box27686_28_gram181_run0_eq

def box27686_28_gram181 : Tree 12 := .close 13 0xa983a341a4909870a940a983a0739073a471a371437170319870
private theorem box27686_28_gram181_checked : box27686_28_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram180_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram181_run (by decide +kernel)

private def box27686_28_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram180_right.bind (run row27686Orientation.signs 6 0xa094a983a073a341a4714371))).map Grid.toRows)
private def box27686_28_gram182_run0 : Option (Grid 12) := box27686_28_gram182_run0Rows.map Grid.ofRows
private theorem box27686_28_gram182_run0_eq : (box27686_28_gram180_right.bind (run row27686Orientation.signs 6 0xa094a983a073a341a4714371)) = box27686_28_gram182_run0 := by decide +kernel

private theorem box27686_28_gram182_run : box27686_28_gram180_right.bind (run row27686Orientation.signs 6 0xa094a983a073a341a4714371) = box27686_28_gram182_run0 :=
  box27686_28_gram182_run0_eq

def box27686_28_gram182 : Tree 12 := .close 6 0xa094a983a073a341a4714371
private theorem box27686_28_gram182_checked : box27686_28_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram180_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram182_run (by decide +kernel)

def box27686_28_gram180 : Tree 12 := .split 13 0x87938073987087938073987087938073987087a3a341a471a051 1 7 (-149811930228766) box27686_28_gram181 box27686_28_gram182
private theorem box27686_28_gram180_checked : box27686_28_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram178_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram180_run box27686_28_gram180_left_eq box27686_28_gram180_right_eq box27686_28_gram181_checked box27686_28_gram182_checked

def box27686_28_gram178 : Tree 12 := .split 7 0x90738073974087a3907350737031 1 10 (130234429369519) box27686_28_gram179 box27686_28_gram180
private theorem box27686_28_gram178_checked : box27686_28_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram172_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram178_run box27686_28_gram178_left_eq box27686_28_gram178_right_eq box27686_28_gram179_checked box27686_28_gram180_checked

def box27686_28_gram172 : Tree 12 := .split 7 0xa34140319740a471437197417031 3 7 (-14329785043531) box27686_28_gram173 box27686_28_gram178
private theorem box27686_28_gram172_checked : box27686_28_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram171_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram172_run box27686_28_gram172_left_eq box27686_28_gram172_right_eq box27686_28_gram173_checked box27686_28_gram178_checked

private def box27686_28_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram171_right.bind (run row27686Orientation.signs 7 0x504197314031914354a1a4714371))).map Grid.toRows)
private def box27686_28_gram183_run0 : Option (Grid 12) := box27686_28_gram183_run0Rows.map Grid.ofRows
private theorem box27686_28_gram183_run0_eq : (box27686_28_gram171_right.bind (run row27686Orientation.signs 7 0x504197314031914354a1a4714371)) = box27686_28_gram183_run0 := by decide +kernel

private theorem box27686_28_gram183_run : box27686_28_gram171_right.bind (run row27686Orientation.signs 7 0x504197314031914354a1a4714371) = box27686_28_gram183_run0 :=
  box27686_28_gram183_run0_eq

private def box27686_28_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram183_run0 0 0 3 7 (-14329785043531) false).map Grid.toRows)
private def box27686_28_gram183_left : Option (Grid 12) := box27686_28_gram183_leftRows.map Grid.ofRows
private theorem box27686_28_gram183_left_eq : splitChild? row27686Orientation.signs box27686_28_gram183_run0 0 0 3 7 (-14329785043531) false = box27686_28_gram183_left := by decide +kernel

private def box27686_28_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram183_run0 0 0 3 7 (-14329785043531) true).map Grid.toRows)
private def box27686_28_gram183_right : Option (Grid 12) := box27686_28_gram183_rightRows.map Grid.ofRows
private theorem box27686_28_gram183_right_eq : splitChild? row27686Orientation.signs box27686_28_gram183_run0 0 0 3 7 (-14329785043531) true = box27686_28_gram183_right := by decide +kernel

private def box27686_28_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram183_left.bind (run row27686Orientation.signs 8 0x91739740914090734031974043717031))).map Grid.toRows)
private def box27686_28_gram184_run0 : Option (Grid 12) := box27686_28_gram184_run0Rows.map Grid.ofRows
private theorem box27686_28_gram184_run0_eq : (box27686_28_gram183_left.bind (run row27686Orientation.signs 8 0x91739740914090734031974043717031)) = box27686_28_gram184_run0 := by decide +kernel

private theorem box27686_28_gram184_run : box27686_28_gram183_left.bind (run row27686Orientation.signs 8 0x91739740914090734031974043717031) = box27686_28_gram184_run0 :=
  box27686_28_gram184_run0_eq

private def box27686_28_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram184_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram184_left : Option (Grid 12) := box27686_28_gram184_leftRows.map Grid.ofRows
private theorem box27686_28_gram184_left_eq : splitChild? row27686Orientation.signs box27686_28_gram184_run0 0 0 1 10 (130234429369519) false = box27686_28_gram184_left := by decide +kernel

private def box27686_28_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram184_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram184_right : Option (Grid 12) := box27686_28_gram184_rightRows.map Grid.ofRows
private theorem box27686_28_gram184_right_eq : splitChild? row27686Orientation.signs box27686_28_gram184_run0 0 0 1 10 (130234429369519) true = box27686_28_gram184_right := by decide +kernel

private def box27686_28_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram184_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490974073a88793a98398739073a091a341a49098409740914084a797a387a380a38793a98391739073a341a4909840974097a38493a98390738471a341a49097a387a3a9839073a341a490984097a38493a98398408493809184719870a94084a787a380a3879380919871a341a04187a3a471a051a341))).map Grid.toRows)
private def box27686_28_gram185_run0 : Option (Grid 12) := box27686_28_gram185_run0Rows.map Grid.ofRows
private theorem box27686_28_gram185_run0_eq : (box27686_28_gram184_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490974073a88793a98398739073a091a341a49098409740914084a797a387a380a38793a98391739073a341a4909840974097a38493a98390738471a341a49097a387a3a9839073a341a490984097a38493a98398408493809184719870a94084a787a380a3879380919871a341a04187a3a471a051a341)) = box27686_28_gram185_run0 := by decide +kernel

private def box27686_28_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram185_run0.bind (run row27686Orientation.signs 31 0x73a88793a341a490974073a88793a98398739073a091a341a49098409740914084a797a387a380a38793a98391739073a341a4909840974097a38493a983))).map Grid.toRows)
private def box27686_28_gram185_run32 : Option (Grid 12) := box27686_28_gram185_run32Rows.map Grid.ofRows
private theorem box27686_28_gram185_run32_eq : (box27686_28_gram185_run0.bind (run row27686Orientation.signs 31 0x73a88793a341a490974073a88793a98398739073a091a341a49098409740914084a797a387a380a38793a98391739073a341a4909840974097a38493a983)) = box27686_28_gram185_run32 := by decide +kernel

private theorem box27686_28_gram185_run : box27686_28_gram184_left.bind (run row27686Orientation.signs 63 0x73a88793a341a490974073a88793a98398739073a091a341a49098409740914084a797a387a380a38793a98391739073a341a4909840974097a38493a98390738471a341a49097a387a3a9839073a341a490984097a38493a98398408493809184719870a94084a787a380a3879380919871a341a04187a3a471a051a341) = box27686_28_gram185_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x73a88793a341a490974073a88793a98398739073a091a341a49098409740914084a797a387a380a38793a98391739073a341a4909840974097a38493a98390738471a341a49097a387a3a9839073a341a490984097a38493a98398408493809184719870a94084a787a380a3879380919871a341a04187a3a471a051a341 box27686_28_gram185_run0_eq (box27686_28_gram185_run32_eq)

def box27686_28_gram185 : Tree 12 := .close 63 0x73a88793a341a490974073a88793a98398739073a091a341a49098409740914084a797a387a380a38793a98391739073a341a4909840974097a38493a98390738471a341a49097a387a3a9839073a341a490984097a38493a98398408493809184719870a94084a787a380a3879380919871a341a04187a3a471a051a341
private theorem box27686_28_gram185_checked : box27686_28_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram184_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram185_run (by decide +kernel)

private def box27686_28_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram184_right.bind (run row27686Orientation.signs 12 0x8493984084a7879384938091981087a380a3a341a041a471))).map Grid.toRows)
private def box27686_28_gram186_run0 : Option (Grid 12) := box27686_28_gram186_run0Rows.map Grid.ofRows
private theorem box27686_28_gram186_run0_eq : (box27686_28_gram184_right.bind (run row27686Orientation.signs 12 0x8493984084a7879384938091981087a380a3a341a041a471)) = box27686_28_gram186_run0 := by decide +kernel

private theorem box27686_28_gram186_run : box27686_28_gram184_right.bind (run row27686Orientation.signs 12 0x8493984084a7879384938091981087a380a3a341a041a471) = box27686_28_gram186_run0 :=
  box27686_28_gram186_run0_eq

private def box27686_28_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram186_run0 0 0 1 7 (-129244998758839) false).map Grid.toRows)
private def box27686_28_gram186_left : Option (Grid 12) := box27686_28_gram186_leftRows.map Grid.ofRows
private theorem box27686_28_gram186_left_eq : splitChild? row27686Orientation.signs box27686_28_gram186_run0 0 0 1 7 (-129244998758839) false = box27686_28_gram186_left := by decide +kernel

private def box27686_28_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram186_run0 0 0 1 7 (-129244998758839) true).map Grid.toRows)
private def box27686_28_gram186_right : Option (Grid 12) := box27686_28_gram186_rightRows.map Grid.ofRows
private theorem box27686_28_gram186_right_eq : splitChild? row27686Orientation.signs box27686_28_gram186_run0 0 0 1 7 (-129244998758839) true = box27686_28_gram186_right := by decide +kernel

private def box27686_28_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram186_left.bind (run row27686Orientation.signs 22 0xa09790a4a094a983a073a371a04173a887939873a3419840974087a380a38493a4718471a371437170319840))).map Grid.toRows)
private def box27686_28_gram187_run0 : Option (Grid 12) := box27686_28_gram187_run0Rows.map Grid.ofRows
private theorem box27686_28_gram187_run0_eq : (box27686_28_gram186_left.bind (run row27686Orientation.signs 22 0xa09790a4a094a983a073a371a04173a887939873a3419840974087a380a38493a4718471a371437170319840)) = box27686_28_gram187_run0 := by decide +kernel

private theorem box27686_28_gram187_run : box27686_28_gram186_left.bind (run row27686Orientation.signs 22 0xa09790a4a094a983a073a371a04173a887939873a3419840974087a380a38493a4718471a371437170319840) = box27686_28_gram187_run0 :=
  box27686_28_gram187_run0_eq

def box27686_28_gram187 : Tree 12 := .close 22 0xa09790a4a094a983a073a371a04173a887939873a3419840974087a380a38493a4718471a371437170319840
private theorem box27686_28_gram187_checked : box27686_28_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram186_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram187_run (by decide +kernel)

private def box27686_28_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram186_right.bind (run row27686Orientation.signs 32 0xa3b9a3b8ba98b375ba93b793b573b3a9a9b8b7a8b375b7a3ba93b793b375b783b573b3a9b7a8ba81b781a940b1988793b193987391739073a051503197409140b398a98398735371a341a04140319840974087a380a387938493907375a1a4718471a371437170319840))).map Grid.toRows)
private def box27686_28_gram188_run0 : Option (Grid 12) := box27686_28_gram188_run0Rows.map Grid.ofRows
private theorem box27686_28_gram188_run0_eq : (box27686_28_gram186_right.bind (run row27686Orientation.signs 32 0xa3b9a3b8ba98b375ba93b793b573b3a9a9b8b7a8b375b7a3ba93b793b375b783b573b3a9b7a8ba81b781a940b1988793b193987391739073a051503197409140b398a98398735371a341a04140319840974087a380a387938493907375a1a4718471a371437170319840)) = box27686_28_gram188_run0 := by decide +kernel

private def box27686_28_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram188_run0.bind (run row27686Orientation.signs 21 0xa3b9a3b8ba98b375ba93b793b573b3a9a9b8b7a8b375b7a3ba93b793b375b783b573b3a9b7a8ba81b781))).map Grid.toRows)
private def box27686_28_gram188_run32 : Option (Grid 12) := box27686_28_gram188_run32Rows.map Grid.ofRows
private theorem box27686_28_gram188_run32_eq : (box27686_28_gram188_run0.bind (run row27686Orientation.signs 21 0xa3b9a3b8ba98b375ba93b793b573b3a9a9b8b7a8b375b7a3ba93b793b375b783b573b3a9b7a8ba81b781)) = box27686_28_gram188_run32 := by decide +kernel

private theorem box27686_28_gram188_run : box27686_28_gram186_right.bind (run row27686Orientation.signs 53 0xa3b9a3b8ba98b375ba93b793b573b3a9a9b8b7a8b375b7a3ba93b793b375b783b573b3a9b7a8ba81b781a940b1988793b193987391739073a051503197409140b398a98398735371a341a04140319840974087a380a387938493907375a1a4718471a371437170319840) = box27686_28_gram188_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xa3b9a3b8ba98b375ba93b793b573b3a9a9b8b7a8b375b7a3ba93b793b375b783b573b3a9b7a8ba81b781a940b1988793b193987391739073a051503197409140b398a98398735371a341a04140319840974087a380a387938493907375a1a4718471a371437170319840 box27686_28_gram188_run0_eq (box27686_28_gram188_run32_eq)

def box27686_28_gram188 : Tree 12 := .close 53 0xa3b9a3b8ba98b375ba93b793b573b3a9a9b8b7a8b375b7a3ba93b793b375b783b573b3a9b7a8ba81b781a940b1988793b193987391739073a051503197409140b398a98398735371a341a04140319840974087a380a387938493907375a1a4718471a371437170319840
private theorem box27686_28_gram188_checked : box27686_28_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram186_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram188_run (by decide +kernel)

def box27686_28_gram186 : Tree 12 := .split 12 0x8493984084a7879384938091981087a380a3a341a041a471 1 7 (-129244998758839) box27686_28_gram187 box27686_28_gram188
private theorem box27686_28_gram186_checked : box27686_28_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram184_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram186_run box27686_28_gram186_left_eq box27686_28_gram186_right_eq box27686_28_gram187_checked box27686_28_gram188_checked

def box27686_28_gram184 : Tree 12 := .split 8 0x91739740914090734031974043717031 1 10 (130234429369519) box27686_28_gram185 box27686_28_gram186
private theorem box27686_28_gram184_checked : box27686_28_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram183_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram184_run box27686_28_gram184_left_eq box27686_28_gram184_right_eq box27686_28_gram185_checked box27686_28_gram186_checked

private def box27686_28_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram183_right.bind (run row27686Orientation.signs 4 0x8091917397407031))).map Grid.toRows)
private def box27686_28_gram189_run0 : Option (Grid 12) := box27686_28_gram189_run0Rows.map Grid.ofRows
private theorem box27686_28_gram189_run0_eq : (box27686_28_gram183_right.bind (run row27686Orientation.signs 4 0x8091917397407031)) = box27686_28_gram189_run0 := by decide +kernel

private theorem box27686_28_gram189_run : box27686_28_gram183_right.bind (run row27686Orientation.signs 4 0x8091917397407031) = box27686_28_gram189_run0 :=
  box27686_28_gram189_run0_eq

private def box27686_28_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram189_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram189_left : Option (Grid 12) := box27686_28_gram189_leftRows.map Grid.ofRows
private theorem box27686_28_gram189_left_eq : splitChild? row27686Orientation.signs box27686_28_gram189_run0 0 0 1 10 (130234429369519) false = box27686_28_gram189_left := by decide +kernel

private def box27686_28_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram189_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram189_right : Option (Grid 12) := box27686_28_gram189_rightRows.map Grid.ofRows
private theorem box27686_28_gram189_right_eq : splitChild? row27686Orientation.signs box27686_28_gram189_run0 0 0 1 10 (130234429369519) true = box27686_28_gram189_right := by decide +kernel

private theorem box27686_28_gram190_run : box27686_28_gram189_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram189_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram189_left

private def box27686_28_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram189_left 0 0 1 7 (-129244998758839) false).map Grid.toRows)
private def box27686_28_gram190_left : Option (Grid 12) := box27686_28_gram190_leftRows.map Grid.ofRows
private theorem box27686_28_gram190_left_eq : splitChild? row27686Orientation.signs box27686_28_gram189_left 0 0 1 7 (-129244998758839) false = box27686_28_gram190_left := by decide +kernel

private def box27686_28_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram189_left 0 0 1 7 (-129244998758839) true).map Grid.toRows)
private def box27686_28_gram190_right : Option (Grid 12) := box27686_28_gram190_rightRows.map Grid.ofRows
private theorem box27686_28_gram190_right_eq : splitChild? row27686Orientation.signs box27686_28_gram189_left 0 0 1 7 (-129244998758839) true = box27686_28_gram190_right := by decide +kernel

private def box27686_28_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram190_left.bind (run row27686Orientation.signs 9 0xa094a983a041987087a380a3a073a471a371))).map Grid.toRows)
private def box27686_28_gram191_run0 : Option (Grid 12) := box27686_28_gram191_run0Rows.map Grid.ofRows
private theorem box27686_28_gram191_run0_eq : (box27686_28_gram190_left.bind (run row27686Orientation.signs 9 0xa094a983a041987087a380a3a073a471a371)) = box27686_28_gram191_run0 := by decide +kernel

private theorem box27686_28_gram191_run : box27686_28_gram190_left.bind (run row27686Orientation.signs 9 0xa094a983a041987087a380a3a073a471a371) = box27686_28_gram191_run0 :=
  box27686_28_gram191_run0_eq

def box27686_28_gram191 : Tree 12 := .close 9 0xa094a983a041987087a380a3a073a471a371
private theorem box27686_28_gram191_checked : box27686_28_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram190_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram191_run (by decide +kernel)

private def box27686_28_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram190_right.bind (run row27686Orientation.signs 16 0xa094a0848493a983987380738091981087a380a39173a073a471a37143717031))).map Grid.toRows)
private def box27686_28_gram192_run0 : Option (Grid 12) := box27686_28_gram192_run0Rows.map Grid.ofRows
private theorem box27686_28_gram192_run0_eq : (box27686_28_gram190_right.bind (run row27686Orientation.signs 16 0xa094a0848493a983987380738091981087a380a39173a073a471a37143717031)) = box27686_28_gram192_run0 := by decide +kernel

private theorem box27686_28_gram192_run : box27686_28_gram190_right.bind (run row27686Orientation.signs 16 0xa094a0848493a983987380738091981087a380a39173a073a471a37143717031) = box27686_28_gram192_run0 :=
  box27686_28_gram192_run0_eq

def box27686_28_gram192 : Tree 12 := .close 16 0xa094a0848493a983987380738091981087a380a39173a073a471a37143717031
private theorem box27686_28_gram192_checked : box27686_28_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram190_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram192_run (by decide +kernel)

def box27686_28_gram190 : Tree 12 := .split 0 0x0 1 7 (-129244998758839) box27686_28_gram191 box27686_28_gram192
private theorem box27686_28_gram190_checked : box27686_28_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram189_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram190_run box27686_28_gram190_left_eq box27686_28_gram190_right_eq box27686_28_gram191_checked box27686_28_gram192_checked

private def box27686_28_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram189_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051))).map Grid.toRows)
private def box27686_28_gram193_run0 : Option (Grid 12) := box27686_28_gram193_run0Rows.map Grid.ofRows
private theorem box27686_28_gram193_run0_eq : (box27686_28_gram189_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051)) = box27686_28_gram193_run0 := by decide +kernel

private theorem box27686_28_gram193_run : box27686_28_gram189_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051) = box27686_28_gram193_run0 :=
  box27686_28_gram193_run0_eq

private def box27686_28_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram193_run0 0 0 1 7 (-129244998758839) false).map Grid.toRows)
private def box27686_28_gram193_left : Option (Grid 12) := box27686_28_gram193_leftRows.map Grid.ofRows
private theorem box27686_28_gram193_left_eq : splitChild? row27686Orientation.signs box27686_28_gram193_run0 0 0 1 7 (-129244998758839) false = box27686_28_gram193_left := by decide +kernel

private def box27686_28_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram193_run0 0 0 1 7 (-129244998758839) true).map Grid.toRows)
private def box27686_28_gram193_right : Option (Grid 12) := box27686_28_gram193_rightRows.map Grid.ofRows
private theorem box27686_28_gram193_right_eq : splitChild? row27686Orientation.signs box27686_28_gram193_run0 0 0 1 7 (-129244998758839) true = box27686_28_gram193_right := by decide +kernel

private def box27686_28_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram193_left.bind (run row27686Orientation.signs 19 0xa083a37080a7a0948793a9839073a341a04140319870974087a390738073a471a37143717031))).map Grid.toRows)
private def box27686_28_gram194_run0 : Option (Grid 12) := box27686_28_gram194_run0Rows.map Grid.ofRows
private theorem box27686_28_gram194_run0_eq : (box27686_28_gram193_left.bind (run row27686Orientation.signs 19 0xa083a37080a7a0948793a9839073a341a04140319870974087a390738073a471a37143717031)) = box27686_28_gram194_run0 := by decide +kernel

private theorem box27686_28_gram194_run : box27686_28_gram193_left.bind (run row27686Orientation.signs 19 0xa083a37080a7a0948793a9839073a341a04140319870974087a390738073a471a37143717031) = box27686_28_gram194_run0 :=
  box27686_28_gram194_run0_eq

def box27686_28_gram194 : Tree 12 := .close 19 0xa083a37080a7a0948793a9839073a341a04140319870974087a390738073a471a37143717031
private theorem box27686_28_gram194_checked : box27686_28_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram193_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram194_run (by decide +kernel)

private def box27686_28_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram193_right.bind (run row27686Orientation.signs 32 0xb7a852b6b375b265ba73b573b73252b6b375b265b7a3ba73b573b73252b6b265b7a3ba73b573b73252b6b265b7a3b573b732ba8152b6b265b7a3b573b173ba8152b6b265b7a3b573b173b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a9409840974097a387a3a983527390738073987184715371a341a04140313270a940974084a787a38793849375a19871a471a37143717031))).map Grid.toRows)
private def box27686_28_gram195_run0 : Option (Grid 12) := box27686_28_gram195_run0Rows.map Grid.ofRows
private theorem box27686_28_gram195_run0_eq : (box27686_28_gram193_right.bind (run row27686Orientation.signs 32 0xb7a852b6b375b265ba73b573b73252b6b375b265b7a3ba73b573b73252b6b265b7a3ba73b573b73252b6b265b7a3b573b732ba8152b6b265b7a3b573b173ba8152b6b265b7a3b573b173b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a9409840974097a387a3a983527390738073987184715371a341a04140313270a940974084a787a38793849375a19871a471a37143717031)) = box27686_28_gram195_run0 := by decide +kernel

private def box27686_28_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram195_run0.bind (run row27686Orientation.signs 32 0xb7a852b6b375b265ba73b573b73252b6b375b265b7a3ba73b573b73252b6b265b7a3ba73b573b73252b6b265b7a3b573b732ba8152b6b265b7a3b573b173ba8152b6b265b7a3b573b173b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a3))).map Grid.toRows)
private def box27686_28_gram195_run32 : Option (Grid 12) := box27686_28_gram195_run32Rows.map Grid.ofRows
private theorem box27686_28_gram195_run32_eq : (box27686_28_gram195_run0.bind (run row27686Orientation.signs 32 0xb7a852b6b375b265ba73b573b73252b6b375b265b7a3ba73b573b73252b6b265b7a3ba73b573b73252b6b265b7a3b573b732ba8152b6b265b7a3b573b173ba8152b6b265b7a3b573b173b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a3)) = box27686_28_gram195_run32 := by decide +kernel

private def box27686_28_gram195_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram195_run32.bind (run row27686Orientation.signs 20 0xb7a852b6b375b265ba73b573b73252b6b375b265b7a3ba73b573b73252b6b265b7a3ba73b573b732))).map Grid.toRows)
private def box27686_28_gram195_run64 : Option (Grid 12) := box27686_28_gram195_run64Rows.map Grid.ofRows
private theorem box27686_28_gram195_run64_eq : (box27686_28_gram195_run32.bind (run row27686Orientation.signs 20 0xb7a852b6b375b265ba73b573b73252b6b375b265b7a3ba73b573b73252b6b265b7a3ba73b573b732)) = box27686_28_gram195_run64 := by decide +kernel

private theorem box27686_28_gram195_run : box27686_28_gram193_right.bind (run row27686Orientation.signs 84 0xb7a852b6b375b265ba73b573b73252b6b375b265b7a3ba73b573b73252b6b265b7a3ba73b573b73252b6b265b7a3b573b732ba8152b6b265b7a3b573b173ba8152b6b265b7a3b573b173b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a9409840974097a387a3a983527390738073987184715371a341a04140313270a940974084a787a38793849375a19871a471a37143717031) = box27686_28_gram195_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0xb7a852b6b375b265ba73b573b73252b6b375b265b7a3ba73b573b73252b6b265b7a3ba73b573b73252b6b265b7a3b573b732ba8152b6b265b7a3b573b173ba8152b6b265b7a3b573b173b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a9409840974097a387a3a983527390738073987184715371a341a04140313270a940974084a787a38793849375a19871a471a37143717031 box27686_28_gram195_run0_eq (run_from_eq row27686Orientation.signs 32 20 0xb7a852b6b375b265ba73b573b73252b6b375b265b7a3ba73b573b73252b6b265b7a3ba73b573b73252b6b265b7a3b573b732ba8152b6b265b7a3b573b173ba8152b6b265b7a3b573b173b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a3 box27686_28_gram195_run32_eq (box27686_28_gram195_run64_eq))

private def box27686_28_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram195_run64 0 0 3 7 (-8448877442674) false).map Grid.toRows)
private def box27686_28_gram195_left : Option (Grid 12) := box27686_28_gram195_leftRows.map Grid.ofRows
private theorem box27686_28_gram195_left_eq : splitChild? row27686Orientation.signs box27686_28_gram195_run64 0 0 3 7 (-8448877442674) false = box27686_28_gram195_left := by decide +kernel

private def box27686_28_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram195_run64 0 0 3 7 (-8448877442674) true).map Grid.toRows)
private def box27686_28_gram195_right : Option (Grid 12) := box27686_28_gram195_rightRows.map Grid.ofRows
private theorem box27686_28_gram195_right_eq : splitChild? row27686Orientation.signs box27686_28_gram195_run64 0 0 3 7 (-8448877442674) true = box27686_28_gram195_right := by decide +kernel

private def box27686_28_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram195_left.bind (run row27686Orientation.signs 23 0x52b6b265b573b2735273b7323270b3a9b7a852b6b375b26587a38793a983ba73b5735273b732a371537170313270))).map Grid.toRows)
private def box27686_28_gram196_run0 : Option (Grid 12) := box27686_28_gram196_run0Rows.map Grid.ofRows
private theorem box27686_28_gram196_run0_eq : (box27686_28_gram195_left.bind (run row27686Orientation.signs 23 0x52b6b265b573b2735273b7323270b3a9b7a852b6b375b26587a38793a983ba73b5735273b732a371537170313270)) = box27686_28_gram196_run0 := by decide +kernel

private theorem box27686_28_gram196_run : box27686_28_gram195_left.bind (run row27686Orientation.signs 23 0x52b6b265b573b2735273b7323270b3a9b7a852b6b375b26587a38793a983ba73b5735273b732a371537170313270) = box27686_28_gram196_run0 :=
  box27686_28_gram196_run0_eq

def box27686_28_gram196 : Tree 12 := .close 23 0x52b6b265b573b2735273b7323270b3a9b7a852b6b375b26587a38793a983ba73b5735273b732a371537170313270
private theorem box27686_28_gram196_checked : box27686_28_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram195_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram196_run (by decide +kernel)

private def box27686_28_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram195_right.bind (run row27686Orientation.signs 15 0x52b6b265b573b27352733270b3a9b7a887a38793a983ba73b732a3717031))).map Grid.toRows)
private def box27686_28_gram197_run0 : Option (Grid 12) := box27686_28_gram197_run0Rows.map Grid.ofRows
private theorem box27686_28_gram197_run0_eq : (box27686_28_gram195_right.bind (run row27686Orientation.signs 15 0x52b6b265b573b27352733270b3a9b7a887a38793a983ba73b732a3717031)) = box27686_28_gram197_run0 := by decide +kernel

private theorem box27686_28_gram197_run : box27686_28_gram195_right.bind (run row27686Orientation.signs 15 0x52b6b265b573b27352733270b3a9b7a887a38793a983ba73b732a3717031) = box27686_28_gram197_run0 :=
  box27686_28_gram197_run0_eq

def box27686_28_gram197 : Tree 12 := .close 15 0x52b6b265b573b27352733270b3a9b7a887a38793a983ba73b732a3717031
private theorem box27686_28_gram197_checked : box27686_28_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram195_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram197_run (by decide +kernel)

def box27686_28_gram195 : Tree 12 := .split 84 0xb7a852b6b375b265ba73b573b73252b6b375b265b7a3ba73b573b73252b6b265b7a3ba73b573b73252b6b265b7a3b573b732ba8152b6b265b7a3b573b173ba8152b6b265b7a3b573b173b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a9409840974097a387a3a983527390738073987184715371a341a04140313270a940974084a787a38793849375a19871a471a37143717031 3 7 (-8448877442674) box27686_28_gram196 box27686_28_gram197
private theorem box27686_28_gram195_checked : box27686_28_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram193_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram195_run box27686_28_gram195_left_eq box27686_28_gram195_right_eq box27686_28_gram196_checked box27686_28_gram197_checked

def box27686_28_gram193 : Tree 12 := .split 4 0x87a3a341a471a051 1 7 (-129244998758839) box27686_28_gram194 box27686_28_gram195
private theorem box27686_28_gram193_checked : box27686_28_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram189_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram193_run box27686_28_gram193_left_eq box27686_28_gram193_right_eq box27686_28_gram194_checked box27686_28_gram195_checked

def box27686_28_gram189 : Tree 12 := .split 4 0x8091917397407031 1 10 (130234429369519) box27686_28_gram190 box27686_28_gram193
private theorem box27686_28_gram189_checked : box27686_28_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram183_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram189_run box27686_28_gram189_left_eq box27686_28_gram189_right_eq box27686_28_gram190_checked box27686_28_gram193_checked

def box27686_28_gram183 : Tree 12 := .split 7 0x504197314031914354a1a4714371 3 7 (-14329785043531) box27686_28_gram184 box27686_28_gram189
private theorem box27686_28_gram183_checked : box27686_28_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram171_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram183_run box27686_28_gram183_left_eq box27686_28_gram183_right_eq box27686_28_gram184_checked box27686_28_gram189_checked

def box27686_28_gram171 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139528464493802) box27686_28_gram172 box27686_28_gram183
theorem box27686_28_gram171_checked : box27686_28_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram170_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram171_run box27686_28_gram171_left_eq box27686_28_gram171_right_eq box27686_28_gram172_checked box27686_28_gram183_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
