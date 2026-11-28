module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram143_left.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
private def box27686_18_gram144_run0 : Option (Grid 12) := box27686_18_gram144_run0Rows.map Grid.ofRows
private theorem box27686_18_gram144_run0_eq : (box27686_18_gram143_left.bind (run row27686Orientation.signs 1 0x4375)) = box27686_18_gram144_run0 := by decide +kernel

private theorem box27686_18_gram144_run : box27686_18_gram143_left.bind (run row27686Orientation.signs 1 0x4375) = box27686_18_gram144_run0 :=
  box27686_18_gram144_run0_eq

private def box27686_18_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram144_run0 0 0 1 7 (-138304980232202) false).map Grid.toRows)
private def box27686_18_gram144_left : Option (Grid 12) := box27686_18_gram144_leftRows.map Grid.ofRows
private theorem box27686_18_gram144_left_eq : splitChild? row27686Orientation.signs box27686_18_gram144_run0 0 0 1 7 (-138304980232202) false = box27686_18_gram144_left := by decide +kernel

private def box27686_18_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram144_run0 0 0 1 7 (-138304980232202) true).map Grid.toRows)
private def box27686_18_gram144_right : Option (Grid 12) := box27686_18_gram144_rightRows.map Grid.ofRows
private theorem box27686_18_gram144_right_eq : splitChild? row27686Orientation.signs box27686_18_gram144_run0 0 0 1 7 (-138304980232202) true = box27686_18_gram144_right := by decide +kernel

private def box27686_18_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram144_left.bind (run row27686Orientation.signs 6 0x40319740a974437197417031))).map Grid.toRows)
private def box27686_18_gram145_run0 : Option (Grid 12) := box27686_18_gram145_run0Rows.map Grid.ofRows
private theorem box27686_18_gram145_run0_eq : (box27686_18_gram144_left.bind (run row27686Orientation.signs 6 0x40319740a974437197417031)) = box27686_18_gram145_run0 := by decide +kernel

private theorem box27686_18_gram145_run : box27686_18_gram144_left.bind (run row27686Orientation.signs 6 0x40319740a974437197417031) = box27686_18_gram145_run0 :=
  box27686_18_gram145_run0_eq

private def box27686_18_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram145_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
private def box27686_18_gram145_left : Option (Grid 12) := box27686_18_gram145_leftRows.map Grid.ofRows
private theorem box27686_18_gram145_left_eq : splitChild? row27686Orientation.signs box27686_18_gram145_run0 0 0 1 10 (138304980232201) false = box27686_18_gram145_left := by decide +kernel

private def box27686_18_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram145_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
private def box27686_18_gram145_right : Option (Grid 12) := box27686_18_gram145_rightRows.map Grid.ofRows
private theorem box27686_18_gram145_right_eq : splitChild? row27686Orientation.signs box27686_18_gram145_run0 0 0 1 10 (138304980232201) true = box27686_18_gram145_right := by decide +kernel

private def box27686_18_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram145_left.bind (run row27686Orientation.signs 3 0xa051a041a471))).map Grid.toRows)
private def box27686_18_gram146_run0 : Option (Grid 12) := box27686_18_gram146_run0Rows.map Grid.ofRows
private theorem box27686_18_gram146_run0_eq : (box27686_18_gram145_left.bind (run row27686Orientation.signs 3 0xa051a041a471)) = box27686_18_gram146_run0 := by decide +kernel

private theorem box27686_18_gram146_run : box27686_18_gram145_left.bind (run row27686Orientation.signs 3 0xa051a041a471) = box27686_18_gram146_run0 :=
  box27686_18_gram146_run0_eq

private def box27686_18_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram146_run0 0 0 3 7 (-18970789882913) false).map Grid.toRows)
private def box27686_18_gram146_left : Option (Grid 12) := box27686_18_gram146_leftRows.map Grid.ofRows
private theorem box27686_18_gram146_left_eq : splitChild? row27686Orientation.signs box27686_18_gram146_run0 0 0 3 7 (-18970789882913) false = box27686_18_gram146_left := by decide +kernel

private def box27686_18_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram146_run0 0 0 3 7 (-18970789882913) true).map Grid.toRows)
private def box27686_18_gram146_right : Option (Grid 12) := box27686_18_gram146_rightRows.map Grid.ofRows
private theorem box27686_18_gram146_right_eq : splitChild? row27686Orientation.signs box27686_18_gram146_run0 0 0 3 7 (-18970789882913) true = box27686_18_gram146_right := by decide +kernel

private def box27686_18_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram146_left.bind (run row27686Orientation.signs 16 0x80919870a940974087a380a391738091a341a041403197409173907343717031))).map Grid.toRows)
private def box27686_18_gram147_run0 : Option (Grid 12) := box27686_18_gram147_run0Rows.map Grid.ofRows
private theorem box27686_18_gram147_run0_eq : (box27686_18_gram146_left.bind (run row27686Orientation.signs 16 0x80919870a940974087a380a391738091a341a041403197409173907343717031)) = box27686_18_gram147_run0 := by decide +kernel

private theorem box27686_18_gram147_run : box27686_18_gram146_left.bind (run row27686Orientation.signs 16 0x80919870a940974087a380a391738091a341a041403197409173907343717031) = box27686_18_gram147_run0 :=
  box27686_18_gram147_run0_eq

private def box27686_18_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram147_run0 0 0 1 7 (-149803737569231) false).map Grid.toRows)
private def box27686_18_gram147_left : Option (Grid 12) := box27686_18_gram147_leftRows.map Grid.ofRows
private theorem box27686_18_gram147_left_eq : splitChild? row27686Orientation.signs box27686_18_gram147_run0 0 0 1 7 (-149803737569231) false = box27686_18_gram147_left := by decide +kernel

private def box27686_18_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram147_run0 0 0 1 7 (-149803737569231) true).map Grid.toRows)
private def box27686_18_gram147_right : Option (Grid 12) := box27686_18_gram147_rightRows.map Grid.ofRows
private theorem box27686_18_gram147_right_eq : splitChild? row27686Orientation.signs box27686_18_gram147_run0 0 0 1 7 (-149803737569231) true = box27686_18_gram147_right := by decide +kernel

private def box27686_18_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram147_left.bind (run row27686Orientation.signs 11 0xa970974070a9a097a094a983a0839073a471a3717031))).map Grid.toRows)
private def box27686_18_gram148_run0 : Option (Grid 12) := box27686_18_gram148_run0Rows.map Grid.ofRows
private theorem box27686_18_gram148_run0_eq : (box27686_18_gram147_left.bind (run row27686Orientation.signs 11 0xa970974070a9a097a094a983a0839073a471a3717031)) = box27686_18_gram148_run0 := by decide +kernel

private theorem box27686_18_gram148_run : box27686_18_gram147_left.bind (run row27686Orientation.signs 11 0xa970974070a9a097a094a983a0839073a471a3717031) = box27686_18_gram148_run0 :=
  box27686_18_gram148_run0_eq

def box27686_18_gram148 : Tree 12 := .close 11 0xa970974070a9a097a094a983a0839073a471a3717031
private theorem box27686_18_gram148_checked : box27686_18_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram147_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram148_run (by decide +kernel)

private def box27686_18_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram147_right.bind (run row27686Orientation.signs 14 0xa983a341a490a9709870a09487a380a3a983a083a471a37143717031))).map Grid.toRows)
private def box27686_18_gram149_run0 : Option (Grid 12) := box27686_18_gram149_run0Rows.map Grid.ofRows
private theorem box27686_18_gram149_run0_eq : (box27686_18_gram147_right.bind (run row27686Orientation.signs 14 0xa983a341a490a9709870a09487a380a3a983a083a471a37143717031)) = box27686_18_gram149_run0 := by decide +kernel

private theorem box27686_18_gram149_run : box27686_18_gram147_right.bind (run row27686Orientation.signs 14 0xa983a341a490a9709870a09487a380a3a983a083a471a37143717031) = box27686_18_gram149_run0 :=
  box27686_18_gram149_run0_eq

def box27686_18_gram149 : Tree 12 := .close 14 0xa983a341a490a9709870a09487a380a3a983a083a471a37143717031
private theorem box27686_18_gram149_checked : box27686_18_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram147_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram149_run (by decide +kernel)

def box27686_18_gram147 : Tree 12 := .split 16 0x80919870a940974087a380a391738091a341a041403197409173907343717031 1 7 (-149803737569231) box27686_18_gram148 box27686_18_gram149
private theorem box27686_18_gram147_checked : box27686_18_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram146_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram147_run box27686_18_gram147_left_eq box27686_18_gram147_right_eq box27686_18_gram148_checked box27686_18_gram149_checked

private def box27686_18_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram146_right.bind (run row27686Orientation.signs 2 0x80919173))).map Grid.toRows)
private def box27686_18_gram150_run0 : Option (Grid 12) := box27686_18_gram150_run0Rows.map Grid.ofRows
private theorem box27686_18_gram150_run0_eq : (box27686_18_gram146_right.bind (run row27686Orientation.signs 2 0x80919173)) = box27686_18_gram150_run0 := by decide +kernel

private theorem box27686_18_gram150_run : box27686_18_gram146_right.bind (run row27686Orientation.signs 2 0x80919173) = box27686_18_gram150_run0 :=
  box27686_18_gram150_run0_eq

private def box27686_18_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram150_run0 0 0 1 7 (-149803737569231) false).map Grid.toRows)
private def box27686_18_gram150_left : Option (Grid 12) := box27686_18_gram150_leftRows.map Grid.ofRows
private theorem box27686_18_gram150_left_eq : splitChild? row27686Orientation.signs box27686_18_gram150_run0 0 0 1 7 (-149803737569231) false = box27686_18_gram150_left := by decide +kernel

private def box27686_18_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram150_run0 0 0 1 7 (-149803737569231) true).map Grid.toRows)
private def box27686_18_gram150_right : Option (Grid 12) := box27686_18_gram150_rightRows.map Grid.ofRows
private theorem box27686_18_gram150_right_eq : splitChild? row27686Orientation.signs box27686_18_gram150_run0 0 0 1 7 (-149803737569231) true = box27686_18_gram150_right := by decide +kernel

private def box27686_18_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram150_left.bind (run row27686Orientation.signs 11 0xa094a983a041987087a380a3a0739073a471a3717031))).map Grid.toRows)
private def box27686_18_gram151_run0 : Option (Grid 12) := box27686_18_gram151_run0Rows.map Grid.ofRows
private theorem box27686_18_gram151_run0_eq : (box27686_18_gram150_left.bind (run row27686Orientation.signs 11 0xa094a983a041987087a380a3a0739073a471a3717031)) = box27686_18_gram151_run0 := by decide +kernel

private theorem box27686_18_gram151_run : box27686_18_gram150_left.bind (run row27686Orientation.signs 11 0xa094a983a041987087a380a3a0739073a471a3717031) = box27686_18_gram151_run0 :=
  box27686_18_gram151_run0_eq

def box27686_18_gram151 : Tree 12 := .close 11 0xa094a983a041987087a380a3a0739073a471a3717031
private theorem box27686_18_gram151_checked : box27686_18_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram150_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram151_run (by decide +kernel)

private def box27686_18_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram150_right.bind (run row27686Orientation.signs 13 0xa094a983a04140319870974087a380a39073a471a37143717031))).map Grid.toRows)
private def box27686_18_gram152_run0 : Option (Grid 12) := box27686_18_gram152_run0Rows.map Grid.ofRows
private theorem box27686_18_gram152_run0_eq : (box27686_18_gram150_right.bind (run row27686Orientation.signs 13 0xa094a983a04140319870974087a380a39073a471a37143717031)) = box27686_18_gram152_run0 := by decide +kernel

private theorem box27686_18_gram152_run : box27686_18_gram150_right.bind (run row27686Orientation.signs 13 0xa094a983a04140319870974087a380a39073a471a37143717031) = box27686_18_gram152_run0 :=
  box27686_18_gram152_run0_eq

def box27686_18_gram152 : Tree 12 := .close 13 0xa094a983a04140319870974087a380a39073a471a37143717031
private theorem box27686_18_gram152_checked : box27686_18_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram150_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram152_run (by decide +kernel)

def box27686_18_gram150 : Tree 12 := .split 2 0x80919173 1 7 (-149803737569231) box27686_18_gram151 box27686_18_gram152
private theorem box27686_18_gram150_checked : box27686_18_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram146_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram150_run box27686_18_gram150_left_eq box27686_18_gram150_right_eq box27686_18_gram151_checked box27686_18_gram152_checked

def box27686_18_gram146 : Tree 12 := .split 3 0xa051a041a471 3 7 (-18970789882913) box27686_18_gram147 box27686_18_gram150
private theorem box27686_18_gram146_checked : box27686_18_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram145_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram146_run box27686_18_gram146_left_eq box27686_18_gram146_right_eq box27686_18_gram147_checked box27686_18_gram150_checked

private def box27686_18_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram145_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_18_gram153_run0 : Option (Grid 12) := box27686_18_gram153_run0Rows.map Grid.ofRows
private theorem box27686_18_gram153_run0_eq : (box27686_18_gram145_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_18_gram153_run0 := by decide +kernel

private theorem box27686_18_gram153_run : box27686_18_gram145_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_18_gram153_run0 :=
  box27686_18_gram153_run0_eq

private def box27686_18_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram153_run0 0 0 3 7 (-18970789882913) false).map Grid.toRows)
private def box27686_18_gram153_left : Option (Grid 12) := box27686_18_gram153_leftRows.map Grid.ofRows
private theorem box27686_18_gram153_left_eq : splitChild? row27686Orientation.signs box27686_18_gram153_run0 0 0 3 7 (-18970789882913) false = box27686_18_gram153_left := by decide +kernel

private def box27686_18_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram153_run0 0 0 3 7 (-18970789882913) true).map Grid.toRows)
private def box27686_18_gram153_right : Option (Grid 12) := box27686_18_gram153_rightRows.map Grid.ofRows
private theorem box27686_18_gram153_right_eq : splitChild? row27686Orientation.signs box27686_18_gram153_run0 0 0 3 7 (-18970789882913) true = box27686_18_gram153_right := by decide +kernel

private def box27686_18_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram153_left.bind (run row27686Orientation.signs 17 0x879391739073809198709740914087a380a3917390735073a341a041403143717031))).map Grid.toRows)
private def box27686_18_gram154_run0 : Option (Grid 12) := box27686_18_gram154_run0Rows.map Grid.ofRows
private theorem box27686_18_gram154_run0_eq : (box27686_18_gram153_left.bind (run row27686Orientation.signs 17 0x879391739073809198709740914087a380a3917390735073a341a041403143717031)) = box27686_18_gram154_run0 := by decide +kernel

private theorem box27686_18_gram154_run : box27686_18_gram153_left.bind (run row27686Orientation.signs 17 0x879391739073809198709740914087a380a3917390735073a341a041403143717031) = box27686_18_gram154_run0 :=
  box27686_18_gram154_run0_eq

private def box27686_18_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram154_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram154_left : Option (Grid 12) := box27686_18_gram154_leftRows.map Grid.ofRows
private theorem box27686_18_gram154_left_eq : splitChild? row27686Orientation.signs box27686_18_gram154_run0 0 0 1 10 (149803737569230) false = box27686_18_gram154_left := by decide +kernel

private def box27686_18_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram154_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram154_right : Option (Grid 12) := box27686_18_gram154_rightRows.map Grid.ofRows
private theorem box27686_18_gram154_right_eq : splitChild? row27686Orientation.signs box27686_18_gram154_run0 0 0 1 10 (149803737569230) true = box27686_18_gram154_right := by decide +kernel

private def box27686_18_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram154_left.bind (run row27686Orientation.signs 19 0xa09790a4a094a983a341a490a9b8ba81b198b193b3989873987087a380a3a341a041a471a051))).map Grid.toRows)
private def box27686_18_gram155_run0 : Option (Grid 12) := box27686_18_gram155_run0Rows.map Grid.ofRows
private theorem box27686_18_gram155_run0_eq : (box27686_18_gram154_left.bind (run row27686Orientation.signs 19 0xa09790a4a094a983a341a490a9b8ba81b198b193b3989873987087a380a3a341a041a471a051)) = box27686_18_gram155_run0 := by decide +kernel

private theorem box27686_18_gram155_run : box27686_18_gram154_left.bind (run row27686Orientation.signs 19 0xa09790a4a094a983a341a490a9b8ba81b198b193b3989873987087a380a3a341a041a471a051) = box27686_18_gram155_run0 :=
  box27686_18_gram155_run0_eq

def box27686_18_gram155 : Tree 12 := .close 19 0xa09790a4a094a983a341a490a9b8ba81b198b193b3989873987087a380a3a341a041a471a051
private theorem box27686_18_gram155_checked : box27686_18_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram154_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram155_run (by decide +kernel)

private def box27686_18_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram154_right.bind (run row27686Orientation.signs 17 0x40a9a9b8ba81b198b1939873a940b39887a39873a341a041987087a3a471a051a341))).map Grid.toRows)
private def box27686_18_gram156_run0 : Option (Grid 12) := box27686_18_gram156_run0Rows.map Grid.ofRows
private theorem box27686_18_gram156_run0_eq : (box27686_18_gram154_right.bind (run row27686Orientation.signs 17 0x40a9a9b8ba81b198b1939873a940b39887a39873a341a041987087a3a471a051a341)) = box27686_18_gram156_run0 := by decide +kernel

private theorem box27686_18_gram156_run : box27686_18_gram154_right.bind (run row27686Orientation.signs 17 0x40a9a9b8ba81b198b1939873a940b39887a39873a341a041987087a3a471a051a341) = box27686_18_gram156_run0 :=
  box27686_18_gram156_run0_eq

def box27686_18_gram156 : Tree 12 := .close 17 0x40a9a9b8ba81b198b1939873a940b39887a39873a341a041987087a3a471a051a341
private theorem box27686_18_gram156_checked : box27686_18_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram154_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram156_run (by decide +kernel)

def box27686_18_gram154 : Tree 12 := .split 17 0x879391739073809198709740914087a380a3917390735073a341a041403143717031 1 10 (149803737569230) box27686_18_gram155 box27686_18_gram156
private theorem box27686_18_gram154_checked : box27686_18_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram153_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram154_run box27686_18_gram154_left_eq box27686_18_gram154_right_eq box27686_18_gram155_checked box27686_18_gram156_checked

private def box27686_18_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram153_right.bind (run row27686Orientation.signs 6 0x917390739740907350737031))).map Grid.toRows)
private def box27686_18_gram157_run0 : Option (Grid 12) := box27686_18_gram157_run0Rows.map Grid.ofRows
private theorem box27686_18_gram157_run0_eq : (box27686_18_gram153_right.bind (run row27686Orientation.signs 6 0x917390739740907350737031)) = box27686_18_gram157_run0 := by decide +kernel

private theorem box27686_18_gram157_run : box27686_18_gram153_right.bind (run row27686Orientation.signs 6 0x917390739740907350737031) = box27686_18_gram157_run0 :=
  box27686_18_gram157_run0_eq

private def box27686_18_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram157_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram157_left : Option (Grid 12) := box27686_18_gram157_leftRows.map Grid.ofRows
private theorem box27686_18_gram157_left_eq : splitChild? row27686Orientation.signs box27686_18_gram157_run0 0 0 1 10 (149803737569230) false = box27686_18_gram157_left := by decide +kernel

private def box27686_18_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram157_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram157_right : Option (Grid 12) := box27686_18_gram157_rightRows.map Grid.ofRows
private theorem box27686_18_gram157_right_eq : splitChild? row27686Orientation.signs box27686_18_gram157_run0 0 0 1 10 (149803737569230) true = box27686_18_gram157_right := by decide +kernel

private def box27686_18_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram157_left.bind (run row27686Orientation.signs 7 0x987087a380a3a341a041a471a051))).map Grid.toRows)
private def box27686_18_gram158_run0 : Option (Grid 12) := box27686_18_gram158_run0Rows.map Grid.ofRows
private theorem box27686_18_gram158_run0_eq : (box27686_18_gram157_left.bind (run row27686Orientation.signs 7 0x987087a380a3a341a041a471a051)) = box27686_18_gram158_run0 := by decide +kernel

private theorem box27686_18_gram158_run : box27686_18_gram157_left.bind (run row27686Orientation.signs 7 0x987087a380a3a341a041a471a051) = box27686_18_gram158_run0 :=
  box27686_18_gram158_run0_eq

private def box27686_18_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram158_run0 0 0 1 7 (-149803737569231) false).map Grid.toRows)
private def box27686_18_gram158_left : Option (Grid 12) := box27686_18_gram158_leftRows.map Grid.ofRows
private theorem box27686_18_gram158_left_eq : splitChild? row27686Orientation.signs box27686_18_gram158_run0 0 0 1 7 (-149803737569231) false = box27686_18_gram158_left := by decide +kernel

private def box27686_18_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram158_run0 0 0 1 7 (-149803737569231) true).map Grid.toRows)
private def box27686_18_gram158_right : Option (Grid 12) := box27686_18_gram158_rightRows.map Grid.ofRows
private theorem box27686_18_gram158_right_eq : splitChild? row27686Orientation.signs box27686_18_gram158_run0 0 0 1 7 (-149803737569231) true = box27686_18_gram158_right := by decide +kernel

private def box27686_18_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram158_left.bind (run row27686Orientation.signs 12 0xa094a983a341a490a940a983a0739073a471a37143717031))).map Grid.toRows)
private def box27686_18_gram159_run0 : Option (Grid 12) := box27686_18_gram159_run0Rows.map Grid.ofRows
private theorem box27686_18_gram159_run0_eq : (box27686_18_gram158_left.bind (run row27686Orientation.signs 12 0xa094a983a341a490a940a983a0739073a471a37143717031)) = box27686_18_gram159_run0 := by decide +kernel

private theorem box27686_18_gram159_run : box27686_18_gram158_left.bind (run row27686Orientation.signs 12 0xa094a983a341a490a940a983a0739073a471a37143717031) = box27686_18_gram159_run0 :=
  box27686_18_gram159_run0_eq

def box27686_18_gram159 : Tree 12 := .close 12 0xa094a983a341a490a940a983a0739073a471a37143717031
private theorem box27686_18_gram159_checked : box27686_18_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram158_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram159_run (by decide +kernel)

private def box27686_18_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram158_right.bind (run row27686Orientation.signs 9 0xa094a983a341a490a940a983a471a3714371))).map Grid.toRows)
private def box27686_18_gram160_run0 : Option (Grid 12) := box27686_18_gram160_run0Rows.map Grid.ofRows
private theorem box27686_18_gram160_run0_eq : (box27686_18_gram158_right.bind (run row27686Orientation.signs 9 0xa094a983a341a490a940a983a471a3714371)) = box27686_18_gram160_run0 := by decide +kernel

private theorem box27686_18_gram160_run : box27686_18_gram158_right.bind (run row27686Orientation.signs 9 0xa094a983a341a490a940a983a471a3714371) = box27686_18_gram160_run0 :=
  box27686_18_gram160_run0_eq

def box27686_18_gram160 : Tree 12 := .close 9 0xa094a983a341a490a940a983a471a3714371
private theorem box27686_18_gram160_checked : box27686_18_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram158_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram160_run (by decide +kernel)

def box27686_18_gram158 : Tree 12 := .split 7 0x987087a380a3a341a041a471a051 1 7 (-149803737569231) box27686_18_gram159 box27686_18_gram160
private theorem box27686_18_gram158_checked : box27686_18_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram157_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram158_run box27686_18_gram158_left_eq box27686_18_gram158_right_eq box27686_18_gram159_checked box27686_18_gram160_checked

private def box27686_18_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram157_right.bind (run row27686Orientation.signs 24 0xa174a49040a9a9b8ba81b198b19398738173a940b39887a387939873a341a041987087a380a3a471a451a351a051a041))).map Grid.toRows)
private def box27686_18_gram161_run0 : Option (Grid 12) := box27686_18_gram161_run0Rows.map Grid.ofRows
private theorem box27686_18_gram161_run0_eq : (box27686_18_gram157_right.bind (run row27686Orientation.signs 24 0xa174a49040a9a9b8ba81b198b19398738173a940b39887a387939873a341a041987087a380a3a471a451a351a051a041)) = box27686_18_gram161_run0 := by decide +kernel

private theorem box27686_18_gram161_run : box27686_18_gram157_right.bind (run row27686Orientation.signs 24 0xa174a49040a9a9b8ba81b198b19398738173a940b39887a387939873a341a041987087a380a3a471a451a351a051a041) = box27686_18_gram161_run0 :=
  box27686_18_gram161_run0_eq

def box27686_18_gram161 : Tree 12 := .close 24 0xa174a49040a9a9b8ba81b198b19398738173a940b39887a387939873a341a041987087a380a3a471a451a351a051a041
private theorem box27686_18_gram161_checked : box27686_18_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram157_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram161_run (by decide +kernel)

def box27686_18_gram157 : Tree 12 := .split 6 0x917390739740907350737031 1 10 (149803737569230) box27686_18_gram158 box27686_18_gram161
private theorem box27686_18_gram157_checked : box27686_18_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram153_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram157_run box27686_18_gram157_left_eq box27686_18_gram157_right_eq box27686_18_gram158_checked box27686_18_gram161_checked

def box27686_18_gram153 : Tree 12 := .split 1 0xa471 3 7 (-18970789882913) box27686_18_gram154 box27686_18_gram157
private theorem box27686_18_gram153_checked : box27686_18_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram145_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram153_run box27686_18_gram153_left_eq box27686_18_gram153_right_eq box27686_18_gram154_checked box27686_18_gram157_checked

def box27686_18_gram145 : Tree 12 := .split 6 0x40319740a974437197417031 1 10 (138304980232201) box27686_18_gram146 box27686_18_gram153
private theorem box27686_18_gram145_checked : box27686_18_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram144_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram145_run box27686_18_gram145_left_eq box27686_18_gram145_right_eq box27686_18_gram146_checked box27686_18_gram153_checked

private def box27686_18_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram144_right.bind (run row27686Orientation.signs 5 0xa9314031914343719741))).map Grid.toRows)
private def box27686_18_gram162_run0 : Option (Grid 12) := box27686_18_gram162_run0Rows.map Grid.ofRows
private theorem box27686_18_gram162_run0_eq : (box27686_18_gram144_right.bind (run row27686Orientation.signs 5 0xa9314031914343719741)) = box27686_18_gram162_run0 := by decide +kernel

private theorem box27686_18_gram162_run : box27686_18_gram144_right.bind (run row27686Orientation.signs 5 0xa9314031914343719741) = box27686_18_gram162_run0 :=
  box27686_18_gram162_run0_eq

private def box27686_18_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram162_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
private def box27686_18_gram162_left : Option (Grid 12) := box27686_18_gram162_leftRows.map Grid.ofRows
private theorem box27686_18_gram162_left_eq : splitChild? row27686Orientation.signs box27686_18_gram162_run0 0 0 1 10 (138304980232201) false = box27686_18_gram162_left := by decide +kernel

private def box27686_18_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram162_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
private def box27686_18_gram162_right : Option (Grid 12) := box27686_18_gram162_rightRows.map Grid.ofRows
private theorem box27686_18_gram162_right_eq : splitChild? row27686Orientation.signs box27686_18_gram162_run0 0 0 1 10 (138304980232201) true = box27686_18_gram162_right := by decide +kernel

private def box27686_18_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram162_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_18_gram163_run0 : Option (Grid 12) := box27686_18_gram163_run0Rows.map Grid.ofRows
private theorem box27686_18_gram163_run0_eq : (box27686_18_gram162_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_18_gram163_run0 := by decide +kernel

private theorem box27686_18_gram163_run : box27686_18_gram162_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_18_gram163_run0 :=
  box27686_18_gram163_run0_eq

private def box27686_18_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram163_run0 0 0 3 7 (-18970789882913) false).map Grid.toRows)
private def box27686_18_gram163_left : Option (Grid 12) := box27686_18_gram163_leftRows.map Grid.ofRows
private theorem box27686_18_gram163_left_eq : splitChild? row27686Orientation.signs box27686_18_gram163_run0 0 0 3 7 (-18970789882913) false = box27686_18_gram163_left := by decide +kernel

private def box27686_18_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram163_run0 0 0 3 7 (-18970789882913) true).map Grid.toRows)
private def box27686_18_gram163_right : Option (Grid 12) := box27686_18_gram163_rightRows.map Grid.ofRows
private theorem box27686_18_gram163_right_eq : splitChild? row27686Orientation.signs box27686_18_gram163_run0 0 0 3 7 (-18970789882913) true = box27686_18_gram163_right := by decide +kernel

private def box27686_18_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram163_left.bind (run row27686Orientation.signs 24 0x8493809198408493809198408471914084a787938493907380919831974080a39173a0414031974087a3a37143717031))).map Grid.toRows)
private def box27686_18_gram164_run0 : Option (Grid 12) := box27686_18_gram164_run0Rows.map Grid.ofRows
private theorem box27686_18_gram164_run0_eq : (box27686_18_gram163_left.bind (run row27686Orientation.signs 24 0x8493809198408493809198408471914084a787938493907380919831974080a39173a0414031974087a3a37143717031)) = box27686_18_gram164_run0 := by decide +kernel

private theorem box27686_18_gram164_run : box27686_18_gram163_left.bind (run row27686Orientation.signs 24 0x8493809198408493809198408471914084a787938493907380919831974080a39173a0414031974087a3a37143717031) = box27686_18_gram164_run0 :=
  box27686_18_gram164_run0_eq

private def box27686_18_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram164_run0 0 0 1 7 (-126806222895173) false).map Grid.toRows)
private def box27686_18_gram164_left : Option (Grid 12) := box27686_18_gram164_leftRows.map Grid.ofRows
private theorem box27686_18_gram164_left_eq : splitChild? row27686Orientation.signs box27686_18_gram164_run0 0 0 1 7 (-126806222895173) false = box27686_18_gram164_left := by decide +kernel

private def box27686_18_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram164_run0 0 0 1 7 (-126806222895173) true).map Grid.toRows)
private def box27686_18_gram164_right : Option (Grid 12) := box27686_18_gram164_rightRows.map Grid.ofRows
private theorem box27686_18_gram164_right_eq : splitChild? row27686Orientation.signs box27686_18_gram164_run0 0 0 1 7 (-126806222895173) true = box27686_18_gram164_right := by decide +kernel

private def box27686_18_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram164_left.bind (run row27686Orientation.signs 26 0xa094a08480a38493a9839873a341a041403197a0a490a94098409740a09487a380a3a983a0839073a4718471a371437170319840))).map Grid.toRows)
private def box27686_18_gram165_run0 : Option (Grid 12) := box27686_18_gram165_run0Rows.map Grid.ofRows
private theorem box27686_18_gram165_run0_eq : (box27686_18_gram164_left.bind (run row27686Orientation.signs 26 0xa094a08480a38493a9839873a341a041403197a0a490a94098409740a09487a380a3a983a0839073a4718471a371437170319840)) = box27686_18_gram165_run0 := by decide +kernel

private theorem box27686_18_gram165_run : box27686_18_gram164_left.bind (run row27686Orientation.signs 26 0xa094a08480a38493a9839873a341a041403197a0a490a94098409740a09487a380a3a983a0839073a4718471a371437170319840) = box27686_18_gram165_run0 :=
  box27686_18_gram165_run0_eq

def box27686_18_gram165 : Tree 12 := .close 26 0xa094a08480a38493a9839873a341a041403197a0a490a94098409740a09487a380a3a983a0839073a4718471a371437170319840
private theorem box27686_18_gram165_checked : box27686_18_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram164_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram165_run (by decide +kernel)

private def box27686_18_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram164_right.bind (run row27686Orientation.signs 7 0x73a88793984097408471a3717031))).map Grid.toRows)
private def box27686_18_gram166_run0 : Option (Grid 12) := box27686_18_gram166_run0Rows.map Grid.ofRows
private theorem box27686_18_gram166_run0_eq : (box27686_18_gram164_right.bind (run row27686Orientation.signs 7 0x73a88793984097408471a3717031)) = box27686_18_gram166_run0 := by decide +kernel

private theorem box27686_18_gram166_run : box27686_18_gram164_right.bind (run row27686Orientation.signs 7 0x73a88793984097408471a3717031) = box27686_18_gram166_run0 :=
  box27686_18_gram166_run0_eq

def box27686_18_gram166 : Tree 12 := .close 7 0x73a88793984097408471a3717031
private theorem box27686_18_gram166_checked : box27686_18_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram164_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram166_run (by decide +kernel)

def box27686_18_gram164 : Tree 12 := .split 24 0x8493809198408493809198408471914084a787938493907380919831974080a39173a0414031974087a3a37143717031 1 7 (-126806222895173) box27686_18_gram165 box27686_18_gram166
private theorem box27686_18_gram164_checked : box27686_18_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram163_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram164_run box27686_18_gram164_left_eq box27686_18_gram164_right_eq box27686_18_gram165_checked box27686_18_gram166_checked

private def box27686_18_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram163_right.bind (run row27686Orientation.signs 3 0x917397407031))).map Grid.toRows)
private def box27686_18_gram167_run0 : Option (Grid 12) := box27686_18_gram167_run0Rows.map Grid.ofRows
private theorem box27686_18_gram167_run0_eq : (box27686_18_gram163_right.bind (run row27686Orientation.signs 3 0x917397407031)) = box27686_18_gram167_run0 := by decide +kernel

private theorem box27686_18_gram167_run : box27686_18_gram163_right.bind (run row27686Orientation.signs 3 0x917397407031) = box27686_18_gram167_run0 :=
  box27686_18_gram167_run0_eq

private def box27686_18_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram167_run0 0 0 1 7 (-126806222895173) false).map Grid.toRows)
private def box27686_18_gram167_left : Option (Grid 12) := box27686_18_gram167_leftRows.map Grid.ofRows
private theorem box27686_18_gram167_left_eq : splitChild? row27686Orientation.signs box27686_18_gram167_run0 0 0 1 7 (-126806222895173) false = box27686_18_gram167_left := by decide +kernel

private def box27686_18_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram167_run0 0 0 1 7 (-126806222895173) true).map Grid.toRows)
private def box27686_18_gram167_right : Option (Grid 12) := box27686_18_gram167_rightRows.map Grid.ofRows
private theorem box27686_18_gram167_right_eq : splitChild? row27686Orientation.signs box27686_18_gram167_run0 0 0 1 7 (-126806222895173) true = box27686_18_gram167_right := by decide +kernel

private def box27686_18_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram167_left.bind (run row27686Orientation.signs 21 0x30a880a7a397a097a38790a4a09497a38793a98380739871a041a940974087a3a0739073a471a3717031))).map Grid.toRows)
private def box27686_18_gram168_run0 : Option (Grid 12) := box27686_18_gram168_run0Rows.map Grid.ofRows
private theorem box27686_18_gram168_run0_eq : (box27686_18_gram167_left.bind (run row27686Orientation.signs 21 0x30a880a7a397a097a38790a4a09497a38793a98380739871a041a940974087a3a0739073a471a3717031)) = box27686_18_gram168_run0 := by decide +kernel

private theorem box27686_18_gram168_run : box27686_18_gram167_left.bind (run row27686Orientation.signs 21 0x30a880a7a397a097a38790a4a09497a38793a98380739871a041a940974087a3a0739073a471a3717031) = box27686_18_gram168_run0 :=
  box27686_18_gram168_run0_eq

def box27686_18_gram168 : Tree 12 := .close 21 0x30a880a7a397a097a38790a4a09497a38793a98380739871a041a940974087a3a0739073a471a3717031
private theorem box27686_18_gram168_checked : box27686_18_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram167_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram168_run (by decide +kernel)

private def box27686_18_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram167_right.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031))).map Grid.toRows)
private def box27686_18_gram169_run0 : Option (Grid 12) := box27686_18_gram169_run0Rows.map Grid.ofRows
private theorem box27686_18_gram169_run0_eq : (box27686_18_gram167_right.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031)) = box27686_18_gram169_run0 := by decide +kernel

private theorem box27686_18_gram169_run : box27686_18_gram167_right.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031) = box27686_18_gram169_run0 :=
  box27686_18_gram169_run0_eq

def box27686_18_gram169 : Tree 12 := .close 7 0x73a887939871974087a3a3717031
private theorem box27686_18_gram169_checked : box27686_18_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram167_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram169_run (by decide +kernel)

def box27686_18_gram167 : Tree 12 := .split 3 0x917397407031 1 7 (-126806222895173) box27686_18_gram168 box27686_18_gram169
private theorem box27686_18_gram167_checked : box27686_18_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram163_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram167_run box27686_18_gram167_left_eq box27686_18_gram167_right_eq box27686_18_gram168_checked box27686_18_gram169_checked

def box27686_18_gram163 : Tree 12 := .split 1 0xa471 3 7 (-18970789882913) box27686_18_gram164 box27686_18_gram167
private theorem box27686_18_gram163_checked : box27686_18_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram162_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram163_run box27686_18_gram163_left_eq box27686_18_gram163_right_eq box27686_18_gram164_checked box27686_18_gram167_checked

private def box27686_18_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram162_right.bind (run row27686Orientation.signs 5 0xa051a341504154a1a471))).map Grid.toRows)
private def box27686_18_gram170_run0 : Option (Grid 12) := box27686_18_gram170_run0Rows.map Grid.ofRows
private theorem box27686_18_gram170_run0_eq : (box27686_18_gram162_right.bind (run row27686Orientation.signs 5 0xa051a341504154a1a471)) = box27686_18_gram170_run0 := by decide +kernel

private theorem box27686_18_gram170_run : box27686_18_gram162_right.bind (run row27686Orientation.signs 5 0xa051a341504154a1a471) = box27686_18_gram170_run0 :=
  box27686_18_gram170_run0_eq

private def box27686_18_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram170_run0 0 0 3 7 (-18970789882913) false).map Grid.toRows)
private def box27686_18_gram170_left : Option (Grid 12) := box27686_18_gram170_leftRows.map Grid.ofRows
private theorem box27686_18_gram170_left_eq : splitChild? row27686Orientation.signs box27686_18_gram170_run0 0 0 3 7 (-18970789882913) false = box27686_18_gram170_left := by decide +kernel

private def box27686_18_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram170_run0 0 0 3 7 (-18970789882913) true).map Grid.toRows)
private def box27686_18_gram170_right : Option (Grid 12) := box27686_18_gram170_rightRows.map Grid.ofRows
private theorem box27686_18_gram170_right_eq : splitChild? row27686Orientation.signs box27686_18_gram170_run0 0 0 3 7 (-18970789882913) true = box27686_18_gram170_right := by decide +kernel

private def box27686_18_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram170_left.bind (run row27686Orientation.signs 6 0x84a787939871974087a37031))).map Grid.toRows)
private def box27686_18_gram171_run0 : Option (Grid 12) := box27686_18_gram171_run0Rows.map Grid.ofRows
private theorem box27686_18_gram171_run0_eq : (box27686_18_gram170_left.bind (run row27686Orientation.signs 6 0x84a787939871974087a37031)) = box27686_18_gram171_run0 := by decide +kernel

private theorem box27686_18_gram171_run : box27686_18_gram170_left.bind (run row27686Orientation.signs 6 0x84a787939871974087a37031) = box27686_18_gram171_run0 :=
  box27686_18_gram171_run0_eq

private def box27686_18_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram171_run0 0 0 1 7 (-126806222895173) false).map Grid.toRows)
private def box27686_18_gram171_left : Option (Grid 12) := box27686_18_gram171_leftRows.map Grid.ofRows
private theorem box27686_18_gram171_left_eq : splitChild? row27686Orientation.signs box27686_18_gram171_run0 0 0 1 7 (-126806222895173) false = box27686_18_gram171_left := by decide +kernel

private def box27686_18_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram171_run0 0 0 1 7 (-126806222895173) true).map Grid.toRows)
private def box27686_18_gram171_right : Option (Grid 12) := box27686_18_gram171_rightRows.map Grid.ofRows
private theorem box27686_18_gram171_right_eq : splitChild? row27686Orientation.signs box27686_18_gram171_run0 0 0 1 7 (-126806222895173) true = box27686_18_gram171_right := by decide +kernel

private def box27686_18_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram171_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8ba81a940b1988793b19398735273917390739740b3989873a04140313270984087a38493807375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_18_gram172_run0 : Option (Grid 12) := box27686_18_gram172_run0Rows.map Grid.ofRows
private theorem box27686_18_gram172_run0_eq : (box27686_18_gram171_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8ba81a940b1988793b19398735273917390739740b3989873a04140313270984087a38493807375a1a4718471a37143717031)) = box27686_18_gram172_run0 := by decide +kernel

private def box27686_18_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram172_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_18_gram172_run32 : Option (Grid 12) := box27686_18_gram172_run32Rows.map Grid.ofRows
private theorem box27686_18_gram172_run32_eq : (box27686_18_gram172_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_18_gram172_run32 := by decide +kernel

private theorem box27686_18_gram172_run : box27686_18_gram171_left.bind (run row27686Orientation.signs 33 0x52b6b265b573b273b753b3a9a9b8b7a8ba81a940b1988793b19398735273917390739740b3989873a04140313270984087a38493807375a1a4718471a37143717031) = box27686_18_gram172_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b273b753b3a9a9b8b7a8ba81a940b1988793b19398735273917390739740b3989873a04140313270984087a38493807375a1a4718471a37143717031 box27686_18_gram172_run0_eq (box27686_18_gram172_run32_eq)

def box27686_18_gram172 : Tree 12 := .close 33 0x52b6b265b573b273b753b3a9a9b8b7a8ba81a940b1988793b19398735273917390739740b3989873a04140313270984087a38493807375a1a4718471a37143717031
private theorem box27686_18_gram172_checked : box27686_18_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram171_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram172_run (by decide +kernel)

private def box27686_18_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram171_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a973987352739173817353719740b39875a38793987340313270a9409840974087a380a38493a073807375a18471a37143717031))).map Grid.toRows)
private def box27686_18_gram173_run0 : Option (Grid 12) := box27686_18_gram173_run0Rows.map Grid.ofRows
private theorem box27686_18_gram173_run0_eq : (box27686_18_gram171_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a973987352739173817353719740b39875a38793987340313270a9409840974087a380a38493a073807375a18471a37143717031)) = box27686_18_gram173_run0 := by decide +kernel

private def box27686_18_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram173_run0.bind (run row27686Orientation.signs 6 0x52b6b265b573b273b781b3a9))).map Grid.toRows)
private def box27686_18_gram173_run32 : Option (Grid 12) := box27686_18_gram173_run32Rows.map Grid.ofRows
private theorem box27686_18_gram173_run32_eq : (box27686_18_gram173_run0.bind (run row27686Orientation.signs 6 0x52b6b265b573b273b781b3a9)) = box27686_18_gram173_run32 := by decide +kernel

private theorem box27686_18_gram173_run : box27686_18_gram171_right.bind (run row27686Orientation.signs 38 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a973987352739173817353719740b39875a38793987340313270a9409840974087a380a38493a073807375a18471a37143717031) = box27686_18_gram173_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a973987352739173817353719740b39875a38793987340313270a9409840974087a380a38493a073807375a18471a37143717031 box27686_18_gram173_run0_eq (box27686_18_gram173_run32_eq)

def box27686_18_gram173 : Tree 12 := .close 38 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a973987352739173817353719740b39875a38793987340313270a9409840974087a380a38493a073807375a18471a37143717031
private theorem box27686_18_gram173_checked : box27686_18_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram171_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram173_run (by decide +kernel)

def box27686_18_gram171 : Tree 12 := .split 6 0x84a787939871974087a37031 1 7 (-126806222895173) box27686_18_gram172 box27686_18_gram173
private theorem box27686_18_gram171_checked : box27686_18_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram170_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram171_run box27686_18_gram171_left_eq box27686_18_gram171_right_eq box27686_18_gram172_checked box27686_18_gram173_checked

private def box27686_18_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram170_right.bind (run row27686Orientation.signs 9 0x809184a78793917398719740914087a37031))).map Grid.toRows)
private def box27686_18_gram174_run0 : Option (Grid 12) := box27686_18_gram174_run0Rows.map Grid.ofRows
private theorem box27686_18_gram174_run0_eq : (box27686_18_gram170_right.bind (run row27686Orientation.signs 9 0x809184a78793917398719740914087a37031)) = box27686_18_gram174_run0 := by decide +kernel

private theorem box27686_18_gram174_run : box27686_18_gram170_right.bind (run row27686Orientation.signs 9 0x809184a78793917398719740914087a37031) = box27686_18_gram174_run0 :=
  box27686_18_gram174_run0_eq

private def box27686_18_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram174_run0 0 0 1 7 (-126806222895173) false).map Grid.toRows)
private def box27686_18_gram174_left : Option (Grid 12) := box27686_18_gram174_leftRows.map Grid.ofRows
private theorem box27686_18_gram174_left_eq : splitChild? row27686Orientation.signs box27686_18_gram174_run0 0 0 1 7 (-126806222895173) false = box27686_18_gram174_left := by decide +kernel

private def box27686_18_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram174_run0 0 0 1 7 (-126806222895173) true).map Grid.toRows)
private def box27686_18_gram174_right : Option (Grid 12) := box27686_18_gram174_rightRows.map Grid.ofRows
private theorem box27686_18_gram174_right_eq : splitChild? row27686Orientation.signs box27686_18_gram174_run0 0 0 1 7 (-126806222895173) true = box27686_18_gram174_right := by decide +kernel

private def box27686_18_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram174_left.bind (run row27686Orientation.signs 32 0xb791b781b731873181b991b8b397b197b1a5917497a3b783ba73b573a341a490b3a9a9b8b7a8ba81b781a940b198b19398739173817390739740b39887939873a04140319840974087a384939073807375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_18_gram175_run0 : Option (Grid 12) := box27686_18_gram175_run0Rows.map Grid.ofRows
private theorem box27686_18_gram175_run0_eq : (box27686_18_gram174_left.bind (run row27686Orientation.signs 32 0xb791b781b731873181b991b8b397b197b1a5917497a3b783ba73b573a341a490b3a9a9b8b7a8ba81b781a940b198b19398739173817390739740b39887939873a04140319840974087a384939073807375a1a4718471a37143717031)) = box27686_18_gram175_run0 := by decide +kernel

private def box27686_18_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram175_run0.bind (run row27686Orientation.signs 14 0xb791b781b731873181b991b8b397b197b1a5917497a3b783ba73b573))).map Grid.toRows)
private def box27686_18_gram175_run32 : Option (Grid 12) := box27686_18_gram175_run32Rows.map Grid.ofRows
private theorem box27686_18_gram175_run32_eq : (box27686_18_gram175_run0.bind (run row27686Orientation.signs 14 0xb791b781b731873181b991b8b397b197b1a5917497a3b783ba73b573)) = box27686_18_gram175_run32 := by decide +kernel

private theorem box27686_18_gram175_run : box27686_18_gram174_left.bind (run row27686Orientation.signs 46 0xb791b781b731873181b991b8b397b197b1a5917497a3b783ba73b573a341a490b3a9a9b8b7a8ba81b781a940b198b19398739173817390739740b39887939873a04140319840974087a384939073807375a1a4718471a37143717031) = box27686_18_gram175_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb791b781b731873181b991b8b397b197b1a5917497a3b783ba73b573a341a490b3a9a9b8b7a8ba81b781a940b198b19398739173817390739740b39887939873a04140319840974087a384939073807375a1a4718471a37143717031 box27686_18_gram175_run0_eq (box27686_18_gram175_run32_eq)

def box27686_18_gram175 : Tree 12 := .close 46 0xb791b781b731873181b991b8b397b197b1a5917497a3b783ba73b573a341a490b3a9a9b8b7a8ba81b781a940b198b19398739173817390739740b39887939873a04140319840974087a384939073807375a1a4718471a37143717031
private theorem box27686_18_gram175_checked : box27686_18_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram174_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram175_run (by decide +kernel)

private def box27686_18_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram174_right.bind (run row27686Orientation.signs 32 0x43b9b475b375b793b5735372b352b732753252b6b265b573b273b732b7a8b39752b6b375b26597a3b573ba81b781a9b8b7a8b1988173ba81b398b1988793b19398735273917381735471a9409740b39875a3879398735371403132709840974087a384939073807375a18471a37143717031))).map Grid.toRows)
private def box27686_18_gram176_run0 : Option (Grid 12) := box27686_18_gram176_run0Rows.map Grid.ofRows
private theorem box27686_18_gram176_run0_eq : (box27686_18_gram174_right.bind (run row27686Orientation.signs 32 0x43b9b475b375b793b5735372b352b732753252b6b265b573b273b732b7a8b39752b6b375b26597a3b573ba81b781a9b8b7a8b1988173ba81b398b1988793b19398735273917381735471a9409740b39875a3879398735371403132709840974087a384939073807375a18471a37143717031)) = box27686_18_gram176_run0 := by decide +kernel

private def box27686_18_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram176_run0.bind (run row27686Orientation.signs 25 0x43b9b475b375b793b5735372b352b732753252b6b265b573b273b732b7a8b39752b6b375b26597a3b573ba81b781a9b8b7a8))).map Grid.toRows)
private def box27686_18_gram176_run32 : Option (Grid 12) := box27686_18_gram176_run32Rows.map Grid.ofRows
private theorem box27686_18_gram176_run32_eq : (box27686_18_gram176_run0.bind (run row27686Orientation.signs 25 0x43b9b475b375b793b5735372b352b732753252b6b265b573b273b732b7a8b39752b6b375b26597a3b573ba81b781a9b8b7a8)) = box27686_18_gram176_run32 := by decide +kernel

private theorem box27686_18_gram176_run : box27686_18_gram174_right.bind (run row27686Orientation.signs 57 0x43b9b475b375b793b5735372b352b732753252b6b265b573b273b732b7a8b39752b6b375b26597a3b573ba81b781a9b8b7a8b1988173ba81b398b1988793b19398735273917381735471a9409740b39875a3879398735371403132709840974087a384939073807375a18471a37143717031) = box27686_18_gram176_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x43b9b475b375b793b5735372b352b732753252b6b265b573b273b732b7a8b39752b6b375b26597a3b573ba81b781a9b8b7a8b1988173ba81b398b1988793b19398735273917381735471a9409740b39875a3879398735371403132709840974087a384939073807375a18471a37143717031 box27686_18_gram176_run0_eq (box27686_18_gram176_run32_eq)

def box27686_18_gram176 : Tree 12 := .close 57 0x43b9b475b375b793b5735372b352b732753252b6b265b573b273b732b7a8b39752b6b375b26597a3b573ba81b781a9b8b7a8b1988173ba81b398b1988793b19398735273917381735471a9409740b39875a3879398735371403132709840974087a384939073807375a18471a37143717031
private theorem box27686_18_gram176_checked : box27686_18_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram174_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram176_run (by decide +kernel)

def box27686_18_gram174 : Tree 12 := .split 9 0x809184a78793917398719740914087a37031 1 7 (-126806222895173) box27686_18_gram175 box27686_18_gram176
private theorem box27686_18_gram174_checked : box27686_18_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram170_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram174_run box27686_18_gram174_left_eq box27686_18_gram174_right_eq box27686_18_gram175_checked box27686_18_gram176_checked

def box27686_18_gram170 : Tree 12 := .split 5 0xa051a341504154a1a471 3 7 (-18970789882913) box27686_18_gram171 box27686_18_gram174
private theorem box27686_18_gram170_checked : box27686_18_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram162_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram170_run box27686_18_gram170_left_eq box27686_18_gram170_right_eq box27686_18_gram171_checked box27686_18_gram174_checked

def box27686_18_gram162 : Tree 12 := .split 5 0xa9314031914343719741 1 10 (138304980232201) box27686_18_gram163 box27686_18_gram170
private theorem box27686_18_gram162_checked : box27686_18_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram144_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram162_run box27686_18_gram162_left_eq box27686_18_gram162_right_eq box27686_18_gram163_checked box27686_18_gram170_checked

def box27686_18_gram144 : Tree 12 := .split 1 0x4375 1 7 (-138304980232202) box27686_18_gram145 box27686_18_gram162
theorem box27686_18_gram144_checked : box27686_18_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram143_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram144_run box27686_18_gram144_left_eq box27686_18_gram144_right_eq box27686_18_gram145_checked box27686_18_gram162_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
