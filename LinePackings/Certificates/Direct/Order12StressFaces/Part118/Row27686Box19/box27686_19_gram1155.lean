module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1154_left.bind (run row27686Orientation.signs 9 0x43714351a94195415073a471547197317031))).map Grid.toRows)
private def box27686_19_gram1155_run0 : Option (Grid 12) := box27686_19_gram1155_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1155_run0_eq : (box27686_19_gram1154_left.bind (run row27686Orientation.signs 9 0x43714351a94195415073a471547197317031)) = box27686_19_gram1155_run0 := by decide +kernel

private theorem box27686_19_gram1155_run : box27686_19_gram1154_left.bind (run row27686Orientation.signs 9 0x43714351a94195415073a471547197317031) = box27686_19_gram1155_run0 :=
  box27686_19_gram1155_run0_eq

private def box27686_19_gram1155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1155_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
private def box27686_19_gram1155_left : Option (Grid 12) := box27686_19_gram1155_leftRows.map Grid.ofRows
private theorem box27686_19_gram1155_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1155_run0 0 0 1 10 (138624396537688) false = box27686_19_gram1155_left := by decide +kernel

private def box27686_19_gram1155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1155_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
private def box27686_19_gram1155_right : Option (Grid 12) := box27686_19_gram1155_rightRows.map Grid.ofRows
private theorem box27686_19_gram1155_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1155_run0 0 0 1 10 (138624396537688) true = box27686_19_gram1155_right := by decide +kernel

private def box27686_19_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1155_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a051))).map Grid.toRows)
private def box27686_19_gram1156_run0 : Option (Grid 12) := box27686_19_gram1156_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1156_run0_eq : (box27686_19_gram1155_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a051)) = box27686_19_gram1156_run0 := by decide +kernel

private theorem box27686_19_gram1156_run : box27686_19_gram1155_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a051) = box27686_19_gram1156_run0 :=
  box27686_19_gram1156_run0_eq

private def box27686_19_gram1156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1156_run0 0 0 3 7 (52854312531021) false).map Grid.toRows)
private def box27686_19_gram1156_left : Option (Grid 12) := box27686_19_gram1156_leftRows.map Grid.ofRows
private theorem box27686_19_gram1156_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1156_run0 0 0 3 7 (52854312531021) false = box27686_19_gram1156_left := by decide +kernel

private def box27686_19_gram1156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1156_run0 0 0 3 7 (52854312531021) true).map Grid.toRows)
private def box27686_19_gram1156_right : Option (Grid 12) := box27686_19_gram1156_rightRows.map Grid.ofRows
private theorem box27686_19_gram1156_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1156_run0 0 0 3 7 (52854312531021) true = box27686_19_gram1156_right := by decide +kernel

private def box27686_19_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1156_left.bind (run row27686Orientation.signs 5 0x857387a3a34140314371))).map Grid.toRows)
private def box27686_19_gram1157_run0 : Option (Grid 12) := box27686_19_gram1157_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1157_run0_eq : (box27686_19_gram1156_left.bind (run row27686Orientation.signs 5 0x857387a3a34140314371)) = box27686_19_gram1157_run0 := by decide +kernel

private theorem box27686_19_gram1157_run : box27686_19_gram1156_left.bind (run row27686Orientation.signs 5 0x857387a3a34140314371) = box27686_19_gram1157_run0 :=
  box27686_19_gram1157_run0_eq

private def box27686_19_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1157_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram1157_left : Option (Grid 12) := box27686_19_gram1157_leftRows.map Grid.ofRows
private theorem box27686_19_gram1157_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1157_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram1157_left := by decide +kernel

private def box27686_19_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1157_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram1157_right : Option (Grid 12) := box27686_19_gram1157_rightRows.map Grid.ofRows
private theorem box27686_19_gram1157_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1157_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram1157_right := by decide +kernel

private def box27686_19_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1157_left.bind (run row27686Orientation.signs 21 0xa094a9839073a34198a0a94097409810a983a0738073985395439143a4715471a3715371437175317031))).map Grid.toRows)
private def box27686_19_gram1158_run0 : Option (Grid 12) := box27686_19_gram1158_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1158_run0_eq : (box27686_19_gram1157_left.bind (run row27686Orientation.signs 21 0xa094a9839073a34198a0a94097409810a983a0738073985395439143a4715471a3715371437175317031)) = box27686_19_gram1158_run0 := by decide +kernel

private theorem box27686_19_gram1158_run : box27686_19_gram1157_left.bind (run row27686Orientation.signs 21 0xa094a9839073a34198a0a94097409810a983a0738073985395439143a4715471a3715371437175317031) = box27686_19_gram1158_run0 :=
  box27686_19_gram1158_run0_eq

def box27686_19_gram1158 : Tree 12 := .close 21 0xa094a9839073a34198a0a94097409810a983a0738073985395439143a4715471a3715371437175317031
private theorem box27686_19_gram1158_checked : box27686_19_gram1158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1157_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1158_run (by decide +kernel)

private def box27686_19_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1157_right.bind (run row27686Orientation.signs 16 0x93a8a9839873a9409840974084a787a38493a0738073a3414031a47143717031))).map Grid.toRows)
private def box27686_19_gram1159_run0 : Option (Grid 12) := box27686_19_gram1159_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1159_run0_eq : (box27686_19_gram1157_right.bind (run row27686Orientation.signs 16 0x93a8a9839873a9409840974084a787a38493a0738073a3414031a47143717031)) = box27686_19_gram1159_run0 := by decide +kernel

private theorem box27686_19_gram1159_run : box27686_19_gram1157_right.bind (run row27686Orientation.signs 16 0x93a8a9839873a9409840974084a787a38493a0738073a3414031a47143717031) = box27686_19_gram1159_run0 :=
  box27686_19_gram1159_run0_eq

def box27686_19_gram1159 : Tree 12 := .close 16 0x93a8a9839873a9409840974084a787a38493a0738073a3414031a47143717031
private theorem box27686_19_gram1159_checked : box27686_19_gram1159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1157_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1159_run (by decide +kernel)

def box27686_19_gram1157 : Tree 12 := .split 5 0x857387a3a34140314371 1 7 (-104195473702613) box27686_19_gram1158 box27686_19_gram1159
private theorem box27686_19_gram1157_checked : box27686_19_gram1157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1156_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1157_run box27686_19_gram1157_left_eq box27686_19_gram1157_right_eq box27686_19_gram1158_checked box27686_19_gram1159_checked

private def box27686_19_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1156_right.bind (run row27686Orientation.signs 3 0x403187a34371))).map Grid.toRows)
private def box27686_19_gram1160_run0 : Option (Grid 12) := box27686_19_gram1160_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1160_run0_eq : (box27686_19_gram1156_right.bind (run row27686Orientation.signs 3 0x403187a34371)) = box27686_19_gram1160_run0 := by decide +kernel

private theorem box27686_19_gram1160_run : box27686_19_gram1156_right.bind (run row27686Orientation.signs 3 0x403187a34371) = box27686_19_gram1160_run0 :=
  box27686_19_gram1160_run0_eq

private def box27686_19_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1160_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram1160_left : Option (Grid 12) := box27686_19_gram1160_leftRows.map Grid.ofRows
private theorem box27686_19_gram1160_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1160_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram1160_left := by decide +kernel

private def box27686_19_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1160_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram1160_right : Option (Grid 12) := box27686_19_gram1160_rightRows.map Grid.ofRows
private theorem box27686_19_gram1160_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1160_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram1160_right := by decide +kernel

private def box27686_19_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1160_left.bind (run row27686Orientation.signs 25 0xa094a983907370519841a34184a0974084a7a37587a384939173a073807398539543a4715471a37153714371873175317031))).map Grid.toRows)
private def box27686_19_gram1161_run0 : Option (Grid 12) := box27686_19_gram1161_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1161_run0_eq : (box27686_19_gram1160_left.bind (run row27686Orientation.signs 25 0xa094a983907370519841a34184a0974084a7a37587a384939173a073807398539543a4715471a37153714371873175317031)) = box27686_19_gram1161_run0 := by decide +kernel

private theorem box27686_19_gram1161_run : box27686_19_gram1160_left.bind (run row27686Orientation.signs 25 0xa094a983907370519841a34184a0974084a7a37587a384939173a073807398539543a4715471a37153714371873175317031) = box27686_19_gram1161_run0 :=
  box27686_19_gram1161_run0_eq

def box27686_19_gram1161 : Tree 12 := .close 25 0xa094a983907370519841a34184a0974084a7a37587a384939173a073807398539543a4715471a37153714371873175317031
private theorem box27686_19_gram1161_checked : box27686_19_gram1161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1160_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1161_run (by decide +kernel)

private def box27686_19_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1160_right.bind (run row27686Orientation.signs 28 0x93a8a39898a3a983a341a490a940a0848493a98398739073807398a09840974084a787a380a38493a983a073a3414031a940a47143717031))).map Grid.toRows)
private def box27686_19_gram1162_run0 : Option (Grid 12) := box27686_19_gram1162_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1162_run0_eq : (box27686_19_gram1160_right.bind (run row27686Orientation.signs 28 0x93a8a39898a3a983a341a490a940a0848493a98398739073807398a09840974084a787a380a38493a983a073a3414031a940a47143717031)) = box27686_19_gram1162_run0 := by decide +kernel

private theorem box27686_19_gram1162_run : box27686_19_gram1160_right.bind (run row27686Orientation.signs 28 0x93a8a39898a3a983a341a490a940a0848493a98398739073807398a09840974084a787a380a38493a983a073a3414031a940a47143717031) = box27686_19_gram1162_run0 :=
  box27686_19_gram1162_run0_eq

def box27686_19_gram1162 : Tree 12 := .close 28 0x93a8a39898a3a983a341a490a940a0848493a98398739073807398a09840974084a787a380a38493a983a073a3414031a940a47143717031
private theorem box27686_19_gram1162_checked : box27686_19_gram1162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1160_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1162_run (by decide +kernel)

def box27686_19_gram1160 : Tree 12 := .split 3 0x403187a34371 1 7 (-104195473702613) box27686_19_gram1161 box27686_19_gram1162
private theorem box27686_19_gram1160_checked : box27686_19_gram1160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1156_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1160_run box27686_19_gram1160_left_eq box27686_19_gram1160_right_eq box27686_19_gram1161_checked box27686_19_gram1162_checked

def box27686_19_gram1156 : Tree 12 := .split 4 0xa34175a1a471a051 3 7 (52854312531021) box27686_19_gram1157 box27686_19_gram1160
private theorem box27686_19_gram1156_checked : box27686_19_gram1156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1155_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1156_run box27686_19_gram1156_left_eq box27686_19_gram1156_right_eq box27686_19_gram1157_checked box27686_19_gram1160_checked

private def box27686_19_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1155_right.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_19_gram1163_run0 : Option (Grid 12) := box27686_19_gram1163_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1163_run0_eq : (box27686_19_gram1155_right.bind (run row27686Orientation.signs 1 0xa051)) = box27686_19_gram1163_run0 := by decide +kernel

private theorem box27686_19_gram1163_run : box27686_19_gram1155_right.bind (run row27686Orientation.signs 1 0xa051) = box27686_19_gram1163_run0 :=
  box27686_19_gram1163_run0_eq

private def box27686_19_gram1163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1163_run0 0 0 3 7 (52854312531021) false).map Grid.toRows)
private def box27686_19_gram1163_left : Option (Grid 12) := box27686_19_gram1163_leftRows.map Grid.ofRows
private theorem box27686_19_gram1163_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1163_run0 0 0 3 7 (52854312531021) false = box27686_19_gram1163_left := by decide +kernel

private def box27686_19_gram1163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1163_run0 0 0 3 7 (52854312531021) true).map Grid.toRows)
private def box27686_19_gram1163_right : Option (Grid 12) := box27686_19_gram1163_rightRows.map Grid.ofRows
private theorem box27686_19_gram1163_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1163_run0 0 0 3 7 (52854312531021) true = box27686_19_gram1163_right := by decide +kernel

private def box27686_19_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1163_left.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_19_gram1164_run0 : Option (Grid 12) := box27686_19_gram1164_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1164_run0_eq : (box27686_19_gram1163_left.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_19_gram1164_run0 := by decide +kernel

private theorem box27686_19_gram1164_run : box27686_19_gram1163_left.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_19_gram1164_run0 :=
  box27686_19_gram1164_run0_eq

private def box27686_19_gram1164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1164_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram1164_left : Option (Grid 12) := box27686_19_gram1164_leftRows.map Grid.ofRows
private theorem box27686_19_gram1164_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1164_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram1164_left := by decide +kernel

private def box27686_19_gram1164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1164_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram1164_right : Option (Grid 12) := box27686_19_gram1164_rightRows.map Grid.ofRows
private theorem box27686_19_gram1164_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1164_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram1164_right := by decide +kernel

private def box27686_19_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1164_left.bind (run row27686Orientation.signs 31 0x93a8a37598a375a3a98398735371a9409840974084a7a37587a375a390a3a9835371a3414031a940984084a7a3758493a073807375a1a471437175317031))).map Grid.toRows)
private def box27686_19_gram1165_run0 : Option (Grid 12) := box27686_19_gram1165_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1165_run0_eq : (box27686_19_gram1164_left.bind (run row27686Orientation.signs 31 0x93a8a37598a375a3a98398735371a9409840974084a7a37587a375a390a3a9835371a3414031a940984084a7a3758493a073807375a1a471437175317031)) = box27686_19_gram1165_run0 := by decide +kernel

private theorem box27686_19_gram1165_run : box27686_19_gram1164_left.bind (run row27686Orientation.signs 31 0x93a8a37598a375a3a98398735371a9409840974084a7a37587a375a390a3a9835371a3414031a940984084a7a3758493a073807375a1a471437175317031) = box27686_19_gram1165_run0 :=
  box27686_19_gram1165_run0_eq

def box27686_19_gram1165 : Tree 12 := .close 31 0x93a8a37598a375a3a98398735371a9409840974084a7a37587a375a390a3a9835371a3414031a940984084a7a3758493a073807375a1a471437175317031
private theorem box27686_19_gram1165_checked : box27686_19_gram1165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1164_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1165_run (by decide +kernel)

private def box27686_19_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1164_right.bind (run row27686Orientation.signs 14 0x984084a787a38493a34140313270984084a784938073a47143717031))).map Grid.toRows)
private def box27686_19_gram1166_run0 : Option (Grid 12) := box27686_19_gram1166_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1166_run0_eq : (box27686_19_gram1164_right.bind (run row27686Orientation.signs 14 0x984084a787a38493a34140313270984084a784938073a47143717031)) = box27686_19_gram1166_run0 := by decide +kernel

private theorem box27686_19_gram1166_run : box27686_19_gram1164_right.bind (run row27686Orientation.signs 14 0x984084a787a38493a34140313270984084a784938073a47143717031) = box27686_19_gram1166_run0 :=
  box27686_19_gram1166_run0_eq

private def box27686_19_gram1166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1166_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1166_left : Option (Grid 12) := box27686_19_gram1166_leftRows.map Grid.ofRows
private theorem box27686_19_gram1166_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1166_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1166_left := by decide +kernel

private def box27686_19_gram1166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1166_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1166_right : Option (Grid 12) := box27686_19_gram1166_rightRows.map Grid.ofRows
private theorem box27686_19_gram1166_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1166_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1166_right := by decide +kernel

private def box27686_19_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1166_left.bind (run row27686Orientation.signs 12 0x93a898a3a9839873a341a940974087a3a073a471a051a341))).map Grid.toRows)
private def box27686_19_gram1167_run0 : Option (Grid 12) := box27686_19_gram1167_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1167_run0_eq : (box27686_19_gram1166_left.bind (run row27686Orientation.signs 12 0x93a898a3a9839873a341a940974087a3a073a471a051a341)) = box27686_19_gram1167_run0 := by decide +kernel

private theorem box27686_19_gram1167_run : box27686_19_gram1166_left.bind (run row27686Orientation.signs 12 0x93a898a3a9839873a341a940974087a3a073a471a051a341) = box27686_19_gram1167_run0 :=
  box27686_19_gram1167_run0_eq

def box27686_19_gram1167 : Tree 12 := .close 12 0x93a898a3a9839873a341a940974087a3a073a471a051a341
private theorem box27686_19_gram1167_checked : box27686_19_gram1167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1166_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1167_run (by decide +kernel)

private def box27686_19_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1166_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996a561a5819398739573a6219740914061a5a67575a390a38793a273827391732173a62132a0a983a2732173a07376a25371a34132a0a940974061a5a67587a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_19_gram1168_run0 : Option (Grid 12) := box27686_19_gram1168_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1168_run0_eq : (box27686_19_gram1166_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996a561a5819398739573a6219740914061a5a67575a390a38793a273827391732173a62132a0a983a2732173a07376a25371a34132a0a940974061a5a67587a3a273a07375a1a471a051a341)) = box27686_19_gram1168_run0 := by decide +kernel

private def box27686_19_gram1168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1168_run0.bind (run row27686Orientation.signs 11 0x98b696718621762186b996a561a5819398739573a621))).map Grid.toRows)
private def box27686_19_gram1168_run32 : Option (Grid 12) := box27686_19_gram1168_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1168_run32_eq : (box27686_19_gram1168_run0.bind (run row27686Orientation.signs 11 0x98b696718621762186b996a561a5819398739573a621)) = box27686_19_gram1168_run32 := by decide +kernel

private theorem box27686_19_gram1168_run : box27686_19_gram1166_right.bind (run row27686Orientation.signs 43 0x98b696718621762186b996a561a5819398739573a6219740914061a5a67575a390a38793a273827391732173a62132a0a983a2732173a07376a25371a34132a0a940974061a5a67587a3a273a07375a1a471a051a341) = box27686_19_gram1168_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b696718621762186b996a561a5819398739573a6219740914061a5a67575a390a38793a273827391732173a62132a0a983a2732173a07376a25371a34132a0a940974061a5a67587a3a273a07375a1a471a051a341 box27686_19_gram1168_run0_eq (box27686_19_gram1168_run32_eq)

def box27686_19_gram1168 : Tree 12 := .close 43 0x98b696718621762186b996a561a5819398739573a6219740914061a5a67575a390a38793a273827391732173a62132a0a983a2732173a07376a25371a34132a0a940974061a5a67587a3a273a07375a1a471a051a341
private theorem box27686_19_gram1168_checked : box27686_19_gram1168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1166_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1168_run (by decide +kernel)

def box27686_19_gram1166 : Tree 12 := .split 14 0x984084a787a38493a34140313270984084a784938073a47143717031 1 10 (150100704149380) box27686_19_gram1167 box27686_19_gram1168
private theorem box27686_19_gram1166_checked : box27686_19_gram1166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1164_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1166_run box27686_19_gram1166_left_eq box27686_19_gram1166_right_eq box27686_19_gram1167_checked box27686_19_gram1168_checked

def box27686_19_gram1164 : Tree 12 := .split 2 0x87a3a341 1 7 (-104195473702613) box27686_19_gram1165 box27686_19_gram1166
private theorem box27686_19_gram1164_checked : box27686_19_gram1164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1163_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1164_run box27686_19_gram1164_left_eq box27686_19_gram1164_right_eq box27686_19_gram1165_checked box27686_19_gram1166_checked

private def box27686_19_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1163_right.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_19_gram1169_run0 : Option (Grid 12) := box27686_19_gram1169_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1169_run0_eq : (box27686_19_gram1163_right.bind (run row27686Orientation.signs 1 0x7531)) = box27686_19_gram1169_run0 := by decide +kernel

private theorem box27686_19_gram1169_run : box27686_19_gram1163_right.bind (run row27686Orientation.signs 1 0x7531) = box27686_19_gram1169_run0 :=
  box27686_19_gram1169_run0_eq

private def box27686_19_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1169_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram1169_left : Option (Grid 12) := box27686_19_gram1169_leftRows.map Grid.ofRows
private theorem box27686_19_gram1169_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1169_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram1169_left := by decide +kernel

private def box27686_19_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1169_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram1169_right : Option (Grid 12) := box27686_19_gram1169_rightRows.map Grid.ofRows
private theorem box27686_19_gram1169_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1169_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram1169_right := by decide +kernel

private def box27686_19_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1169_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_19_gram1170_run0 : Option (Grid 12) := box27686_19_gram1170_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1170_run0_eq : (box27686_19_gram1169_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_19_gram1170_run0 := by decide +kernel

private theorem box27686_19_gram1170_run : box27686_19_gram1169_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_19_gram1170_run0 :=
  box27686_19_gram1170_run0_eq

def box27686_19_gram1170 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_19_gram1170_checked : box27686_19_gram1170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1169_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1170_run (by decide +kernel)

private def box27686_19_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1169_right.bind (run row27686Orientation.signs 4 0x54314031a4714371))).map Grid.toRows)
private def box27686_19_gram1171_run0 : Option (Grid 12) := box27686_19_gram1171_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1171_run0_eq : (box27686_19_gram1169_right.bind (run row27686Orientation.signs 4 0x54314031a4714371)) = box27686_19_gram1171_run0 := by decide +kernel

private theorem box27686_19_gram1171_run : box27686_19_gram1169_right.bind (run row27686Orientation.signs 4 0x54314031a4714371) = box27686_19_gram1171_run0 :=
  box27686_19_gram1171_run0_eq

private def box27686_19_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1171_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1171_left : Option (Grid 12) := box27686_19_gram1171_leftRows.map Grid.ofRows
private theorem box27686_19_gram1171_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1171_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1171_left := by decide +kernel

private def box27686_19_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1171_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1171_right : Option (Grid 12) := box27686_19_gram1171_rightRows.map Grid.ofRows
private theorem box27686_19_gram1171_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1171_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1171_right := by decide +kernel

private def box27686_19_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1171_left.bind (run row27686Orientation.signs 21 0x93a898a3a9839873a341a490a940974087a390a3a983a341a940984084a787a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_19_gram1172_run0 : Option (Grid 12) := box27686_19_gram1172_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1172_run0_eq : (box27686_19_gram1171_left.bind (run row27686Orientation.signs 21 0x93a898a3a9839873a341a490a940974087a390a3a983a341a940984084a787a380a3a073a471a051a341)) = box27686_19_gram1172_run0 := by decide +kernel

private theorem box27686_19_gram1172_run : box27686_19_gram1171_left.bind (run row27686Orientation.signs 21 0x93a898a3a9839873a341a490a940974087a390a3a983a341a940984084a787a380a3a073a471a051a341) = box27686_19_gram1172_run0 :=
  box27686_19_gram1172_run0_eq

def box27686_19_gram1172 : Tree 12 := .close 21 0x93a898a3a9839873a341a490a940974087a390a3a983a341a940984084a787a380a3a073a471a051a341
private theorem box27686_19_gram1172_checked : box27686_19_gram1172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1171_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1172_run (by decide +kernel)

private def box27686_19_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1171_right.bind (run row27686Orientation.signs 15 0x753171a5a17575a353717351a341753143a771a5a37575a1a471a451a341))).map Grid.toRows)
private def box27686_19_gram1173_run0 : Option (Grid 12) := box27686_19_gram1173_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1173_run0_eq : (box27686_19_gram1171_right.bind (run row27686Orientation.signs 15 0x753171a5a17575a353717351a341753143a771a5a37575a1a471a451a341)) = box27686_19_gram1173_run0 := by decide +kernel

private theorem box27686_19_gram1173_run : box27686_19_gram1171_right.bind (run row27686Orientation.signs 15 0x753171a5a17575a353717351a341753143a771a5a37575a1a471a451a341) = box27686_19_gram1173_run0 :=
  box27686_19_gram1173_run0_eq

def box27686_19_gram1173 : Tree 12 := .close 15 0x753171a5a17575a353717351a341753143a771a5a37575a1a471a451a341
private theorem box27686_19_gram1173_checked : box27686_19_gram1173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1171_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1173_run (by decide +kernel)

def box27686_19_gram1171 : Tree 12 := .split 4 0x54314031a4714371 1 10 (150100704149380) box27686_19_gram1172 box27686_19_gram1173
private theorem box27686_19_gram1171_checked : box27686_19_gram1171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1169_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1171_run box27686_19_gram1171_left_eq box27686_19_gram1171_right_eq box27686_19_gram1172_checked box27686_19_gram1173_checked

def box27686_19_gram1169 : Tree 12 := .split 1 0x7531 1 7 (-104195473702613) box27686_19_gram1170 box27686_19_gram1171
private theorem box27686_19_gram1169_checked : box27686_19_gram1169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1163_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1169_run box27686_19_gram1169_left_eq box27686_19_gram1169_right_eq box27686_19_gram1170_checked box27686_19_gram1171_checked

def box27686_19_gram1163 : Tree 12 := .split 1 0xa051 3 7 (52854312531021) box27686_19_gram1164 box27686_19_gram1169
private theorem box27686_19_gram1163_checked : box27686_19_gram1163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1155_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1163_run box27686_19_gram1163_left_eq box27686_19_gram1163_right_eq box27686_19_gram1164_checked box27686_19_gram1169_checked

def box27686_19_gram1155 : Tree 12 := .split 9 0x43714351a94195415073a471547197317031 1 10 (138624396537688) box27686_19_gram1156 box27686_19_gram1163
theorem box27686_19_gram1155_checked : box27686_19_gram1155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1154_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1155_run box27686_19_gram1155_left_eq box27686_19_gram1155_right_eq box27686_19_gram1156_checked box27686_19_gram1163_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
