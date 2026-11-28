module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1157_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_11_gram1158_run0 : Option (Grid 12) := box27686_11_gram1158_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1158_run0_eq : (box27686_11_gram1157_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_11_gram1158_run0 := by decide +kernel

private theorem box27686_11_gram1158_run : box27686_11_gram1157_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_11_gram1158_run0 :=
  box27686_11_gram1158_run0_eq

private def box27686_11_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1158_run0 0 0 1 7 (-36407312969656) false).map Grid.toRows)
private def box27686_11_gram1158_left : Option (Grid 12) := box27686_11_gram1158_leftRows.map Grid.ofRows
private theorem box27686_11_gram1158_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1158_run0 0 0 1 7 (-36407312969656) false = box27686_11_gram1158_left := by decide +kernel

private def box27686_11_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1158_run0 0 0 1 7 (-36407312969656) true).map Grid.toRows)
private def box27686_11_gram1158_right : Option (Grid 12) := box27686_11_gram1158_rightRows.map Grid.ofRows
private theorem box27686_11_gram1158_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1158_run0 0 0 1 7 (-36407312969656) true = box27686_11_gram1158_right := by decide +kernel

private def box27686_11_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1158_left.bind (run row27686Orientation.signs 29 0xa187a18471848174a4818471874184908173807387a170814081847190318490984084a7918381738073914387a19871a4714371973187317031))).map Grid.toRows)
private def box27686_11_gram1159_run0 : Option (Grid 12) := box27686_11_gram1159_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1159_run0_eq : (box27686_11_gram1158_left.bind (run row27686Orientation.signs 29 0xa187a18471848174a4818471874184908173807387a170814081847190318490984084a7918381738073914387a19871a4714371973187317031)) = box27686_11_gram1159_run0 := by decide +kernel

private theorem box27686_11_gram1159_run : box27686_11_gram1158_left.bind (run row27686Orientation.signs 29 0xa187a18471848174a4818471874184908173807387a170814081847190318490984084a7918381738073914387a19871a4714371973187317031) = box27686_11_gram1159_run0 :=
  box27686_11_gram1159_run0_eq

def box27686_11_gram1159 : Tree 12 := .close 29 0xa187a18471848174a4818471874184908173807387a170814081847190318490984084a7918381738073914387a19871a4714371973187317031
private theorem box27686_11_gram1159_checked : box27686_11_gram1159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1158_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1159_run (by decide +kernel)

private def box27686_11_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1158_right.bind (run row27686Orientation.signs 7 0xa0819230a273a0738073a3717031))).map Grid.toRows)
private def box27686_11_gram1160_run0 : Option (Grid 12) := box27686_11_gram1160_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1160_run0_eq : (box27686_11_gram1158_right.bind (run row27686Orientation.signs 7 0xa0819230a273a0738073a3717031)) = box27686_11_gram1160_run0 := by decide +kernel

private theorem box27686_11_gram1160_run : box27686_11_gram1158_right.bind (run row27686Orientation.signs 7 0xa0819230a273a0738073a3717031) = box27686_11_gram1160_run0 :=
  box27686_11_gram1160_run0_eq

private def box27686_11_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1160_run0 0 0 3 7 (121949845418798) false).map Grid.toRows)
private def box27686_11_gram1160_left : Option (Grid 12) := box27686_11_gram1160_leftRows.map Grid.ofRows
private theorem box27686_11_gram1160_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1160_run0 0 0 3 7 (121949845418798) false = box27686_11_gram1160_left := by decide +kernel

private def box27686_11_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1160_run0 0 0 3 7 (121949845418798) true).map Grid.toRows)
private def box27686_11_gram1160_right : Option (Grid 12) := box27686_11_gram1160_rightRows.map Grid.ofRows
private theorem box27686_11_gram1160_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1160_run0 0 0 3 7 (121949845418798) true = box27686_11_gram1160_right := by decide +kernel

private def box27686_11_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1160_left.bind (run row27686Orientation.signs 4 0x8173217332707031))).map Grid.toRows)
private def box27686_11_gram1161_run0 : Option (Grid 12) := box27686_11_gram1161_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1161_run0_eq : (box27686_11_gram1160_left.bind (run row27686Orientation.signs 4 0x8173217332707031)) = box27686_11_gram1161_run0 := by decide +kernel

private theorem box27686_11_gram1161_run : box27686_11_gram1160_left.bind (run row27686Orientation.signs 4 0x8173217332707031) = box27686_11_gram1161_run0 :=
  box27686_11_gram1161_run0_eq

private def box27686_11_gram1161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1161_run0 0 0 1 10 (77798873050951) false).map Grid.toRows)
private def box27686_11_gram1161_left : Option (Grid 12) := box27686_11_gram1161_leftRows.map Grid.ofRows
private theorem box27686_11_gram1161_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1161_run0 0 0 1 10 (77798873050951) false = box27686_11_gram1161_left := by decide +kernel

private def box27686_11_gram1161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1161_run0 0 0 1 10 (77798873050951) true).map Grid.toRows)
private def box27686_11_gram1161_right : Option (Grid 12) := box27686_11_gram1161_rightRows.map Grid.ofRows
private theorem box27686_11_gram1161_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1161_run0 0 0 1 10 (77798873050951) true = box27686_11_gram1161_right := by decide +kernel

private def box27686_11_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1161_left.bind (run row27686Orientation.signs 32 0x64724297b197b062b78192a021a0b197b781b183a0814081a2719831903121a08490a9806320b3989783918381738073607287a184a1a0817081a971a27198319731a98091839830b0a8b78384738173807387a175a1a471))).map Grid.toRows)
private def box27686_11_gram1162_run0 : Option (Grid 12) := box27686_11_gram1162_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1162_run0_eq : (box27686_11_gram1161_left.bind (run row27686Orientation.signs 32 0x64724297b197b062b78192a021a0b197b781b183a0814081a2719831903121a08490a9806320b3989783918381738073607287a184a1a0817081a971a27198319731a98091839830b0a8b78384738173807387a175a1a471)) = box27686_11_gram1162_run0 := by decide +kernel

private def box27686_11_gram1162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1162_run0.bind (run row27686Orientation.signs 12 0x64724297b197b062b78192a021a0b197b781b183a0814081))).map Grid.toRows)
private def box27686_11_gram1162_run32 : Option (Grid 12) := box27686_11_gram1162_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1162_run32_eq : (box27686_11_gram1162_run0.bind (run row27686Orientation.signs 12 0x64724297b197b062b78192a021a0b197b781b183a0814081)) = box27686_11_gram1162_run32 := by decide +kernel

private theorem box27686_11_gram1162_run : box27686_11_gram1161_left.bind (run row27686Orientation.signs 44 0x64724297b197b062b78192a021a0b197b781b183a0814081a2719831903121a08490a9806320b3989783918381738073607287a184a1a0817081a971a27198319731a98091839830b0a8b78384738173807387a175a1a471) = box27686_11_gram1162_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x64724297b197b062b78192a021a0b197b781b183a0814081a2719831903121a08490a9806320b3989783918381738073607287a184a1a0817081a971a27198319731a98091839830b0a8b78384738173807387a175a1a471 box27686_11_gram1162_run0_eq (box27686_11_gram1162_run32_eq)

private def box27686_11_gram1162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1162_run32 0 0 1 7 (-27965450844586) false).map Grid.toRows)
private def box27686_11_gram1162_left : Option (Grid 12) := box27686_11_gram1162_leftRows.map Grid.ofRows
private theorem box27686_11_gram1162_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1162_run32 0 0 1 7 (-27965450844586) false = box27686_11_gram1162_left := by decide +kernel

private def box27686_11_gram1162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1162_run32 0 0 1 7 (-27965450844586) true).map Grid.toRows)
private def box27686_11_gram1162_right : Option (Grid 12) := box27686_11_gram1162_rightRows.map Grid.ofRows
private theorem box27686_11_gram1162_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1162_run32 0 0 1 7 (-27965450844586) true = box27686_11_gram1162_right := by decide +kernel

private def box27686_11_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1162_left.bind (run row27686Orientation.signs 29 0x80b990b8b072b781b2818271874121a08490b1809840b098b297b1979783918382738173a073807387a184a1b781a471a371a271974187317031))).map Grid.toRows)
private def box27686_11_gram1163_run0 : Option (Grid 12) := box27686_11_gram1163_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1163_run0_eq : (box27686_11_gram1162_left.bind (run row27686Orientation.signs 29 0x80b990b8b072b781b2818271874121a08490b1809840b098b297b1979783918382738173a073807387a184a1b781a471a371a271974187317031)) = box27686_11_gram1163_run0 := by decide +kernel

private theorem box27686_11_gram1163_run : box27686_11_gram1162_left.bind (run row27686Orientation.signs 29 0x80b990b8b072b781b2818271874121a08490b1809840b098b297b1979783918382738173a073807387a184a1b781a471a371a271974187317031) = box27686_11_gram1163_run0 :=
  box27686_11_gram1163_run0_eq

def box27686_11_gram1163 : Tree 12 := .close 29 0x80b990b8b072b781b2818271874121a08490b1809840b098b297b1979783918382738173a073807387a184a1b781a471a371a271974187317031
private theorem box27686_11_gram1163_checked : box27686_11_gram1163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1162_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1163_run (by decide +kernel)

private def box27686_11_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1162_right.bind (run row27686Orientation.signs 32 0x806464939672637260729762637192a04390768086b960a996b861a5a6856453967285715371a27192a021a032708640a983a07380736453607287a175a184a1a971a4715471a371637153714371a271765197317031))).map Grid.toRows)
private def box27686_11_gram1164_run0 : Option (Grid 12) := box27686_11_gram1164_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1164_run0_eq : (box27686_11_gram1162_right.bind (run row27686Orientation.signs 32 0x806464939672637260729762637192a04390768086b960a996b861a5a6856453967285715371a27192a021a032708640a983a07380736453607287a175a184a1a971a4715471a371637153714371a271765197317031)) = box27686_11_gram1164_run0 := by decide +kernel

private def box27686_11_gram1164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1164_run0.bind (run row27686Orientation.signs 11 0x806464939672637260729762637192a04390768086b9))).map Grid.toRows)
private def box27686_11_gram1164_run32 : Option (Grid 12) := box27686_11_gram1164_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1164_run32_eq : (box27686_11_gram1164_run0.bind (run row27686Orientation.signs 11 0x806464939672637260729762637192a04390768086b9)) = box27686_11_gram1164_run32 := by decide +kernel

private theorem box27686_11_gram1164_run : box27686_11_gram1162_right.bind (run row27686Orientation.signs 43 0x806464939672637260729762637192a04390768086b960a996b861a5a6856453967285715371a27192a021a032708640a983a07380736453607287a175a184a1a971a4715471a371637153714371a271765197317031) = box27686_11_gram1164_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x806464939672637260729762637192a04390768086b960a996b861a5a6856453967285715371a27192a021a032708640a983a07380736453607287a175a184a1a971a4715471a371637153714371a271765197317031 box27686_11_gram1164_run0_eq (box27686_11_gram1164_run32_eq)

def box27686_11_gram1164 : Tree 12 := .close 43 0x806464939672637260729762637192a04390768086b960a996b861a5a6856453967285715371a27192a021a032708640a983a07380736453607287a175a184a1a971a4715471a371637153714371a271765197317031
private theorem box27686_11_gram1164_checked : box27686_11_gram1164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1162_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1164_run (by decide +kernel)

def box27686_11_gram1162 : Tree 12 := .split 44 0x64724297b197b062b78192a021a0b197b781b183a0814081a2719831903121a08490a9806320b3989783918381738073607287a184a1a0817081a971a27198319731a98091839830b0a8b78384738173807387a175a1a471 1 7 (-27965450844586) box27686_11_gram1163 box27686_11_gram1164
private theorem box27686_11_gram1162_checked : box27686_11_gram1162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1161_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1162_run box27686_11_gram1162_left_eq box27686_11_gram1162_right_eq box27686_11_gram1163_checked box27686_11_gram1164_checked

private def box27686_11_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1161_right.bind (run row27686Orientation.signs 10 0xa0814051847381738073507387a175a154a1a471))).map Grid.toRows)
private def box27686_11_gram1165_run0 : Option (Grid 12) := box27686_11_gram1165_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1165_run0_eq : (box27686_11_gram1161_right.bind (run row27686Orientation.signs 10 0xa0814051847381738073507387a175a154a1a471)) = box27686_11_gram1165_run0 := by decide +kernel

private theorem box27686_11_gram1165_run : box27686_11_gram1161_right.bind (run row27686Orientation.signs 10 0xa0814051847381738073507387a175a154a1a471) = box27686_11_gram1165_run0 :=
  box27686_11_gram1165_run0_eq

private def box27686_11_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1165_run0 0 0 1 7 (-27965450844586) false).map Grid.toRows)
private def box27686_11_gram1165_left : Option (Grid 12) := box27686_11_gram1165_leftRows.map Grid.ofRows
private theorem box27686_11_gram1165_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1165_run0 0 0 1 7 (-27965450844586) false = box27686_11_gram1165_left := by decide +kernel

private def box27686_11_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1165_run0 0 0 1 7 (-27965450844586) true).map Grid.toRows)
private def box27686_11_gram1165_right : Option (Grid 12) := box27686_11_gram1165_rightRows.map Grid.ofRows
private theorem box27686_11_gram1165_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1165_run0 0 0 1 7 (-27965450844586) true = box27686_11_gram1165_right := by decide +kernel

private def box27686_11_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1165_left.bind (run row27686Orientation.signs 32 0x8760762086b960a996b8a6858073967287a185719741854192a08490a980a9409840864076206084917497839183817380736453647287a142a1a08140818471547153714371a27121a084909840632043a78173a0738073607287a175a184a1a471a3716371a27187317031))).map Grid.toRows)
private def box27686_11_gram1166_run0 : Option (Grid 12) := box27686_11_gram1166_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1166_run0_eq : (box27686_11_gram1165_left.bind (run row27686Orientation.signs 32 0x8760762086b960a996b8a6858073967287a185719741854192a08490a980a9409840864076206084917497839183817380736453647287a142a1a08140818471547153714371a27121a084909840632043a78173a0738073607287a175a184a1a471a3716371a27187317031)) = box27686_11_gram1166_run0 := by decide +kernel

private def box27686_11_gram1166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1166_run0.bind (run row27686Orientation.signs 22 0x8760762086b960a996b8a6858073967287a185719741854192a08490a980a940984086407620608491749783))).map Grid.toRows)
private def box27686_11_gram1166_run32 : Option (Grid 12) := box27686_11_gram1166_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1166_run32_eq : (box27686_11_gram1166_run0.bind (run row27686Orientation.signs 22 0x8760762086b960a996b8a6858073967287a185719741854192a08490a980a940984086407620608491749783)) = box27686_11_gram1166_run32 := by decide +kernel

private theorem box27686_11_gram1166_run : box27686_11_gram1165_left.bind (run row27686Orientation.signs 54 0x8760762086b960a996b8a6858073967287a185719741854192a08490a980a9409840864076206084917497839183817380736453647287a142a1a08140818471547153714371a27121a084909840632043a78173a0738073607287a175a184a1a471a3716371a27187317031) = box27686_11_gram1166_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x8760762086b960a996b8a6858073967287a185719741854192a08490a980a9409840864076206084917497839183817380736453647287a142a1a08140818471547153714371a27121a084909840632043a78173a0738073607287a175a184a1a471a3716371a27187317031 box27686_11_gram1166_run0_eq (box27686_11_gram1166_run32_eq)

def box27686_11_gram1166 : Tree 12 := .close 54 0x8760762086b960a996b8a6858073967287a185719741854192a08490a980a9409840864076206084917497839183817380736453647287a142a1a08140818471547153714371a27121a084909840632043a78173a0738073607287a175a184a1a471a3716371a27187317031
private theorem box27686_11_gram1166_checked : box27686_11_gram1166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1165_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1166_run (by decide +kernel)

private def box27686_11_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1165_right.bind (run row27686Orientation.signs 32 0x86b996b886b996b876929672a27192a08640634096b821a79783807364536472607284a1a971a27195419831973163708640632021a7429797838173914376929672607287a1a2719831973192a0439096b821a7978381737653914387a1a27140514390864063208173217364536472607287a150a1a97154715371765140519831973150318490327098306320a98342738173a07380739143a072607287a175a184a19871a4715471a371637153714371765197317031))).map Grid.toRows)
private def box27686_11_gram1167_run0 : Option (Grid 12) := box27686_11_gram1167_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1167_run0_eq : (box27686_11_gram1165_right.bind (run row27686Orientation.signs 32 0x86b996b886b996b876929672a27192a08640634096b821a79783807364536472607284a1a971a27195419831973163708640632021a7429797838173914376929672607287a1a2719831973192a0439096b821a7978381737653914387a1a27140514390864063208173217364536472607287a150a1a97154715371765140519831973150318490327098306320a98342738173a07380739143a072607287a175a184a19871a4715471a371637153714371765197317031)) = box27686_11_gram1167_run0 := by decide +kernel

private def box27686_11_gram1167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1167_run0.bind (run row27686Orientation.signs 32 0x86b996b886b996b876929672a27192a08640634096b821a79783807364536472607284a1a971a27195419831973163708640632021a7429797838173914376929672607287a1a2719831973192a0439096b821a7978381737653914387a1a27140514390864063208173217364536472607287a150a1a971))).map Grid.toRows)
private def box27686_11_gram1167_run32 : Option (Grid 12) := box27686_11_gram1167_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1167_run32_eq : (box27686_11_gram1167_run0.bind (run row27686Orientation.signs 32 0x86b996b886b996b876929672a27192a08640634096b821a79783807364536472607284a1a971a27195419831973163708640632021a7429797838173914376929672607287a1a2719831973192a0439096b821a7978381737653914387a1a27140514390864063208173217364536472607287a150a1a971)) = box27686_11_gram1167_run32 := by decide +kernel

private def box27686_11_gram1167_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1167_run32.bind (run row27686Orientation.signs 28 0x86b996b886b996b876929672a27192a08640634096b821a79783807364536472607284a1a971a27195419831973163708640632021a74297))).map Grid.toRows)
private def box27686_11_gram1167_run64 : Option (Grid 12) := box27686_11_gram1167_run64Rows.map Grid.ofRows
private theorem box27686_11_gram1167_run64_eq : (box27686_11_gram1167_run32.bind (run row27686Orientation.signs 28 0x86b996b886b996b876929672a27192a08640634096b821a79783807364536472607284a1a971a27195419831973163708640632021a74297)) = box27686_11_gram1167_run64 := by decide +kernel

private theorem box27686_11_gram1167_run : box27686_11_gram1165_right.bind (run row27686Orientation.signs 92 0x86b996b886b996b876929672a27192a08640634096b821a79783807364536472607284a1a971a27195419831973163708640632021a7429797838173914376929672607287a1a2719831973192a0439096b821a7978381737653914387a1a27140514390864063208173217364536472607287a150a1a97154715371765140519831973150318490327098306320a98342738173a07380739143a072607287a175a184a19871a4715471a371637153714371765197317031) = box27686_11_gram1167_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0x86b996b886b996b876929672a27192a08640634096b821a79783807364536472607284a1a971a27195419831973163708640632021a7429797838173914376929672607287a1a2719831973192a0439096b821a7978381737653914387a1a27140514390864063208173217364536472607287a150a1a97154715371765140519831973150318490327098306320a98342738173a07380739143a072607287a175a184a19871a4715471a371637153714371765197317031 box27686_11_gram1167_run0_eq (run_from_eq row27686Orientation.signs 32 28 0x86b996b886b996b876929672a27192a08640634096b821a79783807364536472607284a1a971a27195419831973163708640632021a7429797838173914376929672607287a1a2719831973192a0439096b821a7978381737653914387a1a27140514390864063208173217364536472607287a150a1a971 box27686_11_gram1167_run32_eq (box27686_11_gram1167_run64_eq))

private def box27686_11_gram1167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1167_run64 0 0 3 7 (115945941621561) false).map Grid.toRows)
private def box27686_11_gram1167_left : Option (Grid 12) := box27686_11_gram1167_leftRows.map Grid.ofRows
private theorem box27686_11_gram1167_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1167_run64 0 0 3 7 (115945941621561) false = box27686_11_gram1167_left := by decide +kernel

private def box27686_11_gram1167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1167_run64 0 0 3 7 (115945941621561) true).map Grid.toRows)
private def box27686_11_gram1167_right : Option (Grid 12) := box27686_11_gram1167_rightRows.map Grid.ofRows
private theorem box27686_11_gram1167_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1167_run64 0 0 3 7 (115945941621561) true = box27686_11_gram1167_right := by decide +kernel

private def box27686_11_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1167_left.bind (run row27686Orientation.signs 32 0x706376536043649296726472637260727632637192a043907680637086b996b842a74273807376929672a072607287a1a971a27140519831503192a021a03270864086b996b832a7a98397838173a0738073975376536453a0726072a37153717031))).map Grid.toRows)
private def box27686_11_gram1168_run0 : Option (Grid 12) := box27686_11_gram1168_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1168_run0_eq : (box27686_11_gram1167_left.bind (run row27686Orientation.signs 32 0x706376536043649296726472637260727632637192a043907680637086b996b842a74273807376929672a072607287a1a971a27140519831503192a021a03270864086b996b832a7a98397838173a0738073975376536453a0726072a37153717031)) = box27686_11_gram1168_run0 := by decide +kernel

private def box27686_11_gram1168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1168_run0.bind (run row27686Orientation.signs 17 0x706376536043649296726472637260727632637192a043907680637086b996b842a7))).map Grid.toRows)
private def box27686_11_gram1168_run32 : Option (Grid 12) := box27686_11_gram1168_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1168_run32_eq : (box27686_11_gram1168_run0.bind (run row27686Orientation.signs 17 0x706376536043649296726472637260727632637192a043907680637086b996b842a7)) = box27686_11_gram1168_run32 := by decide +kernel

private theorem box27686_11_gram1168_run : box27686_11_gram1167_left.bind (run row27686Orientation.signs 49 0x706376536043649296726472637260727632637192a043907680637086b996b842a74273807376929672a072607287a1a971a27140519831503192a021a03270864086b996b832a7a98397838173a0738073975376536453a0726072a37153717031) = box27686_11_gram1168_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x706376536043649296726472637260727632637192a043907680637086b996b842a74273807376929672a072607287a1a971a27140519831503192a021a03270864086b996b832a7a98397838173a0738073975376536453a0726072a37153717031 box27686_11_gram1168_run0_eq (box27686_11_gram1168_run32_eq)

def box27686_11_gram1168 : Tree 12 := .close 49 0x706376536043649296726472637260727632637192a043907680637086b996b842a74273807376929672a072607287a1a971a27140519831503192a021a03270864086b996b832a7a98397838173a0738073975376536453a0726072a37153717031
private theorem box27686_11_gram1168_checked : box27686_11_gram1168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1167_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1168_run (by decide +kernel)

private def box27686_11_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1167_right.bind (run row27686Orientation.signs 24 0x86b996b898b686757692967287a18571983192a0a98086b98173a073807390439672a072a9719871a371437197317031))).map Grid.toRows)
private def box27686_11_gram1169_run0 : Option (Grid 12) := box27686_11_gram1169_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1169_run0_eq : (box27686_11_gram1167_right.bind (run row27686Orientation.signs 24 0x86b996b898b686757692967287a18571983192a0a98086b98173a073807390439672a072a9719871a371437197317031)) = box27686_11_gram1169_run0 := by decide +kernel

private theorem box27686_11_gram1169_run : box27686_11_gram1167_right.bind (run row27686Orientation.signs 24 0x86b996b898b686757692967287a18571983192a0a98086b98173a073807390439672a072a9719871a371437197317031) = box27686_11_gram1169_run0 :=
  box27686_11_gram1169_run0_eq

def box27686_11_gram1169 : Tree 12 := .close 24 0x86b996b898b686757692967287a18571983192a0a98086b98173a073807390439672a072a9719871a371437197317031
private theorem box27686_11_gram1169_checked : box27686_11_gram1169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1167_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1169_run (by decide +kernel)

def box27686_11_gram1167 : Tree 12 := .split 92 0x86b996b886b996b876929672a27192a08640634096b821a79783807364536472607284a1a971a27195419831973163708640632021a7429797838173914376929672607287a1a2719831973192a0439096b821a7978381737653914387a1a27140514390864063208173217364536472607287a150a1a97154715371765140519831973150318490327098306320a98342738173a07380739143a072607287a175a184a19871a4715471a371637153714371765197317031 3 7 (115945941621561) box27686_11_gram1168 box27686_11_gram1169
private theorem box27686_11_gram1167_checked : box27686_11_gram1167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1165_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1167_run box27686_11_gram1167_left_eq box27686_11_gram1167_right_eq box27686_11_gram1168_checked box27686_11_gram1169_checked

def box27686_11_gram1165 : Tree 12 := .split 10 0xa0814051847381738073507387a175a154a1a471 1 7 (-27965450844586) box27686_11_gram1166 box27686_11_gram1167
private theorem box27686_11_gram1165_checked : box27686_11_gram1165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1161_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1165_run box27686_11_gram1165_left_eq box27686_11_gram1165_right_eq box27686_11_gram1166_checked box27686_11_gram1167_checked

def box27686_11_gram1161 : Tree 12 := .split 4 0x8173217332707031 1 10 (77798873050951) box27686_11_gram1162 box27686_11_gram1165
private theorem box27686_11_gram1161_checked : box27686_11_gram1161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1160_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1161_run box27686_11_gram1161_left_eq box27686_11_gram1161_right_eq box27686_11_gram1162_checked box27686_11_gram1165_checked

private def box27686_11_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1160_right.bind (run row27686Orientation.signs 32 0xb197b781b197b78121803270b297b1979783b183918381738073b7817081903192a0a980b398b197b18387a1b781a081a971a271827198319731a980b1802180b398b098b197b78397839183817387a198319830b0a882a78273817380739143437187317031))).map Grid.toRows)
private def box27686_11_gram1170_run0 : Option (Grid 12) := box27686_11_gram1170_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1170_run0_eq : (box27686_11_gram1160_right.bind (run row27686Orientation.signs 32 0xb197b781b197b78121803270b297b1979783b183918381738073b7817081903192a0a980b398b197b18387a1b781a081a971a271827198319731a980b1802180b398b098b197b78397839183817387a198319830b0a882a78273817380739143437187317031)) = box27686_11_gram1170_run0 := by decide +kernel

private def box27686_11_gram1170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1170_run0.bind (run row27686Orientation.signs 19 0xb197b781b197b78121803270b297b1979783b183918381738073b7817081903192a0a980b398))).map Grid.toRows)
private def box27686_11_gram1170_run32 : Option (Grid 12) := box27686_11_gram1170_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1170_run32_eq : (box27686_11_gram1170_run0.bind (run row27686Orientation.signs 19 0xb197b781b197b78121803270b297b1979783b183918381738073b7817081903192a0a980b398)) = box27686_11_gram1170_run32 := by decide +kernel

private theorem box27686_11_gram1170_run : box27686_11_gram1160_right.bind (run row27686Orientation.signs 51 0xb197b781b197b78121803270b297b1979783b183918381738073b7817081903192a0a980b398b197b18387a1b781a081a971a271827198319731a980b1802180b398b098b197b78397839183817387a198319830b0a882a78273817380739143437187317031) = box27686_11_gram1170_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xb197b781b197b78121803270b297b1979783b183918381738073b7817081903192a0a980b398b197b18387a1b781a081a971a271827198319731a980b1802180b398b098b197b78397839183817387a198319830b0a882a78273817380739143437187317031 box27686_11_gram1170_run0_eq (box27686_11_gram1170_run32_eq)

private def box27686_11_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1170_run32 0 0 1 10 (77798873050951) false).map Grid.toRows)
private def box27686_11_gram1170_left : Option (Grid 12) := box27686_11_gram1170_leftRows.map Grid.ofRows
private theorem box27686_11_gram1170_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1170_run32 0 0 1 10 (77798873050951) false = box27686_11_gram1170_left := by decide +kernel

private def box27686_11_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1170_run32 0 0 1 10 (77798873050951) true).map Grid.toRows)
private def box27686_11_gram1170_right : Option (Grid 12) := box27686_11_gram1170_rightRows.map Grid.ofRows
private theorem box27686_11_gram1170_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1170_run32 0 0 1 10 (77798873050951) true = box27686_11_gram1170_right := by decide +kernel

private def box27686_11_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1170_left.bind (run row27686Orientation.signs 24 0x907397b2b792b2a1ba81b78192a0a980b1802180b098b19797839183718381738073b07287a1b781b281a081ba71a971))).map Grid.toRows)
private def box27686_11_gram1171_run0 : Option (Grid 12) := box27686_11_gram1171_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1171_run0_eq : (box27686_11_gram1170_left.bind (run row27686Orientation.signs 24 0x907397b2b792b2a1ba81b78192a0a980b1802180b098b19797839183718381738073b07287a1b781b281a081ba71a971)) = box27686_11_gram1171_run0 := by decide +kernel

private theorem box27686_11_gram1171_run : box27686_11_gram1170_left.bind (run row27686Orientation.signs 24 0x907397b2b792b2a1ba81b78192a0a980b1802180b098b19797839183718381738073b07287a1b781b281a081ba71a971) = box27686_11_gram1171_run0 :=
  box27686_11_gram1171_run0_eq

def box27686_11_gram1171 : Tree 12 := .close 24 0x907397b2b792b2a1ba81b78192a0a980b1802180b098b19797839183718381738073b07287a1b781b281a081ba71a971
private theorem box27686_11_gram1171_checked : box27686_11_gram1171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1170_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1171_run (by decide +kernel)

private def box27686_11_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1170_right.bind (run row27686Orientation.signs 32 0x907397b2b762b2a1ba8076b9b197b7929672b072b781b281ba71a27182717651973192a0a980213032a7b197978391838173807387a175a1b781a081a371a271))).map Grid.toRows)
private def box27686_11_gram1172_run0 : Option (Grid 12) := box27686_11_gram1172_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1172_run0_eq : (box27686_11_gram1170_right.bind (run row27686Orientation.signs 32 0x907397b2b762b2a1ba8076b9b197b7929672b072b781b281ba71a27182717651973192a0a980213032a7b197978391838173807387a175a1b781a081a371a271)) = box27686_11_gram1172_run0 := by decide +kernel

private theorem box27686_11_gram1172_run : box27686_11_gram1170_right.bind (run row27686Orientation.signs 32 0x907397b2b762b2a1ba8076b9b197b7929672b072b781b281ba71a27182717651973192a0a980213032a7b197978391838173807387a175a1b781a081a371a271) = box27686_11_gram1172_run0 :=
  box27686_11_gram1172_run0_eq

def box27686_11_gram1172 : Tree 12 := .close 32 0x907397b2b762b2a1ba8076b9b197b7929672b072b781b281ba71a27182717651973192a0a980213032a7b197978391838173807387a175a1b781a081a371a271
private theorem box27686_11_gram1172_checked : box27686_11_gram1172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1170_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1172_run (by decide +kernel)

def box27686_11_gram1170 : Tree 12 := .split 51 0xb197b781b197b78121803270b297b1979783b183918381738073b7817081903192a0a980b398b197b18387a1b781a081a971a271827198319731a980b1802180b398b098b197b78397839183817387a198319830b0a882a78273817380739143437187317031 1 10 (77798873050951) box27686_11_gram1171 box27686_11_gram1172
private theorem box27686_11_gram1170_checked : box27686_11_gram1170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1160_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1170_run box27686_11_gram1170_left_eq box27686_11_gram1170_right_eq box27686_11_gram1171_checked box27686_11_gram1172_checked

def box27686_11_gram1160 : Tree 12 := .split 7 0xa0819230a273a0738073a3717031 3 7 (121949845418798) box27686_11_gram1161 box27686_11_gram1170
private theorem box27686_11_gram1160_checked : box27686_11_gram1160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1158_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1160_run box27686_11_gram1160_left_eq box27686_11_gram1160_right_eq box27686_11_gram1161_checked box27686_11_gram1170_checked

def box27686_11_gram1158 : Tree 12 := .split 1 0x87a1 1 7 (-36407312969656) box27686_11_gram1159 box27686_11_gram1160
theorem box27686_11_gram1158_checked : box27686_11_gram1158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1157_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1158_run box27686_11_gram1158_left_eq box27686_11_gram1158_right_eq box27686_11_gram1159_checked box27686_11_gram1160_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
