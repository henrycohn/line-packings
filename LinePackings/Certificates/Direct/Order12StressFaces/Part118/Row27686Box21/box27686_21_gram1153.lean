module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1137_right.bind (run row27686Orientation.signs 3 0x547176517031))).map Grid.toRows)
private def box27686_21_gram1153_run0 : Option (Grid 12) := box27686_21_gram1153_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1153_run0_eq : (box27686_21_gram1137_right.bind (run row27686Orientation.signs 3 0x547176517031)) = box27686_21_gram1153_run0 := by decide +kernel

private theorem box27686_21_gram1153_run : box27686_21_gram1137_right.bind (run row27686Orientation.signs 3 0x547176517031) = box27686_21_gram1153_run0 :=
  box27686_21_gram1153_run0_eq

private def box27686_21_gram1153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1153_run0 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram1153_left : Option (Grid 12) := box27686_21_gram1153_leftRows.map Grid.ofRows
private theorem box27686_21_gram1153_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1153_run0 0 0 1 10 (104969822908416) false = box27686_21_gram1153_left := by decide +kernel

private def box27686_21_gram1153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1153_run0 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram1153_right : Option (Grid 12) := box27686_21_gram1153_rightRows.map Grid.ofRows
private theorem box27686_21_gram1153_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1153_run0 0 0 1 10 (104969822908416) true = box27686_21_gram1153_right := by decide +kernel

private def box27686_21_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1153_left.bind (run row27686Orientation.signs 2 0x75a154a1))).map Grid.toRows)
private def box27686_21_gram1154_run0 : Option (Grid 12) := box27686_21_gram1154_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1154_run0_eq : (box27686_21_gram1153_left.bind (run row27686Orientation.signs 2 0x75a154a1)) = box27686_21_gram1154_run0 := by decide +kernel

private theorem box27686_21_gram1154_run : box27686_21_gram1153_left.bind (run row27686Orientation.signs 2 0x75a154a1) = box27686_21_gram1154_run0 :=
  box27686_21_gram1154_run0_eq

private def box27686_21_gram1154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1154_run0 0 0 3 7 (95129900223887) false).map Grid.toRows)
private def box27686_21_gram1154_left : Option (Grid 12) := box27686_21_gram1154_leftRows.map Grid.ofRows
private theorem box27686_21_gram1154_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1154_run0 0 0 3 7 (95129900223887) false = box27686_21_gram1154_left := by decide +kernel

private def box27686_21_gram1154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1154_run0 0 0 3 7 (95129900223887) true).map Grid.toRows)
private def box27686_21_gram1154_right : Option (Grid 12) := box27686_21_gram1154_rightRows.map Grid.ofRows
private theorem box27686_21_gram1154_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1154_run0 0 0 3 7 (95129900223887) true = box27686_21_gram1154_right := by decide +kernel

private def box27686_21_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1154_left.bind (run row27686Orientation.signs 20 0x983061a58073a6537653635287a1632052738173217387a140515031327050736072a37153717031))).map Grid.toRows)
private def box27686_21_gram1155_run0 : Option (Grid 12) := box27686_21_gram1155_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1155_run0_eq : (box27686_21_gram1154_left.bind (run row27686Orientation.signs 20 0x983061a58073a6537653635287a1632052738173217387a140515031327050736072a37153717031)) = box27686_21_gram1155_run0 := by decide +kernel

private theorem box27686_21_gram1155_run : box27686_21_gram1154_left.bind (run row27686Orientation.signs 20 0x983061a58073a6537653635287a1632052738173217387a140515031327050736072a37153717031) = box27686_21_gram1155_run0 :=
  box27686_21_gram1155_run0_eq

private def box27686_21_gram1155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1155_run0 0 0 1 7 (-30666260814936) false).map Grid.toRows)
private def box27686_21_gram1155_left : Option (Grid 12) := box27686_21_gram1155_leftRows.map Grid.ofRows
private theorem box27686_21_gram1155_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1155_run0 0 0 1 7 (-30666260814936) false = box27686_21_gram1155_left := by decide +kernel

private def box27686_21_gram1155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1155_run0 0 0 1 7 (-30666260814936) true).map Grid.toRows)
private def box27686_21_gram1155_right : Option (Grid 12) := box27686_21_gram1155_rightRows.map Grid.ofRows
private theorem box27686_21_gram1155_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1155_run0 0 0 1 7 (-30666260814936) true = box27686_21_gram1155_right := by decide +kernel

private def box27686_21_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1155_left.bind (run row27686Orientation.signs 31 0x86b996b898b696758675978386738573984395435471537143719541762184a043a761a587a32173a0738073a653a072635275a1a471a371637153717031))).map Grid.toRows)
private def box27686_21_gram1156_run0 : Option (Grid 12) := box27686_21_gram1156_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1156_run0_eq : (box27686_21_gram1155_left.bind (run row27686Orientation.signs 31 0x86b996b898b696758675978386738573984395435471537143719541762184a043a761a587a32173a0738073a653a072635275a1a471a371637153717031)) = box27686_21_gram1156_run0 := by decide +kernel

private theorem box27686_21_gram1156_run : box27686_21_gram1155_left.bind (run row27686Orientation.signs 31 0x86b996b898b696758675978386738573984395435471537143719541762184a043a761a587a32173a0738073a653a072635275a1a471a371637153717031) = box27686_21_gram1156_run0 :=
  box27686_21_gram1156_run0_eq

def box27686_21_gram1156 : Tree 12 := .close 31 0x86b996b898b696758675978386738573984395435471537143719541762184a043a761a587a32173a0738073a653a072635275a1a471a371637153717031
private theorem box27686_21_gram1156_checked : box27686_21_gram1156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1155_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1156_run (by decide +kernel)

private def box27686_21_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1155_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597839753867153719541762198a0a94096b88675617587a3857381732173a07380739143a07287a175a18671a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_21_gram1157_run0 : Option (Grid 12) := box27686_21_gram1157_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1157_run0_eq : (box27686_21_gram1155_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597839753867153719541762198a0a94096b88675617587a3857381732173a07380739143a07287a175a18671a4715471a3715371437170317621)) = box27686_21_gram1157_run0 := by decide +kernel

private def box27686_21_gram1157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1157_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398))).map Grid.toRows)
private def box27686_21_gram1157_run32 : Option (Grid 12) := box27686_21_gram1157_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1157_run32_eq : (box27686_21_gram1157_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398)) = box27686_21_gram1157_run32 := by decide +kernel

private theorem box27686_21_gram1157_run : box27686_21_gram1155_right.bind (run row27686Orientation.signs 35 0x63b996b8b39898b69675637597839753867153719541762198a0a94096b88675617587a3857381732173a07380739143a07287a175a18671a4715471a3715371437170317621) = box27686_21_gram1157_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x63b996b8b39898b69675637597839753867153719541762198a0a94096b88675617587a3857381732173a07380739143a07287a175a18671a4715471a3715371437170317621 box27686_21_gram1157_run0_eq (box27686_21_gram1157_run32_eq)

def box27686_21_gram1157 : Tree 12 := .close 35 0x63b996b8b39898b69675637597839753867153719541762198a0a94096b88675617587a3857381732173a07380739143a07287a175a18671a4715471a3715371437170317621
private theorem box27686_21_gram1157_checked : box27686_21_gram1157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1155_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1157_run (by decide +kernel)

def box27686_21_gram1155 : Tree 12 := .split 20 0x983061a58073a6537653635287a1632052738173217387a140515031327050736072a37153717031 1 7 (-30666260814936) box27686_21_gram1156 box27686_21_gram1157
private theorem box27686_21_gram1155_checked : box27686_21_gram1155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1154_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1155_run box27686_21_gram1155_left_eq box27686_21_gram1155_right_eq box27686_21_gram1156_checked box27686_21_gram1157_checked

private def box27686_21_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1154_right.bind (run row27686Orientation.signs 5 0x40515031507353713270))).map Grid.toRows)
private def box27686_21_gram1158_run0 : Option (Grid 12) := box27686_21_gram1158_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1158_run0_eq : (box27686_21_gram1154_right.bind (run row27686Orientation.signs 5 0x40515031507353713270)) = box27686_21_gram1158_run0 := by decide +kernel

private theorem box27686_21_gram1158_run : box27686_21_gram1154_right.bind (run row27686Orientation.signs 5 0x40515031507353713270) = box27686_21_gram1158_run0 :=
  box27686_21_gram1158_run0_eq

private def box27686_21_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1158_run0 0 0 1 7 (-30666260814936) false).map Grid.toRows)
private def box27686_21_gram1158_left : Option (Grid 12) := box27686_21_gram1158_leftRows.map Grid.ofRows
private theorem box27686_21_gram1158_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1158_run0 0 0 1 7 (-30666260814936) false = box27686_21_gram1158_left := by decide +kernel

private def box27686_21_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1158_run0 0 0 1 7 (-30666260814936) true).map Grid.toRows)
private def box27686_21_gram1158_right : Option (Grid 12) := box27686_21_gram1158_rightRows.map Grid.ofRows
private theorem box27686_21_gram1158_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1158_run0 0 0 1 7 (-30666260814936) true = box27686_21_gram1158_right := by decide +kernel

private def box27686_21_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1158_left.bind (run row27686Orientation.signs 32 0x409898b696758675975398439043954185414031762184a096b886a561a584939783857321738073a653984391436352547153714371405184a032709830632043a787a35273a07380735073a072607287a175a1a4715471a37153717031))).map Grid.toRows)
private def box27686_21_gram1159_run0 : Option (Grid 12) := box27686_21_gram1159_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1159_run0_eq : (box27686_21_gram1158_left.bind (run row27686Orientation.signs 32 0x409898b696758675975398439043954185414031762184a096b886a561a584939783857321738073a653984391436352547153714371405184a032709830632043a787a35273a07380735073a072607287a175a1a4715471a37153717031)) = box27686_21_gram1159_run0 := by decide +kernel

private def box27686_21_gram1159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1159_run0.bind (run row27686Orientation.signs 15 0x409898b696758675975398439043954185414031762184a096b886a561a5))).map Grid.toRows)
private def box27686_21_gram1159_run32 : Option (Grid 12) := box27686_21_gram1159_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1159_run32_eq : (box27686_21_gram1159_run0.bind (run row27686Orientation.signs 15 0x409898b696758675975398439043954185414031762184a096b886a561a5)) = box27686_21_gram1159_run32 := by decide +kernel

private theorem box27686_21_gram1159_run : box27686_21_gram1158_left.bind (run row27686Orientation.signs 47 0x409898b696758675975398439043954185414031762184a096b886a561a584939783857321738073a653984391436352547153714371405184a032709830632043a787a35273a07380735073a072607287a175a1a4715471a37153717031) = box27686_21_gram1159_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x409898b696758675975398439043954185414031762184a096b886a561a584939783857321738073a653984391436352547153714371405184a032709830632043a787a35273a07380735073a072607287a175a1a4715471a37153717031 box27686_21_gram1159_run0_eq (box27686_21_gram1159_run32_eq)

def box27686_21_gram1159 : Tree 12 := .close 47 0x409898b696758675975398439043954185414031762184a096b886a561a584939783857321738073a653984391436352547153714371405184a032709830632043a787a35273a07380735073a072607287a175a1a4715471a37153717031
private theorem box27686_21_gram1159_checked : box27686_21_gram1159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1158_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1159_run (by decide +kernel)

private def box27686_21_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1158_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675867195417621983021a761a58573a27321738073a653914363525471537132709740632087a35273607275a1a3715371437197317031))).map Grid.toRows)
private def box27686_21_gram1160_run0 : Option (Grid 12) := box27686_21_gram1160_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1160_run0_eq : (box27686_21_gram1158_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675867195417621983021a761a58573a27321738073a653914363525471537132709740632087a35273607275a1a3715371437197317031)) = box27686_21_gram1160_run0 := by decide +kernel

private theorem box27686_21_gram1160_run : box27686_21_gram1158_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675867195417621983021a761a58573a27321738073a653914363525471537132709740632087a35273607275a1a3715371437197317031) = box27686_21_gram1160_run0 :=
  box27686_21_gram1160_run0_eq

def box27686_21_gram1160 : Tree 12 := .close 32 0x86b996b898b696758675867195417621983021a761a58573a27321738073a653914363525471537132709740632087a35273607275a1a3715371437197317031
private theorem box27686_21_gram1160_checked : box27686_21_gram1160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1158_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1160_run (by decide +kernel)

def box27686_21_gram1158 : Tree 12 := .split 5 0x40515031507353713270 1 7 (-30666260814936) box27686_21_gram1159 box27686_21_gram1160
private theorem box27686_21_gram1158_checked : box27686_21_gram1158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1154_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1158_run box27686_21_gram1158_left_eq box27686_21_gram1158_right_eq box27686_21_gram1159_checked box27686_21_gram1160_checked

def box27686_21_gram1154 : Tree 12 := .split 2 0x75a154a1 3 7 (95129900223887) box27686_21_gram1155 box27686_21_gram1158
private theorem box27686_21_gram1154_checked : box27686_21_gram1154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1153_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1154_run box27686_21_gram1154_left_eq box27686_21_gram1154_right_eq box27686_21_gram1155_checked box27686_21_gram1158_checked

private def box27686_21_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1153_right.bind (run row27686Orientation.signs 6 0x84a787a375a154a1a471a371))).map Grid.toRows)
private def box27686_21_gram1161_run0 : Option (Grid 12) := box27686_21_gram1161_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1161_run0_eq : (box27686_21_gram1153_right.bind (run row27686Orientation.signs 6 0x84a787a375a154a1a471a371)) = box27686_21_gram1161_run0 := by decide +kernel

private theorem box27686_21_gram1161_run : box27686_21_gram1153_right.bind (run row27686Orientation.signs 6 0x84a787a375a154a1a471a371) = box27686_21_gram1161_run0 :=
  box27686_21_gram1161_run0_eq

private def box27686_21_gram1161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1161_run0 0 0 3 7 (95129900223887) false).map Grid.toRows)
private def box27686_21_gram1161_left : Option (Grid 12) := box27686_21_gram1161_leftRows.map Grid.ofRows
private theorem box27686_21_gram1161_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1161_run0 0 0 3 7 (95129900223887) false = box27686_21_gram1161_left := by decide +kernel

private def box27686_21_gram1161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1161_run0 0 0 3 7 (95129900223887) true).map Grid.toRows)
private def box27686_21_gram1161_right : Option (Grid 12) := box27686_21_gram1161_rightRows.map Grid.ofRows
private theorem box27686_21_gram1161_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1161_run0 0 0 3 7 (95129900223887) true = box27686_21_gram1161_right := by decide +kernel

private def box27686_21_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1161_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696756175817386717621984096b88675617587a185418621762184a0984061a597537653635240519541a62184a0974021a761a58573a27382735273817321738073a6539143635287a150a1405150313270632043a787a35273a0735073a0726072a371537170313270))).map Grid.toRows)
private def box27686_21_gram1162_run0 : Option (Grid 12) := box27686_21_gram1162_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1162_run0_eq : (box27686_21_gram1161_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696756175817386717621984096b88675617587a185418621762184a0984061a597537653635240519541a62184a0974021a761a58573a27382735273817321738073a6539143635287a150a1405150313270632043a787a35273a0735073a0726072a371537170313270)) = box27686_21_gram1162_run0 := by decide +kernel

private def box27686_21_gram1162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1162_run0.bind (run row27686Orientation.signs 27 0x70627681608186b996b898b696756175817386717621984096b88675617587a185418621762184a0984061a597537653635240519541))).map Grid.toRows)
private def box27686_21_gram1162_run32 : Option (Grid 12) := box27686_21_gram1162_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1162_run32_eq : (box27686_21_gram1162_run0.bind (run row27686Orientation.signs 27 0x70627681608186b996b898b696756175817386717621984096b88675617587a185418621762184a0984061a597537653635240519541)) = box27686_21_gram1162_run32 := by decide +kernel

private theorem box27686_21_gram1162_run : box27686_21_gram1161_left.bind (run row27686Orientation.signs 59 0x70627681608186b996b898b696756175817386717621984096b88675617587a185418621762184a0984061a597537653635240519541a62184a0974021a761a58573a27382735273817321738073a6539143635287a150a1405150313270632043a787a35273a0735073a0726072a371537170313270) = box27686_21_gram1162_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x70627681608186b996b898b696756175817386717621984096b88675617587a185418621762184a0984061a597537653635240519541a62184a0974021a761a58573a27382735273817321738073a6539143635287a150a1405150313270632043a787a35273a0735073a0726072a371537170313270 box27686_21_gram1162_run0_eq (box27686_21_gram1162_run32_eq)

def box27686_21_gram1162 : Tree 12 := .close 59 0x70627681608186b996b898b696756175817386717621984096b88675617587a185418621762184a0984061a597537653635240519541a62184a0974021a761a58573a27382735273817321738073a6539143635287a150a1405150313270632043a787a35273a0735073a0726072a371537170313270
private theorem box27686_21_gram1162_checked : box27686_21_gram1162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1161_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1162_run (by decide +kernel)

private def box27686_21_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1161_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198406175817387a1762184a061a581739753a6537653635287a1405195415273217380739143327097402130632043a732a787a3a0735073a0726072a371537170313270))).map Grid.toRows)
private def box27686_21_gram1163_run0 : Option (Grid 12) := box27686_21_gram1163_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1163_run0_eq : (box27686_21_gram1161_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198406175817387a1762184a061a581739753a6537653635287a1405195415273217380739143327097402130632043a732a787a3a0735073a0726072a371537170313270)) = box27686_21_gram1163_run0 := by decide +kernel

private def box27686_21_gram1163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1163_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758671762198406175))).map Grid.toRows)
private def box27686_21_gram1163_run32 : Option (Grid 12) := box27686_21_gram1163_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1163_run32_eq : (box27686_21_gram1163_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758671762198406175)) = box27686_21_gram1163_run32 := by decide +kernel

private theorem box27686_21_gram1163_run : box27686_21_gram1161_right.bind (run row27686Orientation.signs 40 0x86b996b898b696758671762198406175817387a1762184a061a581739753a6537653635287a1405195415273217380739143327097402130632043a732a787a3a0735073a0726072a371537170313270) = box27686_21_gram1163_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b696758671762198406175817387a1762184a061a581739753a6537653635287a1405195415273217380739143327097402130632043a732a787a3a0735073a0726072a371537170313270 box27686_21_gram1163_run0_eq (box27686_21_gram1163_run32_eq)

def box27686_21_gram1163 : Tree 12 := .close 40 0x86b996b898b696758671762198406175817387a1762184a061a581739753a6537653635287a1405195415273217380739143327097402130632043a732a787a3a0735073a0726072a371537170313270
private theorem box27686_21_gram1163_checked : box27686_21_gram1163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1161_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1163_run (by decide +kernel)

def box27686_21_gram1161 : Tree 12 := .split 6 0x84a787a375a154a1a471a371 3 7 (95129900223887) box27686_21_gram1162 box27686_21_gram1163
private theorem box27686_21_gram1161_checked : box27686_21_gram1161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1153_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1161_run box27686_21_gram1161_left_eq box27686_21_gram1161_right_eq box27686_21_gram1162_checked box27686_21_gram1163_checked

def box27686_21_gram1153 : Tree 12 := .split 3 0x547176517031 1 10 (104969822908416) box27686_21_gram1154 box27686_21_gram1161
theorem box27686_21_gram1153_checked : box27686_21_gram1153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1137_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1153_run box27686_21_gram1153_left_eq box27686_21_gram1153_right_eq box27686_21_gram1154_checked box27686_21_gram1161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
