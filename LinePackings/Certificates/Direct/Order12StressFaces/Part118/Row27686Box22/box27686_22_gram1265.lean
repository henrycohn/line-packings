module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1249_right.bind (run row27686Orientation.signs 3 0xa974a4715471))).map Grid.toRows)
private def box27686_22_gram1265_run0 : Option (Grid 12) := box27686_22_gram1265_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1265_run0_eq : (box27686_22_gram1249_right.bind (run row27686Orientation.signs 3 0xa974a4715471)) = box27686_22_gram1265_run0 := by decide +kernel

private theorem box27686_22_gram1265_run : box27686_22_gram1249_right.bind (run row27686Orientation.signs 3 0xa974a4715471) = box27686_22_gram1265_run0 :=
  box27686_22_gram1265_run0_eq

private def box27686_22_gram1265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1265_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram1265_left : Option (Grid 12) := box27686_22_gram1265_leftRows.map Grid.ofRows
private theorem box27686_22_gram1265_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1265_run0 0 0 1 10 (105357406632722) false = box27686_22_gram1265_left := by decide +kernel

private def box27686_22_gram1265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1265_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram1265_right : Option (Grid 12) := box27686_22_gram1265_rightRows.map Grid.ofRows
private theorem box27686_22_gram1265_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1265_run0 0 0 1 10 (105357406632722) true = box27686_22_gram1265_right := by decide +kernel

private def box27686_22_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1265_left.bind (run row27686Orientation.signs 3 0x547175a154a1))).map Grid.toRows)
private def box27686_22_gram1266_run0 : Option (Grid 12) := box27686_22_gram1266_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1266_run0_eq : (box27686_22_gram1265_left.bind (run row27686Orientation.signs 3 0x547175a154a1)) = box27686_22_gram1266_run0 := by decide +kernel

private theorem box27686_22_gram1266_run : box27686_22_gram1265_left.bind (run row27686Orientation.signs 3 0x547175a154a1) = box27686_22_gram1266_run0 :=
  box27686_22_gram1266_run0_eq

private def box27686_22_gram1266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1266_run0 0 0 3 7 (95453350801911) false).map Grid.toRows)
private def box27686_22_gram1266_left : Option (Grid 12) := box27686_22_gram1266_leftRows.map Grid.ofRows
private theorem box27686_22_gram1266_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1266_run0 0 0 3 7 (95453350801911) false = box27686_22_gram1266_left := by decide +kernel

private def box27686_22_gram1266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1266_run0 0 0 3 7 (95453350801911) true).map Grid.toRows)
private def box27686_22_gram1266_right : Option (Grid 12) := box27686_22_gram1266_rightRows.map Grid.ofRows
private theorem box27686_22_gram1266_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1266_run0 0 0 3 7 (95453350801911) true = box27686_22_gram1266_right := by decide +kernel

private def box27686_22_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1266_left.bind (run row27686Orientation.signs 12 0x632052738173765387a14051327063205073607253717031))).map Grid.toRows)
private def box27686_22_gram1267_run0 : Option (Grid 12) := box27686_22_gram1267_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1267_run0_eq : (box27686_22_gram1266_left.bind (run row27686Orientation.signs 12 0x632052738173765387a14051327063205073607253717031)) = box27686_22_gram1267_run0 := by decide +kernel

private theorem box27686_22_gram1267_run : box27686_22_gram1266_left.bind (run row27686Orientation.signs 12 0x632052738173765387a14051327063205073607253717031) = box27686_22_gram1267_run0 :=
  box27686_22_gram1267_run0_eq

private def box27686_22_gram1267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1267_run0 0 0 1 7 (-31200358707072) false).map Grid.toRows)
private def box27686_22_gram1267_left : Option (Grid 12) := box27686_22_gram1267_leftRows.map Grid.ofRows
private theorem box27686_22_gram1267_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1267_run0 0 0 1 7 (-31200358707072) false = box27686_22_gram1267_left := by decide +kernel

private def box27686_22_gram1267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1267_run0 0 0 1 7 (-31200358707072) true).map Grid.toRows)
private def box27686_22_gram1267_right : Option (Grid 12) := box27686_22_gram1267_rightRows.map Grid.ofRows
private theorem box27686_22_gram1267_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1267_run0 0 0 1 7 (-31200358707072) true = box27686_22_gram1267_right := by decide +kernel

private def box27686_22_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1267_left.bind (run row27686Orientation.signs 32 0x64909680648086b996b864a59675867584939783857380739843954386716471547153714371405195415031762184a0983043a761a587a32173a0738073a6537653a0726072635287a175a1a4715471a37153717031))).map Grid.toRows)
private def box27686_22_gram1268_run0 : Option (Grid 12) := box27686_22_gram1268_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1268_run0_eq : (box27686_22_gram1267_left.bind (run row27686Orientation.signs 32 0x64909680648086b996b864a59675867584939783857380739843954386716471547153714371405195415031762184a0983043a761a587a32173a0738073a6537653a0726072635287a175a1a4715471a37153717031)) = box27686_22_gram1268_run0 := by decide +kernel

private def box27686_22_gram1268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1268_run0.bind (run row27686Orientation.signs 11 0x64909680648086b996b864a596758675849397838573))).map Grid.toRows)
private def box27686_22_gram1268_run32 : Option (Grid 12) := box27686_22_gram1268_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1268_run32_eq : (box27686_22_gram1268_run0.bind (run row27686Orientation.signs 11 0x64909680648086b996b864a596758675849397838573)) = box27686_22_gram1268_run32 := by decide +kernel

private theorem box27686_22_gram1268_run : box27686_22_gram1267_left.bind (run row27686Orientation.signs 43 0x64909680648086b996b864a59675867584939783857380739843954386716471547153714371405195415031762184a0983043a761a587a32173a0738073a6537653a0726072635287a175a1a4715471a37153717031) = box27686_22_gram1268_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x64909680648086b996b864a59675867584939783857380739843954386716471547153714371405195415031762184a0983043a761a587a32173a0738073a6537653a0726072635287a175a1a4715471a37153717031 box27686_22_gram1268_run0_eq (box27686_22_gram1268_run32_eq)

def box27686_22_gram1268 : Tree 12 := .close 43 0x64909680648086b996b864a59675867584939783857380739843954386716471547153714371405195415031762184a0983043a761a587a32173a0738073a6537653a0726072635287a175a1a4715471a37153717031
private theorem box27686_22_gram1268_checked : box27686_22_gram1268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1267_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1268_run (by decide +kernel)

private def box27686_22_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1267_right.bind (run row27686Orientation.signs 32 0x409898b696759783807397538671405195415031762184a096b8867561758673857381732173547153714051762198a03270a94061a587a32173a07380735073a65376539143a072635287a175a184715471a3716371537143717031))).map Grid.toRows)
private def box27686_22_gram1269_run0 : Option (Grid 12) := box27686_22_gram1269_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1269_run0_eq : (box27686_22_gram1267_right.bind (run row27686Orientation.signs 32 0x409898b696759783807397538671405195415031762184a096b8867561758673857381732173547153714051762198a03270a94061a587a32173a07380735073a65376539143a072635287a175a184715471a3716371537143717031)) = box27686_22_gram1269_run0 := by decide +kernel

private def box27686_22_gram1269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1269_run0.bind (run row27686Orientation.signs 14 0x409898b696759783807397538671405195415031762184a096b88675))).map Grid.toRows)
private def box27686_22_gram1269_run32 : Option (Grid 12) := box27686_22_gram1269_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1269_run32_eq : (box27686_22_gram1269_run0.bind (run row27686Orientation.signs 14 0x409898b696759783807397538671405195415031762184a096b88675)) = box27686_22_gram1269_run32 := by decide +kernel

private theorem box27686_22_gram1269_run : box27686_22_gram1267_right.bind (run row27686Orientation.signs 46 0x409898b696759783807397538671405195415031762184a096b8867561758673857381732173547153714051762198a03270a94061a587a32173a07380735073a65376539143a072635287a175a184715471a3716371537143717031) = box27686_22_gram1269_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x409898b696759783807397538671405195415031762184a096b8867561758673857381732173547153714051762198a03270a94061a587a32173a07380735073a65376539143a072635287a175a184715471a3716371537143717031 box27686_22_gram1269_run0_eq (box27686_22_gram1269_run32_eq)

def box27686_22_gram1269 : Tree 12 := .close 46 0x409898b696759783807397538671405195415031762184a096b8867561758673857381732173547153714051762198a03270a94061a587a32173a07380735073a65376539143a072635287a175a184715471a3716371537143717031
private theorem box27686_22_gram1269_checked : box27686_22_gram1269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1267_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1269_run (by decide +kernel)

def box27686_22_gram1267 : Tree 12 := .split 12 0x632052738173765387a14051327063205073607253717031 1 7 (-31200358707072) box27686_22_gram1268 box27686_22_gram1269
private theorem box27686_22_gram1267_checked : box27686_22_gram1267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1266_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1267_run box27686_22_gram1267_left_eq box27686_22_gram1267_right_eq box27686_22_gram1268_checked box27686_22_gram1269_checked

private def box27686_22_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1266_right.bind (run row27686Orientation.signs 8 0x40515031327087a35073a37153717031))).map Grid.toRows)
private def box27686_22_gram1270_run0 : Option (Grid 12) := box27686_22_gram1270_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1270_run0_eq : (box27686_22_gram1266_right.bind (run row27686Orientation.signs 8 0x40515031327087a35073a37153717031)) = box27686_22_gram1270_run0 := by decide +kernel

private theorem box27686_22_gram1270_run : box27686_22_gram1266_right.bind (run row27686Orientation.signs 8 0x40515031327087a35073a37153717031) = box27686_22_gram1270_run0 :=
  box27686_22_gram1270_run0_eq

private def box27686_22_gram1270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1270_run0 0 0 1 7 (-31200358707072) false).map Grid.toRows)
private def box27686_22_gram1270_left : Option (Grid 12) := box27686_22_gram1270_leftRows.map Grid.ofRows
private theorem box27686_22_gram1270_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1270_run0 0 0 1 7 (-31200358707072) false = box27686_22_gram1270_left := by decide +kernel

private def box27686_22_gram1270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1270_run0 0 0 1 7 (-31200358707072) true).map Grid.toRows)
private def box27686_22_gram1270_right : Option (Grid 12) := box27686_22_gram1270_rightRows.map Grid.ofRows
private theorem box27686_22_gram1270_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1270_run0 0 0 1 7 (-31200358707072) true = box27686_22_gram1270_right := by decide +kernel

private def box27686_22_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1270_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759753984386719541762184a0984061a5857321738073a6537653914363525471537143713270632084a743a787a35273a073a072607275a1a471a37153717031))).map Grid.toRows)
private def box27686_22_gram1271_run0 : Option (Grid 12) := box27686_22_gram1271_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1271_run0_eq : (box27686_22_gram1270_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759753984386719541762184a0984061a5857321738073a6537653914363525471537143713270632084a743a787a35273a073a072607275a1a471a37153717031)) = box27686_22_gram1271_run0 := by decide +kernel

private def box27686_22_gram1271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1271_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967586756375))).map Grid.toRows)
private def box27686_22_gram1271_run32 : Option (Grid 12) := box27686_22_gram1271_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1271_run32_eq : (box27686_22_gram1271_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967586756375)) = box27686_22_gram1271_run32 := by decide +kernel

private theorem box27686_22_gram1271_run : box27686_22_gram1270_left.bind (run row27686Orientation.signs 39 0x63b996b8b39898b69675867563759753984386719541762184a0984061a5857321738073a6537653914363525471537143713270632084a743a787a35273a073a072607275a1a471a37153717031) = box27686_22_gram1271_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b69675867563759753984386719541762184a0984061a5857321738073a6537653914363525471537143713270632084a743a787a35273a073a072607275a1a471a37153717031 box27686_22_gram1271_run0_eq (box27686_22_gram1271_run32_eq)

def box27686_22_gram1271 : Tree 12 := .close 39 0x63b996b8b39898b69675867563759753984386719541762184a0984061a5857321738073a6537653914363525471537143713270632084a743a787a35273a073a072607275a1a471a37153717031
private theorem box27686_22_gram1271_checked : box27686_22_gram1271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1270_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1271_run (by decide +kernel)

private def box27686_22_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1270_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978395417621984021a786a561a58573a27321738073a653765391436352547153714051503184a03270632043a732a787a35273a0738073a072607275a184715471a371537143717031))).map Grid.toRows)
private def box27686_22_gram1272_run0 : Option (Grid 12) := box27686_22_gram1272_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1272_run0_eq : (box27686_22_gram1270_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978395417621984021a786a561a58573a27321738073a653765391436352547153714051503184a03270632043a732a787a35273a0738073a072607275a184715471a371537143717031)) = box27686_22_gram1272_run0 := by decide +kernel

private def box27686_22_gram1272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1272_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696758675978395417621984021a7))).map Grid.toRows)
private def box27686_22_gram1272_run32 : Option (Grid 12) := box27686_22_gram1272_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1272_run32_eq : (box27686_22_gram1272_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696758675978395417621984021a7)) = box27686_22_gram1272_run32 := by decide +kernel

private theorem box27686_22_gram1272_run : box27686_22_gram1270_right.bind (run row27686Orientation.signs 42 0x86b996b898b696758675978395417621984021a786a561a58573a27321738073a653765391436352547153714051503184a03270632043a732a787a35273a0738073a072607275a184715471a371537143717031) = box27686_22_gram1272_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b696758675978395417621984021a786a561a58573a27321738073a653765391436352547153714051503184a03270632043a732a787a35273a0738073a072607275a184715471a371537143717031 box27686_22_gram1272_run0_eq (box27686_22_gram1272_run32_eq)

def box27686_22_gram1272 : Tree 12 := .close 42 0x86b996b898b696758675978395417621984021a786a561a58573a27321738073a653765391436352547153714051503184a03270632043a732a787a35273a0738073a072607275a184715471a371537143717031
private theorem box27686_22_gram1272_checked : box27686_22_gram1272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1270_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1272_run (by decide +kernel)

def box27686_22_gram1270 : Tree 12 := .split 8 0x40515031327087a35073a37153717031 1 7 (-31200358707072) box27686_22_gram1271 box27686_22_gram1272
private theorem box27686_22_gram1270_checked : box27686_22_gram1270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1266_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1270_run box27686_22_gram1270_left_eq box27686_22_gram1270_right_eq box27686_22_gram1271_checked box27686_22_gram1272_checked

def box27686_22_gram1266 : Tree 12 := .split 3 0x547175a154a1 3 7 (95453350801911) box27686_22_gram1267 box27686_22_gram1270
private theorem box27686_22_gram1266_checked : box27686_22_gram1266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1265_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1266_run box27686_22_gram1266_left_eq box27686_22_gram1266_right_eq box27686_22_gram1267_checked box27686_22_gram1270_checked

private def box27686_22_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1265_right.bind (run row27686Orientation.signs 5 0x84a787a375a154a1a371))).map Grid.toRows)
private def box27686_22_gram1273_run0 : Option (Grid 12) := box27686_22_gram1273_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1273_run0_eq : (box27686_22_gram1265_right.bind (run row27686Orientation.signs 5 0x84a787a375a154a1a371)) = box27686_22_gram1273_run0 := by decide +kernel

private theorem box27686_22_gram1273_run : box27686_22_gram1265_right.bind (run row27686Orientation.signs 5 0x84a787a375a154a1a371) = box27686_22_gram1273_run0 :=
  box27686_22_gram1273_run0_eq

private def box27686_22_gram1273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1273_run0 0 0 3 7 (95453350801911) false).map Grid.toRows)
private def box27686_22_gram1273_left : Option (Grid 12) := box27686_22_gram1273_leftRows.map Grid.ofRows
private theorem box27686_22_gram1273_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1273_run0 0 0 3 7 (95453350801911) false = box27686_22_gram1273_left := by decide +kernel

private def box27686_22_gram1273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1273_run0 0 0 3 7 (95453350801911) true).map Grid.toRows)
private def box27686_22_gram1273_right : Option (Grid 12) := box27686_22_gram1273_rightRows.map Grid.ofRows
private theorem box27686_22_gram1273_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1273_run0 0 0 3 7 (95453350801911) true = box27686_22_gram1273_right := by decide +kernel

private def box27686_22_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1273_left.bind (run row27686Orientation.signs 32 0xa09898b6a07380a2a382967186718261762186b996b898b6967561758671762161757621984061a5a62161a5a62184a0a940974061a59753a6537653635240519541632021a7a27382735273817321738073914387a150a15031327043a787a3a0735073a0726072a37153717031))).map Grid.toRows)
private def box27686_22_gram1274_run0 : Option (Grid 12) := box27686_22_gram1274_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1274_run0_eq : (box27686_22_gram1273_left.bind (run row27686Orientation.signs 32 0xa09898b6a07380a2a382967186718261762186b996b898b6967561758671762161757621984061a5a62161a5a62184a0a940974061a59753a6537653635240519541632021a7a27382735273817321738073914387a150a15031327043a787a3a0735073a0726072a37153717031)) = box27686_22_gram1274_run0 := by decide +kernel

private def box27686_22_gram1274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1274_run0.bind (run row27686Orientation.signs 23 0xa09898b6a07380a2a382967186718261762186b996b898b6967561758671762161757621984061a5a62161a5a621))).map Grid.toRows)
private def box27686_22_gram1274_run32 : Option (Grid 12) := box27686_22_gram1274_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1274_run32_eq : (box27686_22_gram1274_run0.bind (run row27686Orientation.signs 23 0xa09898b6a07380a2a382967186718261762186b996b898b6967561758671762161757621984061a5a62161a5a621)) = box27686_22_gram1274_run32 := by decide +kernel

private theorem box27686_22_gram1274_run : box27686_22_gram1273_left.bind (run row27686Orientation.signs 55 0xa09898b6a07380a2a382967186718261762186b996b898b6967561758671762161757621984061a5a62161a5a62184a0a940974061a59753a6537653635240519541632021a7a27382735273817321738073914387a150a15031327043a787a3a0735073a0726072a37153717031) = box27686_22_gram1274_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa09898b6a07380a2a382967186718261762186b996b898b6967561758671762161757621984061a5a62161a5a62184a0a940974061a59753a6537653635240519541632021a7a27382735273817321738073914387a150a15031327043a787a3a0735073a0726072a37153717031 box27686_22_gram1274_run0_eq (box27686_22_gram1274_run32_eq)

def box27686_22_gram1274 : Tree 12 := .close 55 0xa09898b6a07380a2a382967186718261762186b996b898b6967561758671762161757621984061a5a62161a5a62184a0a940974061a59753a6537653635240519541632021a7a27382735273817321738073914387a150a15031327043a787a3a0735073a0726072a37153717031
private theorem box27686_22_gram1274_checked : box27686_22_gram1274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1273_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1274_run (by decide +kernel)

private def box27686_22_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1273_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586717621984061758173762184a0974061a59753a653765363522130632021a7a27352738073405195415031327032a787a3a07350739143a0726072a371537143717031))).map Grid.toRows)
private def box27686_22_gram1275_run0 : Option (Grid 12) := box27686_22_gram1275_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1275_run0_eq : (box27686_22_gram1273_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586717621984061758173762184a0974061a59753a653765363522130632021a7a27352738073405195415031327032a787a3a07350739143a0726072a371537143717031)) = box27686_22_gram1275_run0 := by decide +kernel

private def box27686_22_gram1275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1275_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967586717621))).map Grid.toRows)
private def box27686_22_gram1275_run32 : Option (Grid 12) := box27686_22_gram1275_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1275_run32_eq : (box27686_22_gram1275_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967586717621)) = box27686_22_gram1275_run32 := by decide +kernel

private theorem box27686_22_gram1275_run : box27686_22_gram1273_right.bind (run row27686Orientation.signs 38 0x86b996b898b6967586717621984061758173762184a0974061a59753a653765363522130632021a7a27352738073405195415031327032a787a3a07350739143a0726072a371537143717031) = box27686_22_gram1275_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b6967586717621984061758173762184a0974061a59753a653765363522130632021a7a27352738073405195415031327032a787a3a07350739143a0726072a371537143717031 box27686_22_gram1275_run0_eq (box27686_22_gram1275_run32_eq)

def box27686_22_gram1275 : Tree 12 := .close 38 0x86b996b898b6967586717621984061758173762184a0974061a59753a653765363522130632021a7a27352738073405195415031327032a787a3a07350739143a0726072a371537143717031
private theorem box27686_22_gram1275_checked : box27686_22_gram1275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1273_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1275_run (by decide +kernel)

def box27686_22_gram1273 : Tree 12 := .split 5 0x84a787a375a154a1a371 3 7 (95453350801911) box27686_22_gram1274 box27686_22_gram1275
private theorem box27686_22_gram1273_checked : box27686_22_gram1273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1265_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1273_run box27686_22_gram1273_left_eq box27686_22_gram1273_right_eq box27686_22_gram1274_checked box27686_22_gram1275_checked

def box27686_22_gram1265 : Tree 12 := .split 3 0xa974a4715471 1 10 (105357406632722) box27686_22_gram1266 box27686_22_gram1273
theorem box27686_22_gram1265_checked : box27686_22_gram1265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1249_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1265_run box27686_22_gram1265_left_eq box27686_22_gram1265_right_eq box27686_22_gram1266_checked box27686_22_gram1273_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
