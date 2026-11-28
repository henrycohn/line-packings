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
private def box27686_19_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1052_right.bind (run row27686Orientation.signs 5 0x3270a273a07254717031))).map Grid.toRows)
private def box27686_19_gram1066_run0 : Option (Grid 12) := box27686_19_gram1066_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1066_run0_eq : (box27686_19_gram1052_right.bind (run row27686Orientation.signs 5 0x3270a273a07254717031)) = box27686_19_gram1066_run0 := by decide +kernel

private theorem box27686_19_gram1066_run : box27686_19_gram1052_right.bind (run row27686Orientation.signs 5 0x3270a273a07254717031) = box27686_19_gram1066_run0 :=
  box27686_19_gram1066_run0_eq

private def box27686_19_gram1066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1066_run0 0 0 1 10 (104195473702612) false).map Grid.toRows)
private def box27686_19_gram1066_left : Option (Grid 12) := box27686_19_gram1066_leftRows.map Grid.ofRows
private theorem box27686_19_gram1066_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1066_run0 0 0 1 10 (104195473702612) false = box27686_19_gram1066_left := by decide +kernel

private def box27686_19_gram1066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1066_run0 0 0 1 10 (104195473702612) true).map Grid.toRows)
private def box27686_19_gram1066_right : Option (Grid 12) := box27686_19_gram1066_rightRows.map Grid.ofRows
private theorem box27686_19_gram1066_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1066_run0 0 0 1 10 (104195473702612) true = box27686_19_gram1066_right := by decide +kernel

private def box27686_19_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1066_left.bind (run row27686Orientation.signs 5 0x547187a175a154a1a471))).map Grid.toRows)
private def box27686_19_gram1067_run0 : Option (Grid 12) := box27686_19_gram1067_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1067_run0_eq : (box27686_19_gram1066_left.bind (run row27686Orientation.signs 5 0x547187a175a154a1a471)) = box27686_19_gram1067_run0 := by decide +kernel

private theorem box27686_19_gram1067_run : box27686_19_gram1066_left.bind (run row27686Orientation.signs 5 0x547187a175a154a1a471) = box27686_19_gram1067_run0 :=
  box27686_19_gram1067_run0_eq

private def box27686_19_gram1067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1067_run0 0 0 3 7 (106379365111458) false).map Grid.toRows)
private def box27686_19_gram1067_left : Option (Grid 12) := box27686_19_gram1067_leftRows.map Grid.ofRows
private theorem box27686_19_gram1067_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1067_run0 0 0 3 7 (106379365111458) false = box27686_19_gram1067_left := by decide +kernel

private def box27686_19_gram1067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1067_run0 0 0 3 7 (106379365111458) true).map Grid.toRows)
private def box27686_19_gram1067_right : Option (Grid 12) := box27686_19_gram1067_rightRows.map Grid.ofRows
private theorem box27686_19_gram1067_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1067_run0 0 0 3 7 (106379365111458) true = box27686_19_gram1067_right := by decide +kernel

private def box27686_19_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1067_left.bind (run row27686Orientation.signs 14 0x84a08490405150a1327063202173a07380735073a0726072a3717031))).map Grid.toRows)
private def box27686_19_gram1068_run0 : Option (Grid 12) := box27686_19_gram1068_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1068_run0_eq : (box27686_19_gram1067_left.bind (run row27686Orientation.signs 14 0x84a08490405150a1327063202173a07380735073a0726072a3717031)) = box27686_19_gram1068_run0 := by decide +kernel

private theorem box27686_19_gram1068_run : box27686_19_gram1067_left.bind (run row27686Orientation.signs 14 0x84a08490405150a1327063202173a07380735073a0726072a3717031) = box27686_19_gram1068_run0 :=
  box27686_19_gram1068_run0_eq

private def box27686_19_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1068_run0 0 0 1 7 (-29599474226615) false).map Grid.toRows)
private def box27686_19_gram1068_left : Option (Grid 12) := box27686_19_gram1068_leftRows.map Grid.ofRows
private theorem box27686_19_gram1068_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1068_run0 0 0 1 7 (-29599474226615) false = box27686_19_gram1068_left := by decide +kernel

private def box27686_19_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1068_run0 0 0 1 7 (-29599474226615) true).map Grid.toRows)
private def box27686_19_gram1068_right : Option (Grid 12) := box27686_19_gram1068_rightRows.map Grid.ofRows
private theorem box27686_19_gram1068_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1068_run0 0 0 1 7 (-29599474226615) true = box27686_19_gram1068_right := by decide +kernel

private def box27686_19_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1068_left.bind (run row27686Orientation.signs 32 0x98b6967586759753984395418541762184a096b821a761a5849397838573a273817321738073a6539843914363525471537143714051503198a084a03270a9408640632043a732a787a35273a0738073765364536472a072607287a175a184a142a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_19_gram1069_run0 : Option (Grid 12) := box27686_19_gram1069_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1069_run0_eq : (box27686_19_gram1068_left.bind (run row27686Orientation.signs 32 0x98b6967586759753984395418541762184a096b821a761a5849397838573a273817321738073a6539843914363525471537143714051503198a084a03270a9408640632043a732a787a35273a0738073765364536472a072607287a175a184a142a1a4715471a3716371537143717031)) = box27686_19_gram1069_run0 := by decide +kernel

private def box27686_19_gram1069_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1069_run0.bind (run row27686Orientation.signs 24 0x98b6967586759753984395418541762184a096b821a761a5849397838573a273817321738073a6539843914363525471))).map Grid.toRows)
private def box27686_19_gram1069_run32 : Option (Grid 12) := box27686_19_gram1069_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1069_run32_eq : (box27686_19_gram1069_run0.bind (run row27686Orientation.signs 24 0x98b6967586759753984395418541762184a096b821a761a5849397838573a273817321738073a6539843914363525471)) = box27686_19_gram1069_run32 := by decide +kernel

private theorem box27686_19_gram1069_run : box27686_19_gram1068_left.bind (run row27686Orientation.signs 56 0x98b6967586759753984395418541762184a096b821a761a5849397838573a273817321738073a6539843914363525471537143714051503198a084a03270a9408640632043a732a787a35273a0738073765364536472a072607287a175a184a142a1a4715471a3716371537143717031) = box27686_19_gram1069_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x98b6967586759753984395418541762184a096b821a761a5849397838573a273817321738073a6539843914363525471537143714051503198a084a03270a9408640632043a732a787a35273a0738073765364536472a072607287a175a184a142a1a4715471a3716371537143717031 box27686_19_gram1069_run0_eq (box27686_19_gram1069_run32_eq)

def box27686_19_gram1069 : Tree 12 := .close 56 0x98b6967586759753984395418541762184a096b821a761a5849397838573a273817321738073a6539843914363525471537143714051503198a084a03270a9408640632043a732a787a35273a0738073765364536472a072607287a175a184a142a1a4715471a3716371537143717031
private theorem box27686_19_gram1069_checked : box27686_19_gram1069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1068_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1069_run (by decide +kernel)

private def box27686_19_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1068_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637595418621762182a09840213021a761a597838573a2738073a65376539143635254715371405184a03270984032a787a35273a073a07275a15471a371537143717031))).map Grid.toRows)
private def box27686_19_gram1070_run0 : Option (Grid 12) := box27686_19_gram1070_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1070_run0_eq : (box27686_19_gram1068_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637595418621762182a09840213021a761a597838573a2738073a65376539143635254715371405184a03270984032a787a35273a073a07275a15471a371537143717031)) = box27686_19_gram1070_run0 := by decide +kernel

private def box27686_19_gram1070_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1070_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69675867563759541))).map Grid.toRows)
private def box27686_19_gram1070_run32 : Option (Grid 12) := box27686_19_gram1070_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1070_run32_eq : (box27686_19_gram1070_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69675867563759541)) = box27686_19_gram1070_run32 := by decide +kernel

private theorem box27686_19_gram1070_run : box27686_19_gram1068_right.bind (run row27686Orientation.signs 40 0x63b996b8b39898b696758675637595418621762182a09840213021a761a597838573a2738073a65376539143635254715371405184a03270984032a787a35273a073a07275a15471a371537143717031) = box27686_19_gram1070_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b696758675637595418621762182a09840213021a761a597838573a2738073a65376539143635254715371405184a03270984032a787a35273a073a07275a15471a371537143717031 box27686_19_gram1070_run0_eq (box27686_19_gram1070_run32_eq)

def box27686_19_gram1070 : Tree 12 := .close 40 0x63b996b8b39898b696758675637595418621762182a09840213021a761a597838573a2738073a65376539143635254715371405184a03270984032a787a35273a073a07275a15471a371537143717031
private theorem box27686_19_gram1070_checked : box27686_19_gram1070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1068_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1070_run (by decide +kernel)

def box27686_19_gram1068 : Tree 12 := .split 14 0x84a08490405150a1327063202173a07380735073a0726072a3717031 1 7 (-29599474226615) box27686_19_gram1069 box27686_19_gram1070
private theorem box27686_19_gram1068_checked : box27686_19_gram1068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1067_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1068_run box27686_19_gram1068_left_eq box27686_19_gram1068_right_eq box27686_19_gram1069_checked box27686_19_gram1070_checked

private def box27686_19_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1067_right.bind (run row27686Orientation.signs 21 0x84a08490439021a77653a27140512130632050a13270983032a7a07380735073a0726072a37153717031))).map Grid.toRows)
private def box27686_19_gram1071_run0 : Option (Grid 12) := box27686_19_gram1071_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1071_run0_eq : (box27686_19_gram1067_right.bind (run row27686Orientation.signs 21 0x84a08490439021a77653a27140512130632050a13270983032a7a07380735073a0726072a37153717031)) = box27686_19_gram1071_run0 := by decide +kernel

private theorem box27686_19_gram1071_run : box27686_19_gram1067_right.bind (run row27686Orientation.signs 21 0x84a08490439021a77653a27140512130632050a13270983032a7a07380735073a0726072a37153717031) = box27686_19_gram1071_run0 :=
  box27686_19_gram1071_run0_eq

private def box27686_19_gram1071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1071_run0 0 0 1 7 (-29599474226615) false).map Grid.toRows)
private def box27686_19_gram1071_left : Option (Grid 12) := box27686_19_gram1071_leftRows.map Grid.ofRows
private theorem box27686_19_gram1071_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1071_run0 0 0 1 7 (-29599474226615) false = box27686_19_gram1071_left := by decide +kernel

private def box27686_19_gram1071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1071_run0 0 0 1 7 (-29599474226615) true).map Grid.toRows)
private def box27686_19_gram1071_right : Option (Grid 12) := box27686_19_gram1071_rightRows.map Grid.ofRows
private theorem box27686_19_gram1071_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1071_run0 0 0 1 7 (-29599474226615) true = box27686_19_gram1071_right := by decide +kernel

private def box27686_19_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1071_left.bind (run row27686Orientation.signs 32 0x2186867561758541762182a0213086b996b821a761a581738073a65398439672635252a1857153714371a271973184a092a03270a9408640213043a732a721a787a3a9835273a0738073645391436472a072607287a175a184a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_19_gram1072_run0 : Option (Grid 12) := box27686_19_gram1072_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1072_run0_eq : (box27686_19_gram1071_left.bind (run row27686Orientation.signs 32 0x2186867561758541762182a0213086b996b821a761a581738073a65398439672635252a1857153714371a271973184a092a03270a9408640213043a732a721a787a3a9835273a0738073645391436472a072607287a175a184a1a4715471a371637153714371a2717031)) = box27686_19_gram1072_run0 := by decide +kernel

private def box27686_19_gram1072_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1072_run0.bind (run row27686Orientation.signs 21 0x2186867561758541762182a0213086b996b821a761a581738073a65398439672635252a1857153714371))).map Grid.toRows)
private def box27686_19_gram1072_run32 : Option (Grid 12) := box27686_19_gram1072_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1072_run32_eq : (box27686_19_gram1072_run0.bind (run row27686Orientation.signs 21 0x2186867561758541762182a0213086b996b821a761a581738073a65398439672635252a1857153714371)) = box27686_19_gram1072_run32 := by decide +kernel

private theorem box27686_19_gram1072_run : box27686_19_gram1071_left.bind (run row27686Orientation.signs 53 0x2186867561758541762182a0213086b996b821a761a581738073a65398439672635252a1857153714371a271973184a092a03270a9408640213043a732a721a787a3a9835273a0738073645391436472a072607287a175a184a1a4715471a371637153714371a2717031) = box27686_19_gram1072_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x2186867561758541762182a0213086b996b821a761a581738073a65398439672635252a1857153714371a271973184a092a03270a9408640213043a732a721a787a3a9835273a0738073645391436472a072607287a175a184a1a4715471a371637153714371a2717031 box27686_19_gram1072_run0_eq (box27686_19_gram1072_run32_eq)

def box27686_19_gram1072 : Tree 12 := .close 53 0x2186867561758541762182a0213086b996b821a761a581738073a65398439672635252a1857153714371a271973184a092a03270a9408640213043a732a721a787a3a9835273a0738073645391436472a072607287a175a184a1a4715471a371637153714371a2717031
private theorem box27686_19_gram1072_checked : box27686_19_gram1072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1071_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1072_run (by decide +kernel)

private def box27686_19_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1071_right.bind (run row27686Orientation.signs 32 0x862182a02130321086b996b821a798b6967586756175978386738573817380735371a27197419541762198a0a94021306120321032a721a787a3a983a073765391439043a072607275a15471a371637153714371a2717031))).map Grid.toRows)
private def box27686_19_gram1073_run0 : Option (Grid 12) := box27686_19_gram1073_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1073_run0_eq : (box27686_19_gram1071_right.bind (run row27686Orientation.signs 32 0x862182a02130321086b996b821a798b6967586756175978386738573817380735371a27197419541762198a0a94021306120321032a721a787a3a983a073765391439043a072607275a15471a371637153714371a2717031)) = box27686_19_gram1073_run0 := by decide +kernel

private def box27686_19_gram1073_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1073_run0.bind (run row27686Orientation.signs 12 0x862182a02130321086b996b821a798b69675867561759783))).map Grid.toRows)
private def box27686_19_gram1073_run32 : Option (Grid 12) := box27686_19_gram1073_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1073_run32_eq : (box27686_19_gram1073_run0.bind (run row27686Orientation.signs 12 0x862182a02130321086b996b821a798b69675867561759783)) = box27686_19_gram1073_run32 := by decide +kernel

private theorem box27686_19_gram1073_run : box27686_19_gram1071_right.bind (run row27686Orientation.signs 44 0x862182a02130321086b996b821a798b6967586756175978386738573817380735371a27197419541762198a0a94021306120321032a721a787a3a983a073765391439043a072607275a15471a371637153714371a2717031) = box27686_19_gram1073_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x862182a02130321086b996b821a798b6967586756175978386738573817380735371a27197419541762198a0a94021306120321032a721a787a3a983a073765391439043a072607275a15471a371637153714371a2717031 box27686_19_gram1073_run0_eq (box27686_19_gram1073_run32_eq)

def box27686_19_gram1073 : Tree 12 := .close 44 0x862182a02130321086b996b821a798b6967586756175978386738573817380735371a27197419541762198a0a94021306120321032a721a787a3a983a073765391439043a072607275a15471a371637153714371a2717031
private theorem box27686_19_gram1073_checked : box27686_19_gram1073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1071_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1073_run (by decide +kernel)

def box27686_19_gram1071 : Tree 12 := .split 21 0x84a08490439021a77653a27140512130632050a13270983032a7a07380735073a0726072a37153717031 1 7 (-29599474226615) box27686_19_gram1072 box27686_19_gram1073
private theorem box27686_19_gram1071_checked : box27686_19_gram1071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1067_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1071_run box27686_19_gram1071_left_eq box27686_19_gram1071_right_eq box27686_19_gram1072_checked box27686_19_gram1073_checked

def box27686_19_gram1067 : Tree 12 := .split 5 0x547187a175a154a1a471 3 7 (106379365111458) box27686_19_gram1068 box27686_19_gram1071
private theorem box27686_19_gram1067_checked : box27686_19_gram1067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1066_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1067_run box27686_19_gram1067_left_eq box27686_19_gram1067_right_eq box27686_19_gram1068_checked box27686_19_gram1071_checked

private def box27686_19_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1066_right.bind (run row27686Orientation.signs 32 0x2130321021a7a2712130321021a7a2712130321021a7a2712130321021a776a2a2712130321021a7a2712130321021a7a2714051503121a75371a2718490213032a78073507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_19_gram1074_run0 : Option (Grid 12) := box27686_19_gram1074_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1074_run0_eq : (box27686_19_gram1066_right.bind (run row27686Orientation.signs 32 0x2130321021a7a2712130321021a7a2712130321021a7a2712130321021a776a2a2712130321021a7a2712130321021a7a2714051503121a75371a2718490213032a78073507387a175a154a150a1a471a371)) = box27686_19_gram1074_run0 := by decide +kernel

private def box27686_19_gram1074_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1074_run0.bind (run row27686Orientation.signs 9 0x2130321021a7a2712130321021a7a2712130))).map Grid.toRows)
private def box27686_19_gram1074_run32 : Option (Grid 12) := box27686_19_gram1074_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1074_run32_eq : (box27686_19_gram1074_run0.bind (run row27686Orientation.signs 9 0x2130321021a7a2712130321021a7a2712130)) = box27686_19_gram1074_run32 := by decide +kernel

private theorem box27686_19_gram1074_run : box27686_19_gram1066_right.bind (run row27686Orientation.signs 41 0x2130321021a7a2712130321021a7a2712130321021a7a2712130321021a776a2a2712130321021a7a2712130321021a7a2714051503121a75371a2718490213032a78073507387a175a154a150a1a471a371) = box27686_19_gram1074_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x2130321021a7a2712130321021a7a2712130321021a7a2712130321021a776a2a2712130321021a7a2712130321021a7a2714051503121a75371a2718490213032a78073507387a175a154a150a1a471a371 box27686_19_gram1074_run0_eq (box27686_19_gram1074_run32_eq)

private def box27686_19_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1074_run32 0 0 3 7 (106379365111458) false).map Grid.toRows)
private def box27686_19_gram1074_left : Option (Grid 12) := box27686_19_gram1074_leftRows.map Grid.ofRows
private theorem box27686_19_gram1074_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1074_run32 0 0 3 7 (106379365111458) false = box27686_19_gram1074_left := by decide +kernel

private def box27686_19_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1074_run32 0 0 3 7 (106379365111458) true).map Grid.toRows)
private def box27686_19_gram1074_right : Option (Grid 12) := box27686_19_gram1074_rightRows.map Grid.ofRows
private theorem box27686_19_gram1074_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1074_run32 0 0 3 7 (106379365111458) true = box27686_19_gram1074_right := by decide +kernel

private def box27686_19_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1074_left.bind (run row27686Orientation.signs 32 0x862182a02130321086b996b821a798b6967586756175827397538671a27195418541762184a098402130321021a761a59783857380739143a271a62198a084a0a94021306120321043a732a721a787a3a0738073a0726072a3715371a271703121303210))).map Grid.toRows)
private def box27686_19_gram1075_run0 : Option (Grid 12) := box27686_19_gram1075_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1075_run0_eq : (box27686_19_gram1074_left.bind (run row27686Orientation.signs 32 0x862182a02130321086b996b821a798b6967586756175827397538671a27195418541762184a098402130321021a761a59783857380739143a271a62198a084a0a94021306120321043a732a721a787a3a0738073a0726072a3715371a271703121303210)) = box27686_19_gram1075_run0 := by decide +kernel

private def box27686_19_gram1075_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1075_run0.bind (run row27686Orientation.signs 18 0x862182a02130321086b996b821a798b6967586756175827397538671a271954185417621))).map Grid.toRows)
private def box27686_19_gram1075_run32 : Option (Grid 12) := box27686_19_gram1075_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1075_run32_eq : (box27686_19_gram1075_run0.bind (run row27686Orientation.signs 18 0x862182a02130321086b996b821a798b6967586756175827397538671a271954185417621)) = box27686_19_gram1075_run32 := by decide +kernel

private theorem box27686_19_gram1075_run : box27686_19_gram1074_left.bind (run row27686Orientation.signs 50 0x862182a02130321086b996b821a798b6967586756175827397538671a27195418541762184a098402130321021a761a59783857380739143a271a62198a084a0a94021306120321043a732a721a787a3a0738073a0726072a3715371a271703121303210) = box27686_19_gram1075_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x862182a02130321086b996b821a798b6967586756175827397538671a27195418541762184a098402130321021a761a59783857380739143a271a62198a084a0a94021306120321043a732a721a787a3a0738073a0726072a3715371a271703121303210 box27686_19_gram1075_run0_eq (box27686_19_gram1075_run32_eq)

def box27686_19_gram1075 : Tree 12 := .close 50 0x862182a02130321086b996b821a798b6967586756175827397538671a27195418541762184a098402130321021a761a59783857380739143a271a62198a084a0a94021306120321043a732a721a787a3a0738073a0726072a3715371a271703121303210
private theorem box27686_19_gram1075_checked : box27686_19_gram1075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1074_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1075_run (by decide +kernel)

private def box27686_19_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1074_right.bind (run row27686Orientation.signs 18 0x2186617582a3a273a37286217621a3212130321021a78273615252a1a271213032a7a371))).map Grid.toRows)
private def box27686_19_gram1076_run0 : Option (Grid 12) := box27686_19_gram1076_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1076_run0_eq : (box27686_19_gram1074_right.bind (run row27686Orientation.signs 18 0x2186617582a3a273a37286217621a3212130321021a78273615252a1a271213032a7a371)) = box27686_19_gram1076_run0 := by decide +kernel

private theorem box27686_19_gram1076_run : box27686_19_gram1074_right.bind (run row27686Orientation.signs 18 0x2186617582a3a273a37286217621a3212130321021a78273615252a1a271213032a7a371) = box27686_19_gram1076_run0 :=
  box27686_19_gram1076_run0_eq

def box27686_19_gram1076 : Tree 12 := .close 18 0x2186617582a3a273a37286217621a3212130321021a78273615252a1a271213032a7a371
private theorem box27686_19_gram1076_checked : box27686_19_gram1076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1074_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1076_run (by decide +kernel)

def box27686_19_gram1074 : Tree 12 := .split 41 0x2130321021a7a2712130321021a7a2712130321021a7a2712130321021a776a2a2712130321021a7a2712130321021a7a2714051503121a75371a2718490213032a78073507387a175a154a150a1a471a371 3 7 (106379365111458) box27686_19_gram1075 box27686_19_gram1076
private theorem box27686_19_gram1074_checked : box27686_19_gram1074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1066_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1074_run box27686_19_gram1074_left_eq box27686_19_gram1074_right_eq box27686_19_gram1075_checked box27686_19_gram1076_checked

def box27686_19_gram1066 : Tree 12 := .split 5 0x3270a273a07254717031 1 10 (104195473702612) box27686_19_gram1067 box27686_19_gram1074
theorem box27686_19_gram1066_checked : box27686_19_gram1066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1052_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1066_run box27686_19_gram1066_left_eq box27686_19_gram1066_right_eq box27686_19_gram1067_checked box27686_19_gram1074_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
