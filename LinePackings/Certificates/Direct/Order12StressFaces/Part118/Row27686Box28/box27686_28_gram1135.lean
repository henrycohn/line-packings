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
private def box27686_28_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1134_left.bind (run row27686Orientation.signs 2 0xa073a371))).map Grid.toRows)
private def box27686_28_gram1135_run0 : Option (Grid 12) := box27686_28_gram1135_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1135_run0_eq : (box27686_28_gram1134_left.bind (run row27686Orientation.signs 2 0xa073a371)) = box27686_28_gram1135_run0 := by decide +kernel

private theorem box27686_28_gram1135_run : box27686_28_gram1134_left.bind (run row27686Orientation.signs 2 0xa073a371) = box27686_28_gram1135_run0 :=
  box27686_28_gram1135_run0_eq

private def box27686_28_gram1135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1135_run0 0 0 1 7 (-50995752594271) false).map Grid.toRows)
private def box27686_28_gram1135_left : Option (Grid 12) := box27686_28_gram1135_leftRows.map Grid.ofRows
private theorem box27686_28_gram1135_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1135_run0 0 0 1 7 (-50995752594271) false = box27686_28_gram1135_left := by decide +kernel

private def box27686_28_gram1135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1135_run0 0 0 1 7 (-50995752594271) true).map Grid.toRows)
private def box27686_28_gram1135_right : Option (Grid 12) := box27686_28_gram1135_rightRows.map Grid.ofRows
private theorem box27686_28_gram1135_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1135_run0 0 0 1 7 (-50995752594271) true = box27686_28_gram1135_right := by decide +kernel

private def box27686_28_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1135_left.bind (run row27686Orientation.signs 26 0x719891749783817387a19731981071949174819397839173807387a180918190981091749783984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_28_gram1136_run0 : Option (Grid 12) := box27686_28_gram1136_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1136_run0_eq : (box27686_28_gram1135_left.bind (run row27686Orientation.signs 26 0x719891749783817387a19731981071949174819397839173807387a180918190981091749783984084a7807387a1a47184717031)) = box27686_28_gram1136_run0 := by decide +kernel

private theorem box27686_28_gram1136_run : box27686_28_gram1135_left.bind (run row27686Orientation.signs 26 0x719891749783817387a19731981071949174819397839173807387a180918190981091749783984084a7807387a1a47184717031) = box27686_28_gram1136_run0 :=
  box27686_28_gram1136_run0_eq

def box27686_28_gram1136 : Tree 12 := .close 26 0x719891749783817387a19731981071949174819397839173807387a180918190981091749783984084a7807387a1a47184717031
private theorem box27686_28_gram1136_checked : box27686_28_gram1136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1135_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1136_run (by decide +kernel)

private def box27686_28_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1135_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_28_gram1137_run0 : Option (Grid 12) := box27686_28_gram1137_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1137_run0_eq : (box27686_28_gram1135_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_28_gram1137_run0 := by decide +kernel

private theorem box27686_28_gram1137_run : box27686_28_gram1135_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_28_gram1137_run0 :=
  box27686_28_gram1137_run0_eq

private def box27686_28_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1137_run0 0 0 3 7 (56241106166754) false).map Grid.toRows)
private def box27686_28_gram1137_left : Option (Grid 12) := box27686_28_gram1137_leftRows.map Grid.ofRows
private theorem box27686_28_gram1137_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1137_run0 0 0 3 7 (56241106166754) false = box27686_28_gram1137_left := by decide +kernel

private def box27686_28_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1137_run0 0 0 3 7 (56241106166754) true).map Grid.toRows)
private def box27686_28_gram1137_right : Option (Grid 12) := box27686_28_gram1137_rightRows.map Grid.ofRows
private theorem box27686_28_gram1137_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1137_run0 0 0 3 7 (56241106166754) true = box27686_28_gram1137_right := by decide +kernel

private def box27686_28_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1137_left.bind (run row27686Orientation.signs 21 0x2173213032102173213032102173321084a7217387a12130321081732173321087a16072703121303210))).map Grid.toRows)
private def box27686_28_gram1138_run0 : Option (Grid 12) := box27686_28_gram1138_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1138_run0_eq : (box27686_28_gram1137_left.bind (run row27686Orientation.signs 21 0x2173213032102173213032102173321084a7217387a12130321081732173321087a16072703121303210)) = box27686_28_gram1138_run0 := by decide +kernel

private theorem box27686_28_gram1138_run : box27686_28_gram1137_left.bind (run row27686Orientation.signs 21 0x2173213032102173213032102173321084a7217387a12130321081732173321087a16072703121303210) = box27686_28_gram1138_run0 :=
  box27686_28_gram1138_run0_eq

private def box27686_28_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1138_run0 0 0 1 10 (40051258604355) false).map Grid.toRows)
private def box27686_28_gram1138_left : Option (Grid 12) := box27686_28_gram1138_leftRows.map Grid.ofRows
private theorem box27686_28_gram1138_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1138_run0 0 0 1 10 (40051258604355) false = box27686_28_gram1138_left := by decide +kernel

private def box27686_28_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1138_run0 0 0 1 10 (40051258604355) true).map Grid.toRows)
private def box27686_28_gram1138_right : Option (Grid 12) := box27686_28_gram1138_rightRows.map Grid.ofRows
private theorem box27686_28_gram1138_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1138_run0 0 0 1 10 (40051258604355) true = box27686_28_gram1138_right := by decide +kernel

private def box27686_28_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1138_left.bind (run row27686Orientation.signs 32 0xb285b5868673607376326387763263875273763285415321849098406387b2768573827352737563763287a184a1b7814081532184906387b18481737632408184909840638780736372763287a184a1408184909840213032106387b7949783b183867352738173217380737653637287a184a140816371a45153218490984021303210b3a861a55273817321738073765387a175a184a154a1a671a471a371a45121303210))).map Grid.toRows)
private def box27686_28_gram1139_run0 : Option (Grid 12) := box27686_28_gram1139_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1139_run0_eq : (box27686_28_gram1138_left.bind (run row27686Orientation.signs 32 0xb285b5868673607376326387763263875273763285415321849098406387b2768573827352737563763287a184a1b7814081532184906387b18481737632408184909840638780736372763287a184a1408184909840213032106387b7949783b183867352738173217380737653637287a184a140816371a45153218490984021303210b3a861a55273817321738073765387a175a184a154a1a671a471a371a45121303210)) = box27686_28_gram1139_run0 := by decide +kernel

private def box27686_28_gram1139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1139_run0.bind (run row27686Orientation.signs 32 0xb285b5868673607376326387763263875273763285415321849098406387b2768573827352737563763287a184a1b7814081532184906387b18481737632408184909840638780736372763287a184a1408184909840213032106387b7949783b18386735273))).map Grid.toRows)
private def box27686_28_gram1139_run32 : Option (Grid 12) := box27686_28_gram1139_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1139_run32_eq : (box27686_28_gram1139_run0.bind (run row27686Orientation.signs 32 0xb285b5868673607376326387763263875273763285415321849098406387b2768573827352737563763287a184a1b7814081532184906387b18481737632408184909840638780736372763287a184a1408184909840213032106387b7949783b18386735273)) = box27686_28_gram1139_run32 := by decide +kernel

private def box27686_28_gram1139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1139_run32.bind (run row27686Orientation.signs 19 0xb285b5868673607376326387763263875273763285415321849098406387b276857382735273))).map Grid.toRows)
private def box27686_28_gram1139_run64 : Option (Grid 12) := box27686_28_gram1139_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1139_run64_eq : (box27686_28_gram1139_run32.bind (run row27686Orientation.signs 19 0xb285b5868673607376326387763263875273763285415321849098406387b276857382735273)) = box27686_28_gram1139_run64 := by decide +kernel

private theorem box27686_28_gram1139_run : box27686_28_gram1138_left.bind (run row27686Orientation.signs 83 0xb285b5868673607376326387763263875273763285415321849098406387b2768573827352737563763287a184a1b7814081532184906387b18481737632408184909840638780736372763287a184a1408184909840213032106387b7949783b183867352738173217380737653637287a184a140816371a45153218490984021303210b3a861a55273817321738073765387a175a184a154a1a671a471a371a45121303210) = box27686_28_gram1139_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0xb285b5868673607376326387763263875273763285415321849098406387b2768573827352737563763287a184a1b7814081532184906387b18481737632408184909840638780736372763287a184a1408184909840213032106387b7949783b183867352738173217380737653637287a184a140816371a45153218490984021303210b3a861a55273817321738073765387a175a184a154a1a671a471a371a45121303210 box27686_28_gram1139_run0_eq (run_from_eq row27686Orientation.signs 32 19 0xb285b5868673607376326387763263875273763285415321849098406387b2768573827352737563763287a184a1b7814081532184906387b18481737632408184909840638780736372763287a184a1408184909840213032106387b7949783b18386735273 box27686_28_gram1139_run32_eq (box27686_28_gram1139_run64_eq))

private def box27686_28_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1139_run64 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1139_left : Option (Grid 12) := box27686_28_gram1139_leftRows.map Grid.ofRows
private theorem box27686_28_gram1139_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1139_run64 0 0 1 7 (-39887057426491) false = box27686_28_gram1139_left := by decide +kernel

private def box27686_28_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1139_run64 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1139_right : Option (Grid 12) := box27686_28_gram1139_rightRows.map Grid.ofRows
private theorem box27686_28_gram1139_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1139_run64 0 0 1 7 (-39887057426491) true = box27686_28_gram1139_right := by decide +kernel

private def box27686_28_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1139_left.bind (run row27686Orientation.signs 13 0xb094b0629031b48091749173807360736072b062408184717031))).map Grid.toRows)
private def box27686_28_gram1140_run0 : Option (Grid 12) := box27686_28_gram1140_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1140_run0_eq : (box27686_28_gram1139_left.bind (run row27686Orientation.signs 13 0xb094b0629031b48091749173807360736072b062408184717031)) = box27686_28_gram1140_run0 := by decide +kernel

private theorem box27686_28_gram1140_run : box27686_28_gram1139_left.bind (run row27686Orientation.signs 13 0xb094b0629031b48091749173807360736072b062408184717031) = box27686_28_gram1140_run0 :=
  box27686_28_gram1140_run0_eq

def box27686_28_gram1140 : Tree 12 := .close 13 0xb094b0629031b48091749173807360736072b062408184717031
private theorem box27686_28_gram1140_checked : box27686_28_gram1140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1139_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1140_run (by decide +kernel)

private def box27686_28_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1139_right.bind (run row27686Orientation.signs 32 0x875454a1a48184b0b490b09885738173807390538072b06287a150a1a0814081537175418490608782b6b2859574b083957385735273817380736072b36287a175a15471537175417031))).map Grid.toRows)
private def box27686_28_gram1141_run0 : Option (Grid 12) := box27686_28_gram1141_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1141_run0_eq : (box27686_28_gram1139_right.bind (run row27686Orientation.signs 32 0x875454a1a48184b0b490b09885738173807390538072b06287a150a1a0814081537175418490608782b6b2859574b083957385735273817380736072b36287a175a15471537175417031)) = box27686_28_gram1141_run0 := by decide +kernel

private def box27686_28_gram1141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1141_run0.bind (run row27686Orientation.signs 5 0x875454a1a48184b0b490))).map Grid.toRows)
private def box27686_28_gram1141_run32 : Option (Grid 12) := box27686_28_gram1141_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1141_run32_eq : (box27686_28_gram1141_run0.bind (run row27686Orientation.signs 5 0x875454a1a48184b0b490)) = box27686_28_gram1141_run32 := by decide +kernel

private theorem box27686_28_gram1141_run : box27686_28_gram1139_right.bind (run row27686Orientation.signs 37 0x875454a1a48184b0b490b09885738173807390538072b06287a150a1a0814081537175418490608782b6b2859574b083957385735273817380736072b36287a175a15471537175417031) = box27686_28_gram1141_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x875454a1a48184b0b490b09885738173807390538072b06287a150a1a0814081537175418490608782b6b2859574b083957385735273817380736072b36287a175a15471537175417031 box27686_28_gram1141_run0_eq (box27686_28_gram1141_run32_eq)

def box27686_28_gram1141 : Tree 12 := .close 37 0x875454a1a48184b0b490b09885738173807390538072b06287a150a1a0814081537175418490608782b6b2859574b083957385735273817380736072b36287a175a15471537175417031
private theorem box27686_28_gram1141_checked : box27686_28_gram1141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1139_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1141_run (by decide +kernel)

def box27686_28_gram1139 : Tree 12 := .split 83 0xb285b5868673607376326387763263875273763285415321849098406387b2768573827352737563763287a184a1b7814081532184906387b18481737632408184909840638780736372763287a184a1408184909840213032106387b7949783b183867352738173217380737653637287a184a140816371a45153218490984021303210b3a861a55273817321738073765387a175a184a154a1a671a471a371a45121303210 1 7 (-39887057426491) box27686_28_gram1140 box27686_28_gram1141
private theorem box27686_28_gram1139_checked : box27686_28_gram1139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1138_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1139_run box27686_28_gram1139_left_eq box27686_28_gram1139_right_eq box27686_28_gram1140_checked box27686_28_gram1141_checked

private def box27686_28_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1138_right.bind (run row27686Orientation.signs 21 0x9783984084a132108475b7949783637287a185a1857198308573817321738073765375a154a1a4713210))).map Grid.toRows)
private def box27686_28_gram1142_run0 : Option (Grid 12) := box27686_28_gram1142_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1142_run0_eq : (box27686_28_gram1138_right.bind (run row27686Orientation.signs 21 0x9783984084a132108475b7949783637287a185a1857198308573817321738073765375a154a1a4713210)) = box27686_28_gram1142_run0 := by decide +kernel

private theorem box27686_28_gram1142_run : box27686_28_gram1138_right.bind (run row27686Orientation.signs 21 0x9783984084a132108475b7949783637287a185a1857198308573817321738073765375a154a1a4713210) = box27686_28_gram1142_run0 :=
  box27686_28_gram1142_run0_eq

private def box27686_28_gram1142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1142_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1142_left : Option (Grid 12) := box27686_28_gram1142_leftRows.map Grid.ofRows
private theorem box27686_28_gram1142_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1142_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram1142_left := by decide +kernel

private def box27686_28_gram1142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1142_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1142_right : Option (Grid 12) := box27686_28_gram1142_rightRows.map Grid.ofRows
private theorem box27686_28_gram1142_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1142_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram1142_right := by decide +kernel

private def box27686_28_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1142_left.bind (run row27686Orientation.signs 32 0x98b6867396536372763287a19871954153419731321086b963b996b8b39871949174819397839573917381732173637287a198715471437197318670321043a7608771949174978391738173217380737653607287a175a1a471a37153717031))).map Grid.toRows)
private def box27686_28_gram1143_run0 : Option (Grid 12) := box27686_28_gram1143_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1143_run0_eq : (box27686_28_gram1142_left.bind (run row27686Orientation.signs 32 0x98b6867396536372763287a19871954153419731321086b963b996b8b39871949174819397839573917381732173637287a198715471437197318670321043a7608771949174978391738173217380737653607287a175a1a471a37153717031)) = box27686_28_gram1143_run0 := by decide +kernel

private def box27686_28_gram1143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1143_run0.bind (run row27686Orientation.signs 16 0x98b6867396536372763287a19871954153419731321086b963b996b8b3987194))).map Grid.toRows)
private def box27686_28_gram1143_run32 : Option (Grid 12) := box27686_28_gram1143_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1143_run32_eq : (box27686_28_gram1143_run0.bind (run row27686Orientation.signs 16 0x98b6867396536372763287a19871954153419731321086b963b996b8b3987194)) = box27686_28_gram1143_run32 := by decide +kernel

private theorem box27686_28_gram1143_run : box27686_28_gram1142_left.bind (run row27686Orientation.signs 48 0x98b6867396536372763287a19871954153419731321086b963b996b8b39871949174819397839573917381732173637287a198715471437197318670321043a7608771949174978391738173217380737653607287a175a1a471a37153717031) = box27686_28_gram1143_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b6867396536372763287a19871954153419731321086b963b996b8b39871949174819397839573917381732173637287a198715471437197318670321043a7608771949174978391738173217380737653607287a175a1a471a37153717031 box27686_28_gram1143_run0_eq (box27686_28_gram1143_run32_eq)

def box27686_28_gram1143 : Tree 12 := .close 48 0x98b6867396536372763287a19871954153419731321086b963b996b8b39871949174819397839573917381732173637287a198715471437197318670321043a7608771949174978391738173217380737653607287a175a1a471a37153717031
private theorem box27686_28_gram1143_checked : box27686_28_gram1143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1142_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1143_run (by decide +kernel)

private def box27686_28_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1142_right.bind (run row27686Orientation.signs 32 0xa1989187a9b698b697b6a6b5ba65a97496749174b593ba83b78397839573b3627632a671867163716451321096b863876187b586b28561758673637276326387b586b27686736372763287a198402130321063878173617321736372763287a184a1b781408163718490984086402130321064a561a5a685b18495749783b183857382735273817321738073a653637287a185a184a1408154715371849021303210b3a881732173807387a175a1a471a37140717031))).map Grid.toRows)
private def box27686_28_gram1144_run0 : Option (Grid 12) := box27686_28_gram1144_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1144_run0_eq : (box27686_28_gram1142_right.bind (run row27686Orientation.signs 32 0xa1989187a9b698b697b6a6b5ba65a97496749174b593ba83b78397839573b3627632a671867163716451321096b863876187b586b28561758673637276326387b586b27686736372763287a198402130321063878173617321736372763287a184a1b781408163718490984086402130321064a561a5a685b18495749783b183857382735273817321738073a653637287a185a184a1408154715371849021303210b3a881732173807387a175a1a471a37140717031)) = box27686_28_gram1144_run0 := by decide +kernel

private def box27686_28_gram1144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1144_run0.bind (run row27686Orientation.signs 32 0xa1989187a9b698b697b6a6b5ba65a97496749174b593ba83b78397839573b3627632a671867163716451321096b863876187b586b28561758673637276326387b586b27686736372763287a198402130321063878173617321736372763287a184a1b781408163718490984086402130321064a561a5))).map Grid.toRows)
private def box27686_28_gram1144_run32 : Option (Grid 12) := box27686_28_gram1144_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1144_run32_eq : (box27686_28_gram1144_run0.bind (run row27686Orientation.signs 32 0xa1989187a9b698b697b6a6b5ba65a97496749174b593ba83b78397839573b3627632a671867163716451321096b863876187b586b28561758673637276326387b586b27686736372763287a198402130321063878173617321736372763287a184a1b781408163718490984086402130321064a561a5)) = box27686_28_gram1144_run32 := by decide +kernel

private def box27686_28_gram1144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1144_run32.bind (run row27686Orientation.signs 27 0xa1989187a9b698b697b6a6b5ba65a97496749174b593ba83b78397839573b3627632a671867163716451321096b863876187b586b285))).map Grid.toRows)
private def box27686_28_gram1144_run64 : Option (Grid 12) := box27686_28_gram1144_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1144_run64_eq : (box27686_28_gram1144_run32.bind (run row27686Orientation.signs 27 0xa1989187a9b698b697b6a6b5ba65a97496749174b593ba83b78397839573b3627632a671867163716451321096b863876187b586b285)) = box27686_28_gram1144_run64 := by decide +kernel

private theorem box27686_28_gram1144_run : box27686_28_gram1142_right.bind (run row27686Orientation.signs 91 0xa1989187a9b698b697b6a6b5ba65a97496749174b593ba83b78397839573b3627632a671867163716451321096b863876187b586b28561758673637276326387b586b27686736372763287a198402130321063878173617321736372763287a184a1b781408163718490984086402130321064a561a5a685b18495749783b183857382735273817321738073a653637287a185a184a1408154715371849021303210b3a881732173807387a175a1a471a37140717031) = box27686_28_gram1144_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0xa1989187a9b698b697b6a6b5ba65a97496749174b593ba83b78397839573b3627632a671867163716451321096b863876187b586b28561758673637276326387b586b27686736372763287a198402130321063878173617321736372763287a184a1b781408163718490984086402130321064a561a5a685b18495749783b183857382735273817321738073a653637287a185a184a1408154715371849021303210b3a881732173807387a175a1a471a37140717031 box27686_28_gram1144_run0_eq (run_from_eq row27686Orientation.signs 32 27 0xa1989187a9b698b697b6a6b5ba65a97496749174b593ba83b78397839573b3627632a671867163716451321096b863876187b586b28561758673637276326387b586b27686736372763287a198402130321063878173617321736372763287a184a1b781408163718490984086402130321064a561a5 box27686_28_gram1144_run32_eq (box27686_28_gram1144_run64_eq))

def box27686_28_gram1144 : Tree 12 := .close 91 0xa1989187a9b698b697b6a6b5ba65a97496749174b593ba83b78397839573b3627632a671867163716451321096b863876187b586b28561758673637276326387b586b27686736372763287a198402130321063878173617321736372763287a184a1b781408163718490984086402130321064a561a5a685b18495749783b183857382735273817321738073a653637287a185a184a1408154715371849021303210b3a881732173807387a175a1a471a37140717031
private theorem box27686_28_gram1144_checked : box27686_28_gram1144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1142_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1144_run (by decide +kernel)

def box27686_28_gram1142 : Tree 12 := .split 21 0x9783984084a132108475b7949783637287a185a1857198308573817321738073765375a154a1a4713210 1 7 (-39887057426491) box27686_28_gram1143 box27686_28_gram1144
private theorem box27686_28_gram1142_checked : box27686_28_gram1142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1138_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1142_run box27686_28_gram1142_left_eq box27686_28_gram1142_right_eq box27686_28_gram1143_checked box27686_28_gram1144_checked

def box27686_28_gram1138 : Tree 12 := .split 21 0x2173213032102173213032102173321084a7217387a12130321081732173321087a16072703121303210 1 10 (40051258604355) box27686_28_gram1139 box27686_28_gram1142
private theorem box27686_28_gram1138_checked : box27686_28_gram1138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1137_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1138_run box27686_28_gram1138_left_eq box27686_28_gram1138_right_eq box27686_28_gram1139_checked box27686_28_gram1142_checked

private def box27686_28_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1137_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_28_gram1145_run0 : Option (Grid 12) := box27686_28_gram1145_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1145_run0_eq : (box27686_28_gram1137_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_28_gram1145_run0 := by decide +kernel

private theorem box27686_28_gram1145_run : box27686_28_gram1137_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_28_gram1145_run0 :=
  box27686_28_gram1145_run0_eq

private def box27686_28_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1145_run0 0 0 1 10 (40051258604355) false).map Grid.toRows)
private def box27686_28_gram1145_left : Option (Grid 12) := box27686_28_gram1145_leftRows.map Grid.ofRows
private theorem box27686_28_gram1145_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1145_run0 0 0 1 10 (40051258604355) false = box27686_28_gram1145_left := by decide +kernel

private def box27686_28_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1145_run0 0 0 1 10 (40051258604355) true).map Grid.toRows)
private def box27686_28_gram1145_right : Option (Grid 12) := box27686_28_gram1145_rightRows.map Grid.ofRows
private theorem box27686_28_gram1145_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1145_run0 0 0 1 10 (40051258604355) true = box27686_28_gram1145_right := by decide +kernel

private def box27686_28_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1145_left.bind (run row27686Orientation.signs 25 0x984061a5978392738073637287a184a14081a671984061a5b7949783817384a1a6718490983084a78073765387a175a1a451))).map Grid.toRows)
private def box27686_28_gram1146_run0 : Option (Grid 12) := box27686_28_gram1146_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1146_run0_eq : (box27686_28_gram1145_left.bind (run row27686Orientation.signs 25 0x984061a5978392738073637287a184a14081a671984061a5b7949783817384a1a6718490983084a78073765387a175a1a451)) = box27686_28_gram1146_run0 := by decide +kernel

private theorem box27686_28_gram1146_run : box27686_28_gram1145_left.bind (run row27686Orientation.signs 25 0x984061a5978392738073637287a184a14081a671984061a5b7949783817384a1a6718490983084a78073765387a175a1a451) = box27686_28_gram1146_run0 :=
  box27686_28_gram1146_run0_eq

private def box27686_28_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1146_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1146_left : Option (Grid 12) := box27686_28_gram1146_leftRows.map Grid.ofRows
private theorem box27686_28_gram1146_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1146_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram1146_left := by decide +kernel

private def box27686_28_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1146_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1146_right : Option (Grid 12) := box27686_28_gram1146_rightRows.map Grid.ofRows
private theorem box27686_28_gram1146_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1146_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram1146_right := by decide +kernel

private def box27686_28_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1146_left.bind (run row27686Orientation.signs 12 0x9184849381934391847171949174978391839173817387a1))).map Grid.toRows)
private def box27686_28_gram1147_run0 : Option (Grid 12) := box27686_28_gram1147_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1147_run0_eq : (box27686_28_gram1146_left.bind (run row27686Orientation.signs 12 0x9184849381934391847171949174978391839173817387a1)) = box27686_28_gram1147_run0 := by decide +kernel

private theorem box27686_28_gram1147_run : box27686_28_gram1146_left.bind (run row27686Orientation.signs 12 0x9184849381934391847171949174978391839173817387a1) = box27686_28_gram1147_run0 :=
  box27686_28_gram1147_run0_eq

def box27686_28_gram1147 : Tree 12 := .close 12 0x9184849381934391847171949174978391839173817387a1
private theorem box27686_28_gram1147_checked : box27686_28_gram1147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1146_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1147_run (by decide +kernel)

private def box27686_28_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1146_right.bind (run row27686Orientation.signs 32 0x912092b890b898b682b6b286b28586738273965392536372b062763287a1532121809840321096b863872187608782b6b2859574978386739573857382735273817321736372763240818490984032106387b586b27697838673217380736372763287a184a1b78140815371a4518541754132106387b184b183817321737632547184906370327063876087867385737653607287a175a16371537175417031))).map Grid.toRows)
private def box27686_28_gram1148_run0 : Option (Grid 12) := box27686_28_gram1148_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1148_run0_eq : (box27686_28_gram1146_right.bind (run row27686Orientation.signs 32 0x912092b890b898b682b6b286b28586738273965392536372b062763287a1532121809840321096b863872187608782b6b2859574978386739573857382735273817321736372763240818490984032106387b586b27697838673217380736372763287a184a1b78140815371a4518541754132106387b184b183817321737632547184906370327063876087867385737653607287a175a16371537175417031)) = box27686_28_gram1148_run0 := by decide +kernel

private def box27686_28_gram1148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1148_run0.bind (run row27686Orientation.signs 32 0x912092b890b898b682b6b286b28586738273965392536372b062763287a1532121809840321096b863872187608782b6b2859574978386739573857382735273817321736372763240818490984032106387b586b27697838673217380736372))).map Grid.toRows)
private def box27686_28_gram1148_run32 : Option (Grid 12) := box27686_28_gram1148_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1148_run32_eq : (box27686_28_gram1148_run0.bind (run row27686Orientation.signs 32 0x912092b890b898b682b6b286b28586738273965392536372b062763287a1532121809840321096b863872187608782b6b2859574978386739573857382735273817321736372763240818490984032106387b586b27697838673217380736372)) = box27686_28_gram1148_run32 := by decide +kernel

private def box27686_28_gram1148_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1148_run32.bind (run row27686Orientation.signs 16 0x912092b890b898b682b6b286b28586738273965392536372b062763287a15321))).map Grid.toRows)
private def box27686_28_gram1148_run64 : Option (Grid 12) := box27686_28_gram1148_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1148_run64_eq : (box27686_28_gram1148_run32.bind (run row27686Orientation.signs 16 0x912092b890b898b682b6b286b28586738273965392536372b062763287a15321)) = box27686_28_gram1148_run64 := by decide +kernel

private theorem box27686_28_gram1148_run : box27686_28_gram1146_right.bind (run row27686Orientation.signs 80 0x912092b890b898b682b6b286b28586738273965392536372b062763287a1532121809840321096b863872187608782b6b2859574978386739573857382735273817321736372763240818490984032106387b586b27697838673217380736372763287a184a1b78140815371a4518541754132106387b184b183817321737632547184906370327063876087867385737653607287a175a16371537175417031) = box27686_28_gram1148_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x912092b890b898b682b6b286b28586738273965392536372b062763287a1532121809840321096b863872187608782b6b2859574978386739573857382735273817321736372763240818490984032106387b586b27697838673217380736372763287a184a1b78140815371a4518541754132106387b184b183817321737632547184906370327063876087867385737653607287a175a16371537175417031 box27686_28_gram1148_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x912092b890b898b682b6b286b28586738273965392536372b062763287a1532121809840321096b863872187608782b6b2859574978386739573857382735273817321736372763240818490984032106387b586b27697838673217380736372 box27686_28_gram1148_run32_eq (box27686_28_gram1148_run64_eq))

def box27686_28_gram1148 : Tree 12 := .close 80 0x912092b890b898b682b6b286b28586738273965392536372b062763287a1532121809840321096b863872187608782b6b2859574978386739573857382735273817321736372763240818490984032106387b586b27697838673217380736372763287a184a1b78140815371a4518541754132106387b184b183817321737632547184906370327063876087867385737653607287a175a16371537175417031
private theorem box27686_28_gram1148_checked : box27686_28_gram1148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1146_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1148_run (by decide +kernel)

def box27686_28_gram1146 : Tree 12 := .split 25 0x984061a5978392738073637287a184a14081a671984061a5b7949783817384a1a6718490983084a78073765387a175a1a451 1 7 (-39887057426491) box27686_28_gram1147 box27686_28_gram1148
private theorem box27686_28_gram1146_checked : box27686_28_gram1146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1145_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1146_run box27686_28_gram1146_left_eq box27686_28_gram1146_right_eq box27686_28_gram1147_checked box27686_28_gram1148_checked

private def box27686_28_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1145_right.bind (run row27686Orientation.signs 5 0x9830807387a1817387a1))).map Grid.toRows)
private def box27686_28_gram1149_run0 : Option (Grid 12) := box27686_28_gram1149_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1149_run0_eq : (box27686_28_gram1145_right.bind (run row27686Orientation.signs 5 0x9830807387a1817387a1)) = box27686_28_gram1149_run0 := by decide +kernel

private theorem box27686_28_gram1149_run : box27686_28_gram1145_right.bind (run row27686Orientation.signs 5 0x9830807387a1817387a1) = box27686_28_gram1149_run0 :=
  box27686_28_gram1149_run0_eq

private def box27686_28_gram1149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1149_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1149_left : Option (Grid 12) := box27686_28_gram1149_leftRows.map Grid.ofRows
private theorem box27686_28_gram1149_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1149_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram1149_left := by decide +kernel

private def box27686_28_gram1149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1149_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1149_right : Option (Grid 12) := box27686_28_gram1149_rightRows.map Grid.ofRows
private theorem box27686_28_gram1149_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1149_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram1149_right := by decide +kernel

private def box27686_28_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1149_left.bind (run row27686Orientation.signs 18 0x917497839183817387a1873171948193978391839173817387a1987191749783817387a1))).map Grid.toRows)
private def box27686_28_gram1150_run0 : Option (Grid 12) := box27686_28_gram1150_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1150_run0_eq : (box27686_28_gram1149_left.bind (run row27686Orientation.signs 18 0x917497839183817387a1873171948193978391839173817387a1987191749783817387a1)) = box27686_28_gram1150_run0 := by decide +kernel

private theorem box27686_28_gram1150_run : box27686_28_gram1149_left.bind (run row27686Orientation.signs 18 0x917497839183817387a1873171948193978391839173817387a1987191749783817387a1) = box27686_28_gram1150_run0 :=
  box27686_28_gram1150_run0_eq

def box27686_28_gram1150 : Tree 12 := .close 18 0x917497839183817387a1873171948193978391839173817387a1987191749783817387a1
private theorem box27686_28_gram1150_checked : box27686_28_gram1150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1149_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1150_run (by decide +kernel)

private def box27686_28_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1149_right.bind (run row27686Orientation.signs 32 0x908490838072408198b084b0b49082b6b094b083867363728072b362b0627632b480321082b6b2858673607352636372b062763285a184a12180638782b6b586b2858673857382735273526363727632321063876087b586b2768673217380736372763287a13210638721736372763232106387817321736372763287a163878640321063a8608764a5817321738073a6537653637287a1849086403210608764a5a6852173a65376536372b7814081849098403210b794b1849783b18385738173217380737653637287a185a184a14081857154715371849032709840817380737653607287a175a184a1a4718471a37140717031))).map Grid.toRows)
private def box27686_28_gram1151_run0 : Option (Grid 12) := box27686_28_gram1151_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1151_run0_eq : (box27686_28_gram1149_right.bind (run row27686Orientation.signs 32 0x908490838072408198b084b0b49082b6b094b083867363728072b362b0627632b480321082b6b2858673607352636372b062763285a184a12180638782b6b586b2858673857382735273526363727632321063876087b586b2768673217380736372763287a13210638721736372763232106387817321736372763287a163878640321063a8608764a5817321738073a6537653637287a1849086403210608764a5a6852173a65376536372b7814081849098403210b794b1849783b18385738173217380737653637287a185a184a14081857154715371849032709840817380737653607287a175a184a1a4718471a37140717031)) = box27686_28_gram1151_run0 := by decide +kernel

private def box27686_28_gram1151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1151_run0.bind (run row27686Orientation.signs 32 0x908490838072408198b084b0b49082b6b094b083867363728072b362b0627632b480321082b6b2858673607352636372b062763285a184a12180638782b6b586b2858673857382735273526363727632321063876087b586b2768673217380736372763287a13210638721736372763232106387817321736372763287a163878640321063a8608764a5817321738073a6537653637287a1849086403210608764a5a6852173a65376536372b7814081849098403210))).map Grid.toRows)
private def box27686_28_gram1151_run32 : Option (Grid 12) := box27686_28_gram1151_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1151_run32_eq : (box27686_28_gram1151_run0.bind (run row27686Orientation.signs 32 0x908490838072408198b084b0b49082b6b094b083867363728072b362b0627632b480321082b6b2858673607352636372b062763285a184a12180638782b6b586b2858673857382735273526363727632321063876087b586b2768673217380736372763287a13210638721736372763232106387817321736372763287a163878640321063a8608764a5817321738073a6537653637287a1849086403210608764a5a6852173a65376536372b7814081849098403210)) = box27686_28_gram1151_run32 := by decide +kernel

private def box27686_28_gram1151_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1151_run32.bind (run row27686Orientation.signs 32 0x908490838072408198b084b0b49082b6b094b083867363728072b362b0627632b480321082b6b2858673607352636372b062763285a184a12180638782b6b586b2858673857382735273526363727632321063876087b586b2768673217380736372763287a132106387217363727632321063878173))).map Grid.toRows)
private def box27686_28_gram1151_run64 : Option (Grid 12) := box27686_28_gram1151_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1151_run64_eq : (box27686_28_gram1151_run32.bind (run row27686Orientation.signs 32 0x908490838072408198b084b0b49082b6b094b083867363728072b362b0627632b480321082b6b2858673607352636372b062763285a184a12180638782b6b586b2858673857382735273526363727632321063876087b586b2768673217380736372763287a132106387217363727632321063878173)) = box27686_28_gram1151_run64 := by decide +kernel

private def box27686_28_gram1151_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1151_run64.bind (run row27686Orientation.signs 27 0x908490838072408198b084b0b49082b6b094b083867363728072b362b0627632b480321082b6b2858673607352636372b062763285a1))).map Grid.toRows)
private def box27686_28_gram1151_run96 : Option (Grid 12) := box27686_28_gram1151_run96Rows.map Grid.ofRows
private theorem box27686_28_gram1151_run96_eq : (box27686_28_gram1151_run64.bind (run row27686Orientation.signs 27 0x908490838072408198b084b0b49082b6b094b083867363728072b362b0627632b480321082b6b2858673607352636372b062763285a1)) = box27686_28_gram1151_run96 := by decide +kernel

private theorem box27686_28_gram1151_run : box27686_28_gram1149_right.bind (run row27686Orientation.signs 123 0x908490838072408198b084b0b49082b6b094b083867363728072b362b0627632b480321082b6b2858673607352636372b062763285a184a12180638782b6b586b2858673857382735273526363727632321063876087b586b2768673217380736372763287a13210638721736372763232106387817321736372763287a163878640321063a8608764a5817321738073a6537653637287a1849086403210608764a5a6852173a65376536372b7814081849098403210b794b1849783b18385738173217380737653637287a185a184a14081857154715371849032709840817380737653607287a175a184a1a4718471a37140717031) = box27686_28_gram1151_run96 :=
  run_from_eq row27686Orientation.signs 32 91 0x908490838072408198b084b0b49082b6b094b083867363728072b362b0627632b480321082b6b2858673607352636372b062763285a184a12180638782b6b586b2858673857382735273526363727632321063876087b586b2768673217380736372763287a13210638721736372763232106387817321736372763287a163878640321063a8608764a5817321738073a6537653637287a1849086403210608764a5a6852173a65376536372b7814081849098403210b794b1849783b18385738173217380737653637287a185a184a14081857154715371849032709840817380737653607287a175a184a1a4718471a37140717031 box27686_28_gram1151_run0_eq (run_from_eq row27686Orientation.signs 32 59 0x908490838072408198b084b0b49082b6b094b083867363728072b362b0627632b480321082b6b2858673607352636372b062763285a184a12180638782b6b586b2858673857382735273526363727632321063876087b586b2768673217380736372763287a13210638721736372763232106387817321736372763287a163878640321063a8608764a5817321738073a6537653637287a1849086403210608764a5a6852173a65376536372b7814081849098403210 box27686_28_gram1151_run32_eq (run_from_eq row27686Orientation.signs 32 27 0x908490838072408198b084b0b49082b6b094b083867363728072b362b0627632b480321082b6b2858673607352636372b062763285a184a12180638782b6b586b2858673857382735273526363727632321063876087b586b2768673217380736372763287a132106387217363727632321063878173 box27686_28_gram1151_run64_eq (box27686_28_gram1151_run96_eq)))

def box27686_28_gram1151 : Tree 12 := .close 123 0x908490838072408198b084b0b49082b6b094b083867363728072b362b0627632b480321082b6b2858673607352636372b062763285a184a12180638782b6b586b2858673857382735273526363727632321063876087b586b2768673217380736372763287a13210638721736372763232106387817321736372763287a163878640321063a8608764a5817321738073a6537653637287a1849086403210608764a5a6852173a65376536372b7814081849098403210b794b1849783b18385738173217380737653637287a185a184a14081857154715371849032709840817380737653607287a175a184a1a4718471a37140717031
private theorem box27686_28_gram1151_checked : box27686_28_gram1151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1149_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1151_run (by decide +kernel)

def box27686_28_gram1149 : Tree 12 := .split 5 0x9830807387a1817387a1 1 7 (-39887057426491) box27686_28_gram1150 box27686_28_gram1151
private theorem box27686_28_gram1149_checked : box27686_28_gram1149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1145_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1149_run box27686_28_gram1149_left_eq box27686_28_gram1149_right_eq box27686_28_gram1150_checked box27686_28_gram1151_checked

def box27686_28_gram1145 : Tree 12 := .split 2 0x32707031 1 10 (40051258604355) box27686_28_gram1146 box27686_28_gram1149
private theorem box27686_28_gram1145_checked : box27686_28_gram1145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1137_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1145_run box27686_28_gram1145_left_eq box27686_28_gram1145_right_eq box27686_28_gram1146_checked box27686_28_gram1149_checked

def box27686_28_gram1137 : Tree 12 := .split 1 0xa471 3 7 (56241106166754) box27686_28_gram1138 box27686_28_gram1145
private theorem box27686_28_gram1137_checked : box27686_28_gram1137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1135_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1137_run box27686_28_gram1137_left_eq box27686_28_gram1137_right_eq box27686_28_gram1138_checked box27686_28_gram1145_checked

def box27686_28_gram1135 : Tree 12 := .split 2 0xa073a371 1 7 (-50995752594271) box27686_28_gram1136 box27686_28_gram1137
theorem box27686_28_gram1135_checked : box27686_28_gram1135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1134_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1135_run box27686_28_gram1135_left_eq box27686_28_gram1135_right_eq box27686_28_gram1136_checked box27686_28_gram1137_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
