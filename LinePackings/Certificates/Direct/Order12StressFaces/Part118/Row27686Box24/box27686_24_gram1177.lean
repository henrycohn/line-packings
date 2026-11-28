module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1176_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_24_gram1177_run0 : Option (Grid 12) := box27686_24_gram1177_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1177_run0_eq : (box27686_24_gram1176_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_24_gram1177_run0 := by decide +kernel

private theorem box27686_24_gram1177_run : box27686_24_gram1176_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_24_gram1177_run0 :=
  box27686_24_gram1177_run0_eq

private def box27686_24_gram1177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1177_run0 0 0 3 7 (78370006716073) false).map Grid.toRows)
private def box27686_24_gram1177_left : Option (Grid 12) := box27686_24_gram1177_leftRows.map Grid.ofRows
private theorem box27686_24_gram1177_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1177_run0 0 0 3 7 (78370006716073) false = box27686_24_gram1177_left := by decide +kernel

private def box27686_24_gram1177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1177_run0 0 0 3 7 (78370006716073) true).map Grid.toRows)
private def box27686_24_gram1177_right : Option (Grid 12) := box27686_24_gram1177_rightRows.map Grid.ofRows
private theorem box27686_24_gram1177_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1177_run0 0 0 3 7 (78370006716073) true = box27686_24_gram1177_right := by decide +kernel

private def box27686_24_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1177_left.bind (run row27686Orientation.signs 8 0x97839830807387a1817387a176537031))).map Grid.toRows)
private def box27686_24_gram1178_run0 : Option (Grid 12) := box27686_24_gram1178_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1178_run0_eq : (box27686_24_gram1177_left.bind (run row27686Orientation.signs 8 0x97839830807387a1817387a176537031)) = box27686_24_gram1178_run0 := by decide +kernel

private theorem box27686_24_gram1178_run : box27686_24_gram1177_left.bind (run row27686Orientation.signs 8 0x97839830807387a1817387a176537031) = box27686_24_gram1178_run0 :=
  box27686_24_gram1178_run0_eq

private def box27686_24_gram1178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1178_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram1178_left : Option (Grid 12) := box27686_24_gram1178_leftRows.map Grid.ofRows
private theorem box27686_24_gram1178_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1178_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1178_left := by decide +kernel

private def box27686_24_gram1178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1178_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram1178_right : Option (Grid 12) := box27686_24_gram1178_rightRows.map Grid.ofRows
private theorem box27686_24_gram1178_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1178_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1178_right := by decide +kernel

private def box27686_24_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1178_left.bind (run row27686Orientation.signs 14 0x9183817387a171949174819397839183817387a19871917491738173))).map Grid.toRows)
private def box27686_24_gram1179_run0 : Option (Grid 12) := box27686_24_gram1179_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1179_run0_eq : (box27686_24_gram1178_left.bind (run row27686Orientation.signs 14 0x9183817387a171949174819397839183817387a19871917491738173)) = box27686_24_gram1179_run0 := by decide +kernel

private theorem box27686_24_gram1179_run : box27686_24_gram1178_left.bind (run row27686Orientation.signs 14 0x9183817387a171949174819397839183817387a19871917491738173) = box27686_24_gram1179_run0 :=
  box27686_24_gram1179_run0_eq

def box27686_24_gram1179 : Tree 12 := .close 14 0x9183817387a171949174819397839183817387a19871917491738173
private theorem box27686_24_gram1179_checked : box27686_24_gram1179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1178_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1179_run (by decide +kernel)

private def box27686_24_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1178_right.bind (run row27686Orientation.signs 16 0x817321737653637284903270b3a860728471a371637153714371407175417031))).map Grid.toRows)
private def box27686_24_gram1180_run0 : Option (Grid 12) := box27686_24_gram1180_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1180_run0_eq : (box27686_24_gram1178_right.bind (run row27686Orientation.signs 16 0x817321737653637284903270b3a860728471a371637153714371407175417031)) = box27686_24_gram1180_run0 := by decide +kernel

private theorem box27686_24_gram1180_run : box27686_24_gram1178_right.bind (run row27686Orientation.signs 16 0x817321737653637284903270b3a860728471a371637153714371407175417031) = box27686_24_gram1180_run0 :=
  box27686_24_gram1180_run0_eq

private def box27686_24_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1180_run0 0 0 1 10 (37951765890127) false).map Grid.toRows)
private def box27686_24_gram1180_left : Option (Grid 12) := box27686_24_gram1180_leftRows.map Grid.ofRows
private theorem box27686_24_gram1180_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1180_run0 0 0 1 10 (37951765890127) false = box27686_24_gram1180_left := by decide +kernel

private def box27686_24_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1180_run0 0 0 1 10 (37951765890127) true).map Grid.toRows)
private def box27686_24_gram1180_right : Option (Grid 12) := box27686_24_gram1180_rightRows.map Grid.ofRows
private theorem box27686_24_gram1180_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1180_run0 0 0 1 10 (37951765890127) true = box27686_24_gram1180_right := by decide +kernel

private def box27686_24_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1180_left.bind (run row27686Orientation.signs 28 0x31203287218782b6b285b253b58686738573827352737632537185416370b3a863876087637586737653637287a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_24_gram1181_run0 : Option (Grid 12) := box27686_24_gram1181_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1181_run0_eq : (box27686_24_gram1180_left.bind (run row27686Orientation.signs 28 0x31203287218782b6b285b253b58686738573827352737632537185416370b3a863876087637586737653637287a175a184a154a1a471a371)) = box27686_24_gram1181_run0 := by decide +kernel

private theorem box27686_24_gram1181_run : box27686_24_gram1180_left.bind (run row27686Orientation.signs 28 0x31203287218782b6b285b253b58686738573827352737632537185416370b3a863876087637586737653637287a175a184a154a1a471a371) = box27686_24_gram1181_run0 :=
  box27686_24_gram1181_run0_eq

def box27686_24_gram1181 : Tree 12 := .close 28 0x31203287218782b6b285b253b58686738573827352737632537185416370b3a863876087637586737653637287a175a184a154a1a471a371
private theorem box27686_24_gram1181_checked : box27686_24_gram1181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1180_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1181_run (by decide +kernel)

private def box27686_24_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1180_right.bind (run row27686Orientation.signs 32 0xb490b480b09480737082b062b48082b6b2855263b06282b6b586b276b7857632864063876087b586645376328640648763876453763240818490984063876087763240816387763284a184906370638776326387765387a163708640321063a8608764a5a685b083857382735273817321738073a653765387a185a140818571547153718490637098408640321043a7608764a5b783817321738073a6537653637287a175a184a154a1a471a3713210))).map Grid.toRows)
private def box27686_24_gram1182_run0 : Option (Grid 12) := box27686_24_gram1182_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1182_run0_eq : (box27686_24_gram1180_right.bind (run row27686Orientation.signs 32 0xb490b480b09480737082b062b48082b6b2855263b06282b6b586b276b7857632864063876087b586645376328640648763876453763240818490984063876087763240816387763284a184906370638776326387765387a163708640321063a8608764a5a685b083857382735273817321738073a653765387a185a140818571547153718490637098408640321043a7608764a5b783817321738073a6537653637287a175a184a154a1a471a3713210)) = box27686_24_gram1182_run0 := by decide +kernel

private def box27686_24_gram1182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1182_run0.bind (run row27686Orientation.signs 32 0xb490b480b09480737082b062b48082b6b2855263b06282b6b586b276b7857632864063876087b586645376328640648763876453763240818490984063876087763240816387763284a184906370638776326387765387a163708640321063a8608764a5a685b0838573827352738173))).map Grid.toRows)
private def box27686_24_gram1182_run32 : Option (Grid 12) := box27686_24_gram1182_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1182_run32_eq : (box27686_24_gram1182_run0.bind (run row27686Orientation.signs 32 0xb490b480b09480737082b062b48082b6b2855263b06282b6b586b276b7857632864063876087b586645376328640648763876453763240818490984063876087763240816387763284a184906370638776326387765387a163708640321063a8608764a5a685b0838573827352738173)) = box27686_24_gram1182_run32 := by decide +kernel

private def box27686_24_gram1182_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1182_run32.bind (run row27686Orientation.signs 24 0xb490b480b09480737082b062b48082b6b2855263b06282b6b586b276b7857632864063876087b5866453763286406487))).map Grid.toRows)
private def box27686_24_gram1182_run64 : Option (Grid 12) := box27686_24_gram1182_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1182_run64_eq : (box27686_24_gram1182_run32.bind (run row27686Orientation.signs 24 0xb490b480b09480737082b062b48082b6b2855263b06282b6b586b276b7857632864063876087b5866453763286406487)) = box27686_24_gram1182_run64 := by decide +kernel

private theorem box27686_24_gram1182_run : box27686_24_gram1180_right.bind (run row27686Orientation.signs 88 0xb490b480b09480737082b062b48082b6b2855263b06282b6b586b276b7857632864063876087b586645376328640648763876453763240818490984063876087763240816387763284a184906370638776326387765387a163708640321063a8608764a5a685b083857382735273817321738073a653765387a185a140818571547153718490637098408640321043a7608764a5b783817321738073a6537653637287a175a184a154a1a471a3713210) = box27686_24_gram1182_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0xb490b480b09480737082b062b48082b6b2855263b06282b6b586b276b7857632864063876087b586645376328640648763876453763240818490984063876087763240816387763284a184906370638776326387765387a163708640321063a8608764a5a685b083857382735273817321738073a653765387a185a140818571547153718490637098408640321043a7608764a5b783817321738073a6537653637287a175a184a154a1a471a3713210 box27686_24_gram1182_run0_eq (run_from_eq row27686Orientation.signs 32 24 0xb490b480b09480737082b062b48082b6b2855263b06282b6b586b276b7857632864063876087b586645376328640648763876453763240818490984063876087763240816387763284a184906370638776326387765387a163708640321063a8608764a5a685b0838573827352738173 box27686_24_gram1182_run32_eq (box27686_24_gram1182_run64_eq))

def box27686_24_gram1182 : Tree 12 := .close 88 0xb490b480b09480737082b062b48082b6b2855263b06282b6b586b276b7857632864063876087b586645376328640648763876453763240818490984063876087763240816387763284a184906370638776326387765387a163708640321063a8608764a5a685b083857382735273817321738073a653765387a185a140818571547153718490637098408640321043a7608764a5b783817321738073a6537653637287a175a184a154a1a471a3713210
private theorem box27686_24_gram1182_checked : box27686_24_gram1182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1180_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1182_run (by decide +kernel)

def box27686_24_gram1180 : Tree 12 := .split 16 0x817321737653637284903270b3a860728471a371637153714371407175417031 1 10 (37951765890127) box27686_24_gram1181 box27686_24_gram1182
private theorem box27686_24_gram1180_checked : box27686_24_gram1180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1178_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1180_run box27686_24_gram1180_left_eq box27686_24_gram1180_right_eq box27686_24_gram1181_checked box27686_24_gram1182_checked

def box27686_24_gram1178 : Tree 12 := .split 8 0x97839830807387a1817387a176537031 1 7 (-37951765890128) box27686_24_gram1179 box27686_24_gram1180
private theorem box27686_24_gram1178_checked : box27686_24_gram1178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1177_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1178_run box27686_24_gram1178_left_eq box27686_24_gram1178_right_eq box27686_24_gram1179_checked box27686_24_gram1180_checked

private def box27686_24_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1177_right.bind (run row27686Orientation.signs 9 0x97836372983080737653637287a132707031))).map Grid.toRows)
private def box27686_24_gram1183_run0 : Option (Grid 12) := box27686_24_gram1183_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1183_run0_eq : (box27686_24_gram1177_right.bind (run row27686Orientation.signs 9 0x97836372983080737653637287a132707031)) = box27686_24_gram1183_run0 := by decide +kernel

private theorem box27686_24_gram1183_run : box27686_24_gram1177_right.bind (run row27686Orientation.signs 9 0x97836372983080737653637287a132707031) = box27686_24_gram1183_run0 :=
  box27686_24_gram1183_run0_eq

private def box27686_24_gram1183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1183_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram1183_left : Option (Grid 12) := box27686_24_gram1183_leftRows.map Grid.ofRows
private theorem box27686_24_gram1183_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1183_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1183_left := by decide +kernel

private def box27686_24_gram1183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1183_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram1183_right : Option (Grid 12) := box27686_24_gram1183_rightRows.map Grid.ofRows
private theorem box27686_24_gram1183_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1183_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1183_right := by decide +kernel

private def box27686_24_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1183_left.bind (run row27686Orientation.signs 15 0x87a18791974171949174819397839183817387a198719741917491738173))).map Grid.toRows)
private def box27686_24_gram1184_run0 : Option (Grid 12) := box27686_24_gram1184_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1184_run0_eq : (box27686_24_gram1183_left.bind (run row27686Orientation.signs 15 0x87a18791974171949174819397839183817387a198719741917491738173)) = box27686_24_gram1184_run0 := by decide +kernel

private theorem box27686_24_gram1184_run : box27686_24_gram1183_left.bind (run row27686Orientation.signs 15 0x87a18791974171949174819397839183817387a198719741917491738173) = box27686_24_gram1184_run0 :=
  box27686_24_gram1184_run0_eq

def box27686_24_gram1184 : Tree 12 := .close 15 0x87a18791974171949174819397839183817387a198719741917491738173
private theorem box27686_24_gram1184_checked : box27686_24_gram1184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1183_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1184_run (by decide +kernel)

private def box27686_24_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1183_right.bind (run row27686Orientation.signs 8 0x32708473817376536072437140717031))).map Grid.toRows)
private def box27686_24_gram1185_run0 : Option (Grid 12) := box27686_24_gram1185_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1185_run0_eq : (box27686_24_gram1183_right.bind (run row27686Orientation.signs 8 0x32708473817376536072437140717031)) = box27686_24_gram1185_run0 := by decide +kernel

private theorem box27686_24_gram1185_run : box27686_24_gram1183_right.bind (run row27686Orientation.signs 8 0x32708473817376536072437140717031) = box27686_24_gram1185_run0 :=
  box27686_24_gram1185_run0_eq

private def box27686_24_gram1185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1185_run0 0 0 1 10 (37951765890127) false).map Grid.toRows)
private def box27686_24_gram1185_left : Option (Grid 12) := box27686_24_gram1185_leftRows.map Grid.ofRows
private theorem box27686_24_gram1185_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1185_run0 0 0 1 10 (37951765890127) false = box27686_24_gram1185_left := by decide +kernel

private def box27686_24_gram1185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1185_run0 0 0 1 10 (37951765890127) true).map Grid.toRows)
private def box27686_24_gram1185_right : Option (Grid 12) := box27686_24_gram1185_rightRows.map Grid.ofRows
private theorem box27686_24_gram1185_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1185_run0 0 0 1 10 (37951765890127) true = box27686_24_gram1185_right := by decide +kernel

private def box27686_24_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1185_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b2858273b2538640b398b5868541849098408640608764a5857352738073a65387a184a140815371a451754184906370765375a184a154a1a471a371a451))).map Grid.toRows)
private def box27686_24_gram1186_run0 : Option (Grid 12) := box27686_24_gram1186_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1186_run0_eq : (box27686_24_gram1185_left.bind (run row27686Orientation.signs 32 0x31203287218782b6b2858273b2538640b398b5868541849098408640608764a5857352738073a65387a184a140815371a451754184906370765375a184a154a1a471a371a451)) = box27686_24_gram1186_run0 := by decide +kernel

private def box27686_24_gram1186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1186_run0.bind (run row27686Orientation.signs 3 0x312032872187))).map Grid.toRows)
private def box27686_24_gram1186_run32 : Option (Grid 12) := box27686_24_gram1186_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1186_run32_eq : (box27686_24_gram1186_run0.bind (run row27686Orientation.signs 3 0x312032872187)) = box27686_24_gram1186_run32 := by decide +kernel

private theorem box27686_24_gram1186_run : box27686_24_gram1185_left.bind (run row27686Orientation.signs 35 0x31203287218782b6b2858273b2538640b398b5868541849098408640608764a5857352738073a65387a184a140815371a451754184906370765375a184a154a1a471a371a451) = box27686_24_gram1186_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x31203287218782b6b2858273b2538640b398b5868541849098408640608764a5857352738073a65387a184a140815371a451754184906370765375a184a154a1a471a371a451 box27686_24_gram1186_run0_eq (box27686_24_gram1186_run32_eq)

def box27686_24_gram1186 : Tree 12 := .close 35 0x31203287218782b6b2858273b2538640b398b5868541849098408640608764a5857352738073a65387a184a140815371a451754184906370765375a184a154a1a471a371a451
private theorem box27686_24_gram1186_checked : box27686_24_gram1186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1185_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1186_run (by decide +kernel)

private def box27686_24_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1185_right.bind (run row27686Orientation.signs 32 0x638776326387763263877632638776326387763263706387608776326387763263879840864063a864a5a6537653a671849063708640608764a56173a653765387a14081857154715371849063706087617581738073765387a175a184a1a471a3716370))).map Grid.toRows)
private def box27686_24_gram1187_run0 : Option (Grid 12) := box27686_24_gram1187_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1187_run0_eq : (box27686_24_gram1185_right.bind (run row27686Orientation.signs 32 0x638776326387763263877632638776326387763263706387608776326387763263879840864063a864a5a6537653a671849063708640608764a56173a653765387a14081857154715371849063706087617581738073765387a175a184a1a471a3716370)) = box27686_24_gram1187_run0 := by decide +kernel

private def box27686_24_gram1187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1187_run0.bind (run row27686Orientation.signs 18 0x638776326387763263877632638776326387763263706387608776326387763263879840))).map Grid.toRows)
private def box27686_24_gram1187_run32 : Option (Grid 12) := box27686_24_gram1187_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1187_run32_eq : (box27686_24_gram1187_run0.bind (run row27686Orientation.signs 18 0x638776326387763263877632638776326387763263706387608776326387763263879840)) = box27686_24_gram1187_run32 := by decide +kernel

private theorem box27686_24_gram1187_run : box27686_24_gram1185_right.bind (run row27686Orientation.signs 50 0x638776326387763263877632638776326387763263706387608776326387763263879840864063a864a5a6537653a671849063708640608764a56173a653765387a14081857154715371849063706087617581738073765387a175a184a1a471a3716370) = box27686_24_gram1187_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x638776326387763263877632638776326387763263706387608776326387763263879840864063a864a5a6537653a671849063708640608764a56173a653765387a14081857154715371849063706087617581738073765387a175a184a1a471a3716370 box27686_24_gram1187_run0_eq (box27686_24_gram1187_run32_eq)

private def box27686_24_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1187_run32 0 0 3 7 (84280726046032) false).map Grid.toRows)
private def box27686_24_gram1187_left : Option (Grid 12) := box27686_24_gram1187_leftRows.map Grid.ofRows
private theorem box27686_24_gram1187_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1187_run32 0 0 3 7 (84280726046032) false = box27686_24_gram1187_left := by decide +kernel

private def box27686_24_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1187_run32 0 0 3 7 (84280726046032) true).map Grid.toRows)
private def box27686_24_gram1187_right : Option (Grid 12) := box27686_24_gram1187_rightRows.map Grid.ofRows
private theorem box27686_24_gram1187_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1187_run32 0 0 3 7 (84280726046032) true = box27686_24_gram1187_right := by decide +kernel

private def box27686_24_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1187_left.bind (run row27686Orientation.signs 28 0x31203287218782b6b28586738573827352738173b253763287a185a163703270b3a86387b58686738573527381737632a371537170313270))).map Grid.toRows)
private def box27686_24_gram1188_run0 : Option (Grid 12) := box27686_24_gram1188_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1188_run0_eq : (box27686_24_gram1187_left.bind (run row27686Orientation.signs 28 0x31203287218782b6b28586738573827352738173b253763287a185a163703270b3a86387b58686738573527381737632a371537170313270)) = box27686_24_gram1188_run0 := by decide +kernel

private theorem box27686_24_gram1188_run : box27686_24_gram1187_left.bind (run row27686Orientation.signs 28 0x31203287218782b6b28586738573827352738173b253763287a185a163703270b3a86387b58686738573527381737632a371537170313270) = box27686_24_gram1188_run0 :=
  box27686_24_gram1188_run0_eq

def box27686_24_gram1188 : Tree 12 := .close 28 0x31203287218782b6b28586738573827352738173b253763287a185a163703270b3a86387b58686738573527381737632a371537170313270
private theorem box27686_24_gram1188_checked : box27686_24_gram1188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1187_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1188_run (by decide +kernel)

private def box27686_24_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1187_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b285857382738173b25387a185a186406087b58664a5849064903270864096b8b3a86487867385735273817380736073a65360727632a37170316370))).map Grid.toRows)
private def box27686_24_gram1189_run0 : Option (Grid 12) := box27686_24_gram1189_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1189_run0_eq : (box27686_24_gram1187_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b285857382738173b25387a185a186406087b58664a5849064903270864096b8b3a86487867385735273817380736073a65360727632a37170316370)) = box27686_24_gram1189_run0 := by decide +kernel

private def box27686_24_gram1189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1189_run0.bind (run row27686Orientation.signs 2 0x31203287))).map Grid.toRows)
private def box27686_24_gram1189_run32 : Option (Grid 12) := box27686_24_gram1189_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1189_run32_eq : (box27686_24_gram1189_run0.bind (run row27686Orientation.signs 2 0x31203287)) = box27686_24_gram1189_run32 := by decide +kernel

private theorem box27686_24_gram1189_run : box27686_24_gram1187_right.bind (run row27686Orientation.signs 34 0x31203287218782b6b285857382738173b25387a185a186406087b58664a5849064903270864096b8b3a86487867385735273817380736073a65360727632a37170316370) = box27686_24_gram1189_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x31203287218782b6b285857382738173b25387a185a186406087b58664a5849064903270864096b8b3a86487867385735273817380736073a65360727632a37170316370 box27686_24_gram1189_run0_eq (box27686_24_gram1189_run32_eq)

def box27686_24_gram1189 : Tree 12 := .close 34 0x31203287218782b6b285857382738173b25387a185a186406087b58664a5849064903270864096b8b3a86487867385735273817380736073a65360727632a37170316370
private theorem box27686_24_gram1189_checked : box27686_24_gram1189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1187_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1189_run (by decide +kernel)

def box27686_24_gram1187 : Tree 12 := .split 50 0x638776326387763263877632638776326387763263706387608776326387763263879840864063a864a5a6537653a671849063708640608764a56173a653765387a14081857154715371849063706087617581738073765387a175a184a1a471a3716370 3 7 (84280726046032) box27686_24_gram1188 box27686_24_gram1189
private theorem box27686_24_gram1187_checked : box27686_24_gram1187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1185_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1187_run box27686_24_gram1187_left_eq box27686_24_gram1187_right_eq box27686_24_gram1188_checked box27686_24_gram1189_checked

def box27686_24_gram1185 : Tree 12 := .split 8 0x32708473817376536072437140717031 1 10 (37951765890127) box27686_24_gram1186 box27686_24_gram1187
private theorem box27686_24_gram1185_checked : box27686_24_gram1185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1183_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1185_run box27686_24_gram1185_left_eq box27686_24_gram1185_right_eq box27686_24_gram1186_checked box27686_24_gram1187_checked

def box27686_24_gram1183 : Tree 12 := .split 9 0x97836372983080737653637287a132707031 1 7 (-37951765890128) box27686_24_gram1184 box27686_24_gram1185
private theorem box27686_24_gram1183_checked : box27686_24_gram1183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1177_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1183_run box27686_24_gram1183_left_eq box27686_24_gram1183_right_eq box27686_24_gram1184_checked box27686_24_gram1185_checked

def box27686_24_gram1177 : Tree 12 := .split 1 0x75a1 3 7 (78370006716073) box27686_24_gram1178 box27686_24_gram1183
theorem box27686_24_gram1177_checked : box27686_24_gram1177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1176_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1177_run box27686_24_gram1177_left_eq box27686_24_gram1177_right_eq box27686_24_gram1178_checked box27686_24_gram1183_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
