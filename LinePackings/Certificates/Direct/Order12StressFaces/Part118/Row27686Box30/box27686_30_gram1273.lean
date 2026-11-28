module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1265_right.bind (run row27686Orientation.signs 5 0x63723270923070313270))).map Grid.toRows)
private def box27686_30_gram1273_run0 : Option (Grid 12) := box27686_30_gram1273_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1273_run0_eq : (box27686_30_gram1265_right.bind (run row27686Orientation.signs 5 0x63723270923070313270)) = box27686_30_gram1273_run0 := by decide +kernel

private theorem box27686_30_gram1273_run : box27686_30_gram1265_right.bind (run row27686Orientation.signs 5 0x63723270923070313270) = box27686_30_gram1273_run0 :=
  box27686_30_gram1273_run0_eq

private def box27686_30_gram1273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1273_run0 0 0 1 10 (41103732437500) false).map Grid.toRows)
private def box27686_30_gram1273_left : Option (Grid 12) := box27686_30_gram1273_leftRows.map Grid.ofRows
private theorem box27686_30_gram1273_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1273_run0 0 0 1 10 (41103732437500) false = box27686_30_gram1273_left := by decide +kernel

private def box27686_30_gram1273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1273_run0 0 0 1 10 (41103732437500) true).map Grid.toRows)
private def box27686_30_gram1273_right : Option (Grid 12) := box27686_30_gram1273_rightRows.map Grid.ofRows
private theorem box27686_30_gram1273_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1273_run0 0 0 1 10 (41103732437500) true = box27686_30_gram1273_right := by decide +kernel

private def box27686_30_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1273_left.bind (run row27686Orientation.signs 15 0x9840b7949783408184909840807387a184a184a7817387a175a1a471a451))).map Grid.toRows)
private def box27686_30_gram1274_run0 : Option (Grid 12) := box27686_30_gram1274_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1274_run0_eq : (box27686_30_gram1273_left.bind (run row27686Orientation.signs 15 0x9840b7949783408184909840807387a184a184a7817387a175a1a471a451)) = box27686_30_gram1274_run0 := by decide +kernel

private theorem box27686_30_gram1274_run : box27686_30_gram1273_left.bind (run row27686Orientation.signs 15 0x9840b7949783408184909840807387a184a184a7817387a175a1a471a451) = box27686_30_gram1274_run0 :=
  box27686_30_gram1274_run0_eq

private def box27686_30_gram1274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1274_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram1274_left : Option (Grid 12) := box27686_30_gram1274_leftRows.map Grid.ofRows
private theorem box27686_30_gram1274_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1274_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram1274_left := by decide +kernel

private def box27686_30_gram1274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1274_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram1274_right : Option (Grid 12) := box27686_30_gram1274_rightRows.map Grid.ofRows
private theorem box27686_30_gram1274_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1274_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram1274_right := by decide +kernel

private def box27686_30_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1274_left.bind (run row27686Orientation.signs 13 0xa198a981a97197419831981071949174978391839173817387a1))).map Grid.toRows)
private def box27686_30_gram1275_run0 : Option (Grid 12) := box27686_30_gram1275_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1275_run0_eq : (box27686_30_gram1274_left.bind (run row27686Orientation.signs 13 0xa198a981a97197419831981071949174978391839173817387a1)) = box27686_30_gram1275_run0 := by decide +kernel

private theorem box27686_30_gram1275_run : box27686_30_gram1274_left.bind (run row27686Orientation.signs 13 0xa198a981a97197419831981071949174978391839173817387a1) = box27686_30_gram1275_run0 :=
  box27686_30_gram1275_run0_eq

def box27686_30_gram1275 : Tree 12 := .close 13 0xa198a981a97197419831981071949174978391839173817387a1
private theorem box27686_30_gram1275_checked : box27686_30_gram1275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1274_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1275_run (by decide +kernel)

private def box27686_30_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1274_right.bind (run row27686Orientation.signs 32 0x875454a1a48184b0b490b098b0838573b362b062408184909840b3986087b28582735273763287a184a1408185418490984032106387b586b276867385738173217380736372763287a184a1b781408185418490984032106387817321738073763287a184a140815371a451754184906370321063876087b184b183817321738073763287a184a1547184908670637032706087637581737653607287a175a1537175417031))).map Grid.toRows)
private def box27686_30_gram1276_run0 : Option (Grid 12) := box27686_30_gram1276_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1276_run0_eq : (box27686_30_gram1274_right.bind (run row27686Orientation.signs 32 0x875454a1a48184b0b490b098b0838573b362b062408184909840b3986087b28582735273763287a184a1408185418490984032106387b586b276867385738173217380736372763287a184a1b781408185418490984032106387817321738073763287a184a140815371a451754184906370321063876087b184b183817321738073763287a184a1547184908670637032706087637581737653607287a175a1537175417031)) = box27686_30_gram1276_run0 := by decide +kernel

private def box27686_30_gram1276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1276_run0.bind (run row27686Orientation.signs 32 0x875454a1a48184b0b490b098b0838573b362b062408184909840b3986087b28582735273763287a184a1408185418490984032106387b586b276867385738173217380736372763287a184a1b781408185418490984032106387817321738073763287a184a1))).map Grid.toRows)
private def box27686_30_gram1276_run32 : Option (Grid 12) := box27686_30_gram1276_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1276_run32_eq : (box27686_30_gram1276_run0.bind (run row27686Orientation.signs 32 0x875454a1a48184b0b490b098b0838573b362b062408184909840b3986087b28582735273763287a184a1408185418490984032106387b586b276867385738173217380736372763287a184a1b781408185418490984032106387817321738073763287a184a1)) = box27686_30_gram1276_run32 := by decide +kernel

private def box27686_30_gram1276_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1276_run32.bind (run row27686Orientation.signs 19 0x875454a1a48184b0b490b098b0838573b362b062408184909840b3986087b285827352737632))).map Grid.toRows)
private def box27686_30_gram1276_run64 : Option (Grid 12) := box27686_30_gram1276_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1276_run64_eq : (box27686_30_gram1276_run32.bind (run row27686Orientation.signs 19 0x875454a1a48184b0b490b098b0838573b362b062408184909840b3986087b285827352737632)) = box27686_30_gram1276_run64 := by decide +kernel

private theorem box27686_30_gram1276_run : box27686_30_gram1274_right.bind (run row27686Orientation.signs 83 0x875454a1a48184b0b490b098b0838573b362b062408184909840b3986087b28582735273763287a184a1408185418490984032106387b586b276867385738173217380736372763287a184a1b781408185418490984032106387817321738073763287a184a140815371a451754184906370321063876087b184b183817321738073763287a184a1547184908670637032706087637581737653607287a175a1537175417031) = box27686_30_gram1276_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x875454a1a48184b0b490b098b0838573b362b062408184909840b3986087b28582735273763287a184a1408185418490984032106387b586b276867385738173217380736372763287a184a1b781408185418490984032106387817321738073763287a184a140815371a451754184906370321063876087b184b183817321738073763287a184a1547184908670637032706087637581737653607287a175a1537175417031 box27686_30_gram1276_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x875454a1a48184b0b490b098b0838573b362b062408184909840b3986087b28582735273763287a184a1408185418490984032106387b586b276867385738173217380736372763287a184a1b781408185418490984032106387817321738073763287a184a1 box27686_30_gram1276_run32_eq (box27686_30_gram1276_run64_eq))

def box27686_30_gram1276 : Tree 12 := .close 83 0x875454a1a48184b0b490b098b0838573b362b062408184909840b3986087b28582735273763287a184a1408185418490984032106387b586b276867385738173217380736372763287a184a1b781408185418490984032106387817321738073763287a184a140815371a451754184906370321063876087b184b183817321738073763287a184a1547184908670637032706087637581737653607287a175a1537175417031
private theorem box27686_30_gram1276_checked : box27686_30_gram1276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1274_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1276_run (by decide +kernel)

def box27686_30_gram1274 : Tree 12 := .split 15 0x9840b7949783408184909840807387a184a184a7817387a175a1a471a451 1 7 (-40828986136859) box27686_30_gram1275 box27686_30_gram1276
private theorem box27686_30_gram1274_checked : box27686_30_gram1274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1273_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1274_run box27686_30_gram1274_left_eq box27686_30_gram1274_right_eq box27686_30_gram1275_checked box27686_30_gram1276_checked

private def box27686_30_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1273_right.bind (run row27686Orientation.signs 6 0x978387a198308173807387a1))).map Grid.toRows)
private def box27686_30_gram1277_run0 : Option (Grid 12) := box27686_30_gram1277_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1277_run0_eq : (box27686_30_gram1273_right.bind (run row27686Orientation.signs 6 0x978387a198308173807387a1)) = box27686_30_gram1277_run0 := by decide +kernel

private theorem box27686_30_gram1277_run : box27686_30_gram1273_right.bind (run row27686Orientation.signs 6 0x978387a198308173807387a1) = box27686_30_gram1277_run0 :=
  box27686_30_gram1277_run0_eq

private def box27686_30_gram1277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1277_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram1277_left : Option (Grid 12) := box27686_30_gram1277_leftRows.map Grid.ofRows
private theorem box27686_30_gram1277_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1277_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram1277_left := by decide +kernel

private def box27686_30_gram1277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1277_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram1277_right : Option (Grid 12) := box27686_30_gram1277_rightRows.map Grid.ofRows
private theorem box27686_30_gram1277_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1277_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram1277_right := by decide +kernel

private def box27686_30_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1277_left.bind (run row27686Orientation.signs 21 0x9871974171949174819397839183817387a171949174819397839183817387a198719731917491738173))).map Grid.toRows)
private def box27686_30_gram1278_run0 : Option (Grid 12) := box27686_30_gram1278_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1278_run0_eq : (box27686_30_gram1277_left.bind (run row27686Orientation.signs 21 0x9871974171949174819397839183817387a171949174819397839183817387a198719731917491738173)) = box27686_30_gram1278_run0 := by decide +kernel

private theorem box27686_30_gram1278_run : box27686_30_gram1277_left.bind (run row27686Orientation.signs 21 0x9871974171949174819397839183817387a171949174819397839183817387a198719731917491738173) = box27686_30_gram1278_run0 :=
  box27686_30_gram1278_run0_eq

def box27686_30_gram1278 : Tree 12 := .close 21 0x9871974171949174819397839183817387a171949174819397839183817387a198719731917491738173
private theorem box27686_30_gram1278_checked : box27686_30_gram1278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1277_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1278_run (by decide +kernel)

private def box27686_30_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1277_right.bind (run row27686Orientation.signs 32 0x6087849064a597832173a6537653637287a14081849098403210b794817321738073765387a184a153713270b3a863758173607275a154a1a4718471a37140717031))).map Grid.toRows)
private def box27686_30_gram1279_run0 : Option (Grid 12) := box27686_30_gram1279_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1279_run0_eq : (box27686_30_gram1277_right.bind (run row27686Orientation.signs 32 0x6087849064a597832173a6537653637287a14081849098403210b794817321738073765387a184a153713270b3a863758173607275a154a1a4718471a37140717031)) = box27686_30_gram1279_run0 := by decide +kernel

private def box27686_30_gram1279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1279_run0.bind (run row27686Orientation.signs 1 0x6087))).map Grid.toRows)
private def box27686_30_gram1279_run32 : Option (Grid 12) := box27686_30_gram1279_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1279_run32_eq : (box27686_30_gram1279_run0.bind (run row27686Orientation.signs 1 0x6087)) = box27686_30_gram1279_run32 := by decide +kernel

private theorem box27686_30_gram1279_run : box27686_30_gram1277_right.bind (run row27686Orientation.signs 33 0x6087849064a597832173a6537653637287a14081849098403210b794817321738073765387a184a153713270b3a863758173607275a154a1a4718471a37140717031) = box27686_30_gram1279_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x6087849064a597832173a6537653637287a14081849098403210b794817321738073765387a184a153713270b3a863758173607275a154a1a4718471a37140717031 box27686_30_gram1279_run0_eq (box27686_30_gram1279_run32_eq)

private def box27686_30_gram1279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1279_run32 0 0 3 7 (62869152204140) false).map Grid.toRows)
private def box27686_30_gram1279_left : Option (Grid 12) := box27686_30_gram1279_leftRows.map Grid.ofRows
private theorem box27686_30_gram1279_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1279_run32 0 0 3 7 (62869152204140) false = box27686_30_gram1279_left := by decide +kernel

private def box27686_30_gram1279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1279_run32 0 0 3 7 (62869152204140) true).map Grid.toRows)
private def box27686_30_gram1279_right : Option (Grid 12) := box27686_30_gram1279_rightRows.map Grid.ofRows
private theorem box27686_30_gram1279_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1279_run32 0 0 3 7 (62869152204140) true = box27686_30_gram1279_right := by decide +kernel

private def box27686_30_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1279_left.bind (run row27686Orientation.signs 32 0x917491839173978198b090b8b098b083b062b3526087b586b28586738573827352736372763287a185a1637098403210b2976387b58697838673857381732173807392536372763287a184a1b78140818490637098403210b3a863876087b184957491749783b1839573527381732173765363726072a3715371703186403210))).map Grid.toRows)
private def box27686_30_gram1280_run0 : Option (Grid 12) := box27686_30_gram1280_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1280_run0_eq : (box27686_30_gram1279_left.bind (run row27686Orientation.signs 32 0x917491839173978198b090b8b098b083b062b3526087b586b28586738573827352736372763287a185a1637098403210b2976387b58697838673857381732173807392536372763287a184a1b78140818490637098403210b3a863876087b184957491749783b1839573527381732173765363726072a3715371703186403210)) = box27686_30_gram1280_run0 := by decide +kernel

private def box27686_30_gram1280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1280_run0.bind (run row27686Orientation.signs 32 0x917491839173978198b090b8b098b083b062b3526087b586b28586738573827352736372763287a185a1637098403210b2976387b58697838673857381732173))).map Grid.toRows)
private def box27686_30_gram1280_run32 : Option (Grid 12) := box27686_30_gram1280_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1280_run32_eq : (box27686_30_gram1280_run0.bind (run row27686Orientation.signs 32 0x917491839173978198b090b8b098b083b062b3526087b586b28586738573827352736372763287a185a1637098403210b2976387b58697838673857381732173)) = box27686_30_gram1280_run32 := by decide +kernel

private theorem box27686_30_gram1280_run : box27686_30_gram1279_left.bind (run row27686Orientation.signs 64 0x917491839173978198b090b8b098b083b062b3526087b586b28586738573827352736372763287a185a1637098403210b2976387b58697838673857381732173807392536372763287a184a1b78140818490637098403210b3a863876087b184957491749783b1839573527381732173765363726072a3715371703186403210) = box27686_30_gram1280_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x917491839173978198b090b8b098b083b062b3526087b586b28586738573827352736372763287a185a1637098403210b2976387b58697838673857381732173807392536372763287a184a1b78140818490637098403210b3a863876087b184957491749783b1839573527381732173765363726072a3715371703186403210 box27686_30_gram1280_run0_eq (box27686_30_gram1280_run32_eq)

def box27686_30_gram1280 : Tree 12 := .close 64 0x917491839173978198b090b8b098b083b062b3526087b586b28586738573827352736372763287a185a1637098403210b2976387b58697838673857381732173807392536372763287a184a1b78140818490637098403210b3a863876087b184957491749783b1839573527381732173765363726072a3715371703186403210
private theorem box27686_30_gram1280_checked : box27686_30_gram1280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1279_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1280_run (by decide +kernel)

private def box27686_30_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1279_right.bind (run row27686Orientation.signs 32 0x91839173817387a198b0984090b8b09891749783b08381738073b362b06287a184a14081849098406087b285527381738073763287a185a184a132106387b586b276867385738273817321737632b781408184906370321063876087b184b183763287a1638763758173217380737653637260725371703186403210))).map Grid.toRows)
private def box27686_30_gram1281_run0 : Option (Grid 12) := box27686_30_gram1281_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1281_run0_eq : (box27686_30_gram1279_right.bind (run row27686Orientation.signs 32 0x91839173817387a198b0984090b8b09891749783b08381738073b362b06287a184a14081849098406087b285527381738073763287a185a184a132106387b586b276867385738273817321737632b781408184906370321063876087b184b183763287a1638763758173217380737653637260725371703186403210)) = box27686_30_gram1281_run0 := by decide +kernel

private def box27686_30_gram1281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1281_run0.bind (run row27686Orientation.signs 30 0x91839173817387a198b0984090b8b09891749783b08381738073b362b06287a184a14081849098406087b285527381738073763287a185a184a13210))).map Grid.toRows)
private def box27686_30_gram1281_run32 : Option (Grid 12) := box27686_30_gram1281_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1281_run32_eq : (box27686_30_gram1281_run0.bind (run row27686Orientation.signs 30 0x91839173817387a198b0984090b8b09891749783b08381738073b362b06287a184a14081849098406087b285527381738073763287a185a184a13210)) = box27686_30_gram1281_run32 := by decide +kernel

private theorem box27686_30_gram1281_run : box27686_30_gram1279_right.bind (run row27686Orientation.signs 62 0x91839173817387a198b0984090b8b09891749783b08381738073b362b06287a184a14081849098406087b285527381738073763287a185a184a132106387b586b276867385738273817321737632b781408184906370321063876087b184b183763287a1638763758173217380737653637260725371703186403210) = box27686_30_gram1281_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x91839173817387a198b0984090b8b09891749783b08381738073b362b06287a184a14081849098406087b285527381738073763287a185a184a132106387b586b276867385738273817321737632b781408184906370321063876087b184b183763287a1638763758173217380737653637260725371703186403210 box27686_30_gram1281_run0_eq (box27686_30_gram1281_run32_eq)

def box27686_30_gram1281 : Tree 12 := .close 62 0x91839173817387a198b0984090b8b09891749783b08381738073b362b06287a184a14081849098406087b285527381738073763287a185a184a132106387b586b276867385738273817321737632b781408184906370321063876087b184b183763287a1638763758173217380737653637260725371703186403210
private theorem box27686_30_gram1281_checked : box27686_30_gram1281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1279_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1281_run (by decide +kernel)

def box27686_30_gram1279 : Tree 12 := .split 33 0x6087849064a597832173a6537653637287a14081849098403210b794817321738073765387a184a153713270b3a863758173607275a154a1a4718471a37140717031 3 7 (62869152204140) box27686_30_gram1280 box27686_30_gram1281
private theorem box27686_30_gram1279_checked : box27686_30_gram1279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1277_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1279_run box27686_30_gram1279_left_eq box27686_30_gram1279_right_eq box27686_30_gram1280_checked box27686_30_gram1281_checked

def box27686_30_gram1277 : Tree 12 := .split 6 0x978387a198308173807387a1 1 7 (-40828986136859) box27686_30_gram1278 box27686_30_gram1279
private theorem box27686_30_gram1277_checked : box27686_30_gram1277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1273_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1277_run box27686_30_gram1277_left_eq box27686_30_gram1277_right_eq box27686_30_gram1278_checked box27686_30_gram1279_checked

def box27686_30_gram1273 : Tree 12 := .split 5 0x63723270923070313270 1 10 (41103732437500) box27686_30_gram1274 box27686_30_gram1277
theorem box27686_30_gram1273_checked : box27686_30_gram1273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1265_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1273_run box27686_30_gram1273_left_eq box27686_30_gram1273_right_eq box27686_30_gram1274_checked box27686_30_gram1277_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
