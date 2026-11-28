module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1274_left.bind (run row27686Orientation.signs 5 0x849084939830807387a1))).map Grid.toRows)
private def box27686_26_gram1275_run0 : Option (Grid 12) := box27686_26_gram1275_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1275_run0_eq : (box27686_26_gram1274_left.bind (run row27686Orientation.signs 5 0x849084939830807387a1)) = box27686_26_gram1275_run0 := by decide +kernel

private theorem box27686_26_gram1275_run : box27686_26_gram1274_left.bind (run row27686Orientation.signs 5 0x849084939830807387a1) = box27686_26_gram1275_run0 :=
  box27686_26_gram1275_run0_eq

private def box27686_26_gram1275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1275_run0 0 0 1 7 (-50210378375383) false).map Grid.toRows)
private def box27686_26_gram1275_left : Option (Grid 12) := box27686_26_gram1275_leftRows.map Grid.ofRows
private theorem box27686_26_gram1275_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1275_run0 0 0 1 7 (-50210378375383) false = box27686_26_gram1275_left := by decide +kernel

private def box27686_26_gram1275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1275_run0 0 0 1 7 (-50210378375383) true).map Grid.toRows)
private def box27686_26_gram1275_right : Option (Grid 12) := box27686_26_gram1275_rightRows.map Grid.ofRows
private theorem box27686_26_gram1275_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1275_run0 0 0 1 7 (-50210378375383) true = box27686_26_gram1275_right := by decide +kernel

private def box27686_26_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1275_left.bind (run row27686Orientation.signs 16 0x91839173817387a191748174978387a18490984084a78173807387a1a4717031))).map Grid.toRows)
private def box27686_26_gram1276_run0 : Option (Grid 12) := box27686_26_gram1276_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1276_run0_eq : (box27686_26_gram1275_left.bind (run row27686Orientation.signs 16 0x91839173817387a191748174978387a18490984084a78173807387a1a4717031)) = box27686_26_gram1276_run0 := by decide +kernel

private theorem box27686_26_gram1276_run : box27686_26_gram1275_left.bind (run row27686Orientation.signs 16 0x91839173817387a191748174978387a18490984084a78173807387a1a4717031) = box27686_26_gram1276_run0 :=
  box27686_26_gram1276_run0_eq

def box27686_26_gram1276 : Tree 12 := .close 16 0x91839173817387a191748174978387a18490984084a78173807387a1a4717031
private theorem box27686_26_gram1276_checked : box27686_26_gram1276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1275_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1276_run (by decide +kernel)

private theorem box27686_26_gram1277_run : box27686_26_gram1275_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1275_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1275_right

private def box27686_26_gram1277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1275_right 0 0 3 7 (79065890324188) false).map Grid.toRows)
private def box27686_26_gram1277_left : Option (Grid 12) := box27686_26_gram1277_leftRows.map Grid.ofRows
private theorem box27686_26_gram1277_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1275_right 0 0 3 7 (79065890324188) false = box27686_26_gram1277_left := by decide +kernel

private def box27686_26_gram1277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1275_right 0 0 3 7 (79065890324188) true).map Grid.toRows)
private def box27686_26_gram1277_right : Option (Grid 12) := box27686_26_gram1277_rightRows.map Grid.ofRows
private theorem box27686_26_gram1277_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1275_right 0 0 3 7 (79065890324188) true = box27686_26_gram1277_right := by decide +kernel

private def box27686_26_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1277_left.bind (run row27686Orientation.signs 3 0x637232707031))).map Grid.toRows)
private def box27686_26_gram1278_run0 : Option (Grid 12) := box27686_26_gram1278_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1278_run0_eq : (box27686_26_gram1277_left.bind (run row27686Orientation.signs 3 0x637232707031)) = box27686_26_gram1278_run0 := by decide +kernel

private theorem box27686_26_gram1278_run : box27686_26_gram1277_left.bind (run row27686Orientation.signs 3 0x637232707031) = box27686_26_gram1278_run0 :=
  box27686_26_gram1278_run0_eq

private def box27686_26_gram1278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1278_run0 0 0 1 10 (39000603088564) false).map Grid.toRows)
private def box27686_26_gram1278_left : Option (Grid 12) := box27686_26_gram1278_leftRows.map Grid.ofRows
private theorem box27686_26_gram1278_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1278_run0 0 0 1 10 (39000603088564) false = box27686_26_gram1278_left := by decide +kernel

private def box27686_26_gram1278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1278_run0 0 0 1 10 (39000603088564) true).map Grid.toRows)
private def box27686_26_gram1278_right : Option (Grid 12) := box27686_26_gram1278_rightRows.map Grid.ofRows
private theorem box27686_26_gram1278_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1278_run0 0 0 1 10 (39000603088564) true = box27686_26_gram1278_right := by decide +kernel

private def box27686_26_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1278_left.bind (run row27686Orientation.signs 24 0x8490984061a54081a6718490984061a5978384a14081a6718173807387a184a1849084a781738073765387a1a471a451))).map Grid.toRows)
private def box27686_26_gram1279_run0 : Option (Grid 12) := box27686_26_gram1279_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1279_run0_eq : (box27686_26_gram1278_left.bind (run row27686Orientation.signs 24 0x8490984061a54081a6718490984061a5978384a14081a6718173807387a184a1849084a781738073765387a1a471a451)) = box27686_26_gram1279_run0 := by decide +kernel

private theorem box27686_26_gram1279_run : box27686_26_gram1278_left.bind (run row27686Orientation.signs 24 0x8490984061a54081a6718490984061a5978384a14081a6718173807387a184a1849084a781738073765387a1a471a451) = box27686_26_gram1279_run0 :=
  box27686_26_gram1279_run0_eq

private def box27686_26_gram1279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1279_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram1279_left : Option (Grid 12) := box27686_26_gram1279_leftRows.map Grid.ofRows
private theorem box27686_26_gram1279_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1279_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram1279_left := by decide +kernel

private def box27686_26_gram1279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1279_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram1279_right : Option (Grid 12) := box27686_26_gram1279_rightRows.map Grid.ofRows
private theorem box27686_26_gram1279_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1279_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram1279_right := by decide +kernel

private def box27686_26_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1279_left.bind (run row27686Orientation.signs 12 0x98719741719491748174978391839173817387a184a1a471))).map Grid.toRows)
private def box27686_26_gram1280_run0 : Option (Grid 12) := box27686_26_gram1280_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1280_run0_eq : (box27686_26_gram1279_left.bind (run row27686Orientation.signs 12 0x98719741719491748174978391839173817387a184a1a471)) = box27686_26_gram1280_run0 := by decide +kernel

private theorem box27686_26_gram1280_run : box27686_26_gram1279_left.bind (run row27686Orientation.signs 12 0x98719741719491748174978391839173817387a184a1a471) = box27686_26_gram1280_run0 :=
  box27686_26_gram1280_run0_eq

def box27686_26_gram1280 : Tree 12 := .close 12 0x98719741719491748174978391839173817387a184a1a471
private theorem box27686_26_gram1280_checked : box27686_26_gram1280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1279_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1280_run (by decide +kernel)

private def box27686_26_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1279_right.bind (run row27686Orientation.signs 32 0x50b6b094b593b493b482b362b062408182713271425153215021213063203210b3986387428732872187608782b6b285957497838573b253763284a1849098408640b39843a763876087b58664a5a653763287a14081a451854184906370984086406387608764a5857382735273817321738073a653763287a184a140815371754184908670637032706320817380737653607287a175a154a1a471a37163717031))).map Grid.toRows)
private def box27686_26_gram1281_run0 : Option (Grid 12) := box27686_26_gram1281_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1281_run0_eq : (box27686_26_gram1279_right.bind (run row27686Orientation.signs 32 0x50b6b094b593b493b482b362b062408182713271425153215021213063203210b3986387428732872187608782b6b285957497838573b253763284a1849098408640b39843a763876087b58664a5a653763287a14081a451854184906370984086406387608764a5857382735273817321738073a653763287a184a140815371754184908670637032706320817380737653607287a175a154a1a471a37163717031)) = box27686_26_gram1281_run0 := by decide +kernel

private def box27686_26_gram1281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1281_run0.bind (run row27686Orientation.signs 32 0x50b6b094b593b493b482b362b062408182713271425153215021213063203210b3986387428732872187608782b6b285957497838573b253763284a1849098408640b39843a763876087b58664a5a653763287a14081a45185418490637098408640))).map Grid.toRows)
private def box27686_26_gram1281_run32 : Option (Grid 12) := box27686_26_gram1281_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1281_run32_eq : (box27686_26_gram1281_run0.bind (run row27686Orientation.signs 32 0x50b6b094b593b493b482b362b062408182713271425153215021213063203210b3986387428732872187608782b6b285957497838573b253763284a1849098408640b39843a763876087b58664a5a653763287a14081a45185418490637098408640)) = box27686_26_gram1281_run32 := by decide +kernel

private def box27686_26_gram1281_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1281_run32.bind (run row27686Orientation.signs 17 0x50b6b094b593b493b482b362b062408182713271425153215021213063203210b398))).map Grid.toRows)
private def box27686_26_gram1281_run64 : Option (Grid 12) := box27686_26_gram1281_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1281_run64_eq : (box27686_26_gram1281_run32.bind (run row27686Orientation.signs 17 0x50b6b094b593b493b482b362b062408182713271425153215021213063203210b398)) = box27686_26_gram1281_run64 := by decide +kernel

private theorem box27686_26_gram1281_run : box27686_26_gram1279_right.bind (run row27686Orientation.signs 81 0x50b6b094b593b493b482b362b062408182713271425153215021213063203210b3986387428732872187608782b6b285957497838573b253763284a1849098408640b39843a763876087b58664a5a653763287a14081a451854184906370984086406387608764a5857382735273817321738073a653763287a184a140815371754184908670637032706320817380737653607287a175a154a1a471a37163717031) = box27686_26_gram1281_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x50b6b094b593b493b482b362b062408182713271425153215021213063203210b3986387428732872187608782b6b285957497838573b253763284a1849098408640b39843a763876087b58664a5a653763287a14081a451854184906370984086406387608764a5857382735273817321738073a653763287a184a140815371754184908670637032706320817380737653607287a175a154a1a471a37163717031 box27686_26_gram1281_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x50b6b094b593b493b482b362b062408182713271425153215021213063203210b3986387428732872187608782b6b285957497838573b253763284a1849098408640b39843a763876087b58664a5a653763287a14081a45185418490637098408640 box27686_26_gram1281_run32_eq (box27686_26_gram1281_run64_eq))

def box27686_26_gram1281 : Tree 12 := .close 81 0x50b6b094b593b493b482b362b062408182713271425153215021213063203210b3986387428732872187608782b6b285957497838573b253763284a1849098408640b39843a763876087b58664a5a653763287a14081a451854184906370984086406387608764a5857382735273817321738073a653763287a184a140815371754184908670637032706320817380737653607287a175a154a1a471a37163717031
private theorem box27686_26_gram1281_checked : box27686_26_gram1281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1279_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1281_run (by decide +kernel)

def box27686_26_gram1279 : Tree 12 := .split 24 0x8490984061a54081a6718490984061a5978384a14081a6718173807387a184a1849084a781738073765387a1a471a451 1 7 (-38946335238856) box27686_26_gram1280 box27686_26_gram1281
private theorem box27686_26_gram1279_checked : box27686_26_gram1279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1278_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1279_run box27686_26_gram1279_left_eq box27686_26_gram1279_right_eq box27686_26_gram1280_checked box27686_26_gram1281_checked

private def box27686_26_gram1282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1278_right.bind (run row27686Orientation.signs 5 0x978398308073765375a1))).map Grid.toRows)
private def box27686_26_gram1282_run0 : Option (Grid 12) := box27686_26_gram1282_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1282_run0_eq : (box27686_26_gram1278_right.bind (run row27686Orientation.signs 5 0x978398308073765375a1)) = box27686_26_gram1282_run0 := by decide +kernel

private theorem box27686_26_gram1282_run : box27686_26_gram1278_right.bind (run row27686Orientation.signs 5 0x978398308073765375a1) = box27686_26_gram1282_run0 :=
  box27686_26_gram1282_run0_eq

private def box27686_26_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1282_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram1282_left : Option (Grid 12) := box27686_26_gram1282_leftRows.map Grid.ofRows
private theorem box27686_26_gram1282_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1282_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram1282_left := by decide +kernel

private def box27686_26_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1282_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram1282_right : Option (Grid 12) := box27686_26_gram1282_rightRows.map Grid.ofRows
private theorem box27686_26_gram1282_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1282_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram1282_right := by decide +kernel

private def box27686_26_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1282_left.bind (run row27686Orientation.signs 22 0x81748493817387a19871437171949174819397839183817387a1981043a7917491738173807387a1a471a371))).map Grid.toRows)
private def box27686_26_gram1283_run0 : Option (Grid 12) := box27686_26_gram1283_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1283_run0_eq : (box27686_26_gram1282_left.bind (run row27686Orientation.signs 22 0x81748493817387a19871437171949174819397839183817387a1981043a7917491738173807387a1a471a371)) = box27686_26_gram1283_run0 := by decide +kernel

private theorem box27686_26_gram1283_run : box27686_26_gram1282_left.bind (run row27686Orientation.signs 22 0x81748493817387a19871437171949174819397839183817387a1981043a7917491738173807387a1a471a371) = box27686_26_gram1283_run0 :=
  box27686_26_gram1283_run0_eq

def box27686_26_gram1283 : Tree 12 := .close 22 0x81748493817387a19871437171949174819397839183817387a1981043a7917491738173807387a1a471a371
private theorem box27686_26_gram1283_checked : box27686_26_gram1283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1282_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1283_run (by decide +kernel)

private def box27686_26_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1282_right.bind (run row27686Orientation.signs 32 0x638776326387763263706387608776326387765387a16370864063a8608764a5a685a653765385a140818490637098408640608764a5857381738073a653765387a184a140818490637098406087817380737653637287a184a185715471537132708475857381737653607287a175a154a1a4718471a371537140717031))).map Grid.toRows)
private def box27686_26_gram1284_run0 : Option (Grid 12) := box27686_26_gram1284_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1284_run0_eq : (box27686_26_gram1282_right.bind (run row27686Orientation.signs 32 0x638776326387763263706387608776326387765387a16370864063a8608764a5a685a653765385a140818490637098408640608764a5857381738073a653765387a184a140818490637098406087817380737653637287a184a185715471537132708475857381737653607287a175a154a1a4718471a371537140717031)) = box27686_26_gram1284_run0 := by decide +kernel

private def box27686_26_gram1284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1284_run0.bind (run row27686Orientation.signs 31 0x638776326387763263706387608776326387765387a16370864063a8608764a5a685a653765385a140818490637098408640608764a5857381738073a653))).map Grid.toRows)
private def box27686_26_gram1284_run32 : Option (Grid 12) := box27686_26_gram1284_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1284_run32_eq : (box27686_26_gram1284_run0.bind (run row27686Orientation.signs 31 0x638776326387763263706387608776326387765387a16370864063a8608764a5a685a653765385a140818490637098408640608764a5857381738073a653)) = box27686_26_gram1284_run32 := by decide +kernel

private theorem box27686_26_gram1284_run : box27686_26_gram1282_right.bind (run row27686Orientation.signs 63 0x638776326387763263706387608776326387765387a16370864063a8608764a5a685a653765385a140818490637098408640608764a5857381738073a653765387a184a140818490637098406087817380737653637287a184a185715471537132708475857381737653607287a175a154a1a4718471a371537140717031) = box27686_26_gram1284_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x638776326387763263706387608776326387765387a16370864063a8608764a5a685a653765385a140818490637098408640608764a5857381738073a653765387a184a140818490637098406087817380737653637287a184a185715471537132708475857381737653607287a175a154a1a4718471a371537140717031 box27686_26_gram1284_run0_eq (box27686_26_gram1284_run32_eq)

private def box27686_26_gram1284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1284_run32 0 0 3 7 (73170009526101) false).map Grid.toRows)
private def box27686_26_gram1284_left : Option (Grid 12) := box27686_26_gram1284_leftRows.map Grid.ofRows
private theorem box27686_26_gram1284_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1284_run32 0 0 3 7 (73170009526101) false = box27686_26_gram1284_left := by decide +kernel

private def box27686_26_gram1284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1284_run32 0 0 3 7 (73170009526101) true).map Grid.toRows)
private def box27686_26_gram1284_right : Option (Grid 12) := box27686_26_gram1284_rightRows.map Grid.ofRows
private theorem box27686_26_gram1284_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1284_run32 0 0 3 7 (73170009526101) true = box27686_26_gram1284_right := by decide +kernel

private def box27686_26_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1284_left.bind (run row27686Orientation.signs 32 0x108381a28072a271213032103287218782b6b2858673857382732173b253763287a185a163703270b3a9b3a86387b586a974a9839783867385735273817360727632a37153717031))).map Grid.toRows)
private def box27686_26_gram1285_run0 : Option (Grid 12) := box27686_26_gram1285_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1285_run0_eq : (box27686_26_gram1284_left.bind (run row27686Orientation.signs 32 0x108381a28072a271213032103287218782b6b2858673857382732173b253763287a185a163703270b3a9b3a86387b586a974a9839783867385735273817360727632a37153717031)) = box27686_26_gram1285_run0 := by decide +kernel

private def box27686_26_gram1285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1285_run0.bind (run row27686Orientation.signs 4 0x108381a28072a271))).map Grid.toRows)
private def box27686_26_gram1285_run32 : Option (Grid 12) := box27686_26_gram1285_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1285_run32_eq : (box27686_26_gram1285_run0.bind (run row27686Orientation.signs 4 0x108381a28072a271)) = box27686_26_gram1285_run32 := by decide +kernel

private theorem box27686_26_gram1285_run : box27686_26_gram1284_left.bind (run row27686Orientation.signs 36 0x108381a28072a271213032103287218782b6b2858673857382732173b253763287a185a163703270b3a9b3a86387b586a974a9839783867385735273817360727632a37153717031) = box27686_26_gram1285_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x108381a28072a271213032103287218782b6b2858673857382732173b253763287a185a163703270b3a9b3a86387b586a974a9839783867385735273817360727632a37153717031 box27686_26_gram1285_run0_eq (box27686_26_gram1285_run32_eq)

def box27686_26_gram1285 : Tree 12 := .close 36 0x108381a28072a271213032103287218782b6b2858673857382732173b253763287a185a163703270b3a9b3a86387b586a974a9839783867385735273817360727632a37153717031
private theorem box27686_26_gram1285_checked : box27686_26_gram1285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1284_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1285_run (by decide +kernel)

private def box27686_26_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1284_right.bind (run row27686Orientation.signs 32 0x108381a280727032a281a271213032103287218782b6b285867385738273b253763287a163703270b3a86387b586867352738173217360727632a371703163703270))).map Grid.toRows)
private def box27686_26_gram1286_run0 : Option (Grid 12) := box27686_26_gram1286_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1286_run0_eq : (box27686_26_gram1284_right.bind (run row27686Orientation.signs 32 0x108381a280727032a281a271213032103287218782b6b285867385738273b253763287a163703270b3a86387b586867352738173217360727632a371703163703270)) = box27686_26_gram1286_run0 := by decide +kernel

private def box27686_26_gram1286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1286_run0.bind (run row27686Orientation.signs 1 0x1083))).map Grid.toRows)
private def box27686_26_gram1286_run32 : Option (Grid 12) := box27686_26_gram1286_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1286_run32_eq : (box27686_26_gram1286_run0.bind (run row27686Orientation.signs 1 0x1083)) = box27686_26_gram1286_run32 := by decide +kernel

private theorem box27686_26_gram1286_run : box27686_26_gram1284_right.bind (run row27686Orientation.signs 33 0x108381a280727032a281a271213032103287218782b6b285867385738273b253763287a163703270b3a86387b586867352738173217360727632a371703163703270) = box27686_26_gram1286_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x108381a280727032a281a271213032103287218782b6b285867385738273b253763287a163703270b3a86387b586867352738173217360727632a371703163703270 box27686_26_gram1286_run0_eq (box27686_26_gram1286_run32_eq)

def box27686_26_gram1286 : Tree 12 := .close 33 0x108381a280727032a281a271213032103287218782b6b285867385738273b253763287a163703270b3a86387b586867352738173217360727632a371703163703270
private theorem box27686_26_gram1286_checked : box27686_26_gram1286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1284_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1286_run (by decide +kernel)

def box27686_26_gram1284 : Tree 12 := .split 63 0x638776326387763263706387608776326387765387a16370864063a8608764a5a685a653765385a140818490637098408640608764a5857381738073a653765387a184a140818490637098406087817380737653637287a184a185715471537132708475857381737653607287a175a154a1a4718471a371537140717031 3 7 (73170009526101) box27686_26_gram1285 box27686_26_gram1286
private theorem box27686_26_gram1284_checked : box27686_26_gram1284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1282_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1284_run box27686_26_gram1284_left_eq box27686_26_gram1284_right_eq box27686_26_gram1285_checked box27686_26_gram1286_checked

def box27686_26_gram1282 : Tree 12 := .split 5 0x978398308073765375a1 1 7 (-38946335238856) box27686_26_gram1283 box27686_26_gram1284
private theorem box27686_26_gram1282_checked : box27686_26_gram1282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1278_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1282_run box27686_26_gram1282_left_eq box27686_26_gram1282_right_eq box27686_26_gram1283_checked box27686_26_gram1284_checked

def box27686_26_gram1278 : Tree 12 := .split 3 0x637232707031 1 10 (39000603088564) box27686_26_gram1279 box27686_26_gram1282
private theorem box27686_26_gram1278_checked : box27686_26_gram1278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1277_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1278_run box27686_26_gram1278_left_eq box27686_26_gram1278_right_eq box27686_26_gram1279_checked box27686_26_gram1282_checked

private def box27686_26_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1277_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_26_gram1287_run0 : Option (Grid 12) := box27686_26_gram1287_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1287_run0_eq : (box27686_26_gram1277_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_26_gram1287_run0 := by decide +kernel

private theorem box27686_26_gram1287_run : box27686_26_gram1277_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_26_gram1287_run0 :=
  box27686_26_gram1287_run0_eq

private def box27686_26_gram1287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1287_run0 0 0 1 10 (39000603088564) false).map Grid.toRows)
private def box27686_26_gram1287_left : Option (Grid 12) := box27686_26_gram1287_leftRows.map Grid.ofRows
private theorem box27686_26_gram1287_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1287_run0 0 0 1 10 (39000603088564) false = box27686_26_gram1287_left := by decide +kernel

private def box27686_26_gram1287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1287_run0 0 0 1 10 (39000603088564) true).map Grid.toRows)
private def box27686_26_gram1287_right : Option (Grid 12) := box27686_26_gram1287_rightRows.map Grid.ofRows
private theorem box27686_26_gram1287_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1287_run0 0 0 1 10 (39000603088564) true = box27686_26_gram1287_right := by decide +kernel

private def box27686_26_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1287_left.bind (run row27686Orientation.signs 18 0x63729783849098409173765363724081978384a1849084a78173807387a175a1a471a451))).map Grid.toRows)
private def box27686_26_gram1288_run0 : Option (Grid 12) := box27686_26_gram1288_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1288_run0_eq : (box27686_26_gram1287_left.bind (run row27686Orientation.signs 18 0x63729783849098409173765363724081978384a1849084a78173807387a175a1a471a451)) = box27686_26_gram1288_run0 := by decide +kernel

private theorem box27686_26_gram1288_run : box27686_26_gram1287_left.bind (run row27686Orientation.signs 18 0x63729783849098409173765363724081978384a1849084a78173807387a175a1a471a451) = box27686_26_gram1288_run0 :=
  box27686_26_gram1288_run0_eq

private def box27686_26_gram1288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1288_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram1288_left : Option (Grid 12) := box27686_26_gram1288_leftRows.map Grid.ofRows
private theorem box27686_26_gram1288_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1288_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram1288_left := by decide +kernel

private def box27686_26_gram1288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1288_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram1288_right : Option (Grid 12) := box27686_26_gram1288_rightRows.map Grid.ofRows
private theorem box27686_26_gram1288_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1288_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram1288_right := by decide +kernel

private def box27686_26_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1288_left.bind (run row27686Orientation.signs 10 0x987197417194917481749183817387a184a1a471))).map Grid.toRows)
private def box27686_26_gram1289_run0 : Option (Grid 12) := box27686_26_gram1289_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1289_run0_eq : (box27686_26_gram1288_left.bind (run row27686Orientation.signs 10 0x987197417194917481749183817387a184a1a471)) = box27686_26_gram1289_run0 := by decide +kernel

private theorem box27686_26_gram1289_run : box27686_26_gram1288_left.bind (run row27686Orientation.signs 10 0x987197417194917481749183817387a184a1a471) = box27686_26_gram1289_run0 :=
  box27686_26_gram1289_run0_eq

def box27686_26_gram1289 : Tree 12 := .close 10 0x987197417194917481749183817387a184a1a471
private theorem box27686_26_gram1289_checked : box27686_26_gram1289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1288_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1289_run (by decide +kernel)

private def box27686_26_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1288_right.bind (run row27686Orientation.signs 32 0x873080b990b8807370828072b062872198402130321032872187608782b6b285b253763287a184a1408184908640b39863876087b58685738273527381738073763287a184a14081a451849098408640638764a581732173a653765384a1408154715371a451854175418490867063703270608780737653607287a175a1a4715471a3716371537175417031))).map Grid.toRows)
private def box27686_26_gram1290_run0 : Option (Grid 12) := box27686_26_gram1290_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1290_run0_eq : (box27686_26_gram1288_right.bind (run row27686Orientation.signs 32 0x873080b990b8807370828072b062872198402130321032872187608782b6b285b253763287a184a1408184908640b39863876087b58685738273527381738073763287a184a14081a451849098408640638764a581732173a653765384a1408154715371a451854175418490867063703270608780737653607287a175a1a4715471a3716371537175417031)) = box27686_26_gram1290_run0 := by decide +kernel

private def box27686_26_gram1290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1290_run0.bind (run row27686Orientation.signs 32 0x873080b990b8807370828072b062872198402130321032872187608782b6b285b253763287a184a1408184908640b39863876087b58685738273527381738073763287a184a14081a4518490))).map Grid.toRows)
private def box27686_26_gram1290_run32 : Option (Grid 12) := box27686_26_gram1290_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1290_run32_eq : (box27686_26_gram1290_run0.bind (run row27686Orientation.signs 32 0x873080b990b8807370828072b062872198402130321032872187608782b6b285b253763287a184a1408184908640b39863876087b58685738273527381738073763287a184a14081a4518490)) = box27686_26_gram1290_run32 := by decide +kernel

private def box27686_26_gram1290_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1290_run32.bind (run row27686Orientation.signs 6 0x873080b990b8807370828072))).map Grid.toRows)
private def box27686_26_gram1290_run64 : Option (Grid 12) := box27686_26_gram1290_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1290_run64_eq : (box27686_26_gram1290_run32.bind (run row27686Orientation.signs 6 0x873080b990b8807370828072)) = box27686_26_gram1290_run64 := by decide +kernel

private theorem box27686_26_gram1290_run : box27686_26_gram1288_right.bind (run row27686Orientation.signs 70 0x873080b990b8807370828072b062872198402130321032872187608782b6b285b253763287a184a1408184908640b39863876087b58685738273527381738073763287a184a14081a451849098408640638764a581732173a653765384a1408154715371a451854175418490867063703270608780737653607287a175a1a4715471a3716371537175417031) = box27686_26_gram1290_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x873080b990b8807370828072b062872198402130321032872187608782b6b285b253763287a184a1408184908640b39863876087b58685738273527381738073763287a184a14081a451849098408640638764a581732173a653765384a1408154715371a451854175418490867063703270608780737653607287a175a1a4715471a3716371537175417031 box27686_26_gram1290_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x873080b990b8807370828072b062872198402130321032872187608782b6b285b253763287a184a1408184908640b39863876087b58685738273527381738073763287a184a14081a4518490 box27686_26_gram1290_run32_eq (box27686_26_gram1290_run64_eq))

def box27686_26_gram1290 : Tree 12 := .close 70 0x873080b990b8807370828072b062872198402130321032872187608782b6b285b253763287a184a1408184908640b39863876087b58685738273527381738073763287a184a14081a451849098408640638764a581732173a653765384a1408154715371a451854175418490867063703270608780737653607287a175a1a4715471a3716371537175417031
private theorem box27686_26_gram1290_checked : box27686_26_gram1290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1288_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1290_run (by decide +kernel)

def box27686_26_gram1288 : Tree 12 := .split 18 0x63729783849098409173765363724081978384a1849084a78173807387a175a1a471a451 1 7 (-38946335238856) box27686_26_gram1289 box27686_26_gram1290
private theorem box27686_26_gram1288_checked : box27686_26_gram1288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1287_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1288_run box27686_26_gram1288_left_eq box27686_26_gram1288_right_eq box27686_26_gram1289_checked box27686_26_gram1290_checked

private def box27686_26_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1287_right.bind (run row27686Orientation.signs 10 0x6372978384737653637287a198308173807375a1))).map Grid.toRows)
private def box27686_26_gram1291_run0 : Option (Grid 12) := box27686_26_gram1291_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1291_run0_eq : (box27686_26_gram1287_right.bind (run row27686Orientation.signs 10 0x6372978384737653637287a198308173807375a1)) = box27686_26_gram1291_run0 := by decide +kernel

private theorem box27686_26_gram1291_run : box27686_26_gram1287_right.bind (run row27686Orientation.signs 10 0x6372978384737653637287a198308173807375a1) = box27686_26_gram1291_run0 :=
  box27686_26_gram1291_run0_eq

private def box27686_26_gram1291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1291_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram1291_left : Option (Grid 12) := box27686_26_gram1291_leftRows.map Grid.ofRows
private theorem box27686_26_gram1291_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1291_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram1291_left := by decide +kernel

private def box27686_26_gram1291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1291_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram1291_right : Option (Grid 12) := box27686_26_gram1291_rightRows.map Grid.ofRows
private theorem box27686_26_gram1291_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1291_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram1291_right := by decide +kernel

private def box27686_26_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1291_left.bind (run row27686Orientation.signs 27 0xa871874184909840719491748193978391838173807387a14081987184719731903184909174918391738173807387a184a1a4717031))).map Grid.toRows)
private def box27686_26_gram1292_run0 : Option (Grid 12) := box27686_26_gram1292_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1292_run0_eq : (box27686_26_gram1291_left.bind (run row27686Orientation.signs 27 0xa871874184909840719491748193978391838173807387a14081987184719731903184909174918391738173807387a184a1a4717031)) = box27686_26_gram1292_run0 := by decide +kernel

private theorem box27686_26_gram1292_run : box27686_26_gram1291_left.bind (run row27686Orientation.signs 27 0xa871874184909840719491748193978391838173807387a14081987184719731903184909174918391738173807387a184a1a4717031) = box27686_26_gram1292_run0 :=
  box27686_26_gram1292_run0_eq

def box27686_26_gram1292 : Tree 12 := .close 27 0xa871874184909840719491748193978391838173807387a14081987184719731903184909174918391738173807387a184a1a4717031
private theorem box27686_26_gram1292_checked : box27686_26_gram1292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1291_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1292_run (by decide +kernel)

private def box27686_26_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1291_right.bind (run row27686Orientation.signs 26 0x40818490608764a59173a653765387a184a140816370817380737653637063757653607287a175a184a1a4715471a37153717031))).map Grid.toRows)
private def box27686_26_gram1293_run0 : Option (Grid 12) := box27686_26_gram1293_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1293_run0_eq : (box27686_26_gram1291_right.bind (run row27686Orientation.signs 26 0x40818490608764a59173a653765387a184a140816370817380737653637063757653607287a175a184a1a4715471a37153717031)) = box27686_26_gram1293_run0 := by decide +kernel

private theorem box27686_26_gram1293_run : box27686_26_gram1291_right.bind (run row27686Orientation.signs 26 0x40818490608764a59173a653765387a184a140816370817380737653637063757653607287a175a184a1a4715471a37153717031) = box27686_26_gram1293_run0 :=
  box27686_26_gram1293_run0_eq

private def box27686_26_gram1293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1293_run0 0 0 3 7 (84961771122275) false).map Grid.toRows)
private def box27686_26_gram1293_left : Option (Grid 12) := box27686_26_gram1293_leftRows.map Grid.ofRows
private theorem box27686_26_gram1293_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1293_run0 0 0 3 7 (84961771122275) false = box27686_26_gram1293_left := by decide +kernel

private def box27686_26_gram1293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1293_run0 0 0 3 7 (84961771122275) true).map Grid.toRows)
private def box27686_26_gram1293_right : Option (Grid 12) := box27686_26_gram1293_rightRows.map Grid.ofRows
private theorem box27686_26_gram1293_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1293_run0 0 0 3 7 (84961771122275) true = box27686_26_gram1293_right := by decide +kernel

private def box27686_26_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1293_left.bind (run row27686Orientation.signs 32 0x108381a280727032a281a271213032103287218782b6b285b25387a1864064876087b58664a586738573827381738073a653763287a14081a6718490637098406387608752738173617321738073763287a184a1408163703270b3a86387817376536072a3715371703163708640))).map Grid.toRows)
private def box27686_26_gram1294_run0 : Option (Grid 12) := box27686_26_gram1294_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1294_run0_eq : (box27686_26_gram1293_left.bind (run row27686Orientation.signs 32 0x108381a280727032a281a271213032103287218782b6b285b25387a1864064876087b58664a586738573827381738073a653763287a14081a6718490637098406387608752738173617321738073763287a184a1408163703270b3a86387817376536072a3715371703163708640)) = box27686_26_gram1294_run0 := by decide +kernel

private def box27686_26_gram1294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1294_run0.bind (run row27686Orientation.signs 23 0x108381a280727032a281a271213032103287218782b6b285b25387a1864064876087b58664a58673857382738173))).map Grid.toRows)
private def box27686_26_gram1294_run32 : Option (Grid 12) := box27686_26_gram1294_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1294_run32_eq : (box27686_26_gram1294_run0.bind (run row27686Orientation.signs 23 0x108381a280727032a281a271213032103287218782b6b285b25387a1864064876087b58664a58673857382738173)) = box27686_26_gram1294_run32 := by decide +kernel

private theorem box27686_26_gram1294_run : box27686_26_gram1293_left.bind (run row27686Orientation.signs 55 0x108381a280727032a281a271213032103287218782b6b285b25387a1864064876087b58664a586738573827381738073a653763287a14081a6718490637098406387608752738173617321738073763287a184a1408163703270b3a86387817376536072a3715371703163708640) = box27686_26_gram1294_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x108381a280727032a281a271213032103287218782b6b285b25387a1864064876087b58664a586738573827381738073a653763287a14081a6718490637098406387608752738173617321738073763287a184a1408163703270b3a86387817376536072a3715371703163708640 box27686_26_gram1294_run0_eq (box27686_26_gram1294_run32_eq)

def box27686_26_gram1294 : Tree 12 := .close 55 0x108381a280727032a281a271213032103287218782b6b285b25387a1864064876087b58664a586738573827381738073a653763287a14081a6718490637098406387608752738173617321738073763287a184a1408163703270b3a86387817376536072a3715371703163708640
private theorem box27686_26_gram1294_checked : box27686_26_gram1294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1293_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1294_run (by decide +kernel)

private def box27686_26_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1293_right.bind (run row27686Orientation.signs 32 0x80b990b8807370828072b0629831608782b6b285918386738273b253763287a16387b58685738173763287a185a1637086406387608764a5527381738073a653763287a184a14081a671857184906370327086409830b3a8608763758173617376536072a371537170316370))).map Grid.toRows)
private def box27686_26_gram1295_run0 : Option (Grid 12) := box27686_26_gram1295_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1295_run0_eq : (box27686_26_gram1293_right.bind (run row27686Orientation.signs 32 0x80b990b8807370828072b0629831608782b6b285918386738273b253763287a16387b58685738173763287a185a1637086406387608764a5527381738073a653763287a184a14081a671857184906370327086409830b3a8608763758173617376536072a371537170316370)) = box27686_26_gram1295_run0 := by decide +kernel

private def box27686_26_gram1295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1295_run0.bind (run row27686Orientation.signs 22 0x80b990b8807370828072b0629831608782b6b285918386738273b253763287a16387b58685738173763287a1))).map Grid.toRows)
private def box27686_26_gram1295_run32 : Option (Grid 12) := box27686_26_gram1295_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1295_run32_eq : (box27686_26_gram1295_run0.bind (run row27686Orientation.signs 22 0x80b990b8807370828072b0629831608782b6b285918386738273b253763287a16387b58685738173763287a1)) = box27686_26_gram1295_run32 := by decide +kernel

private theorem box27686_26_gram1295_run : box27686_26_gram1293_right.bind (run row27686Orientation.signs 54 0x80b990b8807370828072b0629831608782b6b285918386738273b253763287a16387b58685738173763287a185a1637086406387608764a5527381738073a653763287a184a14081a671857184906370327086409830b3a8608763758173617376536072a371537170316370) = box27686_26_gram1295_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x80b990b8807370828072b0629831608782b6b285918386738273b253763287a16387b58685738173763287a185a1637086406387608764a5527381738073a653763287a184a14081a671857184906370327086409830b3a8608763758173617376536072a371537170316370 box27686_26_gram1295_run0_eq (box27686_26_gram1295_run32_eq)

def box27686_26_gram1295 : Tree 12 := .close 54 0x80b990b8807370828072b0629831608782b6b285918386738273b253763287a16387b58685738173763287a185a1637086406387608764a5527381738073a653763287a184a14081a671857184906370327086409830b3a8608763758173617376536072a371537170316370
private theorem box27686_26_gram1295_checked : box27686_26_gram1295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1293_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1295_run (by decide +kernel)

def box27686_26_gram1293 : Tree 12 := .split 26 0x40818490608764a59173a653765387a184a140816370817380737653637063757653607287a175a184a1a4715471a37153717031 3 7 (84961771122275) box27686_26_gram1294 box27686_26_gram1295
private theorem box27686_26_gram1293_checked : box27686_26_gram1293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1291_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1293_run box27686_26_gram1293_left_eq box27686_26_gram1293_right_eq box27686_26_gram1294_checked box27686_26_gram1295_checked

def box27686_26_gram1291 : Tree 12 := .split 10 0x6372978384737653637287a198308173807375a1 1 7 (-38946335238856) box27686_26_gram1292 box27686_26_gram1293
private theorem box27686_26_gram1291_checked : box27686_26_gram1291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1287_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1291_run box27686_26_gram1291_left_eq box27686_26_gram1291_right_eq box27686_26_gram1292_checked box27686_26_gram1293_checked

def box27686_26_gram1287 : Tree 12 := .split 2 0x32707031 1 10 (39000603088564) box27686_26_gram1288 box27686_26_gram1291
private theorem box27686_26_gram1287_checked : box27686_26_gram1287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1277_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1287_run box27686_26_gram1287_left_eq box27686_26_gram1287_right_eq box27686_26_gram1288_checked box27686_26_gram1291_checked

def box27686_26_gram1277 : Tree 12 := .split 0 0x0 3 7 (79065890324188) box27686_26_gram1278 box27686_26_gram1287
private theorem box27686_26_gram1277_checked : box27686_26_gram1277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1275_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1277_run box27686_26_gram1277_left_eq box27686_26_gram1277_right_eq box27686_26_gram1278_checked box27686_26_gram1287_checked

def box27686_26_gram1275 : Tree 12 := .split 5 0x849084939830807387a1 1 7 (-50210378375383) box27686_26_gram1276 box27686_26_gram1277
theorem box27686_26_gram1275_checked : box27686_26_gram1275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1274_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1275_run box27686_26_gram1275_left_eq box27686_26_gram1275_right_eq box27686_26_gram1276_checked box27686_26_gram1277_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
