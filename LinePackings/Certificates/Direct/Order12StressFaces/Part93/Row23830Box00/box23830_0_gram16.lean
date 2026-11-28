module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box00.Bounds

/-! # Gram checks for row 23830 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram0_right.bind (run row23830Orientation.signs 4 0xa1b4502121303210))).map Grid.toRows)
private def box23830_0_gram16_run0 : Option (Grid 12) := box23830_0_gram16_run0Rows.map Grid.ofRows
private theorem box23830_0_gram16_run0_eq : (box23830_0_gram0_right.bind (run row23830Orientation.signs 4 0xa1b4502121303210)) = box23830_0_gram16_run0 := by decide +kernel

private theorem box23830_0_gram16_run : box23830_0_gram0_right.bind (run row23830Orientation.signs 4 0xa1b4502121303210) = box23830_0_gram16_run0 :=
  box23830_0_gram16_run0_eq

private def box23830_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram16_run0 0 0 1 11 (156520458802562) false).map Grid.toRows)
private def box23830_0_gram16_left : Option (Grid 12) := box23830_0_gram16_leftRows.map Grid.ofRows
private theorem box23830_0_gram16_left_eq : splitChild? row23830Orientation.signs box23830_0_gram16_run0 0 0 1 11 (156520458802562) false = box23830_0_gram16_left := by decide +kernel

private def box23830_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram16_run0 0 0 1 11 (156520458802562) true).map Grid.toRows)
private def box23830_0_gram16_right : Option (Grid 12) := box23830_0_gram16_rightRows.map Grid.ofRows
private theorem box23830_0_gram16_right_eq : splitChild? row23830Orientation.signs box23830_0_gram16_run0 0 0 1 11 (156520458802562) true = box23830_0_gram16_right := by decide +kernel

private def box23830_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram16_left.bind (run row23830Orientation.signs 3 0xb69054b1b051))).map Grid.toRows)
private def box23830_0_gram17_run0 : Option (Grid 12) := box23830_0_gram17_run0Rows.map Grid.ofRows
private theorem box23830_0_gram17_run0_eq : (box23830_0_gram16_left.bind (run row23830Orientation.signs 3 0xb69054b1b051)) = box23830_0_gram17_run0 := by decide +kernel

private theorem box23830_0_gram17_run : box23830_0_gram16_left.bind (run row23830Orientation.signs 3 0xb69054b1b051) = box23830_0_gram17_run0 :=
  box23830_0_gram17_run0_eq

private def box23830_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram17_run0 0 0 0 5 (160921300411226) false).map Grid.toRows)
private def box23830_0_gram17_left : Option (Grid 12) := box23830_0_gram17_leftRows.map Grid.ofRows
private theorem box23830_0_gram17_left_eq : splitChild? row23830Orientation.signs box23830_0_gram17_run0 0 0 0 5 (160921300411226) false = box23830_0_gram17_left := by decide +kernel

private def box23830_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram17_run0 0 0 0 5 (160921300411226) true).map Grid.toRows)
private def box23830_0_gram17_right : Option (Grid 12) := box23830_0_gram17_rightRows.map Grid.ofRows
private theorem box23830_0_gram17_right_eq : splitChild? row23830Orientation.signs box23830_0_gram17_run0 0 0 0 5 (160921300411226) true = box23830_0_gram17_right := by decide +kernel

private def box23830_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram17_left.bind (run row23830Orientation.signs 32 0x60a4a094a974a964a07270329761745194b064b0b69064a774a6a2767685867576a4869374537153705365b263b286726572617297627532713298b1439197814351b251b05140518531543182317621b321502164b091b0b69021502130532053109210321097b87385718576a4b7537453825381537153753298b14391b251b051405185315431b321502191b0649061902150213053103210738575324391b0514051502191b02150213053203210738561b27532b251b051502121505310))).map Grid.toRows)
private def box23830_0_gram18_run0 : Option (Grid 12) := box23830_0_gram18_run0Rows.map Grid.ofRows
private theorem box23830_0_gram18_run0_eq : (box23830_0_gram17_left.bind (run row23830Orientation.signs 32 0x60a4a094a974a964a07270329761745194b064b0b69064a774a6a2767685867576a4869374537153705365b263b286726572617297627532713298b1439197814351b251b05140518531543182317621b321502164b091b0b69021502130532053109210321097b87385718576a4b7537453825381537153753298b14391b251b051405185315431b321502191b0649061902150213053103210738575324391b0514051502191b02150213053203210738561b27532b251b051502121505310)) = box23830_0_gram18_run0 := by decide +kernel

private def box23830_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram18_run0.bind (run row23830Orientation.signs 32 0x60a4a094a974a964a07270329761745194b064b0b69064a774a6a2767685867576a4869374537153705365b263b286726572617297627532713298b1439197814351b251b05140518531543182317621b321502164b091b0b69021502130532053109210321097b87385718576a4b7537453825381537153753298b14391b251))).map Grid.toRows)
private def box23830_0_gram18_run32 : Option (Grid 12) := box23830_0_gram18_run32Rows.map Grid.ofRows
private theorem box23830_0_gram18_run32_eq : (box23830_0_gram18_run0.bind (run row23830Orientation.signs 32 0x60a4a094a974a964a07270329761745194b064b0b69064a774a6a2767685867576a4869374537153705365b263b286726572617297627532713298b1439197814351b251b05140518531543182317621b321502164b091b0b69021502130532053109210321097b87385718576a4b7537453825381537153753298b14391b251)) = box23830_0_gram18_run32 := by decide +kernel

private def box23830_0_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram18_run32.bind (run row23830Orientation.signs 32 0x60a4a094a974a964a07270329761745194b064b0b69064a774a6a2767685867576a4869374537153705365b263b286726572617297627532713298b143919781))).map Grid.toRows)
private def box23830_0_gram18_run64 : Option (Grid 12) := box23830_0_gram18_run64Rows.map Grid.ofRows
private theorem box23830_0_gram18_run64_eq : (box23830_0_gram18_run32.bind (run row23830Orientation.signs 32 0x60a4a094a974a964a07270329761745194b064b0b69064a774a6a2767685867576a4869374537153705365b263b286726572617297627532713298b143919781)) = box23830_0_gram18_run64 := by decide +kernel

private theorem box23830_0_gram18_run : box23830_0_gram17_left.bind (run row23830Orientation.signs 96 0x60a4a094a974a964a07270329761745194b064b0b69064a774a6a2767685867576a4869374537153705365b263b286726572617297627532713298b1439197814351b251b05140518531543182317621b321502164b091b0b69021502130532053109210321097b87385718576a4b7537453825381537153753298b14391b251b051405185315431b321502191b0649061902150213053103210738575324391b0514051502191b02150213053203210738561b27532b251b051502121505310) = box23830_0_gram18_run64 :=
  run_from_eq row23830Orientation.signs 32 64 0x60a4a094a974a964a07270329761745194b064b0b69064a774a6a2767685867576a4869374537153705365b263b286726572617297627532713298b1439197814351b251b05140518531543182317621b321502164b091b0b69021502130532053109210321097b87385718576a4b7537453825381537153753298b14391b251b051405185315431b321502191b0649061902150213053103210738575324391b0514051502191b02150213053203210738561b27532b251b051502121505310 box23830_0_gram18_run0_eq (run_from_eq row23830Orientation.signs 32 32 0x60a4a094a974a964a07270329761745194b064b0b69064a774a6a2767685867576a4869374537153705365b263b286726572617297627532713298b1439197814351b251b05140518531543182317621b321502164b091b0b69021502130532053109210321097b87385718576a4b7537453825381537153753298b14391b251 box23830_0_gram18_run32_eq (box23830_0_gram18_run64_eq))

def box23830_0_gram18 : Tree 12 := .close 96 0x60a4a094a974a964a07270329761745194b064b0b69064a774a6a2767685867576a4869374537153705365b263b286726572617297627532713298b1439197814351b251b05140518531543182317621b321502164b091b0b69021502130532053109210321097b87385718576a4b7537453825381537153753298b14391b251b051405185315431b321502191b0649061902150213053103210738575324391b0514051502191b02150213053203210738561b27532b251b051502121505310
private theorem box23830_0_gram18_checked : box23830_0_gram18.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box23830_0_gram18_run (by decide +kernel)

private def box23830_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram17_right.bind (run row23830Orientation.signs 19 0x7385215375322130321073852153753221303210738521537532213032102130321021535310))).map Grid.toRows)
private def box23830_0_gram19_run0 : Option (Grid 12) := box23830_0_gram19_run0Rows.map Grid.ofRows
private theorem box23830_0_gram19_run0_eq : (box23830_0_gram17_right.bind (run row23830Orientation.signs 19 0x7385215375322130321073852153753221303210738521537532213032102130321021535310)) = box23830_0_gram19_run0 := by decide +kernel

private theorem box23830_0_gram19_run : box23830_0_gram17_right.bind (run row23830Orientation.signs 19 0x7385215375322130321073852153753221303210738521537532213032102130321021535310) = box23830_0_gram19_run0 :=
  box23830_0_gram19_run0_eq

private def box23830_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram19_run0 0 0 1 11 (132702028681120) false).map Grid.toRows)
private def box23830_0_gram19_left : Option (Grid 12) := box23830_0_gram19_leftRows.map Grid.ofRows
private theorem box23830_0_gram19_left_eq : splitChild? row23830Orientation.signs box23830_0_gram19_run0 0 0 1 11 (132702028681120) false = box23830_0_gram19_left := by decide +kernel

private def box23830_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram19_run0 0 0 1 11 (132702028681120) true).map Grid.toRows)
private def box23830_0_gram19_right : Option (Grid 12) := box23830_0_gram19_rightRows.map Grid.ofRows
private theorem box23830_0_gram19_right_eq : splitChild? row23830Orientation.signs box23830_0_gram19_run0 0 0 1 11 (132702028681120) true = box23830_0_gram19_right := by decide +kernel

private def box23830_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram19_left.bind (run row23830Orientation.signs 15 0x6490a04194b0738575324251405161b073857532703254b1b05121303210))).map Grid.toRows)
private def box23830_0_gram20_run0 : Option (Grid 12) := box23830_0_gram20_run0Rows.map Grid.ofRows
private theorem box23830_0_gram20_run0_eq : (box23830_0_gram19_left.bind (run row23830Orientation.signs 15 0x6490a04194b0738575324251405161b073857532703254b1b05121303210)) = box23830_0_gram20_run0 := by decide +kernel

private theorem box23830_0_gram20_run : box23830_0_gram19_left.bind (run row23830Orientation.signs 15 0x6490a04194b0738575324251405161b073857532703254b1b05121303210) = box23830_0_gram20_run0 :=
  box23830_0_gram20_run0_eq

private def box23830_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram20_run0 0 0 0 5 (182539309728336) false).map Grid.toRows)
private def box23830_0_gram20_left : Option (Grid 12) := box23830_0_gram20_leftRows.map Grid.ofRows
private theorem box23830_0_gram20_left_eq : splitChild? row23830Orientation.signs box23830_0_gram20_run0 0 0 0 5 (182539309728336) false = box23830_0_gram20_left := by decide +kernel

private def box23830_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram20_run0 0 0 0 5 (182539309728336) true).map Grid.toRows)
private def box23830_0_gram20_right : Option (Grid 12) := box23830_0_gram20_rightRows.map Grid.ofRows
private theorem box23830_0_gram20_right_eq : splitChild? row23830Orientation.signs box23830_0_gram20_run0 0 0 0 5 (182539309728336) true = box23830_0_gram20_right := by decide +kernel

private def box23830_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram20_left.bind (run row23830Orientation.signs 32 0x50425432425140514321426021305420321064a742a774a640a6a296a276a07676a460a470942153a0729762764297327032a0416490924021307420321042a6a276738576a4a1647453215370537532703294b064b061b0b6904390619042502130321091b5738575324351b05140513250215095405310))).map Grid.toRows)
private def box23830_0_gram21_run0 : Option (Grid 12) := box23830_0_gram21_run0Rows.map Grid.ofRows
private theorem box23830_0_gram21_run0_eq : (box23830_0_gram20_left.bind (run row23830Orientation.signs 32 0x50425432425140514321426021305420321064a742a774a640a6a296a276a07676a460a470942153a0729762764297327032a0416490924021307420321042a6a276738576a4a1647453215370537532703294b064b061b0b6904390619042502130321091b5738575324351b05140513250215095405310)) = box23830_0_gram21_run0 := by decide +kernel

private def box23830_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram21_run0.bind (run row23830Orientation.signs 28 0x50425432425140514321426021305420321064a742a774a640a6a296a276a07676a460a470942153a0729762764297327032a04164909240))).map Grid.toRows)
private def box23830_0_gram21_run32 : Option (Grid 12) := box23830_0_gram21_run32Rows.map Grid.ofRows
private theorem box23830_0_gram21_run32_eq : (box23830_0_gram21_run0.bind (run row23830Orientation.signs 28 0x50425432425140514321426021305420321064a742a774a640a6a296a276a07676a460a470942153a0729762764297327032a04164909240)) = box23830_0_gram21_run32 := by decide +kernel

private theorem box23830_0_gram21_run : box23830_0_gram20_left.bind (run row23830Orientation.signs 60 0x50425432425140514321426021305420321064a742a774a640a6a296a276a07676a460a470942153a0729762764297327032a0416490924021307420321042a6a276738576a4a1647453215370537532703294b064b061b0b6904390619042502130321091b5738575324351b05140513250215095405310) = box23830_0_gram21_run32 :=
  run_from_eq row23830Orientation.signs 32 28 0x50425432425140514321426021305420321064a742a774a640a6a296a276a07676a460a470942153a0729762764297327032a0416490924021307420321042a6a276738576a4a1647453215370537532703294b064b061b0b6904390619042502130321091b5738575324351b05140513250215095405310 box23830_0_gram21_run0_eq (box23830_0_gram21_run32_eq)

def box23830_0_gram21 : Tree 12 := .close 60 0x50425432425140514321426021305420321064a742a774a640a6a296a276a07676a460a470942153a0729762764297327032a0416490924021307420321042a6a276738576a4a1647453215370537532703294b064b061b0b6904390619042502130321091b5738575324351b05140513250215095405310
private theorem box23830_0_gram21_checked : box23830_0_gram21.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box23830_0_gram21_run (by decide +kernel)

private def box23830_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram20_right.bind (run row23830Orientation.signs 12 0x94a66490a940a07294b0a27676a4745370534351b0515310))).map Grid.toRows)
private def box23830_0_gram22_run0 : Option (Grid 12) := box23830_0_gram22_run0Rows.map Grid.ofRows
private theorem box23830_0_gram22_run0_eq : (box23830_0_gram20_right.bind (run row23830Orientation.signs 12 0x94a66490a940a07294b0a27676a4745370534351b0515310)) = box23830_0_gram22_run0 := by decide +kernel

private theorem box23830_0_gram22_run : box23830_0_gram20_right.bind (run row23830Orientation.signs 12 0x94a66490a940a07294b0a27676a4745370534351b0515310) = box23830_0_gram22_run0 :=
  box23830_0_gram22_run0_eq

def box23830_0_gram22 : Tree 12 := .close 12 0x94a66490a940a07294b0a27676a4745370534351b0515310
private theorem box23830_0_gram22_checked : box23830_0_gram22.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box23830_0_gram22_run (by decide +kernel)

def box23830_0_gram20 : Tree 12 := .split 15 0x6490a04194b0738575324251405161b073857532703254b1b05121303210 0 5 (182539309728336) box23830_0_gram21 box23830_0_gram22
private theorem box23830_0_gram20_checked : box23830_0_gram20.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box23830_0_gram20_run box23830_0_gram20_left_eq box23830_0_gram20_right_eq box23830_0_gram21_checked box23830_0_gram22_checked

private def box23830_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram19_right.bind (run row23830Orientation.signs 12 0x94b064b086934351405163b098b154b14391b351b05191b0))).map Grid.toRows)
private def box23830_0_gram23_run0 : Option (Grid 12) := box23830_0_gram23_run0Rows.map Grid.ofRows
private theorem box23830_0_gram23_run0_eq : (box23830_0_gram19_right.bind (run row23830Orientation.signs 12 0x94b064b086934351405163b098b154b14391b351b05191b0)) = box23830_0_gram23_run0 := by decide +kernel

private theorem box23830_0_gram23_run : box23830_0_gram19_right.bind (run row23830Orientation.signs 12 0x94b064b086934351405163b098b154b14391b351b05191b0) = box23830_0_gram23_run0 :=
  box23830_0_gram23_run0_eq

private def box23830_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram23_run0 0 0 0 5 (182539309728336) false).map Grid.toRows)
private def box23830_0_gram23_left : Option (Grid 12) := box23830_0_gram23_leftRows.map Grid.ofRows
private theorem box23830_0_gram23_left_eq : splitChild? row23830Orientation.signs box23830_0_gram23_run0 0 0 0 5 (182539309728336) false = box23830_0_gram23_left := by decide +kernel

private def box23830_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram23_run0 0 0 0 5 (182539309728336) true).map Grid.toRows)
private def box23830_0_gram23_right : Option (Grid 12) := box23830_0_gram23_rightRows.map Grid.ofRows
private theorem box23830_0_gram23_right_eq : splitChild? row23830Orientation.signs box23830_0_gram23_run0 0 0 0 5 (182539309728336) true = box23830_0_gram23_right := by decide +kernel

private def box23830_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram23_left.bind (run row23830Orientation.signs 32 0xb541542042a774a6a276768576a48693745365b2657275328691439164b063b061b0b690b3906190321091b5738576a498b37453b2537532b351b0514051215095405310))).map Grid.toRows)
private def box23830_0_gram24_run0 : Option (Grid 12) := box23830_0_gram24_run0Rows.map Grid.ofRows
private theorem box23830_0_gram24_run0_eq : (box23830_0_gram23_left.bind (run row23830Orientation.signs 32 0xb541542042a774a6a276768576a48693745365b2657275328691439164b063b061b0b690b3906190321091b5738576a498b37453b2537532b351b0514051215095405310)) = box23830_0_gram24_run0 := by decide +kernel

private def box23830_0_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram24_run0.bind (run row23830Orientation.signs 2 0xb5415420))).map Grid.toRows)
private def box23830_0_gram24_run32 : Option (Grid 12) := box23830_0_gram24_run32Rows.map Grid.ofRows
private theorem box23830_0_gram24_run32_eq : (box23830_0_gram24_run0.bind (run row23830Orientation.signs 2 0xb5415420)) = box23830_0_gram24_run32 := by decide +kernel

private theorem box23830_0_gram24_run : box23830_0_gram23_left.bind (run row23830Orientation.signs 34 0xb541542042a774a6a276768576a48693745365b2657275328691439164b063b061b0b690b3906190321091b5738576a498b37453b2537532b351b0514051215095405310) = box23830_0_gram24_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0xb541542042a774a6a276768576a48693745365b2657275328691439164b063b061b0b690b3906190321091b5738576a498b37453b2537532b351b0514051215095405310 box23830_0_gram24_run0_eq (box23830_0_gram24_run32_eq)

def box23830_0_gram24 : Tree 12 := .close 34 0xb541542042a774a6a276768576a48693745365b2657275328691439164b063b061b0b690b3906190321091b5738576a498b37453b2537532b351b0514051215095405310
private theorem box23830_0_gram24_checked : box23830_0_gram24.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box23830_0_gram24_run (by decide +kernel)

private def box23830_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram23_right.bind (run row23830Orientation.signs 30 0x94a664b0b690a94060b2a072b690a27676a470947453b25375324391a04194b06490321097b891b5738598b3b7532153b351b0514051215095405310))).map Grid.toRows)
private def box23830_0_gram25_run0 : Option (Grid 12) := box23830_0_gram25_run0Rows.map Grid.ofRows
private theorem box23830_0_gram25_run0_eq : (box23830_0_gram23_right.bind (run row23830Orientation.signs 30 0x94a664b0b690a94060b2a072b690a27676a470947453b25375324391a04194b06490321097b891b5738598b3b7532153b351b0514051215095405310)) = box23830_0_gram25_run0 := by decide +kernel

private theorem box23830_0_gram25_run : box23830_0_gram23_right.bind (run row23830Orientation.signs 30 0x94a664b0b690a94060b2a072b690a27676a470947453b25375324391a04194b06490321097b891b5738598b3b7532153b351b0514051215095405310) = box23830_0_gram25_run0 :=
  box23830_0_gram25_run0_eq

def box23830_0_gram25 : Tree 12 := .close 30 0x94a664b0b690a94060b2a072b690a27676a470947453b25375324391a04194b06490321097b891b5738598b3b7532153b351b0514051215095405310
private theorem box23830_0_gram25_checked : box23830_0_gram25.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box23830_0_gram25_run (by decide +kernel)

def box23830_0_gram23 : Tree 12 := .split 12 0x94b064b086934351405163b098b154b14391b351b05191b0 0 5 (182539309728336) box23830_0_gram24 box23830_0_gram25
private theorem box23830_0_gram23_checked : box23830_0_gram23.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box23830_0_gram23_run box23830_0_gram23_left_eq box23830_0_gram23_right_eq box23830_0_gram24_checked box23830_0_gram25_checked

def box23830_0_gram19 : Tree 12 := .split 19 0x7385215375322130321073852153753221303210738521537532213032102130321021535310 1 11 (132702028681120) box23830_0_gram20 box23830_0_gram23
private theorem box23830_0_gram19_checked : box23830_0_gram19.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box23830_0_gram19_run box23830_0_gram19_left_eq box23830_0_gram19_right_eq box23830_0_gram20_checked box23830_0_gram23_checked

def box23830_0_gram17 : Tree 12 := .split 3 0xb69054b1b051 0 5 (160921300411226) box23830_0_gram18 box23830_0_gram19
private theorem box23830_0_gram17_checked : box23830_0_gram17.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box23830_0_gram17_run box23830_0_gram17_left_eq box23830_0_gram17_right_eq box23830_0_gram18_checked box23830_0_gram19_checked

private def box23830_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram16_right.bind (run row23830Orientation.signs 10 0x4391b09140919541b39891b5958398b154b1b051))).map Grid.toRows)
private def box23830_0_gram26_run0 : Option (Grid 12) := box23830_0_gram26_run0Rows.map Grid.ofRows
private theorem box23830_0_gram26_run0_eq : (box23830_0_gram16_right.bind (run row23830Orientation.signs 10 0x4391b09140919541b39891b5958398b154b1b051)) = box23830_0_gram26_run0 := by decide +kernel

private theorem box23830_0_gram26_run : box23830_0_gram16_right.bind (run row23830Orientation.signs 10 0x4391b09140919541b39891b5958398b154b1b051) = box23830_0_gram26_run0 :=
  box23830_0_gram26_run0_eq

private def box23830_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram26_run0 0 0 0 5 (160976428780992) false).map Grid.toRows)
private def box23830_0_gram26_left : Option (Grid 12) := box23830_0_gram26_leftRows.map Grid.ofRows
private theorem box23830_0_gram26_left_eq : splitChild? row23830Orientation.signs box23830_0_gram26_run0 0 0 0 5 (160976428780992) false = box23830_0_gram26_left := by decide +kernel

private def box23830_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram26_run0 0 0 0 5 (160976428780992) true).map Grid.toRows)
private def box23830_0_gram26_right : Option (Grid 12) := box23830_0_gram26_rightRows.map Grid.ofRows
private theorem box23830_0_gram26_right_eq : splitChild? row23830Orientation.signs box23830_0_gram26_run0 0 0 0 5 (160976428780992) true = box23830_0_gram26_right := by decide +kernel

private def box23830_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram26_left.bind (run row23830Orientation.signs 10 0x50b990b550b3b053b3519541534154b095405310))).map Grid.toRows)
private def box23830_0_gram27_run0 : Option (Grid 12) := box23830_0_gram27_run0Rows.map Grid.ofRows
private theorem box23830_0_gram27_run0_eq : (box23830_0_gram26_left.bind (run row23830Orientation.signs 10 0x50b990b550b3b053b3519541534154b095405310)) = box23830_0_gram27_run0 := by decide +kernel

private theorem box23830_0_gram27_run : box23830_0_gram26_left.bind (run row23830Orientation.signs 10 0x50b990b550b3b053b3519541534154b095405310) = box23830_0_gram27_run0 :=
  box23830_0_gram27_run0_eq

def box23830_0_gram27 : Tree 12 := .close 10 0x50b990b550b3b053b3519541534154b095405310
private theorem box23830_0_gram27_checked : box23830_0_gram27.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box23830_0_gram27_run (by decide +kernel)

private def box23830_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram26_right.bind (run row23830Orientation.signs 32 0x97b864a77385718576a47194b253b73275327491709197817690321097b864a77385718576a4b732753274917091978176902130321064a77385718576a47194753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b8738571857194b2532153b7327532709197812130321097b873857194b2532153b73275327491b69064902130321097b8738571857532439140912130321081b991b573859583b753b25321537532b3515310))).map Grid.toRows)
private def box23830_0_gram28_run0 : Option (Grid 12) := box23830_0_gram28_run0Rows.map Grid.ofRows
private theorem box23830_0_gram28_run0_eq : (box23830_0_gram26_right.bind (run row23830Orientation.signs 32 0x97b864a77385718576a47194b253b73275327491709197817690321097b864a77385718576a4b732753274917091978176902130321064a77385718576a47194753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b8738571857194b2532153b7327532709197812130321097b873857194b2532153b73275327491b69064902130321097b8738571857532439140912130321081b991b573859583b753b25321537532b3515310)) = box23830_0_gram28_run0 := by decide +kernel

private def box23830_0_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram28_run0.bind (run row23830Orientation.signs 32 0x97b864a77385718576a47194b253b73275327491709197817690321097b864a77385718576a4b732753274917091978176902130321064a77385718576a47194753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b8738571857194b2532153b732753270919781))).map Grid.toRows)
private def box23830_0_gram28_run32 : Option (Grid 12) := box23830_0_gram28_run32Rows.map Grid.ofRows
private theorem box23830_0_gram28_run32_eq : (box23830_0_gram28_run0.bind (run row23830Orientation.signs 32 0x97b864a77385718576a47194b253b73275327491709197817690321097b864a77385718576a4b732753274917091978176902130321064a77385718576a47194753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b8738571857194b2532153b732753270919781)) = box23830_0_gram28_run32 := by decide +kernel

private def box23830_0_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram28_run32.bind (run row23830Orientation.signs 32 0x97b864a77385718576a47194b253b73275327491709197817690321097b864a77385718576a4b732753274917091978176902130321064a77385718576a47194753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b7327532))).map Grid.toRows)
private def box23830_0_gram28_run64 : Option (Grid 12) := box23830_0_gram28_run64Rows.map Grid.ofRows
private theorem box23830_0_gram28_run64_eq : (box23830_0_gram28_run32.bind (run row23830Orientation.signs 32 0x97b864a77385718576a47194b253b73275327491709197817690321097b864a77385718576a4b732753274917091978176902130321064a77385718576a47194753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b7327532)) = box23830_0_gram28_run64 := by decide +kernel

private def box23830_0_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram28_run64.bind (run row23830Orientation.signs 32 0x97b864a77385718576a47194b253b73275327491709197817690321097b864a77385718576a4b732753274917091978176902130321064a77385718576a471947532))).map Grid.toRows)
private def box23830_0_gram28_run96 : Option (Grid 12) := box23830_0_gram28_run96Rows.map Grid.ofRows
private theorem box23830_0_gram28_run96_eq : (box23830_0_gram28_run64.bind (run row23830Orientation.signs 32 0x97b864a77385718576a47194b253b73275327491709197817690321097b864a77385718576a4b732753274917091978176902130321064a77385718576a471947532)) = box23830_0_gram28_run96 := by decide +kernel

private def box23830_0_gram28_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram28_run96.bind (run row23830Orientation.signs 1 0x97b8))).map Grid.toRows)
private def box23830_0_gram28_run128 : Option (Grid 12) := box23830_0_gram28_run128Rows.map Grid.ofRows
private theorem box23830_0_gram28_run128_eq : (box23830_0_gram28_run96.bind (run row23830Orientation.signs 1 0x97b8)) = box23830_0_gram28_run128 := by decide +kernel

private theorem box23830_0_gram28_run : box23830_0_gram26_right.bind (run row23830Orientation.signs 129 0x97b864a77385718576a47194b253b73275327491709197817690321097b864a77385718576a4b732753274917091978176902130321064a77385718576a47194753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b8738571857194b2532153b7327532709197812130321097b873857194b2532153b73275327491b69064902130321097b8738571857532439140912130321081b991b573859583b753b25321537532b3515310) = box23830_0_gram28_run128 :=
  run_from_eq row23830Orientation.signs 32 97 0x97b864a77385718576a47194b253b73275327491709197817690321097b864a77385718576a4b732753274917091978176902130321064a77385718576a47194753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b8738571857194b2532153b7327532709197812130321097b873857194b2532153b73275327491b69064902130321097b8738571857532439140912130321081b991b573859583b753b25321537532b3515310 box23830_0_gram28_run0_eq (run_from_eq row23830Orientation.signs 32 65 0x97b864a77385718576a47194b253b73275327491709197817690321097b864a77385718576a4b732753274917091978176902130321064a77385718576a47194753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b8738571857194b2532153b732753270919781 box23830_0_gram28_run32_eq (run_from_eq row23830Orientation.signs 32 33 0x97b864a77385718576a47194b253b73275327491709197817690321097b864a77385718576a4b732753274917091978176902130321064a77385718576a47194753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b7327532 box23830_0_gram28_run64_eq (run_from_eq row23830Orientation.signs 32 1 0x97b864a77385718576a47194b253b73275327491709197817690321097b864a77385718576a4b732753274917091978176902130321064a77385718576a471947532 box23830_0_gram28_run96_eq (box23830_0_gram28_run128_eq))))

private def box23830_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram28_run128 0 0 1 11 (180338888924004) false).map Grid.toRows)
private def box23830_0_gram28_left : Option (Grid 12) := box23830_0_gram28_leftRows.map Grid.ofRows
private theorem box23830_0_gram28_left_eq : splitChild? row23830Orientation.signs box23830_0_gram28_run128 0 0 1 11 (180338888924004) false = box23830_0_gram28_left := by decide +kernel

private def box23830_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram28_run128 0 0 1 11 (180338888924004) true).map Grid.toRows)
private def box23830_0_gram28_right : Option (Grid 12) := box23830_0_gram28_rightRows.map Grid.ofRows
private theorem box23830_0_gram28_right_eq : splitChild? row23830Orientation.signs box23830_0_gram28_run128 0 0 1 11 (180338888924004) true = box23830_0_gram28_right := by decide +kernel

private def box23830_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram28_left.bind (run row23830Orientation.signs 27 0x548774a676a474537532849184514351534194b064b0b690769064a774a6738576a470949754745360b2753254b1b0919781b0517690))).map Grid.toRows)
private def box23830_0_gram29_run0 : Option (Grid 12) := box23830_0_gram29_run0Rows.map Grid.ofRows
private theorem box23830_0_gram29_run0_eq : (box23830_0_gram28_left.bind (run row23830Orientation.signs 27 0x548774a676a474537532849184514351534194b064b0b690769064a774a6738576a470949754745360b2753254b1b0919781b0517690)) = box23830_0_gram29_run0 := by decide +kernel

private theorem box23830_0_gram29_run : box23830_0_gram28_left.bind (run row23830Orientation.signs 27 0x548774a676a474537532849184514351534194b064b0b690769064a774a6738576a470949754745360b2753254b1b0919781b0517690) = box23830_0_gram29_run0 :=
  box23830_0_gram29_run0_eq

def box23830_0_gram29 : Tree 12 := .close 27 0x548774a676a474537532849184514351534194b064b0b690769064a774a6738576a470949754745360b2753254b1b0919781b0517690
private theorem box23830_0_gram29_checked : box23830_0_gram29.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box23830_0_gram29_run (by decide +kernel)

private def box23830_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram28_right.bind (run row23830Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23830_0_gram30_run0 : Option (Grid 12) := box23830_0_gram30_run0Rows.map Grid.ofRows
private theorem box23830_0_gram30_run0_eq : (box23830_0_gram28_right.bind (run row23830Orientation.signs 1 0xb031)) = box23830_0_gram30_run0 := by decide +kernel

private theorem box23830_0_gram30_run : box23830_0_gram28_right.bind (run row23830Orientation.signs 1 0xb031) = box23830_0_gram30_run0 :=
  box23830_0_gram30_run0_eq

def box23830_0_gram30 : Tree 12 := .close 1 0xb031
private theorem box23830_0_gram30_checked : box23830_0_gram30.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box23830_0_gram30_run (by decide +kernel)

def box23830_0_gram28 : Tree 12 := .split 129 0x97b864a77385718576a47194b253b73275327491709197817690321097b864a77385718576a4b732753274917091978176902130321064a77385718576a47194753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b864a77385718576a47194b2532153b732753274917091978176902130321097b8738571857194b2532153b7327532709197812130321097b873857194b2532153b73275327491b69064902130321097b8738571857532439140912130321081b991b573859583b753b25321537532b3515310 1 11 (180338888924004) box23830_0_gram29 box23830_0_gram30
private theorem box23830_0_gram28_checked : box23830_0_gram28.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box23830_0_gram28_run box23830_0_gram28_left_eq box23830_0_gram28_right_eq box23830_0_gram29_checked box23830_0_gram30_checked

def box23830_0_gram26 : Tree 12 := .split 10 0x4391b09140919541b39891b5958398b154b1b051 0 5 (160976428780992) box23830_0_gram27 box23830_0_gram28
private theorem box23830_0_gram26_checked : box23830_0_gram26.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box23830_0_gram26_run box23830_0_gram26_left_eq box23830_0_gram26_right_eq box23830_0_gram27_checked box23830_0_gram28_checked

def box23830_0_gram16 : Tree 12 := .split 4 0xa1b4502121303210 1 11 (156520458802562) box23830_0_gram17 box23830_0_gram26
theorem box23830_0_gram16_checked : box23830_0_gram16.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box23830_0_gram16_run box23830_0_gram16_left_eq box23830_0_gram16_right_eq box23830_0_gram17_checked box23830_0_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
