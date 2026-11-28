module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box02.Bounds

/-! # Gram checks for row 23068 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram0_left.bind (run row23068Orientation.signs 12 0x502121303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23068_2_gram1_run0 : Option (Grid 12) := box23068_2_gram1_run0Rows.map Grid.ofRows
private theorem box23068_2_gram1_run0_eq : (box23068_2_gram0_left.bind (run row23068Orientation.signs 12 0x502121303210215321303210215321303210215321303210)) = box23068_2_gram1_run0 := by decide +kernel

private theorem box23068_2_gram1_run : box23068_2_gram0_left.bind (run row23068Orientation.signs 12 0x502121303210215321303210215321303210215321303210) = box23068_2_gram1_run0 :=
  box23068_2_gram1_run0_eq

private def box23068_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram1_run0 0 0 0 5 (161737370168327) false).map Grid.toRows)
private def box23068_2_gram1_left : Option (Grid 12) := box23068_2_gram1_leftRows.map Grid.ofRows
private theorem box23068_2_gram1_left_eq : splitChild? row23068Orientation.signs box23068_2_gram1_run0 0 0 0 5 (161737370168327) false = box23068_2_gram1_left := by decide +kernel

private def box23068_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram1_run0 0 0 0 5 (161737370168327) true).map Grid.toRows)
private def box23068_2_gram1_right : Option (Grid 12) := box23068_2_gram1_rightRows.map Grid.ofRows
private theorem box23068_2_gram1_right_eq : splitChild? row23068Orientation.signs box23068_2_gram1_run0 0 0 0 5 (161737370168327) true = box23068_2_gram1_right := by decide +kernel

private def box23068_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram1_left.bind (run row23068Orientation.signs 27 0x502121502130325150212150213053203210502121502130321050212150213032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23068_2_gram2_run0 : Option (Grid 12) := box23068_2_gram2_run0Rows.map Grid.ofRows
private theorem box23068_2_gram2_run0_eq : (box23068_2_gram1_left.bind (run row23068Orientation.signs 27 0x502121502130325150212150213053203210502121502130321050212150213032105021215021303210502121502130321050212150)) = box23068_2_gram2_run0 := by decide +kernel

private theorem box23068_2_gram2_run : box23068_2_gram1_left.bind (run row23068Orientation.signs 27 0x502121502130325150212150213053203210502121502130321050212150213032105021215021303210502121502130321050212150) = box23068_2_gram2_run0 :=
  box23068_2_gram2_run0_eq

def box23068_2_gram2 : Tree 12 := .close 27 0x502121502130325150212150213053203210502121502130321050212150213032105021215021303210502121502130321050212150
private theorem box23068_2_gram2_checked : box23068_2_gram2.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box23068_2_gram2_run (by decide +kernel)

private theorem box23068_2_gram3_run : box23068_2_gram1_right.bind (run row23068Orientation.signs 0 0x0) = box23068_2_gram1_right :=
  run_from_zero row23068Orientation.signs 0 box23068_2_gram1_right

private def box23068_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram1_right 0 0 1 11 (47452031290144) false).map Grid.toRows)
private def box23068_2_gram3_left : Option (Grid 12) := box23068_2_gram3_leftRows.map Grid.ofRows
private theorem box23068_2_gram3_left_eq : splitChild? row23068Orientation.signs box23068_2_gram1_right 0 0 1 11 (47452031290144) false = box23068_2_gram3_left := by decide +kernel

private def box23068_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram1_right 0 0 1 11 (47452031290144) true).map Grid.toRows)
private def box23068_2_gram3_right : Option (Grid 12) := box23068_2_gram3_rightRows.map Grid.ofRows
private theorem box23068_2_gram3_right_eq : splitChild? row23068Orientation.signs box23068_2_gram1_right 0 0 1 11 (47452031290144) true = box23068_2_gram3_right := by decide +kernel

private def box23068_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram3_left.bind (run row23068Orientation.signs 5 0xb96054b1b941b460b051))).map Grid.toRows)
private def box23068_2_gram4_run0 : Option (Grid 12) := box23068_2_gram4_run0Rows.map Grid.ofRows
private theorem box23068_2_gram4_run0_eq : (box23068_2_gram3_left.bind (run row23068Orientation.signs 5 0xb96054b1b941b460b051)) = box23068_2_gram4_run0 := by decide +kernel

private theorem box23068_2_gram4_run : box23068_2_gram3_left.bind (run row23068Orientation.signs 5 0xb96054b1b941b460b051) = box23068_2_gram4_run0 :=
  box23068_2_gram4_run0_eq

private def box23068_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram4_run0 0 0 0 5 (183316780513819) false).map Grid.toRows)
private def box23068_2_gram4_left : Option (Grid 12) := box23068_2_gram4_leftRows.map Grid.ofRows
private theorem box23068_2_gram4_left_eq : splitChild? row23068Orientation.signs box23068_2_gram4_run0 0 0 0 5 (183316780513819) false = box23068_2_gram4_left := by decide +kernel

private def box23068_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram4_run0 0 0 0 5 (183316780513819) true).map Grid.toRows)
private def box23068_2_gram4_right : Option (Grid 12) := box23068_2_gram4_rightRows.map Grid.ofRows
private theorem box23068_2_gram4_right_eq : splitChild? row23068Orientation.signs box23068_2_gram4_run0 0 0 0 5 (183316780513819) true = box23068_2_gram4_right := by decide +kernel

private def box23068_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram4_left.bind (run row23068Orientation.signs 32 0x6193215365702130321071947094215363526152b0527032b25191b065707460764084302130321021537032b46074607640213032107094649043907460213032104251b051405121505310))).map Grid.toRows)
private def box23068_2_gram5_run0 : Option (Grid 12) := box23068_2_gram5_run0Rows.map Grid.ofRows
private theorem box23068_2_gram5_run0_eq : (box23068_2_gram4_left.bind (run row23068Orientation.signs 32 0x6193215365702130321071947094215363526152b0527032b25191b065707460764084302130321021537032b46074607640213032107094649043907460213032104251b051405121505310)) = box23068_2_gram5_run0 := by decide +kernel

private def box23068_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram5_run0.bind (run row23068Orientation.signs 6 0x619321536570213032107194))).map Grid.toRows)
private def box23068_2_gram5_run32 : Option (Grid 12) := box23068_2_gram5_run32Rows.map Grid.ofRows
private theorem box23068_2_gram5_run32_eq : (box23068_2_gram5_run0.bind (run row23068Orientation.signs 6 0x619321536570213032107194)) = box23068_2_gram5_run32 := by decide +kernel

private theorem box23068_2_gram5_run : box23068_2_gram4_left.bind (run row23068Orientation.signs 38 0x6193215365702130321071947094215363526152b0527032b25191b065707460764084302130321021537032b46074607640213032107094649043907460213032104251b051405121505310) = box23068_2_gram5_run32 :=
  run_from_eq row23068Orientation.signs 32 6 0x6193215365702130321071947094215363526152b0527032b25191b065707460764084302130321021537032b46074607640213032107094649043907460213032104251b051405121505310 box23068_2_gram5_run0_eq (box23068_2_gram5_run32_eq)

private def box23068_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram5_run32 0 0 1 11 (31602780607015) false).map Grid.toRows)
private def box23068_2_gram5_left : Option (Grid 12) := box23068_2_gram5_leftRows.map Grid.ofRows
private theorem box23068_2_gram5_left_eq : splitChild? row23068Orientation.signs box23068_2_gram5_run32 0 0 1 11 (31602780607015) false = box23068_2_gram5_left := by decide +kernel

private def box23068_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram5_run32 0 0 1 11 (31602780607015) true).map Grid.toRows)
private def box23068_2_gram5_right : Option (Grid 12) := box23068_2_gram5_rightRows.map Grid.ofRows
private theorem box23068_2_gram5_right_eq : splitChild? row23068Orientation.signs box23068_2_gram5_run32 0 0 1 11 (31602780607015) true = box23068_2_gram5_right := by decide +kernel

private def box23068_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram5_left.bind (run row23068Orientation.signs 14 0xba81ba41a1b8a194a9b1ba81ba4191b0b960b460a18484b1b451b051))).map Grid.toRows)
private def box23068_2_gram6_run0 : Option (Grid 12) := box23068_2_gram6_run0Rows.map Grid.ofRows
private theorem box23068_2_gram6_run0_eq : (box23068_2_gram5_left.bind (run row23068Orientation.signs 14 0xba81ba41a1b8a194a9b1ba81ba4191b0b960b460a18484b1b451b051)) = box23068_2_gram6_run0 := by decide +kernel

private theorem box23068_2_gram6_run : box23068_2_gram5_left.bind (run row23068Orientation.signs 14 0xba81ba41a1b8a194a9b1ba81ba4191b0b960b460a18484b1b451b051) = box23068_2_gram6_run0 :=
  box23068_2_gram6_run0_eq

def box23068_2_gram6 : Tree 12 := .close 14 0xba81ba41a1b8a194a9b1ba81ba4191b0b960b460a18484b1b451b051
private theorem box23068_2_gram6_checked : box23068_2_gram6.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box23068_2_gram6_run (by decide +kernel)

private def box23068_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram5_right.bind (run row23068Orientation.signs 32 0x819691a481a4a13286b1846161b06490a9b8a3b86198b375a273604298b1b981ba71a3b8429792b6b796985386b1ba81b981ba719541a184985354b18461b7519541923191b061b0b960b4608430b31098b66193b762b35263527532713286b185b154b180b1b251b051423161b021303210))).map Grid.toRows)
private def box23068_2_gram7_run0 : Option (Grid 12) := box23068_2_gram7_run0Rows.map Grid.ofRows
private theorem box23068_2_gram7_run0_eq : (box23068_2_gram5_right.bind (run row23068Orientation.signs 32 0x819691a481a4a13286b1846161b06490a9b8a3b86198b375a273604298b1b981ba71a3b8429792b6b796985386b1ba81b981ba719541a184985354b18461b7519541923191b061b0b960b4608430b31098b66193b762b35263527532713286b185b154b180b1b251b051423161b021303210)) = box23068_2_gram7_run0 := by decide +kernel

private def box23068_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram7_run0.bind (run row23068Orientation.signs 25 0x819691a481a4a13286b1846161b06490a9b8a3b86198b375a273604298b1b981ba71a3b8429792b6b796985386b1ba81b981))).map Grid.toRows)
private def box23068_2_gram7_run32 : Option (Grid 12) := box23068_2_gram7_run32Rows.map Grid.ofRows
private theorem box23068_2_gram7_run32_eq : (box23068_2_gram7_run0.bind (run row23068Orientation.signs 25 0x819691a481a4a13286b1846161b06490a9b8a3b86198b375a273604298b1b981ba71a3b8429792b6b796985386b1ba81b981)) = box23068_2_gram7_run32 := by decide +kernel

private theorem box23068_2_gram7_run : box23068_2_gram5_right.bind (run row23068Orientation.signs 57 0x819691a481a4a13286b1846161b06490a9b8a3b86198b375a273604298b1b981ba71a3b8429792b6b796985386b1ba81b981ba719541a184985354b18461b7519541923191b061b0b960b4608430b31098b66193b762b35263527532713286b185b154b180b1b251b051423161b021303210) = box23068_2_gram7_run32 :=
  run_from_eq row23068Orientation.signs 32 25 0x819691a481a4a13286b1846161b06490a9b8a3b86198b375a273604298b1b981ba71a3b8429792b6b796985386b1ba81b981ba719541a184985354b18461b7519541923191b061b0b960b4608430b31098b66193b762b35263527532713286b185b154b180b1b251b051423161b021303210 box23068_2_gram7_run0_eq (box23068_2_gram7_run32_eq)

def box23068_2_gram7 : Tree 12 := .close 57 0x819691a481a4a13286b1846161b06490a9b8a3b86198b375a273604298b1b981ba71a3b8429792b6b796985386b1ba81b981ba719541a184985354b18461b7519541923191b061b0b960b4608430b31098b66193b762b35263527532713286b185b154b180b1b251b051423161b021303210
private theorem box23068_2_gram7_checked : box23068_2_gram7.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box23068_2_gram7_run (by decide +kernel)

def box23068_2_gram5 : Tree 12 := .split 38 0x6193215365702130321071947094215363526152b0527032b25191b065707460764084302130321021537032b46074607640213032107094649043907460213032104251b051405121505310 1 11 (31602780607015) box23068_2_gram6 box23068_2_gram7
private theorem box23068_2_gram5_checked : box23068_2_gram5.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box23068_2_gram5_run box23068_2_gram5_left_eq box23068_2_gram5_right_eq box23068_2_gram6_checked box23068_2_gram7_checked

private def box23068_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram4_right.bind (run row23068Orientation.signs 32 0xa3b898b67194a18486b1846174516193635286b161b08430b310b095719465936193635280b16593635275327451ba41954191b03210b0957194a184659321536352a541954191b065903210b09565937132703254b1954191b0b960b46063b9b0952153b352753254b1954191b0b960b4603210b095215354b19541953191b0b960b460b09554b1954191b0b960b460b095954154b191b0b960b4603210a573b052b251b051215095305310))).map Grid.toRows)
private def box23068_2_gram8_run0 : Option (Grid 12) := box23068_2_gram8_run0Rows.map Grid.ofRows
private theorem box23068_2_gram8_run0_eq : (box23068_2_gram4_right.bind (run row23068Orientation.signs 32 0xa3b898b67194a18486b1846174516193635286b161b08430b310b095719465936193635280b16593635275327451ba41954191b03210b0957194a184659321536352a541954191b065903210b09565937132703254b1954191b0b960b46063b9b0952153b352753254b1954191b0b960b4603210b095215354b19541953191b0b960b460b09554b1954191b0b960b460b095954154b191b0b960b4603210a573b052b251b051215095305310)) = box23068_2_gram8_run0 := by decide +kernel

private def box23068_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram8_run0.bind (run row23068Orientation.signs 32 0xa3b898b67194a18486b1846174516193635286b161b08430b310b095719465936193635280b16593635275327451ba41954191b03210b0957194a184659321536352a541954191b065903210b09565937132703254b1954191b0b960b46063b9b0952153b352753254b19541))).map Grid.toRows)
private def box23068_2_gram8_run32 : Option (Grid 12) := box23068_2_gram8_run32Rows.map Grid.ofRows
private theorem box23068_2_gram8_run32_eq : (box23068_2_gram8_run0.bind (run row23068Orientation.signs 32 0xa3b898b67194a18486b1846174516193635286b161b08430b310b095719465936193635280b16593635275327451ba41954191b03210b0957194a184659321536352a541954191b065903210b09565937132703254b1954191b0b960b46063b9b0952153b352753254b19541)) = box23068_2_gram8_run32 := by decide +kernel

private def box23068_2_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram8_run32.bind (run row23068Orientation.signs 22 0xa3b898b67194a18486b1846174516193635286b161b08430b310b095719465936193635280b1659363527532))).map Grid.toRows)
private def box23068_2_gram8_run64 : Option (Grid 12) := box23068_2_gram8_run64Rows.map Grid.ofRows
private theorem box23068_2_gram8_run64_eq : (box23068_2_gram8_run32.bind (run row23068Orientation.signs 22 0xa3b898b67194a18486b1846174516193635286b161b08430b310b095719465936193635280b1659363527532)) = box23068_2_gram8_run64 := by decide +kernel

private theorem box23068_2_gram8_run : box23068_2_gram4_right.bind (run row23068Orientation.signs 86 0xa3b898b67194a18486b1846174516193635286b161b08430b310b095719465936193635280b16593635275327451ba41954191b03210b0957194a184659321536352a541954191b065903210b09565937132703254b1954191b0b960b46063b9b0952153b352753254b1954191b0b960b4603210b095215354b19541953191b0b960b460b09554b1954191b0b960b460b095954154b191b0b960b4603210a573b052b251b051215095305310) = box23068_2_gram8_run64 :=
  run_from_eq row23068Orientation.signs 32 54 0xa3b898b67194a18486b1846174516193635286b161b08430b310b095719465936193635280b16593635275327451ba41954191b03210b0957194a184659321536352a541954191b065903210b09565937132703254b1954191b0b960b46063b9b0952153b352753254b1954191b0b960b4603210b095215354b19541953191b0b960b460b09554b1954191b0b960b460b095954154b191b0b960b4603210a573b052b251b051215095305310 box23068_2_gram8_run0_eq (run_from_eq row23068Orientation.signs 32 22 0xa3b898b67194a18486b1846174516193635286b161b08430b310b095719465936193635280b16593635275327451ba41954191b03210b0957194a184659321536352a541954191b065903210b09565937132703254b1954191b0b960b46063b9b0952153b352753254b19541 box23068_2_gram8_run32_eq (box23068_2_gram8_run64_eq))

private def box23068_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram8_run64 0 0 1 11 (31602780607015) false).map Grid.toRows)
private def box23068_2_gram8_left : Option (Grid 12) := box23068_2_gram8_leftRows.map Grid.ofRows
private theorem box23068_2_gram8_left_eq : splitChild? row23068Orientation.signs box23068_2_gram8_run64 0 0 1 11 (31602780607015) false = box23068_2_gram8_left := by decide +kernel

private def box23068_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram8_run64 0 0 1 11 (31602780607015) true).map Grid.toRows)
private def box23068_2_gram8_right : Option (Grid 12) := box23068_2_gram8_rightRows.map Grid.ofRows
private theorem box23068_2_gram8_right_eq : splitChild? row23068Orientation.signs box23068_2_gram8_run64 0 0 1 11 (31602780607015) true = box23068_2_gram8_right := by decide +kernel

private def box23068_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram8_left.bind (run row23068Orientation.signs 8 0x1085809398b185b190b1b981b05191b0))).map Grid.toRows)
private def box23068_2_gram9_run0 : Option (Grid 12) := box23068_2_gram9_run0Rows.map Grid.ofRows
private theorem box23068_2_gram9_run0_eq : (box23068_2_gram8_left.bind (run row23068Orientation.signs 8 0x1085809398b185b190b1b981b05191b0)) = box23068_2_gram9_run0 := by decide +kernel

private theorem box23068_2_gram9_run : box23068_2_gram8_left.bind (run row23068Orientation.signs 8 0x1085809398b185b190b1b981b05191b0) = box23068_2_gram9_run0 :=
  box23068_2_gram9_run0_eq

def box23068_2_gram9 : Tree 12 := .close 8 0x1085809398b185b190b1b981b05191b0
private theorem box23068_2_gram9_checked : box23068_2_gram9.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box23068_2_gram9_run (by decide +kernel)

private def box23068_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram8_right.bind (run row23068Orientation.signs 31 0x751071a88795a1947094819391839083a953a9b198b1ba81b9817451ba41954191b0b960b460a3b8a1947194a9539853a9b185b1ba817451b051ba4191b0))).map Grid.toRows)
private def box23068_2_gram10_run0 : Option (Grid 12) := box23068_2_gram10_run0Rows.map Grid.ofRows
private theorem box23068_2_gram10_run0_eq : (box23068_2_gram8_right.bind (run row23068Orientation.signs 31 0x751071a88795a1947094819391839083a953a9b198b1ba81b9817451ba41954191b0b960b460a3b8a1947194a9539853a9b185b1ba817451b051ba4191b0)) = box23068_2_gram10_run0 := by decide +kernel

private theorem box23068_2_gram10_run : box23068_2_gram8_right.bind (run row23068Orientation.signs 31 0x751071a88795a1947094819391839083a953a9b198b1ba81b9817451ba41954191b0b960b460a3b8a1947194a9539853a9b185b1ba817451b051ba4191b0) = box23068_2_gram10_run0 :=
  box23068_2_gram10_run0_eq

def box23068_2_gram10 : Tree 12 := .close 31 0x751071a88795a1947094819391839083a953a9b198b1ba81b9817451ba41954191b0b960b460a3b8a1947194a9539853a9b185b1ba817451b051ba4191b0
private theorem box23068_2_gram10_checked : box23068_2_gram10.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box23068_2_gram10_run (by decide +kernel)

def box23068_2_gram8 : Tree 12 := .split 86 0xa3b898b67194a18486b1846174516193635286b161b08430b310b095719465936193635280b16593635275327451ba41954191b03210b0957194a184659321536352a541954191b065903210b09565937132703254b1954191b0b960b46063b9b0952153b352753254b1954191b0b960b4603210b095215354b19541953191b0b960b460b09554b1954191b0b960b460b095954154b191b0b960b4603210a573b052b251b051215095305310 1 11 (31602780607015) box23068_2_gram9 box23068_2_gram10
private theorem box23068_2_gram8_checked : box23068_2_gram8.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box23068_2_gram8_run box23068_2_gram8_left_eq box23068_2_gram8_right_eq box23068_2_gram9_checked box23068_2_gram10_checked

def box23068_2_gram4 : Tree 12 := .split 5 0xb96054b1b941b460b051 0 5 (183316780513819) box23068_2_gram5 box23068_2_gram8
private theorem box23068_2_gram4_checked : box23068_2_gram4.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box23068_2_gram4_run box23068_2_gram4_left_eq box23068_2_gram4_right_eq box23068_2_gram5_checked box23068_2_gram8_checked

private def box23068_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram3_right.bind (run row23068Orientation.signs 4 0xb96085b1b0514210))).map Grid.toRows)
private def box23068_2_gram11_run0 : Option (Grid 12) := box23068_2_gram11_run0Rows.map Grid.ofRows
private theorem box23068_2_gram11_run0_eq : (box23068_2_gram3_right.bind (run row23068Orientation.signs 4 0xb96085b1b0514210)) = box23068_2_gram11_run0 := by decide +kernel

private theorem box23068_2_gram11_run : box23068_2_gram3_right.bind (run row23068Orientation.signs 4 0xb96085b1b0514210) = box23068_2_gram11_run0 :=
  box23068_2_gram11_run0_eq

private def box23068_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram11_run0 0 0 0 5 (183316780513819) false).map Grid.toRows)
private def box23068_2_gram11_left : Option (Grid 12) := box23068_2_gram11_leftRows.map Grid.ofRows
private theorem box23068_2_gram11_left_eq : splitChild? row23068Orientation.signs box23068_2_gram11_run0 0 0 0 5 (183316780513819) false = box23068_2_gram11_left := by decide +kernel

private def box23068_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram11_run0 0 0 0 5 (183316780513819) true).map Grid.toRows)
private def box23068_2_gram11_right : Option (Grid 12) := box23068_2_gram11_rightRows.map Grid.ofRows
private theorem box23068_2_gram11_right_eq : splitChild? row23068Orientation.signs box23068_2_gram11_run0 0 0 0 5 (183316780513819) true = box23068_2_gram11_right := by decide +kernel

private def box23068_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram11_left.bind (run row23068Orientation.signs 22 0x7194215371327460213032102153763221303210a1842153635265b091b0b46021303210b051805121505310))).map Grid.toRows)
private def box23068_2_gram12_run0 : Option (Grid 12) := box23068_2_gram12_run0Rows.map Grid.ofRows
private theorem box23068_2_gram12_run0_eq : (box23068_2_gram11_left.bind (run row23068Orientation.signs 22 0x7194215371327460213032102153763221303210a1842153635265b091b0b46021303210b051805121505310)) = box23068_2_gram12_run0 := by decide +kernel

private theorem box23068_2_gram12_run : box23068_2_gram11_left.bind (run row23068Orientation.signs 22 0x7194215371327460213032102153763221303210a1842153635265b091b0b46021303210b051805121505310) = box23068_2_gram12_run0 :=
  box23068_2_gram12_run0_eq

private def box23068_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram12_run0 0 0 1 11 (63301281973273) false).map Grid.toRows)
private def box23068_2_gram12_left : Option (Grid 12) := box23068_2_gram12_leftRows.map Grid.ofRows
private theorem box23068_2_gram12_left_eq : splitChild? row23068Orientation.signs box23068_2_gram12_run0 0 0 1 11 (63301281973273) false = box23068_2_gram12_left := by decide +kernel

private def box23068_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram12_run0 0 0 1 11 (63301281973273) true).map Grid.toRows)
private def box23068_2_gram12_right : Option (Grid 12) := box23068_2_gram12_rightRows.map Grid.ofRows
private theorem box23068_2_gram12_right_eq : splitChild? row23068Orientation.signs box23068_2_gram12_run0 0 0 1 11 (63301281973273) true = box23068_2_gram12_right := by decide +kernel

private def box23068_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram12_left.bind (run row23068Orientation.signs 32 0x87518731732181a471a4a184a13284b1b460a3b884a787a3a2736052ba71b75165b0649074607640a3b8a1b87194a18484b1b781ba71b75140516490b46074607640843071947094a184b762605284b154b1b781405165b0b49064904390b960b46074607640843071947094605254b1b3514051743165b0b490b960b31071948753805375327132703285b154b1b751b251b051743191b021303210))).map Grid.toRows)
private def box23068_2_gram13_run0 : Option (Grid 12) := box23068_2_gram13_run0Rows.map Grid.ofRows
private theorem box23068_2_gram13_run0_eq : (box23068_2_gram12_left.bind (run row23068Orientation.signs 32 0x87518731732181a471a4a184a13284b1b460a3b884a787a3a2736052ba71b75165b0649074607640a3b8a1b87194a18484b1b781ba71b75140516490b46074607640843071947094a184b762605284b154b1b781405165b0b49064904390b960b46074607640843071947094605254b1b3514051743165b0b490b960b31071948753805375327132703285b154b1b751b251b051743191b021303210)) = box23068_2_gram13_run0 := by decide +kernel

private def box23068_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram13_run0.bind (run row23068Orientation.signs 32 0x87518731732181a471a4a184a13284b1b460a3b884a787a3a2736052ba71b75165b0649074607640a3b8a1b87194a18484b1b781ba71b75140516490b46074607640843071947094a184b762605284b154b1b781405165b0b4906490))).map Grid.toRows)
private def box23068_2_gram13_run32 : Option (Grid 12) := box23068_2_gram13_run32Rows.map Grid.ofRows
private theorem box23068_2_gram13_run32_eq : (box23068_2_gram13_run0.bind (run row23068Orientation.signs 32 0x87518731732181a471a4a184a13284b1b460a3b884a787a3a2736052ba71b75165b0649074607640a3b8a1b87194a18484b1b781ba71b75140516490b46074607640843071947094a184b762605284b154b1b781405165b0b4906490)) = box23068_2_gram13_run32 := by decide +kernel

private def box23068_2_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram13_run32.bind (run row23068Orientation.signs 14 0x87518731732181a471a4a184a13284b1b460a3b884a787a3a2736052))).map Grid.toRows)
private def box23068_2_gram13_run64 : Option (Grid 12) := box23068_2_gram13_run64Rows.map Grid.ofRows
private theorem box23068_2_gram13_run64_eq : (box23068_2_gram13_run32.bind (run row23068Orientation.signs 14 0x87518731732181a471a4a184a13284b1b460a3b884a787a3a2736052)) = box23068_2_gram13_run64 := by decide +kernel

private theorem box23068_2_gram13_run : box23068_2_gram12_left.bind (run row23068Orientation.signs 78 0x87518731732181a471a4a184a13284b1b460a3b884a787a3a2736052ba71b75165b0649074607640a3b8a1b87194a18484b1b781ba71b75140516490b46074607640843071947094a184b762605284b154b1b781405165b0b49064904390b960b46074607640843071947094605254b1b3514051743165b0b490b960b31071948753805375327132703285b154b1b751b251b051743191b021303210) = box23068_2_gram13_run64 :=
  run_from_eq row23068Orientation.signs 32 46 0x87518731732181a471a4a184a13284b1b460a3b884a787a3a2736052ba71b75165b0649074607640a3b8a1b87194a18484b1b781ba71b75140516490b46074607640843071947094a184b762605284b154b1b781405165b0b49064904390b960b46074607640843071947094605254b1b3514051743165b0b490b960b31071948753805375327132703285b154b1b751b251b051743191b021303210 box23068_2_gram13_run0_eq (run_from_eq row23068Orientation.signs 32 14 0x87518731732181a471a4a184a13284b1b460a3b884a787a3a2736052ba71b75165b0649074607640a3b8a1b87194a18484b1b781ba71b75140516490b46074607640843071947094a184b762605284b154b1b781405165b0b4906490 box23068_2_gram13_run32_eq (box23068_2_gram13_run64_eq))

def box23068_2_gram13 : Tree 12 := .close 78 0x87518731732181a471a4a184a13284b1b460a3b884a787a3a2736052ba71b75165b0649074607640a3b8a1b87194a18484b1b781ba71b75140516490b46074607640843071947094a184b762605284b154b1b781405165b0b49064904390b960b46074607640843071947094605254b1b3514051743165b0b490b960b31071948753805375327132703285b154b1b751b251b051743191b021303210
private theorem box23068_2_gram13_checked : box23068_2_gram13.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box23068_2_gram13_run (by decide +kernel)

private def box23068_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram12_right.bind (run row23068Orientation.signs 32 0xb781b75181a471a4a18487a3a132a3b884a787a3a273ba718461b75174516490a3b8b7a861b57194a18487a3605274b154b1ba718461b7514051b4906490b960b4606510a3b8b7a861b57194a184605286b184b154b1ba71b751b351743165b091b061b0b490b960b4608430b31061b5b7857194875380537532713285b1ba81b051743121303210))).map Grid.toRows)
private def box23068_2_gram14_run0 : Option (Grid 12) := box23068_2_gram14_run0Rows.map Grid.ofRows
private theorem box23068_2_gram14_run0_eq : (box23068_2_gram12_right.bind (run row23068Orientation.signs 32 0xb781b75181a471a4a18487a3a132a3b884a787a3a273ba718461b75174516490a3b8b7a861b57194a18487a3605274b154b1ba718461b7514051b4906490b960b4606510a3b8b7a861b57194a184605286b184b154b1ba71b751b351743165b091b061b0b490b960b4608430b31061b5b7857194875380537532713285b1ba81b051743121303210)) = box23068_2_gram14_run0 := by decide +kernel

private def box23068_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram14_run0.bind (run row23068Orientation.signs 32 0xb781b75181a471a4a18487a3a132a3b884a787a3a273ba718461b75174516490a3b8b7a861b57194a18487a3605274b154b1ba718461b7514051b4906490b960b4606510a3b8b7a8))).map Grid.toRows)
private def box23068_2_gram14_run32 : Option (Grid 12) := box23068_2_gram14_run32Rows.map Grid.ofRows
private theorem box23068_2_gram14_run32_eq : (box23068_2_gram14_run0.bind (run row23068Orientation.signs 32 0xb781b75181a471a4a18487a3a132a3b884a787a3a273ba718461b75174516490a3b8b7a861b57194a18487a3605274b154b1ba718461b7514051b4906490b960b4606510a3b8b7a8)) = box23068_2_gram14_run32 := by decide +kernel

private def box23068_2_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram14_run32.bind (run row23068Orientation.signs 4 0xb781b75181a471a4))).map Grid.toRows)
private def box23068_2_gram14_run64 : Option (Grid 12) := box23068_2_gram14_run64Rows.map Grid.ofRows
private theorem box23068_2_gram14_run64_eq : (box23068_2_gram14_run32.bind (run row23068Orientation.signs 4 0xb781b75181a471a4)) = box23068_2_gram14_run64 := by decide +kernel

private theorem box23068_2_gram14_run : box23068_2_gram12_right.bind (run row23068Orientation.signs 68 0xb781b75181a471a4a18487a3a132a3b884a787a3a273ba718461b75174516490a3b8b7a861b57194a18487a3605274b154b1ba718461b7514051b4906490b960b4606510a3b8b7a861b57194a184605286b184b154b1ba71b751b351743165b091b061b0b490b960b4608430b31061b5b7857194875380537532713285b1ba81b051743121303210) = box23068_2_gram14_run64 :=
  run_from_eq row23068Orientation.signs 32 36 0xb781b75181a471a4a18487a3a132a3b884a787a3a273ba718461b75174516490a3b8b7a861b57194a18487a3605274b154b1ba718461b7514051b4906490b960b4606510a3b8b7a861b57194a184605286b184b154b1ba71b751b351743165b091b061b0b490b960b4608430b31061b5b7857194875380537532713285b1ba81b051743121303210 box23068_2_gram14_run0_eq (run_from_eq row23068Orientation.signs 32 4 0xb781b75181a471a4a18487a3a132a3b884a787a3a273ba718461b75174516490a3b8b7a861b57194a18487a3605274b154b1ba718461b7514051b4906490b960b4606510a3b8b7a8 box23068_2_gram14_run32_eq (box23068_2_gram14_run64_eq))

def box23068_2_gram14 : Tree 12 := .close 68 0xb781b75181a471a4a18487a3a132a3b884a787a3a273ba718461b75174516490a3b8b7a861b57194a18487a3605274b154b1ba718461b7514051b4906490b960b4606510a3b8b7a861b57194a184605286b184b154b1ba71b751b351743165b091b061b0b490b960b4608430b31061b5b7857194875380537532713285b1ba81b051743121303210
private theorem box23068_2_gram14_checked : box23068_2_gram14.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box23068_2_gram14_run (by decide +kernel)

def box23068_2_gram12 : Tree 12 := .split 22 0x7194215371327460213032102153763221303210a1842153635265b091b0b46021303210b051805121505310 1 11 (63301281973273) box23068_2_gram13 box23068_2_gram14
private theorem box23068_2_gram12_checked : box23068_2_gram12.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box23068_2_gram12_run box23068_2_gram12_left_eq box23068_2_gram12_right_eq box23068_2_gram13_checked box23068_2_gram14_checked

private def box23068_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram11_right.bind (run row23068Orientation.signs 13 0x753271327431321071942153713291b032102153b05121505310))).map Grid.toRows)
private def box23068_2_gram15_run0 : Option (Grid 12) := box23068_2_gram15_run0Rows.map Grid.ofRows
private theorem box23068_2_gram15_run0_eq : (box23068_2_gram11_right.bind (run row23068Orientation.signs 13 0x753271327431321071942153713291b032102153b05121505310)) = box23068_2_gram15_run0 := by decide +kernel

private theorem box23068_2_gram15_run : box23068_2_gram11_right.bind (run row23068Orientation.signs 13 0x753271327431321071942153713291b032102153b05121505310) = box23068_2_gram15_run0 :=
  box23068_2_gram15_run0_eq

private def box23068_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram15_run0 0 0 1 11 (63301281973273) false).map Grid.toRows)
private def box23068_2_gram15_left : Option (Grid 12) := box23068_2_gram15_leftRows.map Grid.ofRows
private theorem box23068_2_gram15_left_eq : splitChild? row23068Orientation.signs box23068_2_gram15_run0 0 0 1 11 (63301281973273) false = box23068_2_gram15_left := by decide +kernel

private def box23068_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram15_run0 0 0 1 11 (63301281973273) true).map Grid.toRows)
private def box23068_2_gram15_right : Option (Grid 12) := box23068_2_gram15_rightRows.map Grid.ofRows
private theorem box23068_2_gram15_right_eq : splitChild? row23068Orientation.signs box23068_2_gram15_run0 0 0 1 11 (63301281973273) true = box23068_2_gram15_right := by decide +kernel

private def box23068_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram15_left.bind (run row23068Orientation.signs 13 0x429771947451b7967194a18454b14391923191b0b490b960b051))).map Grid.toRows)
private def box23068_2_gram16_run0 : Option (Grid 12) := box23068_2_gram16_run0Rows.map Grid.ofRows
private theorem box23068_2_gram16_run0_eq : (box23068_2_gram15_left.bind (run row23068Orientation.signs 13 0x429771947451b7967194a18454b14391923191b0b490b960b051)) = box23068_2_gram16_run0 := by decide +kernel

private theorem box23068_2_gram16_run : box23068_2_gram15_left.bind (run row23068Orientation.signs 13 0x429771947451b7967194a18454b14391923191b0b490b960b051) = box23068_2_gram16_run0 :=
  box23068_2_gram16_run0_eq

private def box23068_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram16_run0 0 0 0 5 (194106485686565) false).map Grid.toRows)
private def box23068_2_gram16_left : Option (Grid 12) := box23068_2_gram16_leftRows.map Grid.ofRows
private theorem box23068_2_gram16_left_eq : splitChild? row23068Orientation.signs box23068_2_gram16_run0 0 0 0 5 (194106485686565) false = box23068_2_gram16_left := by decide +kernel

private def box23068_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram16_run0 0 0 0 5 (194106485686565) true).map Grid.toRows)
private def box23068_2_gram16_right : Option (Grid 12) := box23068_2_gram16_rightRows.map Grid.ofRows
private theorem box23068_2_gram16_right_eq : splitChild? row23068Orientation.signs box23068_2_gram16_run0 0 0 0 5 (194106485686565) true = box23068_2_gram16_right := by decide +kernel

private def box23068_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram16_left.bind (run row23068Orientation.signs 21 0x71a881a77194a1747432713287b1b7517321432132107194427375327432713243514231325021505310))).map Grid.toRows)
private def box23068_2_gram17_run0 : Option (Grid 12) := box23068_2_gram17_run0Rows.map Grid.ofRows
private theorem box23068_2_gram17_run0_eq : (box23068_2_gram16_left.bind (run row23068Orientation.signs 21 0x71a881a77194a1747432713287b1b7517321432132107194427375327432713243514231325021505310)) = box23068_2_gram17_run0 := by decide +kernel

private theorem box23068_2_gram17_run : box23068_2_gram16_left.bind (run row23068Orientation.signs 21 0x71a881a77194a1747432713287b1b7517321432132107194427375327432713243514231325021505310) = box23068_2_gram17_run0 :=
  box23068_2_gram17_run0_eq

def box23068_2_gram17 : Tree 12 := .close 21 0x71a881a77194a1747432713287b1b7517321432132107194427375327432713243514231325021505310
private theorem box23068_2_gram17_checked : box23068_2_gram17.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box23068_2_gram17_run (by decide +kernel)

private def box23068_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram16_right.bind (run row23068Orientation.signs 13 0x7352753232717531732171947432435142317321325021505310))).map Grid.toRows)
private def box23068_2_gram18_run0 : Option (Grid 12) := box23068_2_gram18_run0Rows.map Grid.ofRows
private theorem box23068_2_gram18_run0_eq : (box23068_2_gram16_right.bind (run row23068Orientation.signs 13 0x7352753232717531732171947432435142317321325021505310)) = box23068_2_gram18_run0 := by decide +kernel

private theorem box23068_2_gram18_run : box23068_2_gram16_right.bind (run row23068Orientation.signs 13 0x7352753232717531732171947432435142317321325021505310) = box23068_2_gram18_run0 :=
  box23068_2_gram18_run0_eq

def box23068_2_gram18 : Tree 12 := .close 13 0x7352753232717531732171947432435142317321325021505310
private theorem box23068_2_gram18_checked : box23068_2_gram18.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box23068_2_gram18_run (by decide +kernel)

def box23068_2_gram16 : Tree 12 := .split 13 0x429771947451b7967194a18454b14391923191b0b490b960b051 0 5 (194106485686565) box23068_2_gram17 box23068_2_gram18
private theorem box23068_2_gram16_checked : box23068_2_gram16.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box23068_2_gram16_run box23068_2_gram16_left_eq box23068_2_gram16_right_eq box23068_2_gram17_checked box23068_2_gram18_checked

private def box23068_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram15_right.bind (run row23068Orientation.signs 16 0x7194745171947451719474517194b796a18454b1b490b960b46085b1b051b310))).map Grid.toRows)
private def box23068_2_gram19_run0 : Option (Grid 12) := box23068_2_gram19_run0Rows.map Grid.ofRows
private theorem box23068_2_gram19_run0_eq : (box23068_2_gram15_right.bind (run row23068Orientation.signs 16 0x7194745171947451719474517194b796a18454b1b490b960b46085b1b051b310)) = box23068_2_gram19_run0 := by decide +kernel

private theorem box23068_2_gram19_run : box23068_2_gram15_right.bind (run row23068Orientation.signs 16 0x7194745171947451719474517194b796a18454b1b490b960b46085b1b051b310) = box23068_2_gram19_run0 :=
  box23068_2_gram19_run0_eq

private def box23068_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram19_run0 0 0 0 5 (194106485686565) false).map Grid.toRows)
private def box23068_2_gram19_left : Option (Grid 12) := box23068_2_gram19_leftRows.map Grid.ofRows
private theorem box23068_2_gram19_left_eq : splitChild? row23068Orientation.signs box23068_2_gram19_run0 0 0 0 5 (194106485686565) false = box23068_2_gram19_left := by decide +kernel

private def box23068_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_2_gram19_run0 0 0 0 5 (194106485686565) true).map Grid.toRows)
private def box23068_2_gram19_right : Option (Grid 12) := box23068_2_gram19_rightRows.map Grid.ofRows
private theorem box23068_2_gram19_right_eq : splitChild? row23068Orientation.signs box23068_2_gram19_run0 0 0 0 5 (194106485686565) true = box23068_2_gram19_right := by decide +kernel

private def box23068_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram19_left.bind (run row23068Orientation.signs 19 0xa273a2434321a3b84273ba714371b751432143b042977132b351b05192314231325021505310))).map Grid.toRows)
private def box23068_2_gram20_run0 : Option (Grid 12) := box23068_2_gram20_run0Rows.map Grid.ofRows
private theorem box23068_2_gram20_run0_eq : (box23068_2_gram19_left.bind (run row23068Orientation.signs 19 0xa273a2434321a3b84273ba714371b751432143b042977132b351b05192314231325021505310)) = box23068_2_gram20_run0 := by decide +kernel

private theorem box23068_2_gram20_run : box23068_2_gram19_left.bind (run row23068Orientation.signs 19 0xa273a2434321a3b84273ba714371b751432143b042977132b351b05192314231325021505310) = box23068_2_gram20_run0 :=
  box23068_2_gram20_run0_eq

def box23068_2_gram20 : Tree 12 := .close 19 0xa273a2434321a3b84273ba714371b751432143b042977132b351b05192314231325021505310
private theorem box23068_2_gram20_checked : box23068_2_gram20.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box23068_2_gram20_run (by decide +kernel)

private def box23068_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram19_right.bind (run row23068Orientation.signs 32 0x81a787a47194a174875374537153753284b154b1437154317321432143b0b490b960321084a7429771948753715321537532b351b051743192317321325021505310))).map Grid.toRows)
private def box23068_2_gram21_run0 : Option (Grid 12) := box23068_2_gram21_run0Rows.map Grid.ofRows
private theorem box23068_2_gram21_run0_eq : (box23068_2_gram19_right.bind (run row23068Orientation.signs 32 0x81a787a47194a174875374537153753284b154b1437154317321432143b0b490b960321084a7429771948753715321537532b351b051743192317321325021505310)) = box23068_2_gram21_run0 := by decide +kernel

private def box23068_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_2_gram21_run0.bind (run row23068Orientation.signs 1 0x81a7))).map Grid.toRows)
private def box23068_2_gram21_run32 : Option (Grid 12) := box23068_2_gram21_run32Rows.map Grid.ofRows
private theorem box23068_2_gram21_run32_eq : (box23068_2_gram21_run0.bind (run row23068Orientation.signs 1 0x81a7)) = box23068_2_gram21_run32 := by decide +kernel

private theorem box23068_2_gram21_run : box23068_2_gram19_right.bind (run row23068Orientation.signs 33 0x81a787a47194a174875374537153753284b154b1437154317321432143b0b490b960321084a7429771948753715321537532b351b051743192317321325021505310) = box23068_2_gram21_run32 :=
  run_from_eq row23068Orientation.signs 32 1 0x81a787a47194a174875374537153753284b154b1437154317321432143b0b490b960321084a7429771948753715321537532b351b051743192317321325021505310 box23068_2_gram21_run0_eq (box23068_2_gram21_run32_eq)

def box23068_2_gram21 : Tree 12 := .close 33 0x81a787a47194a174875374537153753284b154b1437154317321432143b0b490b960321084a7429771948753715321537532b351b051743192317321325021505310
private theorem box23068_2_gram21_checked : box23068_2_gram21.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box23068_2_gram21_run (by decide +kernel)

def box23068_2_gram19 : Tree 12 := .split 16 0x7194745171947451719474517194b796a18454b1b490b960b46085b1b051b310 0 5 (194106485686565) box23068_2_gram20 box23068_2_gram21
private theorem box23068_2_gram19_checked : box23068_2_gram19.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box23068_2_gram19_run box23068_2_gram19_left_eq box23068_2_gram19_right_eq box23068_2_gram20_checked box23068_2_gram21_checked

def box23068_2_gram15 : Tree 12 := .split 13 0x753271327431321071942153713291b032102153b05121505310 1 11 (63301281973273) box23068_2_gram16 box23068_2_gram19
private theorem box23068_2_gram15_checked : box23068_2_gram15.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box23068_2_gram15_run box23068_2_gram15_left_eq box23068_2_gram15_right_eq box23068_2_gram16_checked box23068_2_gram19_checked

def box23068_2_gram11 : Tree 12 := .split 4 0xb96085b1b0514210 0 5 (183316780513819) box23068_2_gram12 box23068_2_gram15
private theorem box23068_2_gram11_checked : box23068_2_gram11.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box23068_2_gram11_run box23068_2_gram11_left_eq box23068_2_gram11_right_eq box23068_2_gram12_checked box23068_2_gram15_checked

def box23068_2_gram3 : Tree 12 := .split 0 0x0 1 11 (47452031290144) box23068_2_gram4 box23068_2_gram11
private theorem box23068_2_gram3_checked : box23068_2_gram3.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box23068_2_gram3_run box23068_2_gram3_left_eq box23068_2_gram3_right_eq box23068_2_gram4_checked box23068_2_gram11_checked

def box23068_2_gram1 : Tree 12 := .split 12 0x502121303210215321303210215321303210215321303210 0 5 (161737370168327) box23068_2_gram2 box23068_2_gram3
theorem box23068_2_gram1_checked : box23068_2_gram1.checkToFrom row23068Orientation.signs (fun _ => false) box23068_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box23068_2_gram1_run box23068_2_gram1_left_eq box23068_2_gram1_right_eq box23068_2_gram2_checked box23068_2_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
