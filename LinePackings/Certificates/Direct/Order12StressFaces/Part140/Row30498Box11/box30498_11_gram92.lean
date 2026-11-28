module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.Bounds

/-! # Gram checks for row 30498 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram91_left.bind (run row30498Orientation.signs 7 0x607287624051b2a576a250a2a072))).map Grid.toRows)
private def box30498_11_gram92_run0 : Option (Grid 12) := box30498_11_gram92_run0Rows.map Grid.ofRows
private theorem box30498_11_gram92_run0_eq : (box30498_11_gram91_left.bind (run row30498Orientation.signs 7 0x607287624051b2a576a250a2a072)) = box30498_11_gram92_run0 := by decide +kernel

private theorem box30498_11_gram92_run : box30498_11_gram91_left.bind (run row30498Orientation.signs 7 0x607287624051b2a576a250a2a072) = box30498_11_gram92_run0 :=
  box30498_11_gram92_run0_eq

private def box30498_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram92_run0 0 0 5 10 (106041273033833) false).map Grid.toRows)
private def box30498_11_gram92_left : Option (Grid 12) := box30498_11_gram92_leftRows.map Grid.ofRows
private theorem box30498_11_gram92_left_eq : splitChild? row30498Orientation.signs box30498_11_gram92_run0 0 0 5 10 (106041273033833) false = box30498_11_gram92_left := by decide +kernel

private def box30498_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram92_run0 0 0 5 10 (106041273033833) true).map Grid.toRows)
private def box30498_11_gram92_right : Option (Grid 12) := box30498_11_gram92_rightRows.map Grid.ofRows
private theorem box30498_11_gram92_right_eq : splitChild? row30498Orientation.signs box30498_11_gram92_run0 0 0 5 10 (106041273033833) true = box30498_11_gram92_right := by decide +kernel

private def box30498_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram92_left.bind (run row30498Orientation.signs 2 0x608282a5))).map Grid.toRows)
private def box30498_11_gram93_run0 : Option (Grid 12) := box30498_11_gram93_run0Rows.map Grid.ofRows
private theorem box30498_11_gram93_run0_eq : (box30498_11_gram92_left.bind (run row30498Orientation.signs 2 0x608282a5)) = box30498_11_gram93_run0 := by decide +kernel

private theorem box30498_11_gram93_run : box30498_11_gram92_left.bind (run row30498Orientation.signs 2 0x608282a5) = box30498_11_gram93_run0 :=
  box30498_11_gram93_run0_eq

private def box30498_11_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram93_run0 0 0 2 10 (-87066100680975) false).map Grid.toRows)
private def box30498_11_gram93_left : Option (Grid 12) := box30498_11_gram93_leftRows.map Grid.ofRows
private theorem box30498_11_gram93_left_eq : splitChild? row30498Orientation.signs box30498_11_gram93_run0 0 0 2 10 (-87066100680975) false = box30498_11_gram93_left := by decide +kernel

private def box30498_11_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram93_run0 0 0 2 10 (-87066100680975) true).map Grid.toRows)
private def box30498_11_gram93_right : Option (Grid 12) := box30498_11_gram93_rightRows.map Grid.ofRows
private theorem box30498_11_gram93_right_eq : splitChild? row30498Orientation.signs box30498_11_gram93_run0 0 0 2 10 (-87066100680975) true = box30498_11_gram93_right := by decide +kernel

private def box30498_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram93_left.bind (run row30498Orientation.signs 24 0xa042405142a054a2405142a642a5647554a25471712042a6647570a22150541050a840a6647576a265a250a2a082a072))).map Grid.toRows)
private def box30498_11_gram94_run0 : Option (Grid 12) := box30498_11_gram94_run0Rows.map Grid.ofRows
private theorem box30498_11_gram94_run0_eq : (box30498_11_gram93_left.bind (run row30498Orientation.signs 24 0xa042405142a054a2405142a642a5647554a25471712042a6647570a22150541050a840a6647576a265a250a2a082a072)) = box30498_11_gram94_run0 := by decide +kernel

private theorem box30498_11_gram94_run : box30498_11_gram93_left.bind (run row30498Orientation.signs 24 0xa042405142a054a2405142a642a5647554a25471712042a6647570a22150541050a840a6647576a265a250a2a082a072) = box30498_11_gram94_run0 :=
  box30498_11_gram94_run0_eq

def box30498_11_gram94 : Tree 12 := .close 24 0xa042405142a054a2405142a642a5647554a25471712042a6647570a22150541050a840a6647576a265a250a2a082a072
private theorem box30498_11_gram94_checked : box30498_11_gram94.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram93_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram94_run (by decide +kernel)

private def box30498_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram93_right.bind (run row30498Orientation.signs 26 0x215054104051504154a242a640a66475547171b0712070a2a08260826072b762b052215050a865a782a576a275a265a250a2a072))).map Grid.toRows)
private def box30498_11_gram95_run0 : Option (Grid 12) := box30498_11_gram95_run0Rows.map Grid.ofRows
private theorem box30498_11_gram95_run0_eq : (box30498_11_gram93_right.bind (run row30498Orientation.signs 26 0x215054104051504154a242a640a66475547171b0712070a2a08260826072b762b052215050a865a782a576a275a265a250a2a072)) = box30498_11_gram95_run0 := by decide +kernel

private theorem box30498_11_gram95_run : box30498_11_gram93_right.bind (run row30498Orientation.signs 26 0x215054104051504154a242a640a66475547171b0712070a2a08260826072b762b052215050a865a782a576a275a265a250a2a072) = box30498_11_gram95_run0 :=
  box30498_11_gram95_run0_eq

private def box30498_11_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram95_run0 0 0 5 10 (102087942335717) false).map Grid.toRows)
private def box30498_11_gram95_left : Option (Grid 12) := box30498_11_gram95_leftRows.map Grid.ofRows
private theorem box30498_11_gram95_left_eq : splitChild? row30498Orientation.signs box30498_11_gram95_run0 0 0 5 10 (102087942335717) false = box30498_11_gram95_left := by decide +kernel

private def box30498_11_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram95_run0 0 0 5 10 (102087942335717) true).map Grid.toRows)
private def box30498_11_gram95_right : Option (Grid 12) := box30498_11_gram95_rightRows.map Grid.ofRows
private theorem box30498_11_gram95_right_eq : splitChild? row30498Orientation.signs box30498_11_gram95_run0 0 0 5 10 (102087942335717) true = box30498_11_gram95_right := by decide +kernel

private def box30498_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram95_left.bind (run row30498Orientation.signs 32 0x42a521a5217571945471a1b0712053a821a5a375b175917521757194b0525041a1b0712053a840a621a5a375b175917521757194b0525041a1b064807120b17591752175719491757194712053a840a684a521a5a375917521757194b05254715041a1b06480712053a840a684a521a5a375b17591757194b05254715041a1b06480712053a8b175917571942150712040a684a521a5a37591757194b05254715041a1b064802150712053a840a684a521a5a375b1759175b05254715041a1b071b06480712040a6807386a284a270a2a0826082ba62b05253a895b7b7a587a584a582a5a975b175b765b26575a265a2))).map Grid.toRows)
private def box30498_11_gram96_run0 : Option (Grid 12) := box30498_11_gram96_run0Rows.map Grid.ofRows
private theorem box30498_11_gram96_run0_eq : (box30498_11_gram95_left.bind (run row30498Orientation.signs 32 0x42a521a5217571945471a1b0712053a821a5a375b175917521757194b0525041a1b0712053a840a621a5a375b175917521757194b0525041a1b064807120b17591752175719491757194712053a840a684a521a5a375917521757194b05254715041a1b06480712053a840a684a521a5a375b17591757194b05254715041a1b06480712053a8b175917571942150712040a684a521a5a37591757194b05254715041a1b064802150712053a840a684a521a5a375b1759175b05254715041a1b071b06480712040a6807386a284a270a2a0826082ba62b05253a895b7b7a587a584a582a5a975b175b765b26575a265a2)) = box30498_11_gram96_run0 := by decide +kernel

private def box30498_11_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram96_run0.bind (run row30498Orientation.signs 32 0x42a521a5217571945471a1b0712053a821a5a375b175917521757194b0525041a1b0712053a840a621a5a375b175917521757194b0525041a1b064807120b17591752175719491757194712053a840a684a521a5a375917521757194b05254715041a1b06480712053a840a684a521a5a375b17591757194b05254715041a1b06480712053a8b175917571942150712040a684a521a5a37591757194b05254715041a1b064802150712053a840a684a5))).map Grid.toRows)
private def box30498_11_gram96_run32 : Option (Grid 12) := box30498_11_gram96_run32Rows.map Grid.ofRows
private theorem box30498_11_gram96_run32_eq : (box30498_11_gram96_run0.bind (run row30498Orientation.signs 32 0x42a521a5217571945471a1b0712053a821a5a375b175917521757194b0525041a1b0712053a840a621a5a375b175917521757194b0525041a1b064807120b17591752175719491757194712053a840a684a521a5a375917521757194b05254715041a1b06480712053a840a684a521a5a375b17591757194b05254715041a1b06480712053a8b175917571942150712040a684a521a5a37591757194b05254715041a1b064802150712053a840a684a5)) = box30498_11_gram96_run32 := by decide +kernel

private def box30498_11_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram96_run32.bind (run row30498Orientation.signs 32 0x42a521a5217571945471a1b0712053a821a5a375b175917521757194b0525041a1b0712053a840a621a5a375b175917521757194b0525041a1b064807120b17591752175719491757194712053a840a684a521a5a375917521757194b05254715041a1b06480712053a840a684a521a5))).map Grid.toRows)
private def box30498_11_gram96_run64 : Option (Grid 12) := box30498_11_gram96_run64Rows.map Grid.ofRows
private theorem box30498_11_gram96_run64_eq : (box30498_11_gram96_run32.bind (run row30498Orientation.signs 32 0x42a521a5217571945471a1b0712053a821a5a375b175917521757194b0525041a1b0712053a840a621a5a375b175917521757194b0525041a1b064807120b17591752175719491757194712053a840a684a521a5a375917521757194b05254715041a1b06480712053a840a684a521a5)) = box30498_11_gram96_run64 := by decide +kernel

private def box30498_11_gram96_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram96_run64.bind (run row30498Orientation.signs 24 0x42a521a5217571945471a1b0712053a821a5a375b175917521757194b0525041a1b0712053a840a621a5a375b1759175))).map Grid.toRows)
private def box30498_11_gram96_run96 : Option (Grid 12) := box30498_11_gram96_run96Rows.map Grid.ofRows
private theorem box30498_11_gram96_run96_eq : (box30498_11_gram96_run64.bind (run row30498Orientation.signs 24 0x42a521a5217571945471a1b0712053a821a5a375b175917521757194b0525041a1b0712053a840a621a5a375b1759175)) = box30498_11_gram96_run96 := by decide +kernel

private theorem box30498_11_gram96_run : box30498_11_gram95_left.bind (run row30498Orientation.signs 120 0x42a521a5217571945471a1b0712053a821a5a375b175917521757194b0525041a1b0712053a840a621a5a375b175917521757194b0525041a1b064807120b17591752175719491757194712053a840a684a521a5a375917521757194b05254715041a1b06480712053a840a684a521a5a375b17591757194b05254715041a1b06480712053a8b175917571942150712040a684a521a5a37591757194b05254715041a1b064802150712053a840a684a521a5a375b1759175b05254715041a1b071b06480712040a6807386a284a270a2a0826082ba62b05253a895b7b7a587a584a582a5a975b175b765b26575a265a2) = box30498_11_gram96_run96 :=
  run_from_eq row30498Orientation.signs 32 88 0x42a521a5217571945471a1b0712053a821a5a375b175917521757194b0525041a1b0712053a840a621a5a375b175917521757194b0525041a1b064807120b17591752175719491757194712053a840a684a521a5a375917521757194b05254715041a1b06480712053a840a684a521a5a375b17591757194b05254715041a1b06480712053a8b175917571942150712040a684a521a5a37591757194b05254715041a1b064802150712053a840a684a521a5a375b1759175b05254715041a1b071b06480712040a6807386a284a270a2a0826082ba62b05253a895b7b7a587a584a582a5a975b175b765b26575a265a2 box30498_11_gram96_run0_eq (run_from_eq row30498Orientation.signs 32 56 0x42a521a5217571945471a1b0712053a821a5a375b175917521757194b0525041a1b0712053a840a621a5a375b175917521757194b0525041a1b064807120b17591752175719491757194712053a840a684a521a5a375917521757194b05254715041a1b06480712053a840a684a521a5a375b17591757194b05254715041a1b06480712053a8b175917571942150712040a684a521a5a37591757194b05254715041a1b064802150712053a840a684a5 box30498_11_gram96_run32_eq (run_from_eq row30498Orientation.signs 32 24 0x42a521a5217571945471a1b0712053a821a5a375b175917521757194b0525041a1b0712053a840a621a5a375b175917521757194b0525041a1b064807120b17591752175719491757194712053a840a684a521a5a375917521757194b05254715041a1b06480712053a840a684a521a5 box30498_11_gram96_run64_eq (box30498_11_gram96_run96_eq)))

private def box30498_11_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram96_run96 0 0 2 10 (-84267458395708) false).map Grid.toRows)
private def box30498_11_gram96_left : Option (Grid 12) := box30498_11_gram96_leftRows.map Grid.ofRows
private theorem box30498_11_gram96_left_eq : splitChild? row30498Orientation.signs box30498_11_gram96_run96 0 0 2 10 (-84267458395708) false = box30498_11_gram96_left := by decide +kernel

private def box30498_11_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram96_run96 0 0 2 10 (-84267458395708) true).map Grid.toRows)
private def box30498_11_gram96_right : Option (Grid 12) := box30498_11_gram96_rightRows.map Grid.ofRows
private theorem box30498_11_gram96_right_eq : splitChild? row30498Orientation.signs box30498_11_gram96_run96 0 0 2 10 (-84267458395708) true = box30498_11_gram96_right := by decide +kernel

private def box30498_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram96_left.bind (run row30498Orientation.signs 32 0x541040ba54b7b497b475b0a49783985387a2b0529842a042547140515041712092ba53a895b754b7b49792b642a640a684a574a582a542a521a5ba75a9759675b475a375b765b265a95476a275a265a264a254a250a2a082a072))).map Grid.toRows)
private def box30498_11_gram97_run0 : Option (Grid 12) := box30498_11_gram97_run0Rows.map Grid.ofRows
private theorem box30498_11_gram97_run0_eq : (box30498_11_gram96_left.bind (run row30498Orientation.signs 32 0x541040ba54b7b497b475b0a49783985387a2b0529842a042547140515041712092ba53a895b754b7b49792b642a640a684a574a582a542a521a5ba75a9759675b475a375b765b265a95476a275a265a264a254a250a2a082a072)) = box30498_11_gram97_run0 := by decide +kernel

private def box30498_11_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram97_run0.bind (run row30498Orientation.signs 13 0x541040ba54b7b497b475b0a49783985387a2b0529842a0425471))).map Grid.toRows)
private def box30498_11_gram97_run32 : Option (Grid 12) := box30498_11_gram97_run32Rows.map Grid.ofRows
private theorem box30498_11_gram97_run32_eq : (box30498_11_gram97_run0.bind (run row30498Orientation.signs 13 0x541040ba54b7b497b475b0a49783985387a2b0529842a0425471)) = box30498_11_gram97_run32 := by decide +kernel

private theorem box30498_11_gram97_run : box30498_11_gram96_left.bind (run row30498Orientation.signs 45 0x541040ba54b7b497b475b0a49783985387a2b0529842a042547140515041712092ba53a895b754b7b49792b642a640a684a574a582a542a521a5ba75a9759675b475a375b765b265a95476a275a265a264a254a250a2a082a072) = box30498_11_gram97_run32 :=
  run_from_eq row30498Orientation.signs 32 13 0x541040ba54b7b497b475b0a49783985387a2b0529842a042547140515041712092ba53a895b754b7b49792b642a640a684a574a582a542a521a5ba75a9759675b475a375b765b265a95476a275a265a264a254a250a2a082a072 box30498_11_gram97_run0_eq (box30498_11_gram97_run32_eq)

def box30498_11_gram97 : Tree 12 := .close 45 0x541040ba54b7b497b475b0a49783985387a2b0529842a042547140515041712092ba53a895b754b7b49792b642a640a684a574a582a542a521a5ba75a9759675b475a375b765b265a95476a275a265a264a254a250a2a082a072
private theorem box30498_11_gram97_checked : box30498_11_gram97.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram96_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram97_run (by decide +kernel)

private def box30498_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram96_right.bind (run row30498Orientation.signs 32 0x2180214042ba40bab49774a581a5a1b4b0a4a15497838073985387a270a2ba62b0529842a0424051504192ba53a895b754b7b49792b642a640a674a582a542a5ba75a9759675b475a375b175b765b265a95476a275a265a284a264a254a250a2a07254717120))).map Grid.toRows)
private def box30498_11_gram98_run0 : Option (Grid 12) := box30498_11_gram98_run0Rows.map Grid.ofRows
private theorem box30498_11_gram98_run0_eq : (box30498_11_gram96_right.bind (run row30498Orientation.signs 32 0x2180214042ba40bab49774a581a5a1b4b0a4a15497838073985387a270a2ba62b0529842a0424051504192ba53a895b754b7b49792b642a640a674a582a542a5ba75a9759675b475a375b175b765b265a95476a275a265a284a264a254a250a2a07254717120)) = box30498_11_gram98_run0 := by decide +kernel

private def box30498_11_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram98_run0.bind (run row30498Orientation.signs 19 0x2180214042ba40bab49774a581a5a1b4b0a4a15497838073985387a270a2ba62b0529842a042))).map Grid.toRows)
private def box30498_11_gram98_run32 : Option (Grid 12) := box30498_11_gram98_run32Rows.map Grid.ofRows
private theorem box30498_11_gram98_run32_eq : (box30498_11_gram98_run0.bind (run row30498Orientation.signs 19 0x2180214042ba40bab49774a581a5a1b4b0a4a15497838073985387a270a2ba62b0529842a042)) = box30498_11_gram98_run32 := by decide +kernel

private theorem box30498_11_gram98_run : box30498_11_gram96_right.bind (run row30498Orientation.signs 51 0x2180214042ba40bab49774a581a5a1b4b0a4a15497838073985387a270a2ba62b0529842a0424051504192ba53a895b754b7b49792b642a640a674a582a542a5ba75a9759675b475a375b175b765b265a95476a275a265a284a264a254a250a2a07254717120) = box30498_11_gram98_run32 :=
  run_from_eq row30498Orientation.signs 32 19 0x2180214042ba40bab49774a581a5a1b4b0a4a15497838073985387a270a2ba62b0529842a0424051504192ba53a895b754b7b49792b642a640a674a582a542a5ba75a9759675b475a375b175b765b265a95476a275a265a284a264a254a250a2a07254717120 box30498_11_gram98_run0_eq (box30498_11_gram98_run32_eq)

def box30498_11_gram98 : Tree 12 := .close 51 0x2180214042ba40bab49774a581a5a1b4b0a4a15497838073985387a270a2ba62b0529842a0424051504192ba53a895b754b7b49792b642a640a674a582a542a5ba75a9759675b475a375b175b765b265a95476a275a265a284a264a254a250a2a07254717120
private theorem box30498_11_gram98_checked : box30498_11_gram98.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram96_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram98_run (by decide +kernel)

def box30498_11_gram96 : Tree 12 := .split 120 0x42a521a5217571945471a1b0712053a821a5a375b175917521757194b0525041a1b0712053a840a621a5a375b175917521757194b0525041a1b064807120b17591752175719491757194712053a840a684a521a5a375917521757194b05254715041a1b06480712053a840a684a521a5a375b17591757194b05254715041a1b06480712053a8b175917571942150712040a684a521a5a37591757194b05254715041a1b064802150712053a840a684a521a5a375b1759175b05254715041a1b071b06480712040a6807386a284a270a2a0826082ba62b05253a895b7b7a587a584a582a5a975b175b765b26575a265a2 2 10 (-84267458395708) box30498_11_gram97 box30498_11_gram98
private theorem box30498_11_gram96_checked : box30498_11_gram96.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram95_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram96_run box30498_11_gram96_left_eq box30498_11_gram96_right_eq box30498_11_gram97_checked box30498_11_gram98_checked

private def box30498_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram95_right.bind (run row30498Orientation.signs 32 0x504150a854b7b49740a674a5b475b794978374a260529842a0425041b4a084a042a0ba60541092bab49792b640a69675807384a264a2ba62b762b0526052a0424051504195b7b7a587a5b2a582a542a5a97575a265a254a250a2))).map Grid.toRows)
private def box30498_11_gram99_run0 : Option (Grid 12) := box30498_11_gram99_run0Rows.map Grid.ofRows
private theorem box30498_11_gram99_run0_eq : (box30498_11_gram95_right.bind (run row30498Orientation.signs 32 0x504150a854b7b49740a674a5b475b794978374a260529842a0425041b4a084a042a0ba60541092bab49792b640a69675807384a264a2ba62b762b0526052a0424051504195b7b7a587a5b2a582a542a5a97575a265a254a250a2)) = box30498_11_gram99_run0 := by decide +kernel

private def box30498_11_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram99_run0.bind (run row30498Orientation.signs 13 0x504150a854b7b49740a674a5b475b794978374a260529842a042))).map Grid.toRows)
private def box30498_11_gram99_run32 : Option (Grid 12) := box30498_11_gram99_run32Rows.map Grid.ofRows
private theorem box30498_11_gram99_run32_eq : (box30498_11_gram99_run0.bind (run row30498Orientation.signs 13 0x504150a854b7b49740a674a5b475b794978374a260529842a042)) = box30498_11_gram99_run32 := by decide +kernel

private theorem box30498_11_gram99_run : box30498_11_gram95_right.bind (run row30498Orientation.signs 45 0x504150a854b7b49740a674a5b475b794978374a260529842a0425041b4a084a042a0ba60541092bab49792b640a69675807384a264a2ba62b762b0526052a0424051504195b7b7a587a5b2a582a542a5a97575a265a254a250a2) = box30498_11_gram99_run32 :=
  run_from_eq row30498Orientation.signs 32 13 0x504150a854b7b49740a674a5b475b794978374a260529842a0425041b4a084a042a0ba60541092bab49792b640a69675807384a264a2ba62b762b0526052a0424051504195b7b7a587a5b2a582a542a5a97575a265a254a250a2 box30498_11_gram99_run0_eq (box30498_11_gram99_run32_eq)

def box30498_11_gram99 : Tree 12 := .close 45 0x504150a854b7b49740a674a5b475b794978374a260529842a0425041b4a084a042a0ba60541092bab49792b640a69675807384a264a2ba62b762b0526052a0424051504195b7b7a587a5b2a582a542a5a97575a265a254a250a2
private theorem box30498_11_gram99_checked : box30498_11_gram99.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram95_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram99_run (by decide +kernel)

def box30498_11_gram95 : Tree 12 := .split 26 0x215054104051504154a242a640a66475547171b0712070a2a08260826072b762b052215050a865a782a576a275a265a250a2a072 5 10 (102087942335717) box30498_11_gram96 box30498_11_gram99
private theorem box30498_11_gram95_checked : box30498_11_gram95.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram93_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram95_run box30498_11_gram95_left_eq box30498_11_gram95_right_eq box30498_11_gram96_checked box30498_11_gram99_checked

def box30498_11_gram93 : Tree 12 := .split 2 0x608282a5 2 10 (-87066100680975) box30498_11_gram94 box30498_11_gram95
private theorem box30498_11_gram93_checked : box30498_11_gram93.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram92_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram93_run box30498_11_gram93_left_eq box30498_11_gram93_right_eq box30498_11_gram94_checked box30498_11_gram95_checked

private def box30498_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram92_right.bind (run row30498Orientation.signs 32 0x60a440a2a042405142a054a2a042405142a642a5647554a2547171b0541042a640a6405164ba54a270a2a082ba62b762b05250a8b49742a6b7a5b2a5647565a250a2))).map Grid.toRows)
private def box30498_11_gram100_run0 : Option (Grid 12) := box30498_11_gram100_run0Rows.map Grid.ofRows
private theorem box30498_11_gram100_run0_eq : (box30498_11_gram92_right.bind (run row30498Orientation.signs 32 0x60a440a2a042405142a054a2a042405142a642a5647554a2547171b0541042a640a6405164ba54a270a2a082ba62b762b05250a8b49742a6b7a5b2a5647565a250a2)) = box30498_11_gram100_run0 := by decide +kernel

private def box30498_11_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram100_run0.bind (run row30498Orientation.signs 1 0x60a4))).map Grid.toRows)
private def box30498_11_gram100_run32 : Option (Grid 12) := box30498_11_gram100_run32Rows.map Grid.ofRows
private theorem box30498_11_gram100_run32_eq : (box30498_11_gram100_run0.bind (run row30498Orientation.signs 1 0x60a4)) = box30498_11_gram100_run32 := by decide +kernel

private theorem box30498_11_gram100_run : box30498_11_gram92_right.bind (run row30498Orientation.signs 33 0x60a440a2a042405142a054a2a042405142a642a5647554a2547171b0541042a640a6405164ba54a270a2a082ba62b762b05250a8b49742a6b7a5b2a5647565a250a2) = box30498_11_gram100_run32 :=
  run_from_eq row30498Orientation.signs 32 1 0x60a440a2a042405142a054a2a042405142a642a5647554a2547171b0541042a640a6405164ba54a270a2a082ba62b762b05250a8b49742a6b7a5b2a5647565a250a2 box30498_11_gram100_run0_eq (box30498_11_gram100_run32_eq)

def box30498_11_gram100 : Tree 12 := .close 33 0x60a440a2a042405142a054a2a042405142a642a5647554a2547171b0541042a640a6405164ba54a270a2a082ba62b762b05250a8b49742a6b7a5b2a5647565a250a2
private theorem box30498_11_gram100_checked : box30498_11_gram100.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram92_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram100_run (by decide +kernel)

def box30498_11_gram92 : Tree 12 := .split 7 0x607287624051b2a576a250a2a072 5 10 (106041273033833) box30498_11_gram93 box30498_11_gram100
theorem box30498_11_gram92_checked : box30498_11_gram92.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram91_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram92_run box30498_11_gram92_left_eq box30498_11_gram92_right_eq box30498_11_gram93_checked box30498_11_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
