module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.Bounds

/-! # Gram checks for row 30498 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram34_left.bind (run row30498Orientation.signs 2 0x65a775a2))).map Grid.toRows)
private def box30498_9_gram35_run0 : Option (Grid 12) := box30498_9_gram35_run0Rows.map Grid.ofRows
private theorem box30498_9_gram35_run0_eq : (box30498_9_gram34_left.bind (run row30498Orientation.signs 2 0x65a775a2)) = box30498_9_gram35_run0 := by decide +kernel

private theorem box30498_9_gram35_run : box30498_9_gram34_left.bind (run row30498Orientation.signs 2 0x65a775a2) = box30498_9_gram35_run0 :=
  box30498_9_gram35_run0_eq

private def box30498_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram35_run0 0 0 2 10 (-80539250930689) false).map Grid.toRows)
private def box30498_9_gram35_left : Option (Grid 12) := box30498_9_gram35_leftRows.map Grid.ofRows
private theorem box30498_9_gram35_left_eq : splitChild? row30498Orientation.signs box30498_9_gram35_run0 0 0 2 10 (-80539250930689) false = box30498_9_gram35_left := by decide +kernel

private def box30498_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram35_run0 0 0 2 10 (-80539250930689) true).map Grid.toRows)
private def box30498_9_gram35_right : Option (Grid 12) := box30498_9_gram35_rightRows.map Grid.ofRows
private theorem box30498_9_gram35_right_eq : splitChild? row30498Orientation.signs box30498_9_gram35_run0 0 0 2 10 (-80539250930689) true = box30498_9_gram35_right := by decide +kernel

private def box30498_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram35_left.bind (run row30498Orientation.signs 21 0xa1545471712074a554712150a120712070a250a2a082b76275622150b2a582a576a265a250a2a082a072))).map Grid.toRows)
private def box30498_9_gram36_run0 : Option (Grid 12) := box30498_9_gram36_run0Rows.map Grid.ofRows
private theorem box30498_9_gram36_run0_eq : (box30498_9_gram35_left.bind (run row30498Orientation.signs 21 0xa1545471712074a554712150a120712070a250a2a082b76275622150b2a582a576a265a250a2a082a072)) = box30498_9_gram36_run0 := by decide +kernel

private theorem box30498_9_gram36_run : box30498_9_gram35_left.bind (run row30498Orientation.signs 21 0xa1545471712074a554712150a120712070a250a2a082b76275622150b2a582a576a265a250a2a082a072) = box30498_9_gram36_run0 :=
  box30498_9_gram36_run0_eq

private def box30498_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram36_run0 0 0 5 10 (70684718173559) false).map Grid.toRows)
private def box30498_9_gram36_left : Option (Grid 12) := box30498_9_gram36_leftRows.map Grid.ofRows
private theorem box30498_9_gram36_left_eq : splitChild? row30498Orientation.signs box30498_9_gram36_run0 0 0 5 10 (70684718173559) false = box30498_9_gram36_left := by decide +kernel

private def box30498_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram36_run0 0 0 5 10 (70684718173559) true).map Grid.toRows)
private def box30498_9_gram36_right : Option (Grid 12) := box30498_9_gram36_rightRows.map Grid.ofRows
private theorem box30498_9_gram36_right_eq : splitChild? row30498Orientation.signs box30498_9_gram36_run0 0 0 5 10 (70684718173559) true = box30498_9_gram36_right := by decide +kernel

private def box30498_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram36_left.bind (run row30498Orientation.signs 32 0x5041402140bab0a954b7b4974297b7a697a692a690a6ba7696b576b574a521a5b0a5ba95b795a9759675b47595a4a954a1545471425140519280712095b7549798a574a592a521a5ba75a9759075b7659574a154807370a2a08275625471215095b754b7b497b7a587a574a582a571a5b765a15465a250a2a152))).map Grid.toRows)
private def box30498_9_gram37_run0 : Option (Grid 12) := box30498_9_gram37_run0Rows.map Grid.ofRows
private theorem box30498_9_gram37_run0_eq : (box30498_9_gram36_left.bind (run row30498Orientation.signs 32 0x5041402140bab0a954b7b4974297b7a697a692a690a6ba7696b576b574a521a5b0a5ba95b795a9759675b47595a4a954a1545471425140519280712095b7549798a574a592a521a5ba75a9759075b7659574a154807370a2a08275625471215095b754b7b497b7a587a574a582a571a5b765a15465a250a2a152)) = box30498_9_gram37_run0 := by decide +kernel

private def box30498_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram37_run0.bind (run row30498Orientation.signs 29 0x5041402140bab0a954b7b4974297b7a697a692a690a6ba7696b576b574a521a5b0a5ba95b795a9759675b47595a4a954a1545471425140519280))).map Grid.toRows)
private def box30498_9_gram37_run32 : Option (Grid 12) := box30498_9_gram37_run32Rows.map Grid.ofRows
private theorem box30498_9_gram37_run32_eq : (box30498_9_gram37_run0.bind (run row30498Orientation.signs 29 0x5041402140bab0a954b7b4974297b7a697a692a690a6ba7696b576b574a521a5b0a5ba95b795a9759675b47595a4a954a1545471425140519280)) = box30498_9_gram37_run32 := by decide +kernel

private theorem box30498_9_gram37_run : box30498_9_gram36_left.bind (run row30498Orientation.signs 61 0x5041402140bab0a954b7b4974297b7a697a692a690a6ba7696b576b574a521a5b0a5ba95b795a9759675b47595a4a954a1545471425140519280712095b7549798a574a592a521a5ba75a9759075b7659574a154807370a2a08275625471215095b754b7b497b7a587a574a582a571a5b765a15465a250a2a152) = box30498_9_gram37_run32 :=
  run_from_eq row30498Orientation.signs 32 29 0x5041402140bab0a954b7b4974297b7a697a692a690a6ba7696b576b574a521a5b0a5ba95b795a9759675b47595a4a954a1545471425140519280712095b7549798a574a592a521a5ba75a9759075b7659574a154807370a2a08275625471215095b754b7b497b7a587a574a582a571a5b765a15465a250a2a152 box30498_9_gram37_run0_eq (box30498_9_gram37_run32_eq)

def box30498_9_gram37 : Tree 12 := .close 61 0x5041402140bab0a954b7b4974297b7a697a692a690a6ba7696b576b574a521a5b0a5ba95b795a9759675b47595a4a954a1545471425140519280712095b7549798a574a592a521a5ba75a9759075b7659574a154807370a2a08275625471215095b754b7b497b7a587a574a582a571a5b765a15465a250a2a152
private theorem box30498_9_gram37_checked : box30498_9_gram37.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram37_run (by decide +kernel)

private def box30498_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram36_right.bind (run row30498Orientation.signs 32 0x50a440825471425140515041712054b7b497429797a692a696b584a574a540a5b795a9759675b475b7949574a95470a25471a051504195b7549774a592a542a571a540a5b475a1b4b794a154547150417120b497549774a571a521a540a5b475b175a1947194807354714051712095b7549774a5ba75a975917570a250a2a082b76275625471215095b7b7a587a574a5b2a582a571a5a175b765b26565a250a2))).map Grid.toRows)
private def box30498_9_gram38_run0 : Option (Grid 12) := box30498_9_gram38_run0Rows.map Grid.ofRows
private theorem box30498_9_gram38_run0_eq : (box30498_9_gram36_right.bind (run row30498Orientation.signs 32 0x50a440825471425140515041712054b7b497429797a692a696b584a574a540a5b795a9759675b475b7949574a95470a25471a051504195b7549774a592a542a571a540a5b475a1b4b794a154547150417120b497549774a571a521a540a5b475b175a1947194807354714051712095b7549774a5ba75a975917570a250a2a082b76275625471215095b7b7a587a574a5b2a582a571a5a175b765b26565a250a2)) = box30498_9_gram38_run0 := by decide +kernel

private def box30498_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram38_run0.bind (run row30498Orientation.signs 32 0x50a440825471425140515041712054b7b497429797a692a696b584a574a540a5b795a9759675b475b7949574a95470a25471a051504195b7549774a592a542a571a540a5b475a1b4b794a154547150417120b497549774a571a521a540a5b475))).map Grid.toRows)
private def box30498_9_gram38_run32 : Option (Grid 12) := box30498_9_gram38_run32Rows.map Grid.ofRows
private theorem box30498_9_gram38_run32_eq : (box30498_9_gram38_run0.bind (run row30498Orientation.signs 32 0x50a440825471425140515041712054b7b497429797a692a696b584a574a540a5b795a9759675b475b7949574a95470a25471a051504195b7549774a592a542a571a540a5b475a1b4b794a154547150417120b497549774a571a521a540a5b475)) = box30498_9_gram38_run32 := by decide +kernel

private def box30498_9_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram38_run32.bind (run row30498Orientation.signs 16 0x50a440825471425140515041712054b7b497429797a692a696b584a574a540a5))).map Grid.toRows)
private def box30498_9_gram38_run64 : Option (Grid 12) := box30498_9_gram38_run64Rows.map Grid.ofRows
private theorem box30498_9_gram38_run64_eq : (box30498_9_gram38_run32.bind (run row30498Orientation.signs 16 0x50a440825471425140515041712054b7b497429797a692a696b584a574a540a5)) = box30498_9_gram38_run64 := by decide +kernel

private theorem box30498_9_gram38_run : box30498_9_gram36_right.bind (run row30498Orientation.signs 80 0x50a440825471425140515041712054b7b497429797a692a696b584a574a540a5b795a9759675b475b7949574a95470a25471a051504195b7549774a592a542a571a540a5b475a1b4b794a154547150417120b497549774a571a521a540a5b475b175a1947194807354714051712095b7549774a5ba75a975917570a250a2a082b76275625471215095b7b7a587a574a5b2a582a571a5a175b765b26565a250a2) = box30498_9_gram38_run64 :=
  run_from_eq row30498Orientation.signs 32 48 0x50a440825471425140515041712054b7b497429797a692a696b584a574a540a5b795a9759675b475b7949574a95470a25471a051504195b7549774a592a542a571a540a5b475a1b4b794a154547150417120b497549774a571a521a540a5b475b175a1947194807354714051712095b7549774a5ba75a975917570a250a2a082b76275625471215095b7b7a587a574a5b2a582a571a5a175b765b26565a250a2 box30498_9_gram38_run0_eq (run_from_eq row30498Orientation.signs 32 16 0x50a440825471425140515041712054b7b497429797a692a696b584a574a540a5b795a9759675b475b7949574a95470a25471a051504195b7549774a592a542a571a540a5b475a1b4b794a154547150417120b497549774a571a521a540a5b475 box30498_9_gram38_run32_eq (box30498_9_gram38_run64_eq))

def box30498_9_gram38 : Tree 12 := .close 80 0x50a440825471425140515041712054b7b497429797a692a696b584a574a540a5b795a9759675b475b7949574a95470a25471a051504195b7549774a592a542a571a540a5b475a1b4b794a154547150417120b497549774a571a521a540a5b475b175a1947194807354714051712095b7549774a5ba75a975917570a250a2a082b76275625471215095b7b7a587a574a5b2a582a571a5a175b765b26565a250a2
private theorem box30498_9_gram38_checked : box30498_9_gram38.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram38_run (by decide +kernel)

def box30498_9_gram36 : Tree 12 := .split 21 0xa1545471712074a554712150a120712070a250a2a082b76275622150b2a582a576a265a250a2a082a072 5 10 (70684718173559) box30498_9_gram37 box30498_9_gram38
private theorem box30498_9_gram36_checked : box30498_9_gram36.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram36_run box30498_9_gram36_left_eq box30498_9_gram36_right_eq box30498_9_gram37_checked box30498_9_gram38_checked

private def box30498_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram35_right.bind (run row30498Orientation.signs 14 0x61525471712070a2a082b7627562215082a5b26576a265a250a2a072))).map Grid.toRows)
private def box30498_9_gram39_run0 : Option (Grid 12) := box30498_9_gram39_run0Rows.map Grid.ofRows
private theorem box30498_9_gram39_run0_eq : (box30498_9_gram35_right.bind (run row30498Orientation.signs 14 0x61525471712070a2a082b7627562215082a5b26576a265a250a2a072)) = box30498_9_gram39_run0 := by decide +kernel

private theorem box30498_9_gram39_run : box30498_9_gram35_right.bind (run row30498Orientation.signs 14 0x61525471712070a2a082b7627562215082a5b26576a265a250a2a072) = box30498_9_gram39_run0 :=
  box30498_9_gram39_run0_eq

private def box30498_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram39_run0 0 0 5 10 (70684718173559) false).map Grid.toRows)
private def box30498_9_gram39_left : Option (Grid 12) := box30498_9_gram39_leftRows.map Grid.ofRows
private theorem box30498_9_gram39_left_eq : splitChild? row30498Orientation.signs box30498_9_gram39_run0 0 0 5 10 (70684718173559) false = box30498_9_gram39_left := by decide +kernel

private def box30498_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram39_run0 0 0 5 10 (70684718173559) true).map Grid.toRows)
private def box30498_9_gram39_right : Option (Grid 12) := box30498_9_gram39_rightRows.map Grid.ofRows
private theorem box30498_9_gram39_right_eq : splitChild? row30498Orientation.signs box30498_9_gram39_run0 0 0 5 10 (70684718173559) true = box30498_9_gram39_right := by decide +kernel

private def box30498_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram39_left.bind (run row30498Orientation.signs 32 0x719696b571a5917591a461a495749754a1547154547171b964a995b754b7b49797a696b574a571a5b795a975967591a49574a954a154645261525471425195b7549774a5a97571b4b794547195b7b497549774a542a571a5b475b175b794a194712095b7549774a5a975b4759175b76570a2a08275625471b761712095b774a582a521a5b765a15465a2a152))).map Grid.toRows)
private def box30498_9_gram40_run0 : Option (Grid 12) := box30498_9_gram40_run0Rows.map Grid.ofRows
private theorem box30498_9_gram40_run0_eq : (box30498_9_gram39_left.bind (run row30498Orientation.signs 32 0x719696b571a5917591a461a495749754a1547154547171b964a995b754b7b49797a696b574a571a5b795a975967591a49574a954a154645261525471425195b7549774a5a97571b4b794547195b7b497549774a542a571a5b475b175b794a194712095b7549774a5a975b4759175b76570a2a08275625471b761712095b774a582a521a5b765a15465a2a152)) = box30498_9_gram40_run0 := by decide +kernel

private def box30498_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram40_run0.bind (run row30498Orientation.signs 32 0x719696b571a5917591a461a495749754a1547154547171b964a995b754b7b49797a696b574a571a5b795a975967591a49574a954a154645261525471425195b7549774a5a97571b4b7945471))).map Grid.toRows)
private def box30498_9_gram40_run32 : Option (Grid 12) := box30498_9_gram40_run32Rows.map Grid.ofRows
private theorem box30498_9_gram40_run32_eq : (box30498_9_gram40_run0.bind (run row30498Orientation.signs 32 0x719696b571a5917591a461a495749754a1547154547171b964a995b754b7b49797a696b574a571a5b795a975967591a49574a954a154645261525471425195b7549774a5a97571b4b7945471)) = box30498_9_gram40_run32 := by decide +kernel

private def box30498_9_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram40_run32.bind (run row30498Orientation.signs 6 0x719696b571a5917591a461a4))).map Grid.toRows)
private def box30498_9_gram40_run64 : Option (Grid 12) := box30498_9_gram40_run64Rows.map Grid.ofRows
private theorem box30498_9_gram40_run64_eq : (box30498_9_gram40_run32.bind (run row30498Orientation.signs 6 0x719696b571a5917591a461a4)) = box30498_9_gram40_run64 := by decide +kernel

private theorem box30498_9_gram40_run : box30498_9_gram39_left.bind (run row30498Orientation.signs 70 0x719696b571a5917591a461a495749754a1547154547171b964a995b754b7b49797a696b574a571a5b795a975967591a49574a954a154645261525471425195b7549774a5a97571b4b794547195b7b497549774a542a571a5b475b175b794a194712095b7549774a5a975b4759175b76570a2a08275625471b761712095b774a582a521a5b765a15465a2a152) = box30498_9_gram40_run64 :=
  run_from_eq row30498Orientation.signs 32 38 0x719696b571a5917591a461a495749754a1547154547171b964a995b754b7b49797a696b574a571a5b795a975967591a49574a954a154645261525471425195b7549774a5a97571b4b794547195b7b497549774a542a571a5b475b175b794a194712095b7549774a5a975b4759175b76570a2a08275625471b761712095b774a582a521a5b765a15465a2a152 box30498_9_gram40_run0_eq (run_from_eq row30498Orientation.signs 32 6 0x719696b571a5917591a461a495749754a1547154547171b964a995b754b7b49797a696b574a571a5b795a975967591a49574a954a154645261525471425195b7549774a5a97571b4b7945471 box30498_9_gram40_run32_eq (box30498_9_gram40_run64_eq))

def box30498_9_gram40 : Tree 12 := .close 70 0x719696b571a5917591a461a495749754a1547154547171b964a995b754b7b49797a696b574a571a5b795a975967591a49574a954a154645261525471425195b7549774a5a97571b4b794547195b7b497549774a542a571a5b475b175b794a194712095b7549774a5a975b4759175b76570a2a08275625471b761712095b774a582a521a5b765a15465a2a152
private theorem box30498_9_gram40_checked : box30498_9_gram40.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram40_run (by decide +kernel)

private def box30498_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram39_right.bind (run row30498Orientation.signs 32 0x549774a5a97591757194547195b7549774a59175b7947194547195b7549774a5b4759175b7947194547195b7549774a5b475917571945471b76195b7549774a59175719461525471b76195b7549774a521a59175a19471945471b76195b7549774a59175719461525471b7617120549774a521a5a975b1759175a154615254717120549774a521a5a1545471549774a55471712095b774a521a5b765a15470a2a082b762756282a5b26565a2a152))).map Grid.toRows)
private def box30498_9_gram41_run0 : Option (Grid 12) := box30498_9_gram41_run0Rows.map Grid.ofRows
private theorem box30498_9_gram41_run0_eq : (box30498_9_gram39_right.bind (run row30498Orientation.signs 32 0x549774a5a97591757194547195b7549774a59175b7947194547195b7549774a5b4759175b7947194547195b7549774a5b475917571945471b76195b7549774a59175719461525471b76195b7549774a521a59175a19471945471b76195b7549774a59175719461525471b7617120549774a521a5a975b1759175a154615254717120549774a521a5a1545471549774a55471712095b774a521a5b765a15470a2a082b762756282a5b26565a2a152)) = box30498_9_gram41_run0 := by decide +kernel

private def box30498_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram41_run0.bind (run row30498Orientation.signs 32 0x549774a5a97591757194547195b7549774a59175b7947194547195b7549774a5b4759175b7947194547195b7549774a5b475917571945471b76195b7549774a59175719461525471b76195b7549774a521a59175a19471945471b76195b7549774a59175719461525471b7617120))).map Grid.toRows)
private def box30498_9_gram41_run32 : Option (Grid 12) := box30498_9_gram41_run32Rows.map Grid.ofRows
private theorem box30498_9_gram41_run32_eq : (box30498_9_gram41_run0.bind (run row30498Orientation.signs 32 0x549774a5a97591757194547195b7549774a59175b7947194547195b7549774a5b4759175b7947194547195b7549774a5b475917571945471b76195b7549774a59175719461525471b76195b7549774a521a59175a19471945471b76195b7549774a59175719461525471b7617120)) = box30498_9_gram41_run32 := by decide +kernel

private def box30498_9_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram41_run32.bind (run row30498Orientation.signs 23 0x549774a5a97591757194547195b7549774a59175b7947194547195b7549774a5b4759175b7947194547195b75497))).map Grid.toRows)
private def box30498_9_gram41_run64 : Option (Grid 12) := box30498_9_gram41_run64Rows.map Grid.ofRows
private theorem box30498_9_gram41_run64_eq : (box30498_9_gram41_run32.bind (run row30498Orientation.signs 23 0x549774a5a97591757194547195b7549774a59175b7947194547195b7549774a5b4759175b7947194547195b75497)) = box30498_9_gram41_run64 := by decide +kernel

private theorem box30498_9_gram41_run : box30498_9_gram39_right.bind (run row30498Orientation.signs 87 0x549774a5a97591757194547195b7549774a59175b7947194547195b7549774a5b4759175b7947194547195b7549774a5b475917571945471b76195b7549774a59175719461525471b76195b7549774a521a59175a19471945471b76195b7549774a59175719461525471b7617120549774a521a5a975b1759175a154615254717120549774a521a5a1545471549774a55471712095b774a521a5b765a15470a2a082b762756282a5b26565a2a152) = box30498_9_gram41_run64 :=
  run_from_eq row30498Orientation.signs 32 55 0x549774a5a97591757194547195b7549774a59175b7947194547195b7549774a5b4759175b7947194547195b7549774a5b475917571945471b76195b7549774a59175719461525471b76195b7549774a521a59175a19471945471b76195b7549774a59175719461525471b7617120549774a521a5a975b1759175a154615254717120549774a521a5a1545471549774a55471712095b774a521a5b765a15470a2a082b762756282a5b26565a2a152 box30498_9_gram41_run0_eq (run_from_eq row30498Orientation.signs 32 23 0x549774a5a97591757194547195b7549774a59175b7947194547195b7549774a5b4759175b7947194547195b7549774a5b475917571945471b76195b7549774a59175719461525471b76195b7549774a521a59175a19471945471b76195b7549774a59175719461525471b7617120 box30498_9_gram41_run32_eq (box30498_9_gram41_run64_eq))

private def box30498_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram41_run64 0 0 2 10 (-74817066523812) false).map Grid.toRows)
private def box30498_9_gram41_left : Option (Grid 12) := box30498_9_gram41_leftRows.map Grid.ofRows
private theorem box30498_9_gram41_left_eq : splitChild? row30498Orientation.signs box30498_9_gram41_run64 0 0 2 10 (-74817066523812) false = box30498_9_gram41_left := by decide +kernel

private def box30498_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram41_run64 0 0 2 10 (-74817066523812) true).map Grid.toRows)
private def box30498_9_gram41_right : Option (Grid 12) := box30498_9_gram41_rightRows.map Grid.ofRows
private theorem box30498_9_gram41_right_eq : splitChild? row30498Orientation.signs box30498_9_gram41_run64 0 0 2 10 (-74817066523812) true = box30498_9_gram41_right := by decide +kernel

private def box30498_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram41_left.bind (run row30498Orientation.signs 32 0x52b9b2a995b792a792b6b2a696b5b7a5b2a5b795a97596759574a95475625471ba41712095b754b7b49774a521a5ba75b175b765a194957476a275a265a270a2a082a1525471))).map Grid.toRows)
private def box30498_9_gram42_run0 : Option (Grid 12) := box30498_9_gram42_run0Rows.map Grid.ofRows
private theorem box30498_9_gram42_run0_eq : (box30498_9_gram41_left.bind (run row30498Orientation.signs 32 0x52b9b2a995b792a792b6b2a696b5b7a5b2a5b795a97596759574a95475625471ba41712095b754b7b49774a521a5ba75b175b765a194957476a275a265a270a2a082a1525471)) = box30498_9_gram42_run0 := by decide +kernel

private def box30498_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram42_run0.bind (run row30498Orientation.signs 3 0x52b9b2a995b7))).map Grid.toRows)
private def box30498_9_gram42_run32 : Option (Grid 12) := box30498_9_gram42_run32Rows.map Grid.ofRows
private theorem box30498_9_gram42_run32_eq : (box30498_9_gram42_run0.bind (run row30498Orientation.signs 3 0x52b9b2a995b7)) = box30498_9_gram42_run32 := by decide +kernel

private theorem box30498_9_gram42_run : box30498_9_gram41_left.bind (run row30498Orientation.signs 35 0x52b9b2a995b792a792b6b2a696b5b7a5b2a5b795a97596759574a95475625471ba41712095b754b7b49774a521a5ba75b175b765a194957476a275a265a270a2a082a1525471) = box30498_9_gram42_run32 :=
  run_from_eq row30498Orientation.signs 32 3 0x52b9b2a995b792a792b6b2a696b5b7a5b2a5b795a97596759574a95475625471ba41712095b754b7b49774a521a5ba75b175b765a194957476a275a265a270a2a082a1525471 box30498_9_gram42_run0_eq (box30498_9_gram42_run32_eq)

def box30498_9_gram42 : Tree 12 := .close 35 0x52b9b2a995b792a792b6b2a696b5b7a5b2a5b795a97596759574a95475625471ba41712095b754b7b49774a521a5ba75b175b765a194957476a275a265a270a2a082a1525471
private theorem box30498_9_gram42_checked : box30498_9_gram42.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram42_run (by decide +kernel)

private def box30498_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram41_right.bind (run row30498Orientation.signs 24 0x821081b5b8a581a521a5a1b4b1a4ba62b862ba41b49774a5ba75b475b175b765b265a194807387a276a275a265a2a152))).map Grid.toRows)
private def box30498_9_gram43_run0 : Option (Grid 12) := box30498_9_gram43_run0Rows.map Grid.ofRows
private theorem box30498_9_gram43_run0_eq : (box30498_9_gram41_right.bind (run row30498Orientation.signs 24 0x821081b5b8a581a521a5a1b4b1a4ba62b862ba41b49774a5ba75b475b175b765b265a194807387a276a275a265a2a152)) = box30498_9_gram43_run0 := by decide +kernel

private theorem box30498_9_gram43_run : box30498_9_gram41_right.bind (run row30498Orientation.signs 24 0x821081b5b8a581a521a5a1b4b1a4ba62b862ba41b49774a5ba75b475b175b765b265a194807387a276a275a265a2a152) = box30498_9_gram43_run0 :=
  box30498_9_gram43_run0_eq

def box30498_9_gram43 : Tree 12 := .close 24 0x821081b5b8a581a521a5a1b4b1a4ba62b862ba41b49774a5ba75b475b175b765b265a194807387a276a275a265a2a152
private theorem box30498_9_gram43_checked : box30498_9_gram43.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram43_run (by decide +kernel)

def box30498_9_gram41 : Tree 12 := .split 87 0x549774a5a97591757194547195b7549774a59175b7947194547195b7549774a5b4759175b7947194547195b7549774a5b475917571945471b76195b7549774a59175719461525471b76195b7549774a521a59175a19471945471b76195b7549774a59175719461525471b7617120549774a521a5a975b1759175a154615254717120549774a521a5a1545471549774a55471712095b774a521a5b765a15470a2a082b762756282a5b26565a2a152 2 10 (-74817066523812) box30498_9_gram42 box30498_9_gram43
private theorem box30498_9_gram41_checked : box30498_9_gram41.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram39_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram41_run box30498_9_gram41_left_eq box30498_9_gram41_right_eq box30498_9_gram42_checked box30498_9_gram43_checked

def box30498_9_gram39 : Tree 12 := .split 14 0x61525471712070a2a082b7627562215082a5b26576a265a250a2a072 5 10 (70684718173559) box30498_9_gram40 box30498_9_gram41
private theorem box30498_9_gram39_checked : box30498_9_gram39.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram39_run box30498_9_gram39_left_eq box30498_9_gram39_right_eq box30498_9_gram40_checked box30498_9_gram41_checked

def box30498_9_gram35 : Tree 12 := .split 2 0x65a775a2 2 10 (-80539250930689) box30498_9_gram36 box30498_9_gram39
theorem box30498_9_gram35_checked : box30498_9_gram35.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram35_run box30498_9_gram35_left_eq box30498_9_gram35_right_eq box30498_9_gram36_checked box30498_9_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
