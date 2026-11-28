module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram912_left.bind (run row27686Orientation.signs 12 0x7183817387a173817183817387a17183817387a1718387a1))).map Grid.toRows)
private def box27686_6_gram913_run0 : Option (Grid 12) := box27686_6_gram913_run0Rows.map Grid.ofRows
private theorem box27686_6_gram913_run0_eq : (box27686_6_gram912_left.bind (run row27686Orientation.signs 12 0x7183817387a173817183817387a17183817387a1718387a1)) = box27686_6_gram913_run0 := by decide +kernel

private theorem box27686_6_gram913_run : box27686_6_gram912_left.bind (run row27686Orientation.signs 12 0x7183817387a173817183817387a17183817387a1718387a1) = box27686_6_gram913_run0 :=
  box27686_6_gram913_run0_eq

private def box27686_6_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram913_run0 0 0 1 10 (40359845613659) false).map Grid.toRows)
private def box27686_6_gram913_left : Option (Grid 12) := box27686_6_gram913_leftRows.map Grid.ofRows
private theorem box27686_6_gram913_left_eq : splitChild? row27686Orientation.signs box27686_6_gram913_run0 0 0 1 10 (40359845613659) false = box27686_6_gram913_left := by decide +kernel

private def box27686_6_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram913_run0 0 0 1 10 (40359845613659) true).map Grid.toRows)
private def box27686_6_gram913_right : Option (Grid 12) := box27686_6_gram913_rightRows.map Grid.ofRows
private theorem box27686_6_gram913_right_eq : splitChild? row27686Orientation.signs box27686_6_gram913_run0 0 0 1 10 (40359845613659) true = box27686_6_gram913_right := by decide +kernel

private def box27686_6_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram913_left.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a154a1b78173817081408176519831973187319031803184909780327084a7b193b783b1839183718381738073607287a175a1738170819871a4717651973187318031b3a8a387718381738073914387a175a1738143718731))).map Grid.toRows)
private def box27686_6_gram914_run0 : Option (Grid 12) := box27686_6_gram914_run0Rows.map Grid.ofRows
private theorem box27686_6_gram914_run0_eq : (box27686_6_gram913_left.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a154a1b78173817081408176519831973187319031803184909780327084a7b193b783b1839183718381738073607287a175a1738170819871a4717651973187318031b3a8a387718381738073914387a175a1738143718731)) = box27686_6_gram914_run0 := by decide +kernel

private def box27686_6_gram914_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram914_run0.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a154a1b7817381708140817651983197318731903180318490))).map Grid.toRows)
private def box27686_6_gram914_run32 : Option (Grid 12) := box27686_6_gram914_run32Rows.map Grid.ofRows
private theorem box27686_6_gram914_run32_eq : (box27686_6_gram914_run0.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a154a1b7817381708140817651983197318731903180318490)) = box27686_6_gram914_run32 := by decide +kernel

private def box27686_6_gram914_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram914_run32.bind (run row27686Orientation.signs 7 0x32103287218782b67183217387a1))).map Grid.toRows)
private def box27686_6_gram914_run64 : Option (Grid 12) := box27686_6_gram914_run64Rows.map Grid.ofRows
private theorem box27686_6_gram914_run64_eq : (box27686_6_gram914_run32.bind (run row27686Orientation.signs 7 0x32103287218782b67183217387a1)) = box27686_6_gram914_run64 := by decide +kernel

private theorem box27686_6_gram914_run : box27686_6_gram913_left.bind (run row27686Orientation.signs 71 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a154a1b78173817081408176519831973187319031803184909780327084a7b193b783b1839183718381738073607287a175a1738170819871a4717651973187318031b3a8a387718381738073914387a175a1738143718731) = box27686_6_gram914_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a154a1b78173817081408176519831973187319031803184909780327084a7b193b783b1839183718381738073607287a175a1738170819871a4717651973187318031b3a8a387718381738073914387a175a1738143718731 box27686_6_gram914_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a154a1b7817381708140817651983197318731903180318490 box27686_6_gram914_run32_eq (box27686_6_gram914_run64_eq))

def box27686_6_gram914 : Tree 12 := .close 71 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19764a591837183b083817321736072b06287a154a1b78173817081408176519831973187319031803184909780327084a7b193b783b1839183718381738073607287a175a1738170819871a4717651973187318031b3a8a387718381738073914387a175a1738143718731
private theorem box27686_6_gram914_checked : box27686_6_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram913_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram914_run (by decide +kernel)

private def box27686_6_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram913_right.bind (run row27686Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27686_6_gram915_run0 : Option (Grid 12) := box27686_6_gram915_run0Rows.map Grid.ofRows
private theorem box27686_6_gram915_run0_eq : (box27686_6_gram913_right.bind (run row27686Orientation.signs 1 0xa387)) = box27686_6_gram915_run0 := by decide +kernel

private theorem box27686_6_gram915_run : box27686_6_gram913_right.bind (run row27686Orientation.signs 1 0xa387) = box27686_6_gram915_run0 :=
  box27686_6_gram915_run0_eq

private def box27686_6_gram915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram915_run0 0 0 3 7 (129885973360662) false).map Grid.toRows)
private def box27686_6_gram915_left : Option (Grid 12) := box27686_6_gram915_leftRows.map Grid.ofRows
private theorem box27686_6_gram915_left_eq : splitChild? row27686Orientation.signs box27686_6_gram915_run0 0 0 3 7 (129885973360662) false = box27686_6_gram915_left := by decide +kernel

private def box27686_6_gram915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram915_run0 0 0 3 7 (129885973360662) true).map Grid.toRows)
private def box27686_6_gram915_right : Option (Grid 12) := box27686_6_gram915_rightRows.map Grid.ofRows
private theorem box27686_6_gram915_right_eq : splitChild? row27686Orientation.signs box27686_6_gram915_run0 0 0 3 7 (129885973360662) true = box27686_6_gram915_right := by decide +kernel

private def box27686_6_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram915_left.bind (run row27686Orientation.signs 26 0x90318031b180b398b098b083817387a198318031b3a8a387b783918384739273817387a19871978091808173a073807397317031))).map Grid.toRows)
private def box27686_6_gram916_run0 : Option (Grid 12) := box27686_6_gram916_run0Rows.map Grid.ofRows
private theorem box27686_6_gram916_run0_eq : (box27686_6_gram915_left.bind (run row27686Orientation.signs 26 0x90318031b180b398b098b083817387a198318031b3a8a387b783918384739273817387a19871978091808173a073807397317031)) = box27686_6_gram916_run0 := by decide +kernel

private theorem box27686_6_gram916_run : box27686_6_gram915_left.bind (run row27686Orientation.signs 26 0x90318031b180b398b098b083817387a198318031b3a8a387b783918384739273817387a19871978091808173a073807397317031) = box27686_6_gram916_run0 :=
  box27686_6_gram916_run0_eq

private def box27686_6_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram916_run0 0 0 1 7 (-30642848541849) false).map Grid.toRows)
private def box27686_6_gram916_left : Option (Grid 12) := box27686_6_gram916_leftRows.map Grid.ofRows
private theorem box27686_6_gram916_left_eq : splitChild? row27686Orientation.signs box27686_6_gram916_run0 0 0 1 7 (-30642848541849) false = box27686_6_gram916_left := by decide +kernel

private def box27686_6_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram916_run0 0 0 1 7 (-30642848541849) true).map Grid.toRows)
private def box27686_6_gram916_right : Option (Grid 12) := box27686_6_gram916_rightRows.map Grid.ofRows
private theorem box27686_6_gram916_right_eq : splitChild? row27686Orientation.signs box27686_6_gram916_run0 0 0 1 7 (-30642848541849) true = box27686_6_gram916_right := by decide +kernel

private def box27686_6_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram916_left.bind (run row27686Orientation.signs 5 0x817487a184a1a4718490))).map Grid.toRows)
private def box27686_6_gram917_run0 : Option (Grid 12) := box27686_6_gram917_run0Rows.map Grid.ofRows
private theorem box27686_6_gram917_run0_eq : (box27686_6_gram916_left.bind (run row27686Orientation.signs 5 0x817487a184a1a4718490)) = box27686_6_gram917_run0 := by decide +kernel

private theorem box27686_6_gram917_run : box27686_6_gram916_left.bind (run row27686Orientation.signs 5 0x817487a184a1a4718490) = box27686_6_gram917_run0 :=
  box27686_6_gram917_run0_eq

def box27686_6_gram917 : Tree 12 := .close 5 0x817487a184a1a4718490
private theorem box27686_6_gram917_checked : box27686_6_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram916_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram917_run (by decide +kernel)

private def box27686_6_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram916_right.bind (run row27686Orientation.signs 32 0x607263b996b87653864063206072765363206472607242737653645184904390632082732173607240818571547176519780327075a184a17081a4714371973170318490))).map Grid.toRows)
private def box27686_6_gram918_run0 : Option (Grid 12) := box27686_6_gram918_run0Rows.map Grid.ofRows
private theorem box27686_6_gram918_run0_eq : (box27686_6_gram916_right.bind (run row27686Orientation.signs 32 0x607263b996b87653864063206072765363206472607242737653645184904390632082732173607240818571547176519780327075a184a17081a4714371973170318490)) = box27686_6_gram918_run0 := by decide +kernel

private def box27686_6_gram918_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram918_run0.bind (run row27686Orientation.signs 2 0x607263b9))).map Grid.toRows)
private def box27686_6_gram918_run32 : Option (Grid 12) := box27686_6_gram918_run32Rows.map Grid.ofRows
private theorem box27686_6_gram918_run32_eq : (box27686_6_gram918_run0.bind (run row27686Orientation.signs 2 0x607263b9)) = box27686_6_gram918_run32 := by decide +kernel

private theorem box27686_6_gram918_run : box27686_6_gram916_right.bind (run row27686Orientation.signs 34 0x607263b996b87653864063206072765363206472607242737653645184904390632082732173607240818571547176519780327075a184a17081a4714371973170318490) = box27686_6_gram918_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x607263b996b87653864063206072765363206472607242737653645184904390632082732173607240818571547176519780327075a184a17081a4714371973170318490 box27686_6_gram918_run0_eq (box27686_6_gram918_run32_eq)

private def box27686_6_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram918_run32 0 0 1 10 (52125635842167) false).map Grid.toRows)
private def box27686_6_gram918_left : Option (Grid 12) := box27686_6_gram918_leftRows.map Grid.ofRows
private theorem box27686_6_gram918_left_eq : splitChild? row27686Orientation.signs box27686_6_gram918_run32 0 0 1 10 (52125635842167) false = box27686_6_gram918_left := by decide +kernel

private def box27686_6_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram918_run32 0 0 1 10 (52125635842167) true).map Grid.toRows)
private def box27686_6_gram918_right : Option (Grid 12) := box27686_6_gram918_rightRows.map Grid.ofRows
private theorem box27686_6_gram918_right_eq : splitChild? row27686Orientation.signs box27686_6_gram918_run32 0 0 1 10 (52125635842167) true = box27686_6_gram918_right := by decide +kernel

private def box27686_6_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram918_left.bind (run row27686Orientation.signs 32 0x80b990b8b062b2a1ba81ba71a271b18060a996b8b098b197a685a983607285a1b781a381a081a9719831973180318640b193a983918381737653645387a175a184a154a1a471))).map Grid.toRows)
private def box27686_6_gram919_run0 : Option (Grid 12) := box27686_6_gram919_run0Rows.map Grid.ofRows
private theorem box27686_6_gram919_run0_eq : (box27686_6_gram918_left.bind (run row27686Orientation.signs 32 0x80b990b8b062b2a1ba81ba71a271b18060a996b8b098b197a685a983607285a1b781a381a081a9719831973180318640b193a983918381737653645387a175a184a154a1a471)) = box27686_6_gram919_run0 := by decide +kernel

private def box27686_6_gram919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram919_run0.bind (run row27686Orientation.signs 3 0x80b990b8b062))).map Grid.toRows)
private def box27686_6_gram919_run32 : Option (Grid 12) := box27686_6_gram919_run32Rows.map Grid.ofRows
private theorem box27686_6_gram919_run32_eq : (box27686_6_gram919_run0.bind (run row27686Orientation.signs 3 0x80b990b8b062)) = box27686_6_gram919_run32 := by decide +kernel

private theorem box27686_6_gram919_run : box27686_6_gram918_left.bind (run row27686Orientation.signs 35 0x80b990b8b062b2a1ba81ba71a271b18060a996b8b098b197a685a983607285a1b781a381a081a9719831973180318640b193a983918381737653645387a175a184a154a1a471) = box27686_6_gram919_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x80b990b8b062b2a1ba81ba71a271b18060a996b8b098b197a685a983607285a1b781a381a081a9719831973180318640b193a983918381737653645387a175a184a154a1a471 box27686_6_gram919_run0_eq (box27686_6_gram919_run32_eq)

def box27686_6_gram919 : Tree 12 := .close 35 0x80b990b8b062b2a1ba81ba71a271b18060a996b8b098b197a685a983607285a1b781a381a081a9719831973180318640b193a983918381737653645387a175a184a154a1a471
private theorem box27686_6_gram919_checked : box27686_6_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram918_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram919_run (by decide +kernel)

private def box27686_6_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram918_right.bind (run row27686Orientation.signs 32 0x3287218782b6b28182712180b29782b6b194b781b480b297b194b062b781b480864060a996b8b297b1946072b062b7817651b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651645192a0a6909780b480864060a996b8b297b19764a561a5a685a983b1836072b06285a184a1b781a08176518031a690864060a996b8b398b297b197a38761a5a6856072b78170814081a97192a0a690864060a996b8b19764a5a983b183918381737653607287a185a184a1b781a08164519831973190318031a69097808640632096b8b398b197a38761a5a685a983918381737653607287a185a184a1b781a08170814081a971547153716451983197319031803197808640b197a38761a5a685a983918381737653645387a185a175a184a154a1a471a371a271))).map Grid.toRows)
private def box27686_6_gram920_run0 : Option (Grid 12) := box27686_6_gram920_run0Rows.map Grid.ofRows
private theorem box27686_6_gram920_run0_eq : (box27686_6_gram918_right.bind (run row27686Orientation.signs 32 0x3287218782b6b28182712180b29782b6b194b781b480b297b194b062b781b480864060a996b8b297b1946072b062b7817651b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651645192a0a6909780b480864060a996b8b297b19764a561a5a685a983b1836072b06285a184a1b781a08176518031a690864060a996b8b398b297b197a38761a5a6856072b78170814081a97192a0a690864060a996b8b19764a5a983b183918381737653607287a185a184a1b781a08164519831973190318031a69097808640632096b8b398b197a38761a5a685a983918381737653607287a185a184a1b781a08170814081a971547153716451983197319031803197808640b197a38761a5a685a983918381737653645387a185a175a184a154a1a471a371a271)) = box27686_6_gram920_run0 := by decide +kernel

private def box27686_6_gram920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram920_run0.bind (run row27686Orientation.signs 32 0x3287218782b6b28182712180b29782b6b194b781b480b297b194b062b781b480864060a996b8b297b1946072b062b7817651b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651645192a0a6909780b480864060a996b8b297b19764a561a5a685a983b1836072b06285a184a1b781a08176518031a690864060a996b8b398b297b197a38761a5a6856072b78170814081a97192a0a690864060a996b8b19764a5a983b183918381737653607287a185a184a1b781a08164519831973190318031a69097808640632096b8b398b197a38761a5a685a983918381737653607287a185a1))).map Grid.toRows)
private def box27686_6_gram920_run32 : Option (Grid 12) := box27686_6_gram920_run32Rows.map Grid.ofRows
private theorem box27686_6_gram920_run32_eq : (box27686_6_gram920_run0.bind (run row27686Orientation.signs 32 0x3287218782b6b28182712180b29782b6b194b781b480b297b194b062b781b480864060a996b8b297b1946072b062b7817651b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651645192a0a6909780b480864060a996b8b297b19764a561a5a685a983b1836072b06285a184a1b781a08176518031a690864060a996b8b398b297b197a38761a5a6856072b78170814081a97192a0a690864060a996b8b19764a5a983b183918381737653607287a185a184a1b781a08164519831973190318031a69097808640632096b8b398b197a38761a5a685a983918381737653607287a185a1)) = box27686_6_gram920_run32 := by decide +kernel

private def box27686_6_gram920_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram920_run32.bind (run row27686Orientation.signs 32 0x3287218782b6b28182712180b29782b6b194b781b480b297b194b062b781b480864060a996b8b297b1946072b062b7817651b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651645192a0a6909780b480864060a996b8b297b19764a561a5a685a983b1836072b06285a184a1b781a08176518031a690864060a996b8b398b297b197a38761a5a6856072b78170814081a97192a0a690864060a996b8b19764a5a983))).map Grid.toRows)
private def box27686_6_gram920_run64 : Option (Grid 12) := box27686_6_gram920_run64Rows.map Grid.ofRows
private theorem box27686_6_gram920_run64_eq : (box27686_6_gram920_run32.bind (run row27686Orientation.signs 32 0x3287218782b6b28182712180b29782b6b194b781b480b297b194b062b781b480864060a996b8b297b1946072b062b7817651b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651645192a0a6909780b480864060a996b8b297b19764a561a5a685a983b1836072b06285a184a1b781a08176518031a690864060a996b8b398b297b197a38761a5a6856072b78170814081a97192a0a690864060a996b8b19764a5a983)) = box27686_6_gram920_run64 := by decide +kernel

private def box27686_6_gram920_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram920_run64.bind (run row27686Orientation.signs 32 0x3287218782b6b28182712180b29782b6b194b781b480b297b194b062b781b480864060a996b8b297b1946072b062b7817651b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651645192a0a6909780b480864060a996b8b297b19764a561a5a685a983))).map Grid.toRows)
private def box27686_6_gram920_run96 : Option (Grid 12) := box27686_6_gram920_run96Rows.map Grid.ofRows
private theorem box27686_6_gram920_run96_eq : (box27686_6_gram920_run64.bind (run row27686Orientation.signs 32 0x3287218782b6b28182712180b29782b6b194b781b480b297b194b062b781b480864060a996b8b297b1946072b062b7817651b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651645192a0a6909780b480864060a996b8b297b19764a561a5a685a983)) = box27686_6_gram920_run96 := by decide +kernel

private def box27686_6_gram920_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram920_run96.bind (run row27686Orientation.signs 32 0x3287218782b6b28182712180b29782b6b194b781b480b297b194b062b781b480864060a996b8b297b1946072b062b7817651b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b297))).map Grid.toRows)
private def box27686_6_gram920_run128 : Option (Grid 12) := box27686_6_gram920_run128Rows.map Grid.ofRows
private theorem box27686_6_gram920_run128_eq : (box27686_6_gram920_run96.bind (run row27686Orientation.signs 32 0x3287218782b6b28182712180b29782b6b194b781b480b297b194b062b781b480864060a996b8b297b1946072b062b7817651b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b297)) = box27686_6_gram920_run128 := by decide +kernel

private def box27686_6_gram920_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram920_run128.bind (run row27686Orientation.signs 10 0x3287218782b6b28182712180b29782b6b194b781))).map Grid.toRows)
private def box27686_6_gram920_run160 : Option (Grid 12) := box27686_6_gram920_run160Rows.map Grid.ofRows
private theorem box27686_6_gram920_run160_eq : (box27686_6_gram920_run128.bind (run row27686Orientation.signs 10 0x3287218782b6b28182712180b29782b6b194b781)) = box27686_6_gram920_run160 := by decide +kernel

private theorem box27686_6_gram920_run : box27686_6_gram918_right.bind (run row27686Orientation.signs 170 0x3287218782b6b28182712180b29782b6b194b781b480b297b194b062b781b480864060a996b8b297b1946072b062b7817651b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651645192a0a6909780b480864060a996b8b297b19764a561a5a685a983b1836072b06285a184a1b781a08176518031a690864060a996b8b398b297b197a38761a5a6856072b78170814081a97192a0a690864060a996b8b19764a5a983b183918381737653607287a185a184a1b781a08164519831973190318031a69097808640632096b8b398b197a38761a5a685a983918381737653607287a185a184a1b781a08170814081a971547153716451983197319031803197808640b197a38761a5a685a983918381737653645387a185a175a184a154a1a471a371a271) = box27686_6_gram920_run160 :=
  run_from_eq row27686Orientation.signs 32 138 0x3287218782b6b28182712180b29782b6b194b781b480b297b194b062b781b480864060a996b8b297b1946072b062b7817651b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651645192a0a6909780b480864060a996b8b297b19764a561a5a685a983b1836072b06285a184a1b781a08176518031a690864060a996b8b398b297b197a38761a5a6856072b78170814081a97192a0a690864060a996b8b19764a5a983b183918381737653607287a185a184a1b781a08164519831973190318031a69097808640632096b8b398b197a38761a5a685a983918381737653607287a185a184a1b781a08170814081a971547153716451983197319031803197808640b197a38761a5a685a983918381737653645387a185a175a184a154a1a471a371a271 box27686_6_gram920_run0_eq (run_from_eq row27686Orientation.signs 32 106 0x3287218782b6b28182712180b29782b6b194b781b480b297b194b062b781b480864060a996b8b297b1946072b062b7817651b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651645192a0a6909780b480864060a996b8b297b19764a561a5a685a983b1836072b06285a184a1b781a08176518031a690864060a996b8b398b297b197a38761a5a6856072b78170814081a97192a0a690864060a996b8b19764a5a983b183918381737653607287a185a184a1b781a08164519831973190318031a69097808640632096b8b398b197a38761a5a685a983918381737653607287a185a1 box27686_6_gram920_run32_eq (run_from_eq row27686Orientation.signs 32 74 0x3287218782b6b28182712180b29782b6b194b781b480b297b194b062b781b480864060a996b8b297b1946072b062b7817651b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651645192a0a6909780b480864060a996b8b297b19764a561a5a685a983b1836072b06285a184a1b781a08176518031a690864060a996b8b398b297b197a38761a5a6856072b78170814081a97192a0a690864060a996b8b19764a5a983 box27686_6_gram920_run64_eq (run_from_eq row27686Orientation.signs 32 42 0x3287218782b6b28182712180b29782b6b194b781b480b297b194b062b781b480864060a996b8b297b1946072b062b7817651b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651645192a0a6909780b480864060a996b8b297b19764a561a5a685a983 box27686_6_gram920_run96_eq (run_from_eq row27686Orientation.signs 32 10 0x3287218782b6b28182712180b29782b6b194b781b480b297b194b062b781b480864060a996b8b297b1946072b062b7817651b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b297 box27686_6_gram920_run128_eq (box27686_6_gram920_run160_eq)))))

private def box27686_6_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram920_run160 0 0 3 7 (119177476730190) false).map Grid.toRows)
private def box27686_6_gram920_left : Option (Grid 12) := box27686_6_gram920_leftRows.map Grid.ofRows
private theorem box27686_6_gram920_left_eq : splitChild? row27686Orientation.signs box27686_6_gram920_run160 0 0 3 7 (119177476730190) false = box27686_6_gram920_left := by decide +kernel

private def box27686_6_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram920_run160 0 0 3 7 (119177476730190) true).map Grid.toRows)
private def box27686_6_gram920_right : Option (Grid 12) := box27686_6_gram920_rightRows.map Grid.ofRows
private theorem box27686_6_gram920_right_eq : splitChild? row27686Orientation.signs box27686_6_gram920_run160 0 0 3 7 (119177476730190) true = box27686_6_gram920_right := by decide +kernel

private def box27686_6_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram920_left.bind (run row27686Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27686_6_gram921_run0 : Option (Grid 12) := box27686_6_gram921_run0Rows.map Grid.ofRows
private theorem box27686_6_gram921_run0_eq : (box27686_6_gram920_left.bind (run row27686Orientation.signs 1 0x3210)) = box27686_6_gram921_run0 := by decide +kernel

private theorem box27686_6_gram921_run : box27686_6_gram920_left.bind (run row27686Orientation.signs 1 0x3210) = box27686_6_gram921_run0 :=
  box27686_6_gram921_run0_eq

def box27686_6_gram921 : Tree 12 := .close 1 0x3210
private theorem box27686_6_gram921_checked : box27686_6_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram920_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram921_run (by decide +kernel)

private def box27686_6_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram920_right.bind (run row27686Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27686_6_gram922_run0 : Option (Grid 12) := box27686_6_gram922_run0Rows.map Grid.ofRows
private theorem box27686_6_gram922_run0_eq : (box27686_6_gram920_right.bind (run row27686Orientation.signs 1 0x3210)) = box27686_6_gram922_run0 := by decide +kernel

private theorem box27686_6_gram922_run : box27686_6_gram920_right.bind (run row27686Orientation.signs 1 0x3210) = box27686_6_gram922_run0 :=
  box27686_6_gram922_run0_eq

def box27686_6_gram922 : Tree 12 := .close 1 0x3210
private theorem box27686_6_gram922_checked : box27686_6_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram920_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram922_run (by decide +kernel)

def box27686_6_gram920 : Tree 12 := .split 170 0x3287218782b6b28182712180b29782b6b194b781b480b297b194b062b781b480864060a996b8b297b1946072b062b7817651b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651a690b480864060a996b8b29761a5b1946072b062b7817651645192a0a6909780b480864060a996b8b297b19764a561a5a685a983b1836072b06285a184a1b781a08176518031a690864060a996b8b398b297b197a38761a5a6856072b78170814081a97192a0a690864060a996b8b19764a5a983b183918381737653607287a185a184a1b781a08164519831973190318031a69097808640632096b8b398b197a38761a5a685a983918381737653607287a185a184a1b781a08170814081a971547153716451983197319031803197808640b197a38761a5a685a983918381737653645387a185a175a184a154a1a471a371a271 3 7 (119177476730190) box27686_6_gram921 box27686_6_gram922
private theorem box27686_6_gram920_checked : box27686_6_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram918_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram920_run box27686_6_gram920_left_eq box27686_6_gram920_right_eq box27686_6_gram921_checked box27686_6_gram922_checked

def box27686_6_gram918 : Tree 12 := .split 34 0x607263b996b87653864063206072765363206472607242737653645184904390632082732173607240818571547176519780327075a184a17081a4714371973170318490 1 10 (52125635842167) box27686_6_gram919 box27686_6_gram920
private theorem box27686_6_gram918_checked : box27686_6_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram916_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram918_run box27686_6_gram918_left_eq box27686_6_gram918_right_eq box27686_6_gram919_checked box27686_6_gram920_checked

def box27686_6_gram916 : Tree 12 := .split 26 0x90318031b180b398b098b083817387a198318031b3a8a387b783918384739273817387a19871978091808173a073807397317031 1 7 (-30642848541849) box27686_6_gram917 box27686_6_gram918
private theorem box27686_6_gram916_checked : box27686_6_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram915_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram916_run box27686_6_gram916_left_eq box27686_6_gram916_right_eq box27686_6_gram917_checked box27686_6_gram918_checked

private def box27686_6_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram915_right.bind (run row27686Orientation.signs 1 0x7183))).map Grid.toRows)
private def box27686_6_gram923_run0 : Option (Grid 12) := box27686_6_gram923_run0Rows.map Grid.ofRows
private theorem box27686_6_gram923_run0_eq : (box27686_6_gram915_right.bind (run row27686Orientation.signs 1 0x7183)) = box27686_6_gram923_run0 := by decide +kernel

private theorem box27686_6_gram923_run : box27686_6_gram915_right.bind (run row27686Orientation.signs 1 0x7183) = box27686_6_gram923_run0 :=
  box27686_6_gram923_run0_eq

def box27686_6_gram923 : Tree 12 := .close 1 0x7183
private theorem box27686_6_gram923_checked : box27686_6_gram923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram915_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram923_run (by decide +kernel)

def box27686_6_gram915 : Tree 12 := .split 1 0xa387 3 7 (129885973360662) box27686_6_gram916 box27686_6_gram923
private theorem box27686_6_gram915_checked : box27686_6_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram913_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram915_run box27686_6_gram915_left_eq box27686_6_gram915_right_eq box27686_6_gram916_checked box27686_6_gram923_checked

def box27686_6_gram913 : Tree 12 := .split 12 0x7183817387a173817183817387a17183817387a1718387a1 1 10 (40359845613659) box27686_6_gram914 box27686_6_gram915
theorem box27686_6_gram913_checked : box27686_6_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram912_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram913_run box27686_6_gram913_left_eq box27686_6_gram913_right_eq box27686_6_gram914_checked box27686_6_gram915_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
