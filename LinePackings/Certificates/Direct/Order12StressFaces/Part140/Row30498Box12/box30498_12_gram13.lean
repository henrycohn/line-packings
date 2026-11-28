module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

/-! # Gram checks for row 30498 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram5_right.bind (run row30498Orientation.signs 7 0x70a2a07265a070a676a250a2a072))).map Grid.toRows)
private def box30498_12_gram13_run0 : Option (Grid 12) := box30498_12_gram13_run0Rows.map Grid.ofRows
private theorem box30498_12_gram13_run0_eq : (box30498_12_gram5_right.bind (run row30498Orientation.signs 7 0x70a2a07265a070a676a250a2a072)) = box30498_12_gram13_run0 := by decide +kernel

private theorem box30498_12_gram13_run : box30498_12_gram5_right.bind (run row30498Orientation.signs 7 0x70a2a07265a070a676a250a2a072) = box30498_12_gram13_run0 :=
  box30498_12_gram13_run0_eq

private def box30498_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram13_run0 0 0 5 10 (44341538886162) false).map Grid.toRows)
private def box30498_12_gram13_left : Option (Grid 12) := box30498_12_gram13_leftRows.map Grid.ofRows
private theorem box30498_12_gram13_left_eq : splitChild? row30498Orientation.signs box30498_12_gram13_run0 0 0 5 10 (44341538886162) false = box30498_12_gram13_left := by decide +kernel

private def box30498_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram13_run0 0 0 5 10 (44341538886162) true).map Grid.toRows)
private def box30498_12_gram13_right : Option (Grid 12) := box30498_12_gram13_rightRows.map Grid.ofRows
private theorem box30498_12_gram13_right_eq : splitChild? row30498Orientation.signs box30498_12_gram13_run0 0 0 5 10 (44341538886162) true = box30498_12_gram13_right := by decide +kernel

private def box30498_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram13_left.bind (run row30498Orientation.signs 15 0x74a5547174a5547174a5547174a55471712075626152215050a865a250a2))).map Grid.toRows)
private def box30498_12_gram14_run0 : Option (Grid 12) := box30498_12_gram14_run0Rows.map Grid.ofRows
private theorem box30498_12_gram14_run0_eq : (box30498_12_gram13_left.bind (run row30498Orientation.signs 15 0x74a5547174a5547174a5547174a55471712075626152215050a865a250a2)) = box30498_12_gram14_run0 := by decide +kernel

private theorem box30498_12_gram14_run : box30498_12_gram13_left.bind (run row30498Orientation.signs 15 0x74a5547174a5547174a5547174a55471712075626152215050a865a250a2) = box30498_12_gram14_run0 :=
  box30498_12_gram14_run0_eq

private def box30498_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram14_run0 0 0 2 10 (-81929460027095) false).map Grid.toRows)
private def box30498_12_gram14_left : Option (Grid 12) := box30498_12_gram14_leftRows.map Grid.ofRows
private theorem box30498_12_gram14_left_eq : splitChild? row30498Orientation.signs box30498_12_gram14_run0 0 0 2 10 (-81929460027095) false = box30498_12_gram14_left := by decide +kernel

private def box30498_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram14_run0 0 0 2 10 (-81929460027095) true).map Grid.toRows)
private def box30498_12_gram14_right : Option (Grid 12) := box30498_12_gram14_rightRows.map Grid.ofRows
private theorem box30498_12_gram14_right_eq : splitChild? row30498Orientation.signs box30498_12_gram14_run0 0 0 2 10 (-81929460027095) true = box30498_12_gram14_right := by decide +kernel

private def box30498_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram14_left.bind (run row30498Orientation.signs 32 0xb97575b4b7949574b75454a2425195b754b7b497b7a697a574a5ba75b475b794b762ba42a94254714251928095b754b7b497b7a6b2a692a696b574a542a5ba75a975b475b275b7949574a954ba62b76254714251968095b754b7b497b7a6b2a698a574a5ba75b475b275b794ba625471b76195b754b7b497b2a674a590a5ba75a975b475b275b175b7945471b76154b7b49774a5b475b175b7945471b76195b754b7b49774a5b475b175b7945471b76174a5b475b175b7945471b761712074a5b475b175b79470a2a0825471b76186a082a0712074a5b475b175807387a270a2a0825471b76182a0712087a574a5b175b765807387a270a2a0826072b7628762756261525471b76182a02150712050a887a574a582a580a5b26576a275a265a270a250a2a082a0725471))).map Grid.toRows)
private def box30498_12_gram15_run0 : Option (Grid 12) := box30498_12_gram15_run0Rows.map Grid.ofRows
private theorem box30498_12_gram15_run0_eq : (box30498_12_gram14_left.bind (run row30498Orientation.signs 32 0xb97575b4b7949574b75454a2425195b754b7b497b7a697a574a5ba75b475b794b762ba42a94254714251928095b754b7b497b7a6b2a692a696b574a542a5ba75a975b475b275b7949574a954ba62b76254714251968095b754b7b497b7a6b2a698a574a5ba75b475b275b794ba625471b76195b754b7b497b2a674a590a5ba75a975b475b275b175b7945471b76154b7b49774a5b475b175b7945471b76195b754b7b49774a5b475b175b7945471b76174a5b475b175b7945471b761712074a5b475b175b79470a2a0825471b76186a082a0712074a5b475b175807387a270a2a0825471b76182a0712087a574a5b175b765807387a270a2a0826072b7628762756261525471b76182a02150712050a887a574a582a580a5b26576a275a265a270a250a2a082a0725471)) = box30498_12_gram15_run0 := by decide +kernel

private def box30498_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram15_run0.bind (run row30498Orientation.signs 32 0xb97575b4b7949574b75454a2425195b754b7b497b7a697a574a5ba75b475b794b762ba42a94254714251928095b754b7b497b7a6b2a692a696b574a542a5ba75a975b475b275b7949574a954ba62b76254714251968095b754b7b497b7a6b2a698a574a5ba75b475b275b794ba625471b76195b754b7b497b2a674a590a5ba75a975b475b275b175b7945471b76154b7b49774a5b475b175b7945471b76195b754b7b49774a5b475b175b7945471b76174a5b475b175b7945471b761712074a5b475b175b79470a2a0825471b76186a082a0712074a5b475b175807387a270a2a0825471b76182a07120))).map Grid.toRows)
private def box30498_12_gram15_run32 : Option (Grid 12) := box30498_12_gram15_run32Rows.map Grid.ofRows
private theorem box30498_12_gram15_run32_eq : (box30498_12_gram15_run0.bind (run row30498Orientation.signs 32 0xb97575b4b7949574b75454a2425195b754b7b497b7a697a574a5ba75b475b794b762ba42a94254714251928095b754b7b497b7a6b2a692a696b574a542a5ba75a975b475b275b7949574a954ba62b76254714251968095b754b7b497b7a6b2a698a574a5ba75b475b275b794ba625471b76195b754b7b497b2a674a590a5ba75a975b475b275b175b7945471b76154b7b49774a5b475b175b7945471b76195b754b7b49774a5b475b175b7945471b76174a5b475b175b7945471b761712074a5b475b175b79470a2a0825471b76186a082a0712074a5b475b175807387a270a2a0825471b76182a07120)) = box30498_12_gram15_run32 := by decide +kernel

private def box30498_12_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram15_run32.bind (run row30498Orientation.signs 32 0xb97575b4b7949574b75454a2425195b754b7b497b7a697a574a5ba75b475b794b762ba42a94254714251928095b754b7b497b7a6b2a692a696b574a542a5ba75a975b475b275b7949574a954ba62b76254714251968095b754b7b497b7a6b2a698a574a5ba75b475b275b794ba625471b76195b754b7b497b2a674a590a5ba75a975b475b275b175b7945471b76154b7b49774a5b475b175b7945471b76195b754b7b49774a5b475b175))).map Grid.toRows)
private def box30498_12_gram15_run64 : Option (Grid 12) := box30498_12_gram15_run64Rows.map Grid.ofRows
private theorem box30498_12_gram15_run64_eq : (box30498_12_gram15_run32.bind (run row30498Orientation.signs 32 0xb97575b4b7949574b75454a2425195b754b7b497b7a697a574a5ba75b475b794b762ba42a94254714251928095b754b7b497b7a6b2a692a696b574a542a5ba75a975b475b275b7949574a954ba62b76254714251968095b754b7b497b7a6b2a698a574a5ba75b475b275b794ba625471b76195b754b7b497b2a674a590a5ba75a975b475b275b175b7945471b76154b7b49774a5b475b175b7945471b76195b754b7b49774a5b475b175)) = box30498_12_gram15_run64 := by decide +kernel

private def box30498_12_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram15_run64.bind (run row30498Orientation.signs 32 0xb97575b4b7949574b75454a2425195b754b7b497b7a697a574a5ba75b475b794b762ba42a94254714251928095b754b7b497b7a6b2a692a696b574a542a5ba75a975b475b275b7949574a954ba62b76254714251968095b754b7b497b7a6b2a698a574a5ba75b475b275))).map Grid.toRows)
private def box30498_12_gram15_run96 : Option (Grid 12) := box30498_12_gram15_run96Rows.map Grid.ofRows
private theorem box30498_12_gram15_run96_eq : (box30498_12_gram15_run64.bind (run row30498Orientation.signs 32 0xb97575b4b7949574b75454a2425195b754b7b497b7a697a574a5ba75b475b794b762ba42a94254714251928095b754b7b497b7a6b2a692a696b574a542a5ba75a975b475b275b7949574a954ba62b76254714251968095b754b7b497b7a6b2a698a574a5ba75b475b275)) = box30498_12_gram15_run96 := by decide +kernel

private def box30498_12_gram15_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram15_run96.bind (run row30498Orientation.signs 21 0xb97575b4b7949574b75454a2425195b754b7b497b7a697a574a5ba75b475b794b762ba42a94254714251))).map Grid.toRows)
private def box30498_12_gram15_run128 : Option (Grid 12) := box30498_12_gram15_run128Rows.map Grid.ofRows
private theorem box30498_12_gram15_run128_eq : (box30498_12_gram15_run96.bind (run row30498Orientation.signs 21 0xb97575b4b7949574b75454a2425195b754b7b497b7a697a574a5ba75b475b794b762ba42a94254714251)) = box30498_12_gram15_run128 := by decide +kernel

private theorem box30498_12_gram15_run : box30498_12_gram14_left.bind (run row30498Orientation.signs 149 0xb97575b4b7949574b75454a2425195b754b7b497b7a697a574a5ba75b475b794b762ba42a94254714251928095b754b7b497b7a6b2a692a696b574a542a5ba75a975b475b275b7949574a954ba62b76254714251968095b754b7b497b7a6b2a698a574a5ba75b475b275b794ba625471b76195b754b7b497b2a674a590a5ba75a975b475b275b175b7945471b76154b7b49774a5b475b175b7945471b76195b754b7b49774a5b475b175b7945471b76174a5b475b175b7945471b761712074a5b475b175b79470a2a0825471b76186a082a0712074a5b475b175807387a270a2a0825471b76182a0712087a574a5b175b765807387a270a2a0826072b7628762756261525471b76182a02150712050a887a574a582a580a5b26576a275a265a270a250a2a082a0725471) = box30498_12_gram15_run128 :=
  run_from_eq row30498Orientation.signs 32 117 0xb97575b4b7949574b75454a2425195b754b7b497b7a697a574a5ba75b475b794b762ba42a94254714251928095b754b7b497b7a6b2a692a696b574a542a5ba75a975b475b275b7949574a954ba62b76254714251968095b754b7b497b7a6b2a698a574a5ba75b475b275b794ba625471b76195b754b7b497b2a674a590a5ba75a975b475b275b175b7945471b76154b7b49774a5b475b175b7945471b76195b754b7b49774a5b475b175b7945471b76174a5b475b175b7945471b761712074a5b475b175b79470a2a0825471b76186a082a0712074a5b475b175807387a270a2a0825471b76182a0712087a574a5b175b765807387a270a2a0826072b7628762756261525471b76182a02150712050a887a574a582a580a5b26576a275a265a270a250a2a082a0725471 box30498_12_gram15_run0_eq (run_from_eq row30498Orientation.signs 32 85 0xb97575b4b7949574b75454a2425195b754b7b497b7a697a574a5ba75b475b794b762ba42a94254714251928095b754b7b497b7a6b2a692a696b574a542a5ba75a975b475b275b7949574a954ba62b76254714251968095b754b7b497b7a6b2a698a574a5ba75b475b275b794ba625471b76195b754b7b497b2a674a590a5ba75a975b475b275b175b7945471b76154b7b49774a5b475b175b7945471b76195b754b7b49774a5b475b175b7945471b76174a5b475b175b7945471b761712074a5b475b175b79470a2a0825471b76186a082a0712074a5b475b175807387a270a2a0825471b76182a07120 box30498_12_gram15_run32_eq (run_from_eq row30498Orientation.signs 32 53 0xb97575b4b7949574b75454a2425195b754b7b497b7a697a574a5ba75b475b794b762ba42a94254714251928095b754b7b497b7a6b2a692a696b574a542a5ba75a975b475b275b7949574a954ba62b76254714251968095b754b7b497b7a6b2a698a574a5ba75b475b275b794ba625471b76195b754b7b497b2a674a590a5ba75a975b475b275b175b7945471b76154b7b49774a5b475b175b7945471b76195b754b7b49774a5b475b175 box30498_12_gram15_run64_eq (run_from_eq row30498Orientation.signs 32 21 0xb97575b4b7949574b75454a2425195b754b7b497b7a697a574a5ba75b475b794b762ba42a94254714251928095b754b7b497b7a6b2a692a696b574a542a5ba75a975b475b275b7949574a954ba62b76254714251968095b754b7b497b7a6b2a698a574a5ba75b475b275 box30498_12_gram15_run96_eq (box30498_12_gram15_run128_eq))))

def box30498_12_gram15 : Tree 12 := .close 149 0xb97575b4b7949574b75454a2425195b754b7b497b7a697a574a5ba75b475b794b762ba42a94254714251928095b754b7b497b7a6b2a692a696b574a542a5ba75a975b475b275b7949574a954ba62b76254714251968095b754b7b497b7a6b2a698a574a5ba75b475b275b794ba625471b76195b754b7b497b2a674a590a5ba75a975b475b275b175b7945471b76154b7b49774a5b475b175b7945471b76195b754b7b49774a5b475b175b7945471b76174a5b475b175b7945471b761712074a5b475b175b79470a2a0825471b76186a082a0712074a5b475b175807387a270a2a0825471b76182a0712087a574a5b175b765807387a270a2a0826072b7628762756261525471b76182a02150712050a887a574a582a580a5b26576a275a265a270a250a2a082a0725471
private theorem box30498_12_gram15_checked : box30498_12_gram15.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram15_run (by decide +kernel)

private def box30498_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram14_right.bind (run row30498Orientation.signs 22 0x81736152547121507120318687a270a250a2a082876275626152816063a7b7a687a582a576a265a2a382a072))).map Grid.toRows)
private def box30498_12_gram16_run0 : Option (Grid 12) := box30498_12_gram16_run0Rows.map Grid.ofRows
private theorem box30498_12_gram16_run0_eq : (box30498_12_gram14_right.bind (run row30498Orientation.signs 22 0x81736152547121507120318687a270a250a2a082876275626152816063a7b7a687a582a576a265a2a382a072)) = box30498_12_gram16_run0 := by decide +kernel

private theorem box30498_12_gram16_run : box30498_12_gram14_right.bind (run row30498Orientation.signs 22 0x81736152547121507120318687a270a250a2a082876275626152816063a7b7a687a582a576a265a2a382a072) = box30498_12_gram16_run0 :=
  box30498_12_gram16_run0_eq

private def box30498_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram16_run0 0 0 5 10 (35464850185310) false).map Grid.toRows)
private def box30498_12_gram16_left : Option (Grid 12) := box30498_12_gram16_leftRows.map Grid.ofRows
private theorem box30498_12_gram16_left_eq : splitChild? row30498Orientation.signs box30498_12_gram16_run0 0 0 5 10 (35464850185310) false = box30498_12_gram16_left := by decide +kernel

private def box30498_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram16_run0 0 0 5 10 (35464850185310) true).map Grid.toRows)
private def box30498_12_gram16_right : Option (Grid 12) := box30498_12_gram16_rightRows.map Grid.ofRows
private theorem box30498_12_gram16_right_eq : splitChild? row30498Orientation.signs box30498_12_gram16_run0 0 0 5 10 (35464850185310) true = box30498_12_gram16_right := by decide +kernel

private def box30498_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram16_left.bind (run row30498Orientation.signs 4 0x10a881a5a185a152))).map Grid.toRows)
private def box30498_12_gram17_run0 : Option (Grid 12) := box30498_12_gram17_run0Rows.map Grid.ofRows
private theorem box30498_12_gram17_run0_eq : (box30498_12_gram16_left.bind (run row30498Orientation.signs 4 0x10a881a5a185a152)) = box30498_12_gram17_run0 := by decide +kernel

private theorem box30498_12_gram17_run : box30498_12_gram16_left.bind (run row30498Orientation.signs 4 0x10a881a5a185a152) = box30498_12_gram17_run0 :=
  box30498_12_gram17_run0_eq

def box30498_12_gram17 : Tree 12 := .close 4 0x10a881a5a185a152
private theorem box30498_12_gram17_checked : box30498_12_gram17.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram17_run (by decide +kernel)

private def box30498_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram16_right.bind (run row30498Orientation.signs 32 0x9120921091b7b7a697a692a690a6719696b521b521a5ba75a975b275b1759175b1a491a4b7949574a954a154714354a2ba42b7614251968043b995b754b7b497908696b598a574a5ba75a975b475b175b7949574615254a1b761b36131a895b774a521a5a185b475b175b79481738073615254a16371b761712031a887a574a521a5a185b475b175b765817386a270a2a382a0827562615254a1b761712087a574a582a581a521a5a185b175b765b26565a2a152b761))).map Grid.toRows)
private def box30498_12_gram18_run0 : Option (Grid 12) := box30498_12_gram18_run0Rows.map Grid.ofRows
private theorem box30498_12_gram18_run0_eq : (box30498_12_gram16_right.bind (run row30498Orientation.signs 32 0x9120921091b7b7a697a692a690a6719696b521b521a5ba75a975b275b1759175b1a491a4b7949574a954a154714354a2ba42b7614251968043b995b754b7b497908696b598a574a5ba75a975b475b175b7949574615254a1b761b36131a895b774a521a5a185b475b175b79481738073615254a16371b761712031a887a574a521a5a185b475b175b765817386a270a2a382a0827562615254a1b761712087a574a582a581a521a5a185b175b765b26565a2a152b761)) = box30498_12_gram18_run0 := by decide +kernel

private def box30498_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram18_run0.bind (run row30498Orientation.signs 32 0x9120921091b7b7a697a692a690a6719696b521b521a5ba75a975b275b1759175b1a491a4b7949574a954a154714354a2ba42b7614251968043b995b754b7b497908696b598a574a5ba75a975b475b175b7949574615254a1b761b36131a895b774a521a5a185b475b175b79481738073615254a16371))).map Grid.toRows)
private def box30498_12_gram18_run32 : Option (Grid 12) := box30498_12_gram18_run32Rows.map Grid.ofRows
private theorem box30498_12_gram18_run32_eq : (box30498_12_gram18_run0.bind (run row30498Orientation.signs 32 0x9120921091b7b7a697a692a690a6719696b521b521a5ba75a975b275b1759175b1a491a4b7949574a954a154714354a2ba42b7614251968043b995b754b7b497908696b598a574a5ba75a975b475b175b7949574615254a1b761b36131a895b774a521a5a185b475b175b79481738073615254a16371)) = box30498_12_gram18_run32 := by decide +kernel

private def box30498_12_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram18_run32.bind (run row30498Orientation.signs 27 0x9120921091b7b7a697a692a690a6719696b521b521a5ba75a975b275b1759175b1a491a4b7949574a954a154714354a2ba42b7614251))).map Grid.toRows)
private def box30498_12_gram18_run64 : Option (Grid 12) := box30498_12_gram18_run64Rows.map Grid.ofRows
private theorem box30498_12_gram18_run64_eq : (box30498_12_gram18_run32.bind (run row30498Orientation.signs 27 0x9120921091b7b7a697a692a690a6719696b521b521a5ba75a975b275b1759175b1a491a4b7949574a954a154714354a2ba42b7614251)) = box30498_12_gram18_run64 := by decide +kernel

private theorem box30498_12_gram18_run : box30498_12_gram16_right.bind (run row30498Orientation.signs 91 0x9120921091b7b7a697a692a690a6719696b521b521a5ba75a975b275b1759175b1a491a4b7949574a954a154714354a2ba42b7614251968043b995b754b7b497908696b598a574a5ba75a975b475b175b7949574615254a1b761b36131a895b774a521a5a185b475b175b79481738073615254a16371b761712031a887a574a521a5a185b475b175b765817386a270a2a382a0827562615254a1b761712087a574a582a581a521a5a185b175b765b26565a2a152b761) = box30498_12_gram18_run64 :=
  run_from_eq row30498Orientation.signs 32 59 0x9120921091b7b7a697a692a690a6719696b521b521a5ba75a975b275b1759175b1a491a4b7949574a954a154714354a2ba42b7614251968043b995b754b7b497908696b598a574a5ba75a975b475b175b7949574615254a1b761b36131a895b774a521a5a185b475b175b79481738073615254a16371b761712031a887a574a521a5a185b475b175b765817386a270a2a382a0827562615254a1b761712087a574a582a581a521a5a185b175b765b26565a2a152b761 box30498_12_gram18_run0_eq (run_from_eq row30498Orientation.signs 32 27 0x9120921091b7b7a697a692a690a6719696b521b521a5ba75a975b275b1759175b1a491a4b7949574a954a154714354a2ba42b7614251968043b995b754b7b497908696b598a574a5ba75a975b475b175b7949574615254a1b761b36131a895b774a521a5a185b475b175b79481738073615254a16371 box30498_12_gram18_run32_eq (box30498_12_gram18_run64_eq))

def box30498_12_gram18 : Tree 12 := .close 91 0x9120921091b7b7a697a692a690a6719696b521b521a5ba75a975b275b1759175b1a491a4b7949574a954a154714354a2ba42b7614251968043b995b754b7b497908696b598a574a5ba75a975b475b175b7949574615254a1b761b36131a895b774a521a5a185b475b175b79481738073615254a16371b761712031a887a574a521a5a185b475b175b765817386a270a2a382a0827562615254a1b761712087a574a582a581a521a5a185b175b765b26565a2a152b761
private theorem box30498_12_gram18_checked : box30498_12_gram18.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram18_run (by decide +kernel)

def box30498_12_gram16 : Tree 12 := .split 22 0x81736152547121507120318687a270a250a2a082876275626152816063a7b7a687a582a576a265a2a382a072 5 10 (35464850185310) box30498_12_gram17 box30498_12_gram18
private theorem box30498_12_gram16_checked : box30498_12_gram16.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram16_run box30498_12_gram16_left_eq box30498_12_gram16_right_eq box30498_12_gram17_checked box30498_12_gram18_checked

def box30498_12_gram14 : Tree 12 := .split 15 0x74a5547174a5547174a5547174a55471712075626152215050a865a250a2 2 10 (-81929460027095) box30498_12_gram15 box30498_12_gram16
private theorem box30498_12_gram14_checked : box30498_12_gram14.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram14_run box30498_12_gram14_left_eq box30498_12_gram14_right_eq box30498_12_gram15_checked box30498_12_gram16_checked

private def box30498_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram13_right.bind (run row30498Orientation.signs 4 0xb7628762b2a582a5))).map Grid.toRows)
private def box30498_12_gram19_run0 : Option (Grid 12) := box30498_12_gram19_run0Rows.map Grid.ofRows
private theorem box30498_12_gram19_run0_eq : (box30498_12_gram13_right.bind (run row30498Orientation.signs 4 0xb7628762b2a582a5)) = box30498_12_gram19_run0 := by decide +kernel

private theorem box30498_12_gram19_run : box30498_12_gram13_right.bind (run row30498Orientation.signs 4 0xb7628762b2a582a5) = box30498_12_gram19_run0 :=
  box30498_12_gram19_run0_eq

private def box30498_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram19_run0 0 0 2 10 (-81929460027095) false).map Grid.toRows)
private def box30498_12_gram19_left : Option (Grid 12) := box30498_12_gram19_leftRows.map Grid.ofRows
private theorem box30498_12_gram19_left_eq : splitChild? row30498Orientation.signs box30498_12_gram19_run0 0 0 2 10 (-81929460027095) false = box30498_12_gram19_left := by decide +kernel

private def box30498_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram19_run0 0 0 2 10 (-81929460027095) true).map Grid.toRows)
private def box30498_12_gram19_right : Option (Grid 12) := box30498_12_gram19_rightRows.map Grid.ofRows
private theorem box30498_12_gram19_right_eq : splitChild? row30498Orientation.signs box30498_12_gram19_run0 0 0 2 10 (-81929460027095) true = box30498_12_gram19_right := by decide +kernel

private def box30498_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram19_left.bind (run row30498Orientation.signs 32 0xb475547174a5316063a7a3825471b76132a074a5b1755471b761712074a5a3826152547121507120b76570a250a2a082608260727562215082a587a276a265a2a072))).map Grid.toRows)
private def box30498_12_gram20_run0 : Option (Grid 12) := box30498_12_gram20_run0Rows.map Grid.ofRows
private theorem box30498_12_gram20_run0_eq : (box30498_12_gram19_left.bind (run row30498Orientation.signs 32 0xb475547174a5316063a7a3825471b76132a074a5b1755471b761712074a5a3826152547121507120b76570a250a2a082608260727562215082a587a276a265a2a072)) = box30498_12_gram20_run0 := by decide +kernel

private def box30498_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram20_run0.bind (run row30498Orientation.signs 1 0xb475))).map Grid.toRows)
private def box30498_12_gram20_run32 : Option (Grid 12) := box30498_12_gram20_run32Rows.map Grid.ofRows
private theorem box30498_12_gram20_run32_eq : (box30498_12_gram20_run0.bind (run row30498Orientation.signs 1 0xb475)) = box30498_12_gram20_run32 := by decide +kernel

private theorem box30498_12_gram20_run : box30498_12_gram19_left.bind (run row30498Orientation.signs 33 0xb475547174a5316063a7a3825471b76132a074a5b1755471b761712074a5a3826152547121507120b76570a250a2a082608260727562215082a587a276a265a2a072) = box30498_12_gram20_run32 :=
  run_from_eq row30498Orientation.signs 32 1 0xb475547174a5316063a7a3825471b76132a074a5b1755471b761712074a5a3826152547121507120b76570a250a2a082608260727562215082a587a276a265a2a072 box30498_12_gram20_run0_eq (box30498_12_gram20_run32_eq)

private def box30498_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram20_run32 0 0 5 10 (53218227587014) false).map Grid.toRows)
private def box30498_12_gram20_left : Option (Grid 12) := box30498_12_gram20_leftRows.map Grid.ofRows
private theorem box30498_12_gram20_left_eq : splitChild? row30498Orientation.signs box30498_12_gram20_run32 0 0 5 10 (53218227587014) false = box30498_12_gram20_left := by decide +kernel

private def box30498_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram20_run32 0 0 5 10 (53218227587014) true).map Grid.toRows)
private def box30498_12_gram20_right : Option (Grid 12) := box30498_12_gram20_rightRows.map Grid.ofRows
private theorem box30498_12_gram20_right_eq : splitChild? row30498Orientation.signs box30498_12_gram20_run32 0 0 5 10 (53218227587014) true = box30498_12_gram20_right := by decide +kernel

private def box30498_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram20_left.bind (run row30498Orientation.signs 32 0x524154b7b497429797a692a696b574a521a5b795a97595749274a954a154967254714251928095b754b7b49792a690a696b598a574a571a521a5b795a185b7949574a954987381738073547195b7549774a571a5a185a9759675b475b765b79481737562547195b787a574a5b76565a2))).map Grid.toRows)
private def box30498_12_gram21_run0 : Option (Grid 12) := box30498_12_gram21_run0Rows.map Grid.ofRows
private theorem box30498_12_gram21_run0_eq : (box30498_12_gram20_left.bind (run row30498Orientation.signs 32 0x524154b7b497429797a692a696b574a521a5b795a97595749274a954a154967254714251928095b754b7b49792a690a696b598a574a571a521a5b795a185b7949574a954987381738073547195b7549774a571a5a185a9759675b475b765b79481737562547195b787a574a5b76565a2)) = box30498_12_gram21_run0 := by decide +kernel

private def box30498_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram21_run0.bind (run row30498Orientation.signs 24 0x524154b7b497429797a692a696b574a521a5b795a97595749274a954a154967254714251928095b754b7b49792a690a6))).map Grid.toRows)
private def box30498_12_gram21_run32 : Option (Grid 12) := box30498_12_gram21_run32Rows.map Grid.ofRows
private theorem box30498_12_gram21_run32_eq : (box30498_12_gram21_run0.bind (run row30498Orientation.signs 24 0x524154b7b497429797a692a696b574a521a5b795a97595749274a954a154967254714251928095b754b7b49792a690a6)) = box30498_12_gram21_run32 := by decide +kernel

private theorem box30498_12_gram21_run : box30498_12_gram20_left.bind (run row30498Orientation.signs 56 0x524154b7b497429797a692a696b574a521a5b795a97595749274a954a154967254714251928095b754b7b49792a690a696b598a574a571a521a5b795a185b7949574a954987381738073547195b7549774a571a5a185a9759675b475b765b79481737562547195b787a574a5b76565a2) = box30498_12_gram21_run32 :=
  run_from_eq row30498Orientation.signs 32 24 0x524154b7b497429797a692a696b574a521a5b795a97595749274a954a154967254714251928095b754b7b49792a690a696b598a574a571a521a5b795a185b7949574a954987381738073547195b7549774a571a5a185a9759675b475b765b79481737562547195b787a574a5b76565a2 box30498_12_gram21_run0_eq (box30498_12_gram21_run32_eq)

def box30498_12_gram21 : Tree 12 := .close 56 0x524154b7b497429797a692a696b574a521a5b795a97595749274a954a154967254714251928095b754b7b49792a690a696b598a574a571a521a5b795a185b7949574a954987381738073547195b7549774a571a5a185a9759675b475b765b79481737562547195b787a574a5b76565a2
private theorem box30498_12_gram21_checked : box30498_12_gram21.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram21_run (by decide +kernel)

private def box30498_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram20_right.bind (run row30498Orientation.signs 32 0x21b5b295b194957492749174915454717451425195b754b792a7b497b7a6b2a692a696b597a574a5ba75b47571b4b7949574b7625471ba60b0a995b754b7b49774a5b2a590a5ba75a9759675b47571b4b794a954b0a25471b0a995b754b7b49774a5b475b175917571b4b794a9545471b497549774a5b475b1759075b7945471712095b7549774a521a5a185ba75a975b475b765b794817370a2a0827562547195b787a574a582a5b765b26565a2))).map Grid.toRows)
private def box30498_12_gram22_run0 : Option (Grid 12) := box30498_12_gram22_run0Rows.map Grid.ofRows
private theorem box30498_12_gram22_run0_eq : (box30498_12_gram20_right.bind (run row30498Orientation.signs 32 0x21b5b295b194957492749174915454717451425195b754b792a7b497b7a6b2a692a696b597a574a5ba75b47571b4b7949574b7625471ba60b0a995b754b7b49774a5b2a590a5ba75a9759675b47571b4b794a954b0a25471b0a995b754b7b49774a5b475b175917571b4b794a9545471b497549774a5b475b1759075b7945471712095b7549774a521a5a185ba75a975b475b765b794817370a2a0827562547195b787a574a582a5b765b26565a2)) = box30498_12_gram22_run0 := by decide +kernel

private def box30498_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram22_run0.bind (run row30498Orientation.signs 32 0x21b5b295b194957492749174915454717451425195b754b792a7b497b7a6b2a692a696b597a574a5ba75b47571b4b7949574b7625471ba60b0a995b754b7b49774a5b2a590a5ba75a9759675b47571b4b794a954b0a25471b0a995b754b7b49774a5b475b175917571b4b794a954))).map Grid.toRows)
private def box30498_12_gram22_run32 : Option (Grid 12) := box30498_12_gram22_run32Rows.map Grid.ofRows
private theorem box30498_12_gram22_run32_eq : (box30498_12_gram22_run0.bind (run row30498Orientation.signs 32 0x21b5b295b194957492749174915454717451425195b754b792a7b497b7a6b2a692a696b597a574a5ba75b47571b4b7949574b7625471ba60b0a995b754b7b49774a5b2a590a5ba75a9759675b47571b4b794a954b0a25471b0a995b754b7b49774a5b475b175917571b4b794a954)) = box30498_12_gram22_run32 := by decide +kernel

private def box30498_12_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram22_run32.bind (run row30498Orientation.signs 23 0x21b5b295b194957492749174915454717451425195b754b792a7b497b7a6b2a692a696b597a574a5ba75b47571b4))).map Grid.toRows)
private def box30498_12_gram22_run64 : Option (Grid 12) := box30498_12_gram22_run64Rows.map Grid.ofRows
private theorem box30498_12_gram22_run64_eq : (box30498_12_gram22_run32.bind (run row30498Orientation.signs 23 0x21b5b295b194957492749174915454717451425195b754b792a7b497b7a6b2a692a696b597a574a5ba75b47571b4)) = box30498_12_gram22_run64 := by decide +kernel

private theorem box30498_12_gram22_run : box30498_12_gram20_right.bind (run row30498Orientation.signs 87 0x21b5b295b194957492749174915454717451425195b754b792a7b497b7a6b2a692a696b597a574a5ba75b47571b4b7949574b7625471ba60b0a995b754b7b49774a5b2a590a5ba75a9759675b47571b4b794a954b0a25471b0a995b754b7b49774a5b475b175917571b4b794a9545471b497549774a5b475b1759075b7945471712095b7549774a521a5a185ba75a975b475b765b794817370a2a0827562547195b787a574a582a5b765b26565a2) = box30498_12_gram22_run64 :=
  run_from_eq row30498Orientation.signs 32 55 0x21b5b295b194957492749174915454717451425195b754b792a7b497b7a6b2a692a696b597a574a5ba75b47571b4b7949574b7625471ba60b0a995b754b7b49774a5b2a590a5ba75a9759675b47571b4b794a954b0a25471b0a995b754b7b49774a5b475b175917571b4b794a9545471b497549774a5b475b1759075b7945471712095b7549774a521a5a185ba75a975b475b765b794817370a2a0827562547195b787a574a582a5b765b26565a2 box30498_12_gram22_run0_eq (run_from_eq row30498Orientation.signs 32 23 0x21b5b295b194957492749174915454717451425195b754b792a7b497b7a6b2a692a696b597a574a5ba75b47571b4b7949574b7625471ba60b0a995b754b7b49774a5b2a590a5ba75a9759675b47571b4b794a954b0a25471b0a995b754b7b49774a5b475b175917571b4b794a954 box30498_12_gram22_run32_eq (box30498_12_gram22_run64_eq))

def box30498_12_gram22 : Tree 12 := .close 87 0x21b5b295b194957492749174915454717451425195b754b792a7b497b7a6b2a692a696b597a574a5ba75b47571b4b7949574b7625471ba60b0a995b754b7b49774a5b2a590a5ba75a9759675b47571b4b794a954b0a25471b0a995b754b7b49774a5b475b175917571b4b794a9545471b497549774a5b475b1759075b7945471712095b7549774a521a5a185ba75a975b475b765b794817370a2a0827562547195b787a574a582a5b765b26565a2
private theorem box30498_12_gram22_checked : box30498_12_gram22.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram22_run (by decide +kernel)

def box30498_12_gram20 : Tree 12 := .split 33 0xb475547174a5316063a7a3825471b76132a074a5b1755471b761712074a5a3826152547121507120b76570a250a2a082608260727562215082a587a276a265a2a072 5 10 (53218227587014) box30498_12_gram21 box30498_12_gram22
private theorem box30498_12_gram20_checked : box30498_12_gram20.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram20_run box30498_12_gram20_left_eq box30498_12_gram20_right_eq box30498_12_gram21_checked box30498_12_gram22_checked

private def box30498_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram19_right.bind (run row30498Orientation.signs 3 0x215087a276a2))).map Grid.toRows)
private def box30498_12_gram23_run0 : Option (Grid 12) := box30498_12_gram23_run0Rows.map Grid.ofRows
private theorem box30498_12_gram23_run0_eq : (box30498_12_gram19_right.bind (run row30498Orientation.signs 3 0x215087a276a2)) = box30498_12_gram23_run0 := by decide +kernel

private theorem box30498_12_gram23_run : box30498_12_gram19_right.bind (run row30498Orientation.signs 3 0x215087a276a2) = box30498_12_gram23_run0 :=
  box30498_12_gram23_run0_eq

private def box30498_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram23_run0 0 0 5 10 (53218227587014) false).map Grid.toRows)
private def box30498_12_gram23_left : Option (Grid 12) := box30498_12_gram23_leftRows.map Grid.ofRows
private theorem box30498_12_gram23_left_eq : splitChild? row30498Orientation.signs box30498_12_gram23_run0 0 0 5 10 (53218227587014) false = box30498_12_gram23_left := by decide +kernel

private def box30498_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram23_run0 0 0 5 10 (53218227587014) true).map Grid.toRows)
private def box30498_12_gram23_right : Option (Grid 12) := box30498_12_gram23_rightRows.map Grid.ofRows
private theorem box30498_12_gram23_right_eq : splitChild? row30498Orientation.signs box30498_12_gram23_run0 0 0 5 10 (53218227587014) true = box30498_12_gram23_right := by decide +kernel

private def box30498_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram23_left.bind (run row30498Orientation.signs 32 0x549774a5a97591a495b7a975b791547195b791a4b79174a5a975917591a4547195b7a975b76195b771a5a185b17581736152b7613180712087a521a5a185b7658173807370a2a082756261523180712087a582a581a565a2a152))).map Grid.toRows)
private def box30498_12_gram24_run0 : Option (Grid 12) := box30498_12_gram24_run0Rows.map Grid.ofRows
private theorem box30498_12_gram24_run0_eq : (box30498_12_gram23_left.bind (run row30498Orientation.signs 32 0x549774a5a97591a495b7a975b791547195b791a4b79174a5a975917591a4547195b7a975b76195b771a5a185b17581736152b7613180712087a521a5a185b7658173807370a2a082756261523180712087a582a581a565a2a152)) = box30498_12_gram24_run0 := by decide +kernel

private def box30498_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram24_run0.bind (run row30498Orientation.signs 13 0x549774a5a97591a495b7a975b791547195b791a4b79174a5a975))).map Grid.toRows)
private def box30498_12_gram24_run32 : Option (Grid 12) := box30498_12_gram24_run32Rows.map Grid.ofRows
private theorem box30498_12_gram24_run32_eq : (box30498_12_gram24_run0.bind (run row30498Orientation.signs 13 0x549774a5a97591a495b7a975b791547195b791a4b79174a5a975)) = box30498_12_gram24_run32 := by decide +kernel

private theorem box30498_12_gram24_run : box30498_12_gram23_left.bind (run row30498Orientation.signs 45 0x549774a5a97591a495b7a975b791547195b791a4b79174a5a975917591a4547195b7a975b76195b771a5a185b17581736152b7613180712087a521a5a185b7658173807370a2a082756261523180712087a582a581a565a2a152) = box30498_12_gram24_run32 :=
  run_from_eq row30498Orientation.signs 32 13 0x549774a5a97591a495b7a975b791547195b791a4b79174a5a975917591a4547195b7a975b76195b771a5a185b17581736152b7613180712087a521a5a185b7658173807370a2a082756261523180712087a582a581a565a2a152 box30498_12_gram24_run0_eq (box30498_12_gram24_run32_eq)

private def box30498_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram24_run32 0 0 2 10 (-76395330172831) false).map Grid.toRows)
private def box30498_12_gram24_left : Option (Grid 12) := box30498_12_gram24_leftRows.map Grid.ofRows
private theorem box30498_12_gram24_left_eq : splitChild? row30498Orientation.signs box30498_12_gram24_run32 0 0 2 10 (-76395330172831) false = box30498_12_gram24_left := by decide +kernel

private def box30498_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram24_run32 0 0 2 10 (-76395330172831) true).map Grid.toRows)
private def box30498_12_gram24_right : Option (Grid 12) := box30498_12_gram24_rightRows.map Grid.ofRows
private theorem box30498_12_gram24_right_eq : splitChild? row30498Orientation.signs box30498_12_gram24_run32 0 0 2 10 (-76395330172831) true = box30498_12_gram24_right := by decide +kernel

private def box30498_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram24_left.bind (run row30498Orientation.signs 15 0x754171b954b7b49774a5b475b175b76591a476a275a265a2a152b7915471))).map Grid.toRows)
private def box30498_12_gram25_run0 : Option (Grid 12) := box30498_12_gram25_run0Rows.map Grid.ofRows
private theorem box30498_12_gram25_run0_eq : (box30498_12_gram24_left.bind (run row30498Orientation.signs 15 0x754171b954b7b49774a5b475b175b76591a476a275a265a2a152b7915471)) = box30498_12_gram25_run0 := by decide +kernel

private theorem box30498_12_gram25_run : box30498_12_gram24_left.bind (run row30498Orientation.signs 15 0x754171b954b7b49774a5b475b175b76591a476a275a265a2a152b7915471) = box30498_12_gram25_run0 :=
  box30498_12_gram25_run0_eq

def box30498_12_gram25 : Tree 12 := .close 15 0x754171b954b7b49774a5b475b175b76591a476a275a265a2a152b7915471
private theorem box30498_12_gram25_checked : box30498_12_gram25.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram25_run (by decide +kernel)

private def box30498_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram24_right.bind (run row30498Orientation.signs 13 0x754171b954b7b49774a5b175b76591a475a265a2a152b7915471))).map Grid.toRows)
private def box30498_12_gram26_run0 : Option (Grid 12) := box30498_12_gram26_run0Rows.map Grid.ofRows
private theorem box30498_12_gram26_run0_eq : (box30498_12_gram24_right.bind (run row30498Orientation.signs 13 0x754171b954b7b49774a5b175b76591a475a265a2a152b7915471)) = box30498_12_gram26_run0 := by decide +kernel

private theorem box30498_12_gram26_run : box30498_12_gram24_right.bind (run row30498Orientation.signs 13 0x754171b954b7b49774a5b175b76591a475a265a2a152b7915471) = box30498_12_gram26_run0 :=
  box30498_12_gram26_run0_eq

def box30498_12_gram26 : Tree 12 := .close 13 0x754171b954b7b49774a5b175b76591a475a265a2a152b7915471
private theorem box30498_12_gram26_checked : box30498_12_gram26.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram26_run (by decide +kernel)

def box30498_12_gram24 : Tree 12 := .split 45 0x549774a5a97591a495b7a975b791547195b791a4b79174a5a975917591a4547195b7a975b76195b771a5a185b17581736152b7613180712087a521a5a185b7658173807370a2a082756261523180712087a582a581a565a2a152 2 10 (-76395330172831) box30498_12_gram25 box30498_12_gram26
private theorem box30498_12_gram24_checked : box30498_12_gram24.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram24_run box30498_12_gram24_left_eq box30498_12_gram24_right_eq box30498_12_gram25_checked box30498_12_gram26_checked

private def box30498_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram23_right.bind (run row30498Orientation.signs 19 0x615295b774a55471b761712063a7a38787a521a5b765a15470a2a0827562615282a565a2a152))).map Grid.toRows)
private def box30498_12_gram27_run0 : Option (Grid 12) := box30498_12_gram27_run0Rows.map Grid.ofRows
private theorem box30498_12_gram27_run0_eq : (box30498_12_gram23_right.bind (run row30498Orientation.signs 19 0x615295b774a55471b761712063a7a38787a521a5b765a15470a2a0827562615282a565a2a152)) = box30498_12_gram27_run0 := by decide +kernel

private theorem box30498_12_gram27_run : box30498_12_gram23_right.bind (run row30498Orientation.signs 19 0x615295b774a55471b761712063a7a38787a521a5b765a15470a2a0827562615282a565a2a152) = box30498_12_gram27_run0 :=
  box30498_12_gram27_run0_eq

private def box30498_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram27_run0 0 0 2 10 (-76395330172831) false).map Grid.toRows)
private def box30498_12_gram27_left : Option (Grid 12) := box30498_12_gram27_leftRows.map Grid.ofRows
private theorem box30498_12_gram27_left_eq : splitChild? row30498Orientation.signs box30498_12_gram27_run0 0 0 2 10 (-76395330172831) false = box30498_12_gram27_left := by decide +kernel

private def box30498_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram27_run0 0 0 2 10 (-76395330172831) true).map Grid.toRows)
private def box30498_12_gram27_right : Option (Grid 12) := box30498_12_gram27_rightRows.map Grid.ofRows
private theorem box30498_12_gram27_right_eq : splitChild? row30498Orientation.signs box30498_12_gram27_run0 0 0 2 10 (-76395330172831) true = box30498_12_gram27_right := by decide +kernel

private def box30498_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram27_left.bind (run row30498Orientation.signs 32 0x719591b471b491a49574b79195b7b49797a574a5a975b475b175917571b491a4a954b76275625471b761712095b754b7b49774a521a5a185a975b475b175b765b265817376a275a265a270a2a082a15254713160))).map Grid.toRows)
private def box30498_12_gram28_run0 : Option (Grid 12) := box30498_12_gram28_run0Rows.map Grid.ofRows
private theorem box30498_12_gram28_run0_eq : (box30498_12_gram27_left.bind (run row30498Orientation.signs 32 0x719591b471b491a49574b79195b7b49797a574a5a975b475b175917571b491a4a954b76275625471b761712095b754b7b49774a521a5a185a975b475b175b765b265817376a275a265a270a2a082a15254713160)) = box30498_12_gram28_run0 := by decide +kernel

private def box30498_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram28_run0.bind (run row30498Orientation.signs 10 0x719591b471b491a49574b79195b7b49797a574a5))).map Grid.toRows)
private def box30498_12_gram28_run32 : Option (Grid 12) := box30498_12_gram28_run32Rows.map Grid.ofRows
private theorem box30498_12_gram28_run32_eq : (box30498_12_gram28_run0.bind (run row30498Orientation.signs 10 0x719591b471b491a49574b79195b7b49797a574a5)) = box30498_12_gram28_run32 := by decide +kernel

private theorem box30498_12_gram28_run : box30498_12_gram27_left.bind (run row30498Orientation.signs 42 0x719591b471b491a49574b79195b7b49797a574a5a975b475b175917571b491a4a954b76275625471b761712095b754b7b49774a521a5a185a975b475b175b765b265817376a275a265a270a2a082a15254713160) = box30498_12_gram28_run32 :=
  run_from_eq row30498Orientation.signs 32 10 0x719591b471b491a49574b79195b7b49797a574a5a975b475b175917571b491a4a954b76275625471b761712095b754b7b49774a521a5a185a975b475b175b765b265817376a275a265a270a2a082a15254713160 box30498_12_gram28_run0_eq (box30498_12_gram28_run32_eq)

def box30498_12_gram28 : Tree 12 := .close 42 0x719591b471b491a49574b79195b7b49797a574a5a975b475b175917571b491a4a954b76275625471b761712095b754b7b49774a521a5a185a975b475b175b765b265817376a275a265a270a2a082a15254713160
private theorem box30498_12_gram28_checked : box30498_12_gram28.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram28_run (by decide +kernel)

private def box30498_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram27_right.bind (run row30498Orientation.signs 30 0x719591a4a19495747154547195b754b7b49774a5a975917571b4b76275625471b761712095b754b7b49774a5b175b765b26576a265a270a2a1525471))).map Grid.toRows)
private def box30498_12_gram29_run0 : Option (Grid 12) := box30498_12_gram29_run0Rows.map Grid.ofRows
private theorem box30498_12_gram29_run0_eq : (box30498_12_gram27_right.bind (run row30498Orientation.signs 30 0x719591a4a19495747154547195b754b7b49774a5a975917571b4b76275625471b761712095b754b7b49774a5b175b765b26576a265a270a2a1525471)) = box30498_12_gram29_run0 := by decide +kernel

private theorem box30498_12_gram29_run : box30498_12_gram27_right.bind (run row30498Orientation.signs 30 0x719591a4a19495747154547195b754b7b49774a5a975917571b4b76275625471b761712095b754b7b49774a5b175b765b26576a265a270a2a1525471) = box30498_12_gram29_run0 :=
  box30498_12_gram29_run0_eq

def box30498_12_gram29 : Tree 12 := .close 30 0x719591a4a19495747154547195b754b7b49774a5a975917571b4b76275625471b761712095b754b7b49774a5b175b765b26576a265a270a2a1525471
private theorem box30498_12_gram29_checked : box30498_12_gram29.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram29_run (by decide +kernel)

def box30498_12_gram27 : Tree 12 := .split 19 0x615295b774a55471b761712063a7a38787a521a5b765a15470a2a0827562615282a565a2a152 2 10 (-76395330172831) box30498_12_gram28 box30498_12_gram29
private theorem box30498_12_gram27_checked : box30498_12_gram27.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram27_run box30498_12_gram27_left_eq box30498_12_gram27_right_eq box30498_12_gram28_checked box30498_12_gram29_checked

def box30498_12_gram23 : Tree 12 := .split 3 0x215087a276a2 5 10 (53218227587014) box30498_12_gram24 box30498_12_gram27
private theorem box30498_12_gram23_checked : box30498_12_gram23.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram23_run box30498_12_gram23_left_eq box30498_12_gram23_right_eq box30498_12_gram24_checked box30498_12_gram27_checked

def box30498_12_gram19 : Tree 12 := .split 4 0xb7628762b2a582a5 2 10 (-81929460027095) box30498_12_gram20 box30498_12_gram23
private theorem box30498_12_gram19_checked : box30498_12_gram19.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram19_run box30498_12_gram19_left_eq box30498_12_gram19_right_eq box30498_12_gram20_checked box30498_12_gram23_checked

def box30498_12_gram13 : Tree 12 := .split 7 0x70a2a07265a070a676a250a2a072 5 10 (44341538886162) box30498_12_gram14 box30498_12_gram19
theorem box30498_12_gram13_checked : box30498_12_gram13.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram13_run box30498_12_gram13_left_eq box30498_12_gram13_right_eq box30498_12_gram14_checked box30498_12_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
