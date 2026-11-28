module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box12.Bounds

/-! # Gram checks for row 26376 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram4_left.bind (run row26376Orientation.signs 8 0xb061a6b8b1a5a395a9b186b1ba81ba51))).map Grid.toRows)
private def box26376_12_gram5_run0 : Option (Grid 12) := box26376_12_gram5_run0Rows.map Grid.ofRows
private theorem box26376_12_gram5_run0_eq : (box26376_12_gram4_left.bind (run row26376Orientation.signs 8 0xb061a6b8b1a5a395a9b186b1ba81ba51)) = box26376_12_gram5_run0 := by decide +kernel

private theorem box26376_12_gram5_run : box26376_12_gram4_left.bind (run row26376Orientation.signs 8 0xb061a6b8b1a5a395a9b186b1ba81ba51) = box26376_12_gram5_run0 :=
  box26376_12_gram5_run0_eq

private def box26376_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram5_run0 0 0 3 11 (-63957817985625) false).map Grid.toRows)
private def box26376_12_gram5_left : Option (Grid 12) := box26376_12_gram5_leftRows.map Grid.ofRows
private theorem box26376_12_gram5_left_eq : splitChild? row26376Orientation.signs box26376_12_gram5_run0 0 0 3 11 (-63957817985625) false = box26376_12_gram5_left := by decide +kernel

private def box26376_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram5_run0 0 0 3 11 (-63957817985625) true).map Grid.toRows)
private def box26376_12_gram5_right : Option (Grid 12) := box26376_12_gram5_rightRows.map Grid.ofRows
private theorem box26376_12_gram5_right_eq : splitChild? row26376Orientation.signs box26376_12_gram5_run0 0 0 3 11 (-63957817985625) true = box26376_12_gram5_right := by decide +kernel

private def box26376_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram5_left.bind (run row26376Orientation.signs 6 0xb3a8a9b3ba51a1b5ba83a3b8))).map Grid.toRows)
private def box26376_12_gram6_run0 : Option (Grid 12) := box26376_12_gram6_run0Rows.map Grid.ofRows
private theorem box26376_12_gram6_run0_eq : (box26376_12_gram5_left.bind (run row26376Orientation.signs 6 0xb3a8a9b3ba51a1b5ba83a3b8)) = box26376_12_gram6_run0 := by decide +kernel

private theorem box26376_12_gram6_run : box26376_12_gram5_left.bind (run row26376Orientation.signs 6 0xb3a8a9b3ba51a1b5ba83a3b8) = box26376_12_gram6_run0 :=
  box26376_12_gram6_run0_eq

private def box26376_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram6_run0 0 0 1 11 (67524895947090) false).map Grid.toRows)
private def box26376_12_gram6_left : Option (Grid 12) := box26376_12_gram6_leftRows.map Grid.ofRows
private theorem box26376_12_gram6_left_eq : splitChild? row26376Orientation.signs box26376_12_gram6_run0 0 0 1 11 (67524895947090) false = box26376_12_gram6_left := by decide +kernel

private def box26376_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram6_run0 0 0 1 11 (67524895947090) true).map Grid.toRows)
private def box26376_12_gram6_right : Option (Grid 12) := box26376_12_gram6_rightRows.map Grid.ofRows
private theorem box26376_12_gram6_right_eq : splitChild? row26376Orientation.signs box26376_12_gram6_run0 0 0 1 11 (67524895947090) true = box26376_12_gram6_right := by decide +kernel

private def box26376_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram6_left.bind (run row26376Orientation.signs 5 0xb3a9a3b8b3a8ba81ba51))).map Grid.toRows)
private def box26376_12_gram7_run0 : Option (Grid 12) := box26376_12_gram7_run0Rows.map Grid.ofRows
private theorem box26376_12_gram7_run0_eq : (box26376_12_gram6_left.bind (run row26376Orientation.signs 5 0xb3a9a3b8b3a8ba81ba51)) = box26376_12_gram7_run0 := by decide +kernel

private theorem box26376_12_gram7_run : box26376_12_gram6_left.bind (run row26376Orientation.signs 5 0xb3a9a3b8b3a8ba81ba51) = box26376_12_gram7_run0 :=
  box26376_12_gram7_run0_eq

def box26376_12_gram7 : Tree 12 := .close 5 0xb3a9a3b8b3a8ba81ba51
private theorem box26376_12_gram7_checked : box26376_12_gram7.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box26376_12_gram7_run (by decide +kernel)

private def box26376_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram6_right.bind (run row26376Orientation.signs 26 0xb3a9a3b8ba93ba83a953a3b8b3a893a5a39553b1ba51a3b8b3a8a1b5b9a5a395ba83a95353b1ba51a3b8b3a8a1b5a39553b1ba51))).map Grid.toRows)
private def box26376_12_gram8_run0 : Option (Grid 12) := box26376_12_gram8_run0Rows.map Grid.ofRows
private theorem box26376_12_gram8_run0_eq : (box26376_12_gram6_right.bind (run row26376Orientation.signs 26 0xb3a9a3b8ba93ba83a953a3b8b3a893a5a39553b1ba51a3b8b3a8a1b5b9a5a395ba83a95353b1ba51a3b8b3a8a1b5a39553b1ba51)) = box26376_12_gram8_run0 := by decide +kernel

private theorem box26376_12_gram8_run : box26376_12_gram6_right.bind (run row26376Orientation.signs 26 0xb3a9a3b8ba93ba83a953a3b8b3a893a5a39553b1ba51a3b8b3a8a1b5b9a5a395ba83a95353b1ba51a3b8b3a8a1b5a39553b1ba51) = box26376_12_gram8_run0 :=
  box26376_12_gram8_run0_eq

def box26376_12_gram8 : Tree 12 := .close 26 0xb3a9a3b8ba93ba83a953a3b8b3a893a5a39553b1ba51a3b8b3a8a1b5b9a5a395ba83a95353b1ba51a3b8b3a8a1b5a39553b1ba51
private theorem box26376_12_gram8_checked : box26376_12_gram8.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box26376_12_gram8_run (by decide +kernel)

def box26376_12_gram6 : Tree 12 := .split 6 0xb3a8a9b3ba51a1b5ba83a3b8 1 11 (67524895947090) box26376_12_gram7 box26376_12_gram8
private theorem box26376_12_gram6_checked : box26376_12_gram6.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box26376_12_gram6_run box26376_12_gram6_left_eq box26376_12_gram6_right_eq box26376_12_gram7_checked box26376_12_gram8_checked

private def box26376_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram5_right.bind (run row26376Orientation.signs 2 0x91b32160))).map Grid.toRows)
private def box26376_12_gram9_run0 : Option (Grid 12) := box26376_12_gram9_run0Rows.map Grid.ofRows
private theorem box26376_12_gram9_run0_eq : (box26376_12_gram5_right.bind (run row26376Orientation.signs 2 0x91b32160)) = box26376_12_gram9_run0 := by decide +kernel

private theorem box26376_12_gram9_run : box26376_12_gram5_right.bind (run row26376Orientation.signs 2 0x91b32160) = box26376_12_gram9_run0 :=
  box26376_12_gram9_run0_eq

private def box26376_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram9_run0 0 0 1 11 (64690965516874) false).map Grid.toRows)
private def box26376_12_gram9_left : Option (Grid 12) := box26376_12_gram9_leftRows.map Grid.ofRows
private theorem box26376_12_gram9_left_eq : splitChild? row26376Orientation.signs box26376_12_gram9_run0 0 0 1 11 (64690965516874) false = box26376_12_gram9_left := by decide +kernel

private def box26376_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram9_run0 0 0 1 11 (64690965516874) true).map Grid.toRows)
private def box26376_12_gram9_right : Option (Grid 12) := box26376_12_gram9_rightRows.map Grid.ofRows
private theorem box26376_12_gram9_right_eq : splitChild? row26376Orientation.signs box26376_12_gram9_run0 0 0 1 11 (64690965516874) true = box26376_12_gram9_right := by decide +kernel

private def box26376_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram9_left.bind (run row26376Orientation.signs 8 0xba31a3b8b1a5b39493b1ba81ba51b431))).map Grid.toRows)
private def box26376_12_gram10_run0 : Option (Grid 12) := box26376_12_gram10_run0Rows.map Grid.ofRows
private theorem box26376_12_gram10_run0_eq : (box26376_12_gram9_left.bind (run row26376Orientation.signs 8 0xba31a3b8b1a5b39493b1ba81ba51b431)) = box26376_12_gram10_run0 := by decide +kernel

private theorem box26376_12_gram10_run : box26376_12_gram9_left.bind (run row26376Orientation.signs 8 0xba31a3b8b1a5b39493b1ba81ba51b431) = box26376_12_gram10_run0 :=
  box26376_12_gram10_run0_eq

def box26376_12_gram10 : Tree 12 := .close 8 0xba31a3b8b1a5b39493b1ba81ba51b431
private theorem box26376_12_gram10_checked : box26376_12_gram10.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box26376_12_gram10_run (by decide +kernel)

private def box26376_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram9_right.bind (run row26376Orientation.signs 9 0x3210b21092a7a1b5a0b563b4a9b1b431b031))).map Grid.toRows)
private def box26376_12_gram11_run0 : Option (Grid 12) := box26376_12_gram11_run0Rows.map Grid.ofRows
private theorem box26376_12_gram11_run0_eq : (box26376_12_gram9_right.bind (run row26376Orientation.signs 9 0x3210b21092a7a1b5a0b563b4a9b1b431b031)) = box26376_12_gram11_run0 := by decide +kernel

private theorem box26376_12_gram11_run : box26376_12_gram9_right.bind (run row26376Orientation.signs 9 0x3210b21092a7a1b5a0b563b4a9b1b431b031) = box26376_12_gram11_run0 :=
  box26376_12_gram11_run0_eq

private def box26376_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram11_run0 0 0 3 11 (-45272989735042) false).map Grid.toRows)
private def box26376_12_gram11_left : Option (Grid 12) := box26376_12_gram11_leftRows.map Grid.ofRows
private theorem box26376_12_gram11_left_eq : splitChild? row26376Orientation.signs box26376_12_gram11_run0 0 0 3 11 (-45272989735042) false = box26376_12_gram11_left := by decide +kernel

private def box26376_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram11_run0 0 0 3 11 (-45272989735042) true).map Grid.toRows)
private def box26376_12_gram11_right : Option (Grid 12) := box26376_12_gram11_rightRows.map Grid.ofRows
private theorem box26376_12_gram11_right_eq : splitChild? row26376Orientation.signs box26376_12_gram11_run0 0 0 3 11 (-45272989735042) true = box26376_12_gram11_right := by decide +kernel

private def box26376_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram11_left.bind (run row26376Orientation.signs 32 0xa3b890a7a097a1b56194609496b37062a6b163b176a1ba81a65187a0718071a56194609496b381437062a6b163b176a1a6519341904187a071b975a9b9a591a571a5a3956194609496b384b37062a6b163b1a0b176a1a951a65193419041b49071b975a9b798a1b5b9a598a591a571a56194609498b396b3b093a483a6b185b163b1ba81a081ba51a9519341904175a9a1b5b9a591a5619496b38143a9b163b1a0b1ba81ba51a1b5b9a5619496b384b38143a9b163b1ba81b490619496b384b3b0938143804363b1b490b9a5619496b384b3b493b093a9b193419041b9a591a5ba51a95185baa1b598b1ba819840b9a581438043a9b1ba81904163b490b498b385b384b391b381b3b49353b1b431))).map Grid.toRows)
private def box26376_12_gram12_run0 : Option (Grid 12) := box26376_12_gram12_run0Rows.map Grid.ofRows
private theorem box26376_12_gram12_run0_eq : (box26376_12_gram11_left.bind (run row26376Orientation.signs 32 0xa3b890a7a097a1b56194609496b37062a6b163b176a1ba81a65187a0718071a56194609496b381437062a6b163b176a1a6519341904187a071b975a9b9a591a571a5a3956194609496b384b37062a6b163b1a0b176a1a951a65193419041b49071b975a9b798a1b5b9a598a591a571a56194609498b396b3b093a483a6b185b163b1ba81a081ba51a9519341904175a9a1b5b9a591a5619496b38143a9b163b1a0b1ba81ba51a1b5b9a5619496b384b38143a9b163b1ba81b490619496b384b3b0938143804363b1b490b9a5619496b384b3b493b093a9b193419041b9a591a5ba51a95185baa1b598b1ba819840b9a581438043a9b1ba81904163b490b498b385b384b391b381b3b49353b1b431)) = box26376_12_gram12_run0 := by decide +kernel

private def box26376_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram12_run0.bind (run row26376Orientation.signs 32 0xa3b890a7a097a1b56194609496b37062a6b163b176a1ba81a65187a0718071a56194609496b381437062a6b163b176a1a6519341904187a071b975a9b9a591a571a5a3956194609496b384b37062a6b163b1a0b176a1a951a65193419041b49071b975a9b798a1b5b9a598a591a571a56194609498b396b3b093a483a6b185b163b1ba81a081ba51a9519341904175a9a1b5b9a591a5619496b38143a9b163b1a0b1ba81ba51a1b5b9a5619496b384b38143a9b163b1ba81b490619496b384b3b0938143804363b1b490b9a56194))).map Grid.toRows)
private def box26376_12_gram12_run32 : Option (Grid 12) := box26376_12_gram12_run32Rows.map Grid.ofRows
private theorem box26376_12_gram12_run32_eq : (box26376_12_gram12_run0.bind (run row26376Orientation.signs 32 0xa3b890a7a097a1b56194609496b37062a6b163b176a1ba81a65187a0718071a56194609496b381437062a6b163b176a1a6519341904187a071b975a9b9a591a571a5a3956194609496b384b37062a6b163b1a0b176a1a951a65193419041b49071b975a9b798a1b5b9a598a591a571a56194609498b396b3b093a483a6b185b163b1ba81a081ba51a9519341904175a9a1b5b9a591a5619496b38143a9b163b1a0b1ba81ba51a1b5b9a5619496b384b38143a9b163b1ba81b490619496b384b3b0938143804363b1b490b9a56194)) = box26376_12_gram12_run32 := by decide +kernel

private def box26376_12_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram12_run32.bind (run row26376Orientation.signs 32 0xa3b890a7a097a1b56194609496b37062a6b163b176a1ba81a65187a0718071a56194609496b381437062a6b163b176a1a6519341904187a071b975a9b9a591a571a5a3956194609496b384b37062a6b163b1a0b176a1a951a65193419041b49071b975a9b798a1b5b9a598a591a571a56194609498b396b3b093a483a6b185b163b1ba81a081ba51a95193419041))).map Grid.toRows)
private def box26376_12_gram12_run64 : Option (Grid 12) := box26376_12_gram12_run64Rows.map Grid.ofRows
private theorem box26376_12_gram12_run64_eq : (box26376_12_gram12_run32.bind (run row26376Orientation.signs 32 0xa3b890a7a097a1b56194609496b37062a6b163b176a1ba81a65187a0718071a56194609496b381437062a6b163b176a1a6519341904187a071b975a9b9a591a571a5a3956194609496b384b37062a6b163b1a0b176a1a951a65193419041b49071b975a9b798a1b5b9a598a591a571a56194609498b396b3b093a483a6b185b163b1ba81a081ba51a95193419041)) = box26376_12_gram12_run64 := by decide +kernel

private def box26376_12_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram12_run64.bind (run row26376Orientation.signs 32 0xa3b890a7a097a1b56194609496b37062a6b163b176a1ba81a65187a0718071a56194609496b381437062a6b163b176a1a6519341904187a071b975a9b9a591a571a5a3956194609496b384b37062))).map Grid.toRows)
private def box26376_12_gram12_run96 : Option (Grid 12) := box26376_12_gram12_run96Rows.map Grid.ofRows
private theorem box26376_12_gram12_run96_eq : (box26376_12_gram12_run64.bind (run row26376Orientation.signs 32 0xa3b890a7a097a1b56194609496b37062a6b163b176a1ba81a65187a0718071a56194609496b381437062a6b163b176a1a6519341904187a071b975a9b9a591a571a5a3956194609496b384b37062)) = box26376_12_gram12_run96 := by decide +kernel

private def box26376_12_gram12_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram12_run96.bind (run row26376Orientation.signs 7 0xa3b890a7a097a1b56194609496b3))).map Grid.toRows)
private def box26376_12_gram12_run128 : Option (Grid 12) := box26376_12_gram12_run128Rows.map Grid.ofRows
private theorem box26376_12_gram12_run128_eq : (box26376_12_gram12_run96.bind (run row26376Orientation.signs 7 0xa3b890a7a097a1b56194609496b3)) = box26376_12_gram12_run128 := by decide +kernel

private theorem box26376_12_gram12_run : box26376_12_gram11_left.bind (run row26376Orientation.signs 135 0xa3b890a7a097a1b56194609496b37062a6b163b176a1ba81a65187a0718071a56194609496b381437062a6b163b176a1a6519341904187a071b975a9b9a591a571a5a3956194609496b384b37062a6b163b1a0b176a1a951a65193419041b49071b975a9b798a1b5b9a598a591a571a56194609498b396b3b093a483a6b185b163b1ba81a081ba51a9519341904175a9a1b5b9a591a5619496b38143a9b163b1a0b1ba81ba51a1b5b9a5619496b384b38143a9b163b1ba81b490619496b384b3b0938143804363b1b490b9a5619496b384b3b493b093a9b193419041b9a591a5ba51a95185baa1b598b1ba819840b9a581438043a9b1ba81904163b490b498b385b384b391b381b3b49353b1b431) = box26376_12_gram12_run128 :=
  run_from_eq row26376Orientation.signs 32 103 0xa3b890a7a097a1b56194609496b37062a6b163b176a1ba81a65187a0718071a56194609496b381437062a6b163b176a1a6519341904187a071b975a9b9a591a571a5a3956194609496b384b37062a6b163b1a0b176a1a951a65193419041b49071b975a9b798a1b5b9a598a591a571a56194609498b396b3b093a483a6b185b163b1ba81a081ba51a9519341904175a9a1b5b9a591a5619496b38143a9b163b1a0b1ba81ba51a1b5b9a5619496b384b38143a9b163b1ba81b490619496b384b3b0938143804363b1b490b9a5619496b384b3b493b093a9b193419041b9a591a5ba51a95185baa1b598b1ba819840b9a581438043a9b1ba81904163b490b498b385b384b391b381b3b49353b1b431 box26376_12_gram12_run0_eq (run_from_eq row26376Orientation.signs 32 71 0xa3b890a7a097a1b56194609496b37062a6b163b176a1ba81a65187a0718071a56194609496b381437062a6b163b176a1a6519341904187a071b975a9b9a591a571a5a3956194609496b384b37062a6b163b1a0b176a1a951a65193419041b49071b975a9b798a1b5b9a598a591a571a56194609498b396b3b093a483a6b185b163b1ba81a081ba51a9519341904175a9a1b5b9a591a5619496b38143a9b163b1a0b1ba81ba51a1b5b9a5619496b384b38143a9b163b1ba81b490619496b384b3b0938143804363b1b490b9a56194 box26376_12_gram12_run32_eq (run_from_eq row26376Orientation.signs 32 39 0xa3b890a7a097a1b56194609496b37062a6b163b176a1ba81a65187a0718071a56194609496b381437062a6b163b176a1a6519341904187a071b975a9b9a591a571a5a3956194609496b384b37062a6b163b1a0b176a1a951a65193419041b49071b975a9b798a1b5b9a598a591a571a56194609498b396b3b093a483a6b185b163b1ba81a081ba51a95193419041 box26376_12_gram12_run64_eq (run_from_eq row26376Orientation.signs 32 7 0xa3b890a7a097a1b56194609496b37062a6b163b176a1ba81a65187a0718071a56194609496b381437062a6b163b176a1a6519341904187a071b975a9b9a591a571a5a3956194609496b384b37062 box26376_12_gram12_run96_eq (box26376_12_gram12_run128_eq))))

private def box26376_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram12_run128 0 0 1 11 (75897414361704) false).map Grid.toRows)
private def box26376_12_gram12_left : Option (Grid 12) := box26376_12_gram12_leftRows.map Grid.ofRows
private theorem box26376_12_gram12_left_eq : splitChild? row26376Orientation.signs box26376_12_gram12_run128 0 0 1 11 (75897414361704) false = box26376_12_gram12_left := by decide +kernel

private def box26376_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram12_run128 0 0 1 11 (75897414361704) true).map Grid.toRows)
private def box26376_12_gram12_right : Option (Grid 12) := box26376_12_gram12_rightRows.map Grid.ofRows
private theorem box26376_12_gram12_right_eq : splitChild? row26376Orientation.signs box26376_12_gram12_run128 0 0 1 11 (75897414361704) true = box26376_12_gram12_right := by decide +kernel

private def box26376_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram12_left.bind (run row26376Orientation.signs 12 0x809798a57094706285b187a176a187a074a0a4907180a430))).map Grid.toRows)
private def box26376_12_gram13_run0 : Option (Grid 12) := box26376_12_gram13_run0Rows.map Grid.ofRows
private theorem box26376_12_gram13_run0_eq : (box26376_12_gram12_left.bind (run row26376Orientation.signs 12 0x809798a57094706285b187a176a187a074a0a4907180a430)) = box26376_12_gram13_run0 := by decide +kernel

private theorem box26376_12_gram13_run : box26376_12_gram12_left.bind (run row26376Orientation.signs 12 0x809798a57094706285b187a176a187a074a0a4907180a430) = box26376_12_gram13_run0 :=
  box26376_12_gram13_run0_eq

def box26376_12_gram13 : Tree 12 := .close 12 0x809798a57094706285b187a176a187a074a0a4907180a430
private theorem box26376_12_gram13_checked : box26376_12_gram13.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box26376_12_gram13_run (by decide +kernel)

private def box26376_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram12_right.bind (run row26376Orientation.signs 20 0x8430809798a5709498b385b384b3706285b153b187a176a1a651b43187a074a0a49071809340a430))).map Grid.toRows)
private def box26376_12_gram14_run0 : Option (Grid 12) := box26376_12_gram14_run0Rows.map Grid.ofRows
private theorem box26376_12_gram14_run0_eq : (box26376_12_gram12_right.bind (run row26376Orientation.signs 20 0x8430809798a5709498b385b384b3706285b153b187a176a1a651b43187a074a0a49071809340a430)) = box26376_12_gram14_run0 := by decide +kernel

private theorem box26376_12_gram14_run : box26376_12_gram12_right.bind (run row26376Orientation.signs 20 0x8430809798a5709498b385b384b3706285b153b187a176a1a651b43187a074a0a49071809340a430) = box26376_12_gram14_run0 :=
  box26376_12_gram14_run0_eq

def box26376_12_gram14 : Tree 12 := .close 20 0x8430809798a5709498b385b384b3706285b153b187a176a1a651b43187a074a0a49071809340a430
private theorem box26376_12_gram14_checked : box26376_12_gram14.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box26376_12_gram14_run (by decide +kernel)

def box26376_12_gram12 : Tree 12 := .split 135 0xa3b890a7a097a1b56194609496b37062a6b163b176a1ba81a65187a0718071a56194609496b381437062a6b163b176a1a6519341904187a071b975a9b9a591a571a5a3956194609496b384b37062a6b163b1a0b176a1a951a65193419041b49071b975a9b798a1b5b9a598a591a571a56194609498b396b3b093a483a6b185b163b1ba81a081ba51a9519341904175a9a1b5b9a591a5619496b38143a9b163b1a0b1ba81ba51a1b5b9a5619496b384b38143a9b163b1ba81b490619496b384b3b0938143804363b1b490b9a5619496b384b3b493b093a9b193419041b9a591a5ba51a95185baa1b598b1ba819840b9a581438043a9b1ba81904163b490b498b385b384b391b381b3b49353b1b431 1 11 (75897414361704) box26376_12_gram13 box26376_12_gram14
private theorem box26376_12_gram12_checked : box26376_12_gram12.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box26376_12_gram12_run box26376_12_gram12_left_eq box26376_12_gram12_right_eq box26376_12_gram13_checked box26376_12_gram14_checked

private def box26376_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram11_right.bind (run row26376Orientation.signs 32 0x80626042803286b182b182a1b2613240214042303210a29782b642b632b66194609496b386b3a9b163b1914092302130b21032b693b463b490b4619496b3b493b94363b1b431b031))).map Grid.toRows)
private def box26376_12_gram15_run0 : Option (Grid 12) := box26376_12_gram15_run0Rows.map Grid.ofRows
private theorem box26376_12_gram15_run0_eq : (box26376_12_gram11_right.bind (run row26376Orientation.signs 32 0x80626042803286b182b182a1b2613240214042303210a29782b642b632b66194609496b386b3a9b163b1914092302130b21032b693b463b490b4619496b3b493b94363b1b431b031)) = box26376_12_gram15_run0 := by decide +kernel

private def box26376_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram15_run0.bind (run row26376Orientation.signs 4 0x80626042803286b1))).map Grid.toRows)
private def box26376_12_gram15_run32 : Option (Grid 12) := box26376_12_gram15_run32Rows.map Grid.ofRows
private theorem box26376_12_gram15_run32_eq : (box26376_12_gram15_run0.bind (run row26376Orientation.signs 4 0x80626042803286b1)) = box26376_12_gram15_run32 := by decide +kernel

private theorem box26376_12_gram15_run : box26376_12_gram11_right.bind (run row26376Orientation.signs 36 0x80626042803286b182b182a1b2613240214042303210a29782b642b632b66194609496b386b3a9b163b1914092302130b21032b693b463b490b4619496b3b493b94363b1b431b031) = box26376_12_gram15_run32 :=
  run_from_eq row26376Orientation.signs 32 4 0x80626042803286b182b182a1b2613240214042303210a29782b642b632b66194609496b386b3a9b163b1914092302130b21032b693b463b490b4619496b3b493b94363b1b431b031 box26376_12_gram15_run0_eq (box26376_12_gram15_run32_eq)

def box26376_12_gram15 : Tree 12 := .close 36 0x80626042803286b182b182a1b2613240214042303210a29782b642b632b66194609496b386b3a9b163b1914092302130b21032b693b463b490b4619496b3b493b94363b1b431b031
private theorem box26376_12_gram15_checked : box26376_12_gram15.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box26376_12_gram15_run (by decide +kernel)

def box26376_12_gram11 : Tree 12 := .split 9 0x3210b21092a7a1b5a0b563b4a9b1b431b031 3 11 (-45272989735042) box26376_12_gram12 box26376_12_gram15
private theorem box26376_12_gram11_checked : box26376_12_gram11.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box26376_12_gram11_run box26376_12_gram11_left_eq box26376_12_gram11_right_eq box26376_12_gram12_checked box26376_12_gram15_checked

def box26376_12_gram9 : Tree 12 := .split 2 0x91b32160 1 11 (64690965516874) box26376_12_gram10 box26376_12_gram11
private theorem box26376_12_gram9_checked : box26376_12_gram9.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box26376_12_gram9_run box26376_12_gram9_left_eq box26376_12_gram9_right_eq box26376_12_gram10_checked box26376_12_gram11_checked

def box26376_12_gram5 : Tree 12 := .split 8 0xb061a6b8b1a5a395a9b186b1ba81ba51 3 11 (-63957817985625) box26376_12_gram6 box26376_12_gram9
theorem box26376_12_gram5_checked : box26376_12_gram5.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box26376_12_gram5_run box26376_12_gram5_left_eq box26376_12_gram5_right_eq box26376_12_gram6_checked box26376_12_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
