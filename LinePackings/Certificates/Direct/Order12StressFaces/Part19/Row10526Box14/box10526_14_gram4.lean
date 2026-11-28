module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box14.Bounds

/-! # Gram checks for row 10526 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10526_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram0_right.bind (run row10526Orientation.signs 16 0x4031438043104031438043104031438043104031438043104031438043104031))).map Grid.toRows)
private def box10526_14_gram4_run0 : Option (Grid 12) := box10526_14_gram4_run0Rows.map Grid.ofRows
private theorem box10526_14_gram4_run0_eq : (box10526_14_gram0_right.bind (run row10526Orientation.signs 16 0x4031438043104031438043104031438043104031438043104031438043104031)) = box10526_14_gram4_run0 := by decide +kernel

private theorem box10526_14_gram4_run : box10526_14_gram0_right.bind (run row10526Orientation.signs 16 0x4031438043104031438043104031438043104031438043104031438043104031) = box10526_14_gram4_run0 :=
  box10526_14_gram4_run0_eq

private def box10526_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_14_gram4_run0 0 0 3 4 (100065293295793) false).map Grid.toRows)
private def box10526_14_gram4_left : Option (Grid 12) := box10526_14_gram4_leftRows.map Grid.ofRows
private theorem box10526_14_gram4_left_eq : splitChild? row10526Orientation.signs box10526_14_gram4_run0 0 0 3 4 (100065293295793) false = box10526_14_gram4_left := by decide +kernel

private def box10526_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_14_gram4_run0 0 0 3 4 (100065293295793) true).map Grid.toRows)
private def box10526_14_gram4_right : Option (Grid 12) := box10526_14_gram4_rightRows.map Grid.ofRows
private theorem box10526_14_gram4_right_eq : splitChild? row10526Orientation.signs box10526_14_gram4_run0 0 0 3 4 (100065293295793) true = box10526_14_gram4_right := by decide +kernel

private def box10526_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram4_left.bind (run row10526Orientation.signs 3 0xa041a1838143))).map Grid.toRows)
private def box10526_14_gram5_run0 : Option (Grid 12) := box10526_14_gram5_run0Rows.map Grid.ofRows
private theorem box10526_14_gram5_run0_eq : (box10526_14_gram4_left.bind (run row10526Orientation.signs 3 0xa041a1838143)) = box10526_14_gram5_run0 := by decide +kernel

private theorem box10526_14_gram5_run : box10526_14_gram4_left.bind (run row10526Orientation.signs 3 0xa041a1838143) = box10526_14_gram5_run0 :=
  box10526_14_gram5_run0_eq

private def box10526_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_14_gram5_run0 0 0 4 7 (-72029283308754) false).map Grid.toRows)
private def box10526_14_gram5_left : Option (Grid 12) := box10526_14_gram5_leftRows.map Grid.ofRows
private theorem box10526_14_gram5_left_eq : splitChild? row10526Orientation.signs box10526_14_gram5_run0 0 0 4 7 (-72029283308754) false = box10526_14_gram5_left := by decide +kernel

private def box10526_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_14_gram5_run0 0 0 4 7 (-72029283308754) true).map Grid.toRows)
private def box10526_14_gram5_right : Option (Grid 12) := box10526_14_gram5_rightRows.map Grid.ofRows
private theorem box10526_14_gram5_right_eq : splitChild? row10526Orientation.signs box10526_14_gram5_run0 0 0 4 7 (-72029283308754) true = box10526_14_gram5_right := by decide +kernel

private def box10526_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram5_left.bind (run row10526Orientation.signs 3 0xb073a974b374))).map Grid.toRows)
private def box10526_14_gram6_run0 : Option (Grid 12) := box10526_14_gram6_run0Rows.map Grid.ofRows
private theorem box10526_14_gram6_run0_eq : (box10526_14_gram5_left.bind (run row10526Orientation.signs 3 0xb073a974b374)) = box10526_14_gram6_run0 := by decide +kernel

private theorem box10526_14_gram6_run : box10526_14_gram5_left.bind (run row10526Orientation.signs 3 0xb073a974b374) = box10526_14_gram6_run0 :=
  box10526_14_gram6_run0_eq

private def box10526_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_14_gram6_run0 0 0 3 4 (76313237813578) false).map Grid.toRows)
private def box10526_14_gram6_left : Option (Grid 12) := box10526_14_gram6_leftRows.map Grid.ofRows
private theorem box10526_14_gram6_left_eq : splitChild? row10526Orientation.signs box10526_14_gram6_run0 0 0 3 4 (76313237813578) false = box10526_14_gram6_left := by decide +kernel

private def box10526_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_14_gram6_run0 0 0 3 4 (76313237813578) true).map Grid.toRows)
private def box10526_14_gram6_right : Option (Grid 12) := box10526_14_gram6_rightRows.map Grid.ofRows
private theorem box10526_14_gram6_right_eq : splitChild? row10526Orientation.signs box10526_14_gram6_run0 0 0 3 4 (76313237813578) true = box10526_14_gram6_right := by decide +kernel

private def box10526_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram6_left.bind (run row10526Orientation.signs 16 0x618491a4a143814342a364834380a140a0438043431076946483a08340838043))).map Grid.toRows)
private def box10526_14_gram7_run0 : Option (Grid 12) := box10526_14_gram7_run0Rows.map Grid.ofRows
private theorem box10526_14_gram7_run0_eq : (box10526_14_gram6_left.bind (run row10526Orientation.signs 16 0x618491a4a143814342a364834380a140a0438043431076946483a08340838043)) = box10526_14_gram7_run0 := by decide +kernel

private theorem box10526_14_gram7_run : box10526_14_gram6_left.bind (run row10526Orientation.signs 16 0x618491a4a143814342a364834380a140a0438043431076946483a08340838043) = box10526_14_gram7_run0 :=
  box10526_14_gram7_run0_eq

private def box10526_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_14_gram7_run0 0 0 4 7 (-93654743833776) false).map Grid.toRows)
private def box10526_14_gram7_left : Option (Grid 12) := box10526_14_gram7_leftRows.map Grid.ofRows
private theorem box10526_14_gram7_left_eq : splitChild? row10526Orientation.signs box10526_14_gram7_run0 0 0 4 7 (-93654743833776) false = box10526_14_gram7_left := by decide +kernel

private def box10526_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_14_gram7_run0 0 0 4 7 (-93654743833776) true).map Grid.toRows)
private def box10526_14_gram7_right : Option (Grid 12) := box10526_14_gram7_rightRows.map Grid.ofRows
private theorem box10526_14_gram7_right_eq : splitChild? row10526Orientation.signs box10526_14_gram7_run0 0 0 4 7 (-93654743833776) true = box10526_14_gram7_right := by decide +kernel

private def box10526_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram7_left.bind (run row10526Orientation.signs 32 0xa82082a6a286a2b5b2a5a694b243a062a632643282a042a0a240324063b8b6a74286a2b5a6948243643282a042a0b2403240a2b5426342a0b24032404210a2b54263a840b24032402130421063b8b6a74296a6949263b64364709260ba4032402130429693a490a46084b374a374b074a04360327691647061703240713042104296a074708392638743b043704360327691438032402130421093a491a470a46084a974b374a3748031324021304210))).map Grid.toRows)
private def box10526_14_gram8_run0 : Option (Grid 12) := box10526_14_gram8_run0Rows.map Grid.ofRows
private theorem box10526_14_gram8_run0_eq : (box10526_14_gram7_left.bind (run row10526Orientation.signs 32 0xa82082a6a286a2b5b2a5a694b243a062a632643282a042a0a240324063b8b6a74286a2b5a6948243643282a042a0b2403240a2b5426342a0b24032404210a2b54263a840b24032402130421063b8b6a74296a6949263b64364709260ba4032402130429693a490a46084b374a374b074a04360327691647061703240713042104296a074708392638743b043704360327691438032402130421093a491a470a46084a974b374a3748031324021304210)) = box10526_14_gram8_run0 := by decide +kernel

private def box10526_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram8_run0.bind (run row10526Orientation.signs 32 0xa82082a6a286a2b5b2a5a694b243a062a632643282a042a0a240324063b8b6a74286a2b5a6948243643282a042a0b2403240a2b5426342a0b24032404210a2b54263a840b24032402130421063b8b6a74296a6949263b64364709260ba4032402130429693a490a46084b374a374b074))).map Grid.toRows)
private def box10526_14_gram8_run32 : Option (Grid 12) := box10526_14_gram8_run32Rows.map Grid.ofRows
private theorem box10526_14_gram8_run32_eq : (box10526_14_gram8_run0.bind (run row10526Orientation.signs 32 0xa82082a6a286a2b5b2a5a694b243a062a632643282a042a0a240324063b8b6a74286a2b5a6948243643282a042a0b2403240a2b5426342a0b24032404210a2b54263a840b24032402130421063b8b6a74296a6949263b64364709260ba4032402130429693a490a46084b374a374b074)) = box10526_14_gram8_run32 := by decide +kernel

private def box10526_14_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram8_run32.bind (run row10526Orientation.signs 24 0xa82082a6a286a2b5b2a5a694b243a062a632643282a042a0a240324063b8b6a74286a2b5a6948243643282a042a0b240))).map Grid.toRows)
private def box10526_14_gram8_run64 : Option (Grid 12) := box10526_14_gram8_run64Rows.map Grid.ofRows
private theorem box10526_14_gram8_run64_eq : (box10526_14_gram8_run32.bind (run row10526Orientation.signs 24 0xa82082a6a286a2b5b2a5a694b243a062a632643282a042a0a240324063b8b6a74286a2b5a6948243643282a042a0b240)) = box10526_14_gram8_run64 := by decide +kernel

private theorem box10526_14_gram8_run : box10526_14_gram7_left.bind (run row10526Orientation.signs 88 0xa82082a6a286a2b5b2a5a694b243a062a632643282a042a0a240324063b8b6a74286a2b5a6948243643282a042a0b2403240a2b5426342a0b24032404210a2b54263a840b24032402130421063b8b6a74296a6949263b64364709260ba4032402130429693a490a46084b374a374b074a04360327691647061703240713042104296a074708392638743b043704360327691438032402130421093a491a470a46084a974b374a3748031324021304210) = box10526_14_gram8_run64 :=
  run_from_eq row10526Orientation.signs 32 56 0xa82082a6a286a2b5b2a5a694b243a062a632643282a042a0a240324063b8b6a74286a2b5a6948243643282a042a0b2403240a2b5426342a0b24032404210a2b54263a840b24032402130421063b8b6a74296a6949263b64364709260ba4032402130429693a490a46084b374a374b074a04360327691647061703240713042104296a074708392638743b043704360327691438032402130421093a491a470a46084a974b374a3748031324021304210 box10526_14_gram8_run0_eq (run_from_eq row10526Orientation.signs 32 24 0xa82082a6a286a2b5b2a5a694b243a062a632643282a042a0a240324063b8b6a74286a2b5a6948243643282a042a0b2403240a2b5426342a0b24032404210a2b54263a840b24032402130421063b8b6a74296a6949263b64364709260ba4032402130429693a490a46084b374a374b074 box10526_14_gram8_run32_eq (box10526_14_gram8_run64_eq))

def box10526_14_gram8 : Tree 12 := .close 88 0xa82082a6a286a2b5b2a5a694b243a062a632643282a042a0a240324063b8b6a74286a2b5a6948243643282a042a0b2403240a2b5426342a0b24032404210a2b54263a840b24032402130421063b8b6a74296a6949263b64364709260ba4032402130429693a490a46084b374a374b074a04360327691647061703240713042104296a074708392638743b043704360327691438032402130421093a491a470a46084a974b374a3748031324021304210
private theorem box10526_14_gram8_checked : box10526_14_gram8.checkToFrom row10526Orientation.signs (fun _ => false) box10526_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box10526_14_gram8_run (by decide +kernel)

private def box10526_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram7_right.bind (run row10526Orientation.signs 5 0x60746073764370437691))).map Grid.toRows)
private def box10526_14_gram9_run0 : Option (Grid 12) := box10526_14_gram9_run0Rows.map Grid.ofRows
private theorem box10526_14_gram9_run0_eq : (box10526_14_gram7_right.bind (run row10526Orientation.signs 5 0x60746073764370437691)) = box10526_14_gram9_run0 := by decide +kernel

private theorem box10526_14_gram9_run : box10526_14_gram7_right.bind (run row10526Orientation.signs 5 0x60746073764370437691) = box10526_14_gram9_run0 :=
  box10526_14_gram9_run0_eq

def box10526_14_gram9 : Tree 12 := .close 5 0x60746073764370437691
private theorem box10526_14_gram9_checked : box10526_14_gram9.checkToFrom row10526Orientation.signs (fun _ => false) box10526_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box10526_14_gram9_run (by decide +kernel)

def box10526_14_gram7 : Tree 12 := .split 16 0x618491a4a143814342a364834380a140a0438043431076946483a08340838043 4 7 (-93654743833776) box10526_14_gram8 box10526_14_gram9
private theorem box10526_14_gram7_checked : box10526_14_gram7.checkToFrom row10526Orientation.signs (fun _ => false) box10526_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box10526_14_gram7_run box10526_14_gram7_left_eq box10526_14_gram7_right_eq box10526_14_gram8_checked box10526_14_gram9_checked

private def box10526_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram6_right.bind (run row10526Orientation.signs 5 0x76b9b37442a3b6434031))).map Grid.toRows)
private def box10526_14_gram10_run0 : Option (Grid 12) := box10526_14_gram10_run0Rows.map Grid.ofRows
private theorem box10526_14_gram10_run0_eq : (box10526_14_gram6_right.bind (run row10526Orientation.signs 5 0x76b9b37442a3b6434031)) = box10526_14_gram10_run0 := by decide +kernel

private theorem box10526_14_gram10_run : box10526_14_gram6_right.bind (run row10526Orientation.signs 5 0x76b9b37442a3b6434031) = box10526_14_gram10_run0 :=
  box10526_14_gram10_run0_eq

private def box10526_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_14_gram10_run0 0 0 4 7 (-93654743833776) false).map Grid.toRows)
private def box10526_14_gram10_left : Option (Grid 12) := box10526_14_gram10_leftRows.map Grid.ofRows
private theorem box10526_14_gram10_left_eq : splitChild? row10526Orientation.signs box10526_14_gram10_run0 0 0 4 7 (-93654743833776) false = box10526_14_gram10_left := by decide +kernel

private def box10526_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_14_gram10_run0 0 0 4 7 (-93654743833776) true).map Grid.toRows)
private def box10526_14_gram10_right : Option (Grid 12) := box10526_14_gram10_rightRows.map Grid.ofRows
private theorem box10526_14_gram10_right_eq : splitChild? row10526Orientation.signs box10526_14_gram10_run0 0 0 4 7 (-93654743833776) true = box10526_14_gram10_right := by decide +kernel

private def box10526_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram10_left.bind (run row10526Orientation.signs 6 0x2130324042106487a974b374))).map Grid.toRows)
private def box10526_14_gram11_run0 : Option (Grid 12) := box10526_14_gram11_run0Rows.map Grid.ofRows
private theorem box10526_14_gram11_run0_eq : (box10526_14_gram10_left.bind (run row10526Orientation.signs 6 0x2130324042106487a974b374)) = box10526_14_gram11_run0 := by decide +kernel

private theorem box10526_14_gram11_run : box10526_14_gram10_left.bind (run row10526Orientation.signs 6 0x2130324042106487a974b374) = box10526_14_gram11_run0 :=
  box10526_14_gram11_run0_eq

private def box10526_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_14_gram11_run0 0 0 3 4 (88189265554685) false).map Grid.toRows)
private def box10526_14_gram11_left : Option (Grid 12) := box10526_14_gram11_leftRows.map Grid.ofRows
private theorem box10526_14_gram11_left_eq : splitChild? row10526Orientation.signs box10526_14_gram11_run0 0 0 3 4 (88189265554685) false = box10526_14_gram11_left := by decide +kernel

private def box10526_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_14_gram11_run0 0 0 3 4 (88189265554685) true).map Grid.toRows)
private def box10526_14_gram11_right : Option (Grid 12) := box10526_14_gram11_rightRows.map Grid.ofRows
private theorem box10526_14_gram11_right_eq : splitChild? row10526Orientation.signs box10526_14_gram11_run0 0 0 3 4 (88189265554685) true = box10526_14_gram11_right := by decide +kernel

private def box10526_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram11_left.bind (run row10526Orientation.signs 30 0x63b8b6a776914231324021304231324091a4a694618442312130324042a36483a3b7b9a7b643a143ba40a140a043421070b4a0838143b04380434031))).map Grid.toRows)
private def box10526_14_gram12_run0 : Option (Grid 12) := box10526_14_gram12_run0Rows.map Grid.ofRows
private theorem box10526_14_gram12_run0_eq : (box10526_14_gram11_left.bind (run row10526Orientation.signs 30 0x63b8b6a776914231324021304231324091a4a694618442312130324042a36483a3b7b9a7b643a143ba40a140a043421070b4a0838143b04380434031)) = box10526_14_gram12_run0 := by decide +kernel

private theorem box10526_14_gram12_run : box10526_14_gram11_left.bind (run row10526Orientation.signs 30 0x63b8b6a776914231324021304231324091a4a694618442312130324042a36483a3b7b9a7b643a143ba40a140a043421070b4a0838143b04380434031) = box10526_14_gram12_run0 :=
  box10526_14_gram12_run0_eq

private def box10526_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_14_gram12_run0 0 0 4 7 (-104467474096287) false).map Grid.toRows)
private def box10526_14_gram12_left : Option (Grid 12) := box10526_14_gram12_leftRows.map Grid.ofRows
private theorem box10526_14_gram12_left_eq : splitChild? row10526Orientation.signs box10526_14_gram12_run0 0 0 4 7 (-104467474096287) false = box10526_14_gram12_left := by decide +kernel

private def box10526_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_14_gram12_run0 0 0 4 7 (-104467474096287) true).map Grid.toRows)
private def box10526_14_gram12_right : Option (Grid 12) := box10526_14_gram12_rightRows.map Grid.ofRows
private theorem box10526_14_gram12_right_eq : splitChild? row10526Orientation.signs box10526_14_gram12_run0 0 0 4 7 (-104467474096287) true = box10526_14_gram12_right := by decide +kernel

private def box10526_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram12_left.bind (run row10526Orientation.signs 32 0x432032a6a2b5a69464a34263a63264b0ba40b240324063b8a3b7b6a74286a2b5ba9482a3b643a043a632769164b061b082a042a0b480ba40a840b240324063b8a3b7b9a7b6a74296a2b591a4ba94a69460846483b643a1436143b043a043603276914231b480ba40b240324063b861b8a3b7b9a7b6a7429691a4ba94a6946184ba746483b183b643b043a0434231b4809230213063b8a3b7b9a7b6a790a4ba94a694a974b3749374b174a174b0746483b64370433240))).map Grid.toRows)
private def box10526_14_gram13_run0 : Option (Grid 12) := box10526_14_gram13_run0Rows.map Grid.ofRows
private theorem box10526_14_gram13_run0_eq : (box10526_14_gram12_left.bind (run row10526Orientation.signs 32 0x432032a6a2b5a69464a34263a63264b0ba40b240324063b8a3b7b6a74286a2b5ba9482a3b643a043a632769164b061b082a042a0b480ba40a840b240324063b8a3b7b9a7b6a74296a2b591a4ba94a69460846483b643a1436143b043a043603276914231b480ba40b240324063b861b8a3b7b9a7b6a7429691a4ba94a6946184ba746483b183b643b043a0434231b4809230213063b8a3b7b9a7b6a790a4ba94a694a974b3749374b174a174b0746483b64370433240)) = box10526_14_gram13_run0 := by decide +kernel

private def box10526_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram13_run0.bind (run row10526Orientation.signs 32 0x432032a6a2b5a69464a34263a63264b0ba40b240324063b8a3b7b6a74286a2b5ba9482a3b643a043a632769164b061b082a042a0b480ba40a840b240324063b8a3b7b9a7b6a74296a2b591a4ba94a69460846483b643a1436143b043a043603276914231b480ba40b240324063b861b8a3b7b9a7b6a7))).map Grid.toRows)
private def box10526_14_gram13_run32 : Option (Grid 12) := box10526_14_gram13_run32Rows.map Grid.ofRows
private theorem box10526_14_gram13_run32_eq : (box10526_14_gram13_run0.bind (run row10526Orientation.signs 32 0x432032a6a2b5a69464a34263a63264b0ba40b240324063b8a3b7b6a74286a2b5ba9482a3b643a043a632769164b061b082a042a0b480ba40a840b240324063b8a3b7b9a7b6a74296a2b591a4ba94a69460846483b643a1436143b043a043603276914231b480ba40b240324063b861b8a3b7b9a7b6a7)) = box10526_14_gram13_run32 := by decide +kernel

private def box10526_14_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram13_run32.bind (run row10526Orientation.signs 27 0x432032a6a2b5a69464a34263a63264b0ba40b240324063b8a3b7b6a74286a2b5ba9482a3b643a043a632769164b061b082a042a0b480))).map Grid.toRows)
private def box10526_14_gram13_run64 : Option (Grid 12) := box10526_14_gram13_run64Rows.map Grid.ofRows
private theorem box10526_14_gram13_run64_eq : (box10526_14_gram13_run32.bind (run row10526Orientation.signs 27 0x432032a6a2b5a69464a34263a63264b0ba40b240324063b8a3b7b6a74286a2b5ba9482a3b643a043a632769164b061b082a042a0b480)) = box10526_14_gram13_run64 := by decide +kernel

private theorem box10526_14_gram13_run : box10526_14_gram12_left.bind (run row10526Orientation.signs 91 0x432032a6a2b5a69464a34263a63264b0ba40b240324063b8a3b7b6a74286a2b5ba9482a3b643a043a632769164b061b082a042a0b480ba40a840b240324063b8a3b7b9a7b6a74296a2b591a4ba94a69460846483b643a1436143b043a043603276914231b480ba40b240324063b861b8a3b7b9a7b6a7429691a4ba94a6946184ba746483b183b643b043a0434231b4809230213063b8a3b7b9a7b6a790a4ba94a694a974b3749374b174a174b0746483b64370433240) = box10526_14_gram13_run64 :=
  run_from_eq row10526Orientation.signs 32 59 0x432032a6a2b5a69464a34263a63264b0ba40b240324063b8a3b7b6a74286a2b5ba9482a3b643a043a632769164b061b082a042a0b480ba40a840b240324063b8a3b7b9a7b6a74296a2b591a4ba94a69460846483b643a1436143b043a043603276914231b480ba40b240324063b861b8a3b7b9a7b6a7429691a4ba94a6946184ba746483b183b643b043a0434231b4809230213063b8a3b7b9a7b6a790a4ba94a694a974b3749374b174a174b0746483b64370433240 box10526_14_gram13_run0_eq (run_from_eq row10526Orientation.signs 32 27 0x432032a6a2b5a69464a34263a63264b0ba40b240324063b8a3b7b6a74286a2b5ba9482a3b643a043a632769164b061b082a042a0b480ba40a840b240324063b8a3b7b9a7b6a74296a2b591a4ba94a69460846483b643a1436143b043a043603276914231b480ba40b240324063b861b8a3b7b9a7b6a7 box10526_14_gram13_run32_eq (box10526_14_gram13_run64_eq))

def box10526_14_gram13 : Tree 12 := .close 91 0x432032a6a2b5a69464a34263a63264b0ba40b240324063b8a3b7b6a74286a2b5ba9482a3b643a043a632769164b061b082a042a0b480ba40a840b240324063b8a3b7b9a7b6a74296a2b591a4ba94a69460846483b643a1436143b043a043603276914231b480ba40b240324063b861b8a3b7b9a7b6a7429691a4ba94a6946184ba746483b183b643b043a0434231b4809230213063b8a3b7b9a7b6a790a4ba94a694a974b3749374b174a174b0746483b64370433240
private theorem box10526_14_gram13_checked : box10526_14_gram13.checkToFrom row10526Orientation.signs (fun _ => false) box10526_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box10526_14_gram13_run (by decide +kernel)

private def box10526_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram12_right.bind (run row10526Orientation.signs 32 0x4086608480a260a2648282a042a0a28082a6a2b582a0b2404276a694769142316170726072403240213072a860a8a6876487429691a4a6946184a17492637263874371437691423164706170a8408740764032407130213093a491a461846084ba74a974a374a174b074a074648370436032423132402130))).map Grid.toRows)
private def box10526_14_gram14_run0 : Option (Grid 12) := box10526_14_gram14_run0Rows.map Grid.ofRows
private theorem box10526_14_gram14_run0_eq : (box10526_14_gram12_right.bind (run row10526Orientation.signs 32 0x4086608480a260a2648282a042a0a28082a6a2b582a0b2404276a694769142316170726072403240213072a860a8a6876487429691a4a6946184a17492637263874371437691423164706170a8408740764032407130213093a491a461846084ba74a974a374a174b074a074648370436032423132402130)) = box10526_14_gram14_run0 := by decide +kernel

private def box10526_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram14_run0.bind (run row10526Orientation.signs 28 0x4086608480a260a2648282a042a0a28082a6a2b582a0b2404276a694769142316170726072403240213072a860a8a6876487429691a4a694))).map Grid.toRows)
private def box10526_14_gram14_run32 : Option (Grid 12) := box10526_14_gram14_run32Rows.map Grid.ofRows
private theorem box10526_14_gram14_run32_eq : (box10526_14_gram14_run0.bind (run row10526Orientation.signs 28 0x4086608480a260a2648282a042a0a28082a6a2b582a0b2404276a694769142316170726072403240213072a860a8a6876487429691a4a694)) = box10526_14_gram14_run32 := by decide +kernel

private theorem box10526_14_gram14_run : box10526_14_gram12_right.bind (run row10526Orientation.signs 60 0x4086608480a260a2648282a042a0a28082a6a2b582a0b2404276a694769142316170726072403240213072a860a8a6876487429691a4a6946184a17492637263874371437691423164706170a8408740764032407130213093a491a461846084ba74a974a374a174b074a074648370436032423132402130) = box10526_14_gram14_run32 :=
  run_from_eq row10526Orientation.signs 32 28 0x4086608480a260a2648282a042a0a28082a6a2b582a0b2404276a694769142316170726072403240213072a860a8a6876487429691a4a6946184a17492637263874371437691423164706170a8408740764032407130213093a491a461846084ba74a974a374a174b074a074648370436032423132402130 box10526_14_gram14_run0_eq (box10526_14_gram14_run32_eq)

def box10526_14_gram14 : Tree 12 := .close 60 0x4086608480a260a2648282a042a0a28082a6a2b582a0b2404276a694769142316170726072403240213072a860a8a6876487429691a4a6946184a17492637263874371437691423164706170a8408740764032407130213093a491a461846084ba74a974a374a174b074a074648370436032423132402130
private theorem box10526_14_gram14_checked : box10526_14_gram14.checkToFrom row10526Orientation.signs (fun _ => false) box10526_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box10526_14_gram14_run (by decide +kernel)

def box10526_14_gram12 : Tree 12 := .split 30 0x63b8b6a776914231324021304231324091a4a694618442312130324042a36483a3b7b9a7b643a143ba40a140a043421070b4a0838143b04380434031 4 7 (-104467474096287) box10526_14_gram13 box10526_14_gram14
private theorem box10526_14_gram12_checked : box10526_14_gram12.checkToFrom row10526Orientation.signs (fun _ => false) box10526_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box10526_14_gram12_run box10526_14_gram12_left_eq box10526_14_gram12_right_eq box10526_14_gram13_checked box10526_14_gram14_checked

private def box10526_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram11_right.bind (run row10526Orientation.signs 32 0x432032a882a6a2b5b2a5a6944263a63264324231ba40a840b240324021304263a0436432324063b8a3b7b6a74286a2b5a694b643a6326432423182a0ba40a840b2403240213076b9b9a7a2b582a342a3a0434231ba40b24032402130a3b7a0744231ba403240213070b4a0434231b48032404210a097a68790b470b4b374b074907442a38743b643b043804370434031))).map Grid.toRows)
private def box10526_14_gram15_run0 : Option (Grid 12) := box10526_14_gram15_run0Rows.map Grid.ofRows
private theorem box10526_14_gram15_run0_eq : (box10526_14_gram11_right.bind (run row10526Orientation.signs 32 0x432032a882a6a2b5b2a5a6944263a63264324231ba40a840b240324021304263a0436432324063b8a3b7b6a74286a2b5a694b643a6326432423182a0ba40a840b2403240213076b9b9a7a2b582a342a3a0434231ba40b24032402130a3b7a0744231ba403240213070b4a0434231b48032404210a097a68790b470b4b374b074907442a38743b643b043804370434031)) = box10526_14_gram15_run0 := by decide +kernel

private def box10526_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram15_run0.bind (run row10526Orientation.signs 32 0x432032a882a6a2b5b2a5a6944263a63264324231ba40a840b240324021304263a0436432324063b8a3b7b6a74286a2b5a694b643a6326432423182a0ba40a840b2403240213076b9b9a7a2b582a342a3))).map Grid.toRows)
private def box10526_14_gram15_run32 : Option (Grid 12) := box10526_14_gram15_run32Rows.map Grid.ofRows
private theorem box10526_14_gram15_run32_eq : (box10526_14_gram15_run0.bind (run row10526Orientation.signs 32 0x432032a882a6a2b5b2a5a6944263a63264324231ba40a840b240324021304263a0436432324063b8a3b7b6a74286a2b5a694b643a6326432423182a0ba40a840b2403240213076b9b9a7a2b582a342a3)) = box10526_14_gram15_run32 := by decide +kernel

private def box10526_14_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram15_run32.bind (run row10526Orientation.signs 8 0x432032a882a6a2b5b2a5a6944263a632))).map Grid.toRows)
private def box10526_14_gram15_run64 : Option (Grid 12) := box10526_14_gram15_run64Rows.map Grid.ofRows
private theorem box10526_14_gram15_run64_eq : (box10526_14_gram15_run32.bind (run row10526Orientation.signs 8 0x432032a882a6a2b5b2a5a6944263a632)) = box10526_14_gram15_run64 := by decide +kernel

private theorem box10526_14_gram15_run : box10526_14_gram11_right.bind (run row10526Orientation.signs 72 0x432032a882a6a2b5b2a5a6944263a63264324231ba40a840b240324021304263a0436432324063b8a3b7b6a74286a2b5a694b643a6326432423182a0ba40a840b2403240213076b9b9a7a2b582a342a3a0434231ba40b24032402130a3b7a0744231ba403240213070b4a0434231b48032404210a097a68790b470b4b374b074907442a38743b643b043804370434031) = box10526_14_gram15_run64 :=
  run_from_eq row10526Orientation.signs 32 40 0x432032a882a6a2b5b2a5a6944263a63264324231ba40a840b240324021304263a0436432324063b8a3b7b6a74286a2b5a694b643a6326432423182a0ba40a840b2403240213076b9b9a7a2b582a342a3a0434231ba40b24032402130a3b7a0744231ba403240213070b4a0434231b48032404210a097a68790b470b4b374b074907442a38743b643b043804370434031 box10526_14_gram15_run0_eq (run_from_eq row10526Orientation.signs 32 8 0x432032a882a6a2b5b2a5a6944263a63264324231ba40a840b240324021304263a0436432324063b8a3b7b6a74286a2b5a694b643a6326432423182a0ba40a840b2403240213076b9b9a7a2b582a342a3 box10526_14_gram15_run32_eq (box10526_14_gram15_run64_eq))

def box10526_14_gram15 : Tree 12 := .close 72 0x432032a882a6a2b5b2a5a6944263a63264324231ba40a840b240324021304263a0436432324063b8a3b7b6a74286a2b5a694b643a6326432423182a0ba40a840b2403240213076b9b9a7a2b582a342a3a0434231ba40b24032402130a3b7a0744231ba403240213070b4a0434231b48032404210a097a68790b470b4b374b074907442a38743b643b043804370434031
private theorem box10526_14_gram15_checked : box10526_14_gram15.checkToFrom row10526Orientation.signs (fun _ => false) box10526_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box10526_14_gram15_run (by decide +kernel)

def box10526_14_gram11 : Tree 12 := .split 6 0x2130324042106487a974b374 3 4 (88189265554685) box10526_14_gram12 box10526_14_gram15
private theorem box10526_14_gram11_checked : box10526_14_gram11.checkToFrom row10526Orientation.signs (fun _ => false) box10526_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box10526_14_gram11_run box10526_14_gram11_left_eq box10526_14_gram11_right_eq box10526_14_gram12_checked box10526_14_gram15_checked

private def box10526_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram10_right.bind (run row10526Orientation.signs 4 0x213032404210a974))).map Grid.toRows)
private def box10526_14_gram16_run0 : Option (Grid 12) := box10526_14_gram16_run0Rows.map Grid.ofRows
private theorem box10526_14_gram16_run0_eq : (box10526_14_gram10_right.bind (run row10526Orientation.signs 4 0x213032404210a974)) = box10526_14_gram16_run0 := by decide +kernel

private theorem box10526_14_gram16_run : box10526_14_gram10_right.bind (run row10526Orientation.signs 4 0x213032404210a974) = box10526_14_gram16_run0 :=
  box10526_14_gram16_run0_eq

private def box10526_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_14_gram16_run0 0 0 3 4 (88189265554685) false).map Grid.toRows)
private def box10526_14_gram16_left : Option (Grid 12) := box10526_14_gram16_leftRows.map Grid.ofRows
private theorem box10526_14_gram16_left_eq : splitChild? row10526Orientation.signs box10526_14_gram16_run0 0 0 3 4 (88189265554685) false = box10526_14_gram16_left := by decide +kernel

private def box10526_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_14_gram16_run0 0 0 3 4 (88189265554685) true).map Grid.toRows)
private def box10526_14_gram16_right : Option (Grid 12) := box10526_14_gram16_rightRows.map Grid.ofRows
private theorem box10526_14_gram16_right_eq : splitChild? row10526Orientation.signs box10526_14_gram16_run0 0 0 3 4 (88189265554685) true = box10526_14_gram16_right := by decide +kernel

private def box10526_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram16_left.bind (run row10526Orientation.signs 32 0x432032a882b772a6a376a2b5b2a5a694a2634263b243a6326470ba40824072403240a3764276a2b5a69463747643b243b042603242316470ba407640b2407240324021304276b074726370636032769142316470617072607240324021306320427661746074726360327691423164706170a840764032402130632072a8a68791a4a1746174a074607442a3718387436032769164706170a8408740324076304210a197a09761846084a37491749074648381437143b043a043804370436032904140313240))).map Grid.toRows)
private def box10526_14_gram17_run0 : Option (Grid 12) := box10526_14_gram17_run0Rows.map Grid.ofRows
private theorem box10526_14_gram17_run0_eq : (box10526_14_gram16_left.bind (run row10526Orientation.signs 32 0x432032a882b772a6a376a2b5b2a5a694a2634263b243a6326470ba40824072403240a3764276a2b5a69463747643b243b042603242316470ba407640b2407240324021304276b074726370636032769142316470617072607240324021306320427661746074726360327691423164706170a840764032402130632072a8a68791a4a1746174a074607442a3718387436032769164706170a8408740324076304210a197a09761846084a37491749074648381437143b043a043804370436032904140313240)) = box10526_14_gram17_run0 := by decide +kernel

private def box10526_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram17_run0.bind (run row10526Orientation.signs 32 0x432032a882b772a6a376a2b5b2a5a694a2634263b243a6326470ba40824072403240a3764276a2b5a69463747643b243b042603242316470ba407640b2407240324021304276b074726370636032769142316470617072607240324021306320427661746074726360327691423164706170a840764032402130632072a8a68791a4a1746174))).map Grid.toRows)
private def box10526_14_gram17_run32 : Option (Grid 12) := box10526_14_gram17_run32Rows.map Grid.ofRows
private theorem box10526_14_gram17_run32_eq : (box10526_14_gram17_run0.bind (run row10526Orientation.signs 32 0x432032a882b772a6a376a2b5b2a5a694a2634263b243a6326470ba40824072403240a3764276a2b5a69463747643b243b042603242316470ba407640b2407240324021304276b074726370636032769142316470617072607240324021306320427661746074726360327691423164706170a840764032402130632072a8a68791a4a1746174)) = box10526_14_gram17_run32 := by decide +kernel

private def box10526_14_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram17_run32.bind (run row10526Orientation.signs 32 0x432032a882b772a6a376a2b5b2a5a694a2634263b243a6326470ba40824072403240a3764276a2b5a69463747643b243b042603242316470ba407640b2407240324021304276))).map Grid.toRows)
private def box10526_14_gram17_run64 : Option (Grid 12) := box10526_14_gram17_run64Rows.map Grid.ofRows
private theorem box10526_14_gram17_run64_eq : (box10526_14_gram17_run32.bind (run row10526Orientation.signs 32 0x432032a882b772a6a376a2b5b2a5a694a2634263b243a6326470ba40824072403240a3764276a2b5a69463747643b243b042603242316470ba407640b2407240324021304276)) = box10526_14_gram17_run64 := by decide +kernel

private def box10526_14_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram17_run64.bind (run row10526Orientation.signs 3 0x432032a882b7))).map Grid.toRows)
private def box10526_14_gram17_run96 : Option (Grid 12) := box10526_14_gram17_run96Rows.map Grid.ofRows
private theorem box10526_14_gram17_run96_eq : (box10526_14_gram17_run64.bind (run row10526Orientation.signs 3 0x432032a882b7)) = box10526_14_gram17_run96 := by decide +kernel

private theorem box10526_14_gram17_run : box10526_14_gram16_left.bind (run row10526Orientation.signs 99 0x432032a882b772a6a376a2b5b2a5a694a2634263b243a6326470ba40824072403240a3764276a2b5a69463747643b243b042603242316470ba407640b2407240324021304276b074726370636032769142316470617072607240324021306320427661746074726360327691423164706170a840764032402130632072a8a68791a4a1746174a074607442a3718387436032769164706170a8408740324076304210a197a09761846084a37491749074648381437143b043a043804370436032904140313240) = box10526_14_gram17_run96 :=
  run_from_eq row10526Orientation.signs 32 67 0x432032a882b772a6a376a2b5b2a5a694a2634263b243a6326470ba40824072403240a3764276a2b5a69463747643b243b042603242316470ba407640b2407240324021304276b074726370636032769142316470617072607240324021306320427661746074726360327691423164706170a840764032402130632072a8a68791a4a1746174a074607442a3718387436032769164706170a8408740324076304210a197a09761846084a37491749074648381437143b043a043804370436032904140313240 box10526_14_gram17_run0_eq (run_from_eq row10526Orientation.signs 32 35 0x432032a882b772a6a376a2b5b2a5a694a2634263b243a6326470ba40824072403240a3764276a2b5a69463747643b243b042603242316470ba407640b2407240324021304276b074726370636032769142316470617072607240324021306320427661746074726360327691423164706170a840764032402130632072a8a68791a4a1746174 box10526_14_gram17_run32_eq (run_from_eq row10526Orientation.signs 32 3 0x432032a882b772a6a376a2b5b2a5a694a2634263b243a6326470ba40824072403240a3764276a2b5a69463747643b243b042603242316470ba407640b2407240324021304276 box10526_14_gram17_run64_eq (box10526_14_gram17_run96_eq)))

def box10526_14_gram17 : Tree 12 := .close 99 0x432032a882b772a6a376a2b5b2a5a694a2634263b243a6326470ba40824072403240a3764276a2b5a69463747643b243b042603242316470ba407640b2407240324021304276b074726370636032769142316470617072607240324021306320427661746074726360327691423164706170a840764032402130632072a8a68791a4a1746174a074607442a3718387436032769164706170a8408740324076304210a197a09761846084a37491749074648381437143b043a043804370436032904140313240
private theorem box10526_14_gram17_checked : box10526_14_gram17.checkToFrom row10526Orientation.signs (fun _ => false) box10526_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box10526_14_gram17_run (by decide +kernel)

private def box10526_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram16_right.bind (run row10526Orientation.signs 32 0x81328241324142314280213082a6a2b5b2a5a694b2432143a63264324231ba40324021306320a3b7a2864286a2b5a6946084b042643242314260ba40b240824032402130632082a6a2b5a694608442638243b042a6326432603242314260b2403240213064206320a2b5a69460844263643260324231b240324021304263423132402130427676914231647061707260764072403240213072a891a461846084a17471838743603242316470ba40a840874032402130a0747043604360327691a0414231703132404210a1976184b3749174b07442a3648381437143b043a043804370434031))).map Grid.toRows)
private def box10526_14_gram18_run0 : Option (Grid 12) := box10526_14_gram18_run0Rows.map Grid.ofRows
private theorem box10526_14_gram18_run0_eq : (box10526_14_gram16_right.bind (run row10526Orientation.signs 32 0x81328241324142314280213082a6a2b5b2a5a694b2432143a63264324231ba40324021306320a3b7a2864286a2b5a6946084b042643242314260ba40b240824032402130632082a6a2b5a694608442638243b042a6326432603242314260b2403240213064206320a2b5a69460844263643260324231b240324021304263423132402130427676914231647061707260764072403240213072a891a461846084a17471838743603242316470ba40a840874032402130a0747043604360327691a0414231703132404210a1976184b3749174b07442a3648381437143b043a043804370434031)) = box10526_14_gram18_run0 := by decide +kernel

private def box10526_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram18_run0.bind (run row10526Orientation.signs 32 0x81328241324142314280213082a6a2b5b2a5a694b2432143a63264324231ba40324021306320a3b7a2864286a2b5a6946084b042643242314260ba40b240824032402130632082a6a2b5a694608442638243b042a6326432603242314260b2403240213064206320a2b5a69460844263643260324231b240324021304263423132402130427676914231647061707260764072403240213072a891a461846084a17471838743))).map Grid.toRows)
private def box10526_14_gram18_run32 : Option (Grid 12) := box10526_14_gram18_run32Rows.map Grid.ofRows
private theorem box10526_14_gram18_run32_eq : (box10526_14_gram18_run0.bind (run row10526Orientation.signs 32 0x81328241324142314280213082a6a2b5b2a5a694b2432143a63264324231ba40324021306320a3b7a2864286a2b5a6946084b042643242314260ba40b240824032402130632082a6a2b5a694608442638243b042a6326432603242314260b2403240213064206320a2b5a69460844263643260324231b240324021304263423132402130427676914231647061707260764072403240213072a891a461846084a17471838743)) = box10526_14_gram18_run32 := by decide +kernel

private def box10526_14_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram18_run32.bind (run row10526Orientation.signs 32 0x81328241324142314280213082a6a2b5b2a5a694b2432143a63264324231ba40324021306320a3b7a2864286a2b5a6946084b042643242314260ba40b240824032402130632082a6a2b5a694608442638243b042a6326432603242314260b240324021306420))).map Grid.toRows)
private def box10526_14_gram18_run64 : Option (Grid 12) := box10526_14_gram18_run64Rows.map Grid.ofRows
private theorem box10526_14_gram18_run64_eq : (box10526_14_gram18_run32.bind (run row10526Orientation.signs 32 0x81328241324142314280213082a6a2b5b2a5a694b2432143a63264324231ba40324021306320a3b7a2864286a2b5a6946084b042643242314260ba40b240824032402130632082a6a2b5a694608442638243b042a6326432603242314260b240324021306420)) = box10526_14_gram18_run64 := by decide +kernel

private def box10526_14_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram18_run64.bind (run row10526Orientation.signs 19 0x81328241324142314280213082a6a2b5b2a5a694b2432143a63264324231ba40324021306320))).map Grid.toRows)
private def box10526_14_gram18_run96 : Option (Grid 12) := box10526_14_gram18_run96Rows.map Grid.ofRows
private theorem box10526_14_gram18_run96_eq : (box10526_14_gram18_run64.bind (run row10526Orientation.signs 19 0x81328241324142314280213082a6a2b5b2a5a694b2432143a63264324231ba40324021306320)) = box10526_14_gram18_run96 := by decide +kernel

private theorem box10526_14_gram18_run : box10526_14_gram16_right.bind (run row10526Orientation.signs 115 0x81328241324142314280213082a6a2b5b2a5a694b2432143a63264324231ba40324021306320a3b7a2864286a2b5a6946084b042643242314260ba40b240824032402130632082a6a2b5a694608442638243b042a6326432603242314260b2403240213064206320a2b5a69460844263643260324231b240324021304263423132402130427676914231647061707260764072403240213072a891a461846084a17471838743603242316470ba40a840874032402130a0747043604360327691a0414231703132404210a1976184b3749174b07442a3648381437143b043a043804370434031) = box10526_14_gram18_run96 :=
  run_from_eq row10526Orientation.signs 32 83 0x81328241324142314280213082a6a2b5b2a5a694b2432143a63264324231ba40324021306320a3b7a2864286a2b5a6946084b042643242314260ba40b240824032402130632082a6a2b5a694608442638243b042a6326432603242314260b2403240213064206320a2b5a69460844263643260324231b240324021304263423132402130427676914231647061707260764072403240213072a891a461846084a17471838743603242316470ba40a840874032402130a0747043604360327691a0414231703132404210a1976184b3749174b07442a3648381437143b043a043804370434031 box10526_14_gram18_run0_eq (run_from_eq row10526Orientation.signs 32 51 0x81328241324142314280213082a6a2b5b2a5a694b2432143a63264324231ba40324021306320a3b7a2864286a2b5a6946084b042643242314260ba40b240824032402130632082a6a2b5a694608442638243b042a6326432603242314260b2403240213064206320a2b5a69460844263643260324231b240324021304263423132402130427676914231647061707260764072403240213072a891a461846084a17471838743 box10526_14_gram18_run32_eq (run_from_eq row10526Orientation.signs 32 19 0x81328241324142314280213082a6a2b5b2a5a694b2432143a63264324231ba40324021306320a3b7a2864286a2b5a6946084b042643242314260ba40b240824032402130632082a6a2b5a694608442638243b042a6326432603242314260b240324021306420 box10526_14_gram18_run64_eq (box10526_14_gram18_run96_eq)))

def box10526_14_gram18 : Tree 12 := .close 115 0x81328241324142314280213082a6a2b5b2a5a694b2432143a63264324231ba40324021306320a3b7a2864286a2b5a6946084b042643242314260ba40b240824032402130632082a6a2b5a694608442638243b042a6326432603242314260b2403240213064206320a2b5a69460844263643260324231b240324021304263423132402130427676914231647061707260764072403240213072a891a461846084a17471838743603242316470ba40a840874032402130a0747043604360327691a0414231703132404210a1976184b3749174b07442a3648381437143b043a043804370434031
private theorem box10526_14_gram18_checked : box10526_14_gram18.checkToFrom row10526Orientation.signs (fun _ => false) box10526_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box10526_14_gram18_run (by decide +kernel)

def box10526_14_gram16 : Tree 12 := .split 4 0x213032404210a974 3 4 (88189265554685) box10526_14_gram17 box10526_14_gram18
private theorem box10526_14_gram16_checked : box10526_14_gram16.checkToFrom row10526Orientation.signs (fun _ => false) box10526_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box10526_14_gram16_run box10526_14_gram16_left_eq box10526_14_gram16_right_eq box10526_14_gram17_checked box10526_14_gram18_checked

def box10526_14_gram10 : Tree 12 := .split 5 0x76b9b37442a3b6434031 4 7 (-93654743833776) box10526_14_gram11 box10526_14_gram16
private theorem box10526_14_gram10_checked : box10526_14_gram10.checkToFrom row10526Orientation.signs (fun _ => false) box10526_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box10526_14_gram10_run box10526_14_gram10_left_eq box10526_14_gram10_right_eq box10526_14_gram11_checked box10526_14_gram16_checked

def box10526_14_gram6 : Tree 12 := .split 3 0xb073a974b374 3 4 (76313237813578) box10526_14_gram7 box10526_14_gram10
private theorem box10526_14_gram6_checked : box10526_14_gram6.checkToFrom row10526Orientation.signs (fun _ => false) box10526_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box10526_14_gram6_run box10526_14_gram6_left_eq box10526_14_gram6_right_eq box10526_14_gram7_checked box10526_14_gram10_checked

private def box10526_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram5_right.bind (run row10526Orientation.signs 3 0xa97474a9a974))).map Grid.toRows)
private def box10526_14_gram19_run0 : Option (Grid 12) := box10526_14_gram19_run0Rows.map Grid.ofRows
private theorem box10526_14_gram19_run0_eq : (box10526_14_gram5_right.bind (run row10526Orientation.signs 3 0xa97474a9a974)) = box10526_14_gram19_run0 := by decide +kernel

private theorem box10526_14_gram19_run : box10526_14_gram5_right.bind (run row10526Orientation.signs 3 0xa97474a9a974) = box10526_14_gram19_run0 :=
  box10526_14_gram19_run0_eq

def box10526_14_gram19 : Tree 12 := .close 3 0xa97474a9a974
private theorem box10526_14_gram19_checked : box10526_14_gram19.checkToFrom row10526Orientation.signs (fun _ => false) box10526_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box10526_14_gram19_run (by decide +kernel)

def box10526_14_gram5 : Tree 12 := .split 3 0xa041a1838143 4 7 (-72029283308754) box10526_14_gram6 box10526_14_gram19
private theorem box10526_14_gram5_checked : box10526_14_gram5.checkToFrom row10526Orientation.signs (fun _ => false) box10526_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box10526_14_gram5_run box10526_14_gram5_left_eq box10526_14_gram5_right_eq box10526_14_gram6_checked box10526_14_gram19_checked

private def box10526_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram4_right.bind (run row10526Orientation.signs 32 0x21602130321061846084814321438043603240316480426032402130642043106084426380436432603242314031324021306320431060848043643242314031324021304310423140313240213043104210403132404310421042a3649340314310))).map Grid.toRows)
private def box10526_14_gram20_run0 : Option (Grid 12) := box10526_14_gram20_run0Rows.map Grid.ofRows
private theorem box10526_14_gram20_run0_eq : (box10526_14_gram4_right.bind (run row10526Orientation.signs 32 0x21602130321061846084814321438043603240316480426032402130642043106084426380436432603242314031324021306320431060848043643242314031324021304310423140313240213043104210403132404310421042a3649340314310)) = box10526_14_gram20_run0 := by decide +kernel

private def box10526_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_14_gram20_run0.bind (run row10526Orientation.signs 17 0x21602130321061846084814321438043603240316480426032402130642043106084))).map Grid.toRows)
private def box10526_14_gram20_run32 : Option (Grid 12) := box10526_14_gram20_run32Rows.map Grid.ofRows
private theorem box10526_14_gram20_run32_eq : (box10526_14_gram20_run0.bind (run row10526Orientation.signs 17 0x21602130321061846084814321438043603240316480426032402130642043106084)) = box10526_14_gram20_run32 := by decide +kernel

private theorem box10526_14_gram20_run : box10526_14_gram4_right.bind (run row10526Orientation.signs 49 0x21602130321061846084814321438043603240316480426032402130642043106084426380436432603242314031324021306320431060848043643242314031324021304310423140313240213043104210403132404310421042a3649340314310) = box10526_14_gram20_run32 :=
  run_from_eq row10526Orientation.signs 32 17 0x21602130321061846084814321438043603240316480426032402130642043106084426380436432603242314031324021306320431060848043643242314031324021304310423140313240213043104210403132404310421042a3649340314310 box10526_14_gram20_run0_eq (box10526_14_gram20_run32_eq)

def box10526_14_gram20 : Tree 12 := .close 49 0x21602130321061846084814321438043603240316480426032402130642043106084426380436432603242314031324021306320431060848043643242314031324021304310423140313240213043104210403132404310421042a3649340314310
private theorem box10526_14_gram20_checked : box10526_14_gram20.checkToFrom row10526Orientation.signs (fun _ => false) box10526_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box10526_14_gram20_run (by decide +kernel)

def box10526_14_gram4 : Tree 12 := .split 16 0x4031438043104031438043104031438043104031438043104031438043104031 3 4 (100065293295793) box10526_14_gram5 box10526_14_gram20
theorem box10526_14_gram4_checked : box10526_14_gram4.checkToFrom row10526Orientation.signs (fun _ => false) box10526_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box10526_14_gram4_run box10526_14_gram4_left_eq box10526_14_gram4_right_eq box10526_14_gram5_checked box10526_14_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
