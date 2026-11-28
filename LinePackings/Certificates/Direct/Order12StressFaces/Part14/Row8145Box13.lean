module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8145 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8145_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8145Pattern row8145Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box8145_13_start : Option (Grid 12) := box8145_13_startRows.map Grid.ofRows
private theorem box8145_13_start_eq : (some (angleStart row8145Pattern row8145Cuts (208590549928640, 208959985835573))) = box8145_13_start := by decide +kernel

private def box8145_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_start.bind (run row8145Orientation.signs 32 0xa4b8a798b598b46597ba85ba75ba65ba75b986a985a9a9b8a7b897b896b8a798b59898ba97ba86ba85bab8a9b5a9a9b8b4a8ba98a798b598a498214098ba97ba85bab8a9a9b8ba98a798b5984021214098ba97ba85bab8a9ba98a798b598a9855142))).map Grid.toRows)
private def box8145_13_gram0_run0 : Option (Grid 12) := box8145_13_gram0_run0Rows.map Grid.ofRows
private theorem box8145_13_gram0_run0_eq : (box8145_13_start.bind (run row8145Orientation.signs 32 0xa4b8a798b598b46597ba85ba75ba65ba75b986a985a9a9b8a7b897b896b8a798b59898ba97ba86ba85bab8a9b5a9a9b8b4a8ba98a798b598a498214098ba97ba85bab8a9a9b8ba98a798b5984021214098ba97ba85bab8a9ba98a798b598a9855142)) = box8145_13_gram0_run0 := by decide +kernel

private def box8145_13_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram0_run0.bind (run row8145Orientation.signs 17 0xa4b8a798b598b46597ba85ba75ba65ba75b986a985a9a9b8a7b897b896b8a798b598))).map Grid.toRows)
private def box8145_13_gram0_run32 : Option (Grid 12) := box8145_13_gram0_run32Rows.map Grid.ofRows
private theorem box8145_13_gram0_run32_eq : (box8145_13_gram0_run0.bind (run row8145Orientation.signs 17 0xa4b8a798b598b46597ba85ba75ba65ba75b986a985a9a9b8a7b897b896b8a798b598)) = box8145_13_gram0_run32 := by decide +kernel

private theorem box8145_13_gram0_run : box8145_13_start.bind (run row8145Orientation.signs 49 0xa4b8a798b598b46597ba85ba75ba65ba75b986a985a9a9b8a7b897b896b8a798b59898ba97ba86ba85bab8a9b5a9a9b8b4a8ba98a798b598a498214098ba97ba85bab8a9a9b8ba98a798b5984021214098ba97ba85bab8a9ba98a798b598a9855142) = box8145_13_gram0_run32 :=
  run_from_eq row8145Orientation.signs 32 17 0xa4b8a798b598b46597ba85ba75ba65ba75b986a985a9a9b8a7b897b896b8a798b59898ba97ba86ba85bab8a9b5a9a9b8b4a8ba98a798b598a498214098ba97ba85bab8a9a9b8ba98a798b5984021214098ba97ba85bab8a9ba98a798b598a9855142 box8145_13_gram0_run0_eq (box8145_13_gram0_run32_eq)

private def box8145_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram0_run32 0 0 1 5 (71047258992863) false).map Grid.toRows)
private def box8145_13_gram0_left : Option (Grid 12) := box8145_13_gram0_leftRows.map Grid.ofRows
private theorem box8145_13_gram0_left_eq : splitChild? row8145Orientation.signs box8145_13_gram0_run32 0 0 1 5 (71047258992863) false = box8145_13_gram0_left := by decide +kernel

private def box8145_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram0_run32 0 0 1 5 (71047258992863) true).map Grid.toRows)
private def box8145_13_gram0_right : Option (Grid 12) := box8145_13_gram0_rightRows.map Grid.ofRows
private theorem box8145_13_gram0_right_eq : splitChild? row8145Orientation.signs box8145_13_gram0_run32 0 0 1 5 (71047258992863) true = box8145_13_gram0_right := by decide +kernel

private theorem box8145_13_gram1_run : box8145_13_gram0_left.bind (run row8145Orientation.signs 0 0x0) = box8145_13_gram0_left :=
  run_from_zero row8145Orientation.signs 0 box8145_13_gram0_left

private def box8145_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram0_left 0 0 5 6 (101432490305128) false).map Grid.toRows)
private def box8145_13_gram1_left : Option (Grid 12) := box8145_13_gram1_leftRows.map Grid.ofRows
private theorem box8145_13_gram1_left_eq : splitChild? row8145Orientation.signs box8145_13_gram0_left 0 0 5 6 (101432490305128) false = box8145_13_gram1_left := by decide +kernel

private def box8145_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram0_left 0 0 5 6 (101432490305128) true).map Grid.toRows)
private def box8145_13_gram1_right : Option (Grid 12) := box8145_13_gram1_rightRows.map Grid.ofRows
private theorem box8145_13_gram1_right_eq : splitChild? row8145Orientation.signs box8145_13_gram0_left 0 0 5 6 (101432490305128) true = box8145_13_gram1_right := by decide +kernel

private def box8145_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram1_left.bind (run row8145Orientation.signs 4 0x82a992a582a5a265))).map Grid.toRows)
private def box8145_13_gram2_run0 : Option (Grid 12) := box8145_13_gram2_run0Rows.map Grid.ofRows
private theorem box8145_13_gram2_run0_eq : (box8145_13_gram1_left.bind (run row8145Orientation.signs 4 0x82a992a582a5a265)) = box8145_13_gram2_run0 := by decide +kernel

private theorem box8145_13_gram2_run : box8145_13_gram1_left.bind (run row8145Orientation.signs 4 0x82a992a582a5a265) = box8145_13_gram2_run0 :=
  box8145_13_gram2_run0_eq

private def box8145_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram2_run0 0 0 1 5 (2090895571508) false).map Grid.toRows)
private def box8145_13_gram2_left : Option (Grid 12) := box8145_13_gram2_leftRows.map Grid.ofRows
private theorem box8145_13_gram2_left_eq : splitChild? row8145Orientation.signs box8145_13_gram2_run0 0 0 1 5 (2090895571508) false = box8145_13_gram2_left := by decide +kernel

private def box8145_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram2_run0 0 0 1 5 (2090895571508) true).map Grid.toRows)
private def box8145_13_gram2_right : Option (Grid 12) := box8145_13_gram2_rightRows.map Grid.ofRows
private theorem box8145_13_gram2_right_eq : splitChild? row8145Orientation.signs box8145_13_gram2_run0 0 0 1 5 (2090895571508) true = box8145_13_gram2_right := by decide +kernel

private def box8145_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram2_left.bind (run row8145Orientation.signs 23 0x61a8a198a184618491546154a452a152814251428651425165215421218421548241542182a68165215454618651))).map Grid.toRows)
private def box8145_13_gram3_run0 : Option (Grid 12) := box8145_13_gram3_run0Rows.map Grid.ofRows
private theorem box8145_13_gram3_run0_eq : (box8145_13_gram2_left.bind (run row8145Orientation.signs 23 0x61a8a198a184618491546154a452a152814251428651425165215421218421548241542182a68165215454618651)) = box8145_13_gram3_run0 := by decide +kernel

private theorem box8145_13_gram3_run : box8145_13_gram2_left.bind (run row8145Orientation.signs 23 0x61a8a198a184618491546154a452a152814251428651425165215421218421548241542182a68165215454618651) = box8145_13_gram3_run0 :=
  box8145_13_gram3_run0_eq

def box8145_13_gram3 : Tree 12 := .close 23 0x61a8a198a184618491546154a452a152814251428651425165215421218421548241542182a68165215454618651
private theorem box8145_13_gram3_checked : box8145_13_gram3.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box8145_13_gram3_run (by decide +kernel)

private def box8145_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram2_right.bind (run row8145Orientation.signs 2 0x81655461))).map Grid.toRows)
private def box8145_13_gram4_run0 : Option (Grid 12) := box8145_13_gram4_run0Rows.map Grid.ofRows
private theorem box8145_13_gram4_run0_eq : (box8145_13_gram2_right.bind (run row8145Orientation.signs 2 0x81655461)) = box8145_13_gram4_run0 := by decide +kernel

private theorem box8145_13_gram4_run : box8145_13_gram2_right.bind (run row8145Orientation.signs 2 0x81655461) = box8145_13_gram4_run0 :=
  box8145_13_gram4_run0_eq

private def box8145_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram4_run0 0 0 4 5 (90173047890966) false).map Grid.toRows)
private def box8145_13_gram4_left : Option (Grid 12) := box8145_13_gram4_leftRows.map Grid.ofRows
private theorem box8145_13_gram4_left_eq : splitChild? row8145Orientation.signs box8145_13_gram4_run0 0 0 4 5 (90173047890966) false = box8145_13_gram4_left := by decide +kernel

private def box8145_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram4_run0 0 0 4 5 (90173047890966) true).map Grid.toRows)
private def box8145_13_gram4_right : Option (Grid 12) := box8145_13_gram4_rightRows.map Grid.ofRows
private theorem box8145_13_gram4_right_eq : splitChild? row8145Orientation.signs box8145_13_gram4_run0 0 0 4 5 (90173047890966) true = box8145_13_gram4_right := by decide +kernel

private theorem box8145_13_gram5_run : box8145_13_gram4_left.bind (run row8145Orientation.signs 0 0x0) = box8145_13_gram4_left :=
  run_from_zero row8145Orientation.signs 0 box8145_13_gram4_left

private def box8145_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram4_left 0 0 5 6 (64557391203728) false).map Grid.toRows)
private def box8145_13_gram5_left : Option (Grid 12) := box8145_13_gram5_leftRows.map Grid.ofRows
private theorem box8145_13_gram5_left_eq : splitChild? row8145Orientation.signs box8145_13_gram4_left 0 0 5 6 (64557391203728) false = box8145_13_gram5_left := by decide +kernel

private def box8145_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram4_left 0 0 5 6 (64557391203728) true).map Grid.toRows)
private def box8145_13_gram5_right : Option (Grid 12) := box8145_13_gram5_rightRows.map Grid.ofRows
private theorem box8145_13_gram5_right_eq : splitChild? row8145Orientation.signs box8145_13_gram4_left 0 0 5 6 (64557391203728) true = box8145_13_gram5_right := by decide +kernel

private def box8145_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram5_left.bind (run row8145Orientation.signs 1 0xa652))).map Grid.toRows)
private def box8145_13_gram6_run0 : Option (Grid 12) := box8145_13_gram6_run0Rows.map Grid.ofRows
private theorem box8145_13_gram6_run0_eq : (box8145_13_gram5_left.bind (run row8145Orientation.signs 1 0xa652)) = box8145_13_gram6_run0 := by decide +kernel

private theorem box8145_13_gram6_run : box8145_13_gram5_left.bind (run row8145Orientation.signs 1 0xa652) = box8145_13_gram6_run0 :=
  box8145_13_gram6_run0_eq

def box8145_13_gram6 : Tree 12 := .close 1 0xa652
private theorem box8145_13_gram6_checked : box8145_13_gram6.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box8145_13_gram6_run (by decide +kernel)

private def box8145_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram5_right.bind (run row8145Orientation.signs 4 0xa4b8b465a2658654))).map Grid.toRows)
private def box8145_13_gram7_run0 : Option (Grid 12) := box8145_13_gram7_run0Rows.map Grid.ofRows
private theorem box8145_13_gram7_run0_eq : (box8145_13_gram5_right.bind (run row8145Orientation.signs 4 0xa4b8b465a2658654)) = box8145_13_gram7_run0 := by decide +kernel

private theorem box8145_13_gram7_run : box8145_13_gram5_right.bind (run row8145Orientation.signs 4 0xa4b8b465a2658654) = box8145_13_gram7_run0 :=
  box8145_13_gram7_run0_eq

private def box8145_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram7_run0 0 0 1 5 (36569077282185) false).map Grid.toRows)
private def box8145_13_gram7_left : Option (Grid 12) := box8145_13_gram7_leftRows.map Grid.ofRows
private theorem box8145_13_gram7_left_eq : splitChild? row8145Orientation.signs box8145_13_gram7_run0 0 0 1 5 (36569077282185) false = box8145_13_gram7_left := by decide +kernel

private def box8145_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram7_run0 0 0 1 5 (36569077282185) true).map Grid.toRows)
private def box8145_13_gram7_right : Option (Grid 12) := box8145_13_gram7_rightRows.map Grid.ofRows
private theorem box8145_13_gram7_right_eq : splitChild? row8145Orientation.signs box8145_13_gram7_run0 0 0 1 5 (36569077282185) true = box8145_13_gram7_right := by decide +kernel

private def box8145_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram7_left.bind (run row8145Orientation.signs 32 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152a43285b18651b4519251854143212130321086b9b1a891a881a6a18461842184a392a152a432965186519251854143212130321086b991a8938782a681a69265a165a18461842184b154a3928342a461965186519251854143212130321086b9b1a996b891a8938782a681a6b4659265a165a184618421848342a46196518651854143212130321086b996b891a882a681a696518651a35185412130321091a8b598a38781a6a165a1846184218483429142a46186518541934182415321432121304310321081a6a165a18461842184a4618651854153418241402121304310321082a681a6a165a18461842184a46186518541824140212130321082a681a6a165a184618421848254a461865185412130321082a681a6a165a184618421848254a4618651854182a681a6a165a184618486518165b19491542154a1528651))).map Grid.toRows)
private def box8145_13_gram8_run0 : Option (Grid 12) := box8145_13_gram8_run0Rows.map Grid.ofRows
private theorem box8145_13_gram8_run0_eq : (box8145_13_gram7_left.bind (run row8145Orientation.signs 32 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152a43285b18651b4519251854143212130321086b9b1a891a881a6a18461842184a392a152a432965186519251854143212130321086b991a8938782a681a69265a165a18461842184b154a3928342a461965186519251854143212130321086b9b1a996b891a8938782a681a6b4659265a165a184618421848342a46196518651854143212130321086b996b891a882a681a696518651a35185412130321091a8b598a38781a6a165a1846184218483429142a46186518541934182415321432121304310321081a6a165a18461842184a4618651854153418241402121304310321082a681a6a165a18461842184a46186518541824140212130321082a681a6a165a184618421848254a461865185412130321082a681a6a165a184618421848254a4618651854182a681a6a165a184618486518165b19491542154a1528651)) = box8145_13_gram8_run0 := by decide +kernel

private def box8145_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram8_run0.bind (run row8145Orientation.signs 32 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152a43285b18651b4519251854143212130321086b9b1a891a881a6a18461842184a392a152a432965186519251854143212130321086b991a8938782a681a69265a165a18461842184b154a3928342a461965186519251854143212130321086b9b1a996b891a8938782a681a6b4659265a165a184618421848342a46196518651854143212130321086b996b891a882a681a696518651a35185412130321091a8b598a38781a6a165a1846184218483429142a46186518541934182415321432121304310321081a6a165a18461842184a4618651854153418241402121304310321082a681a6a165a18461842184a46186518541824140212130321082a681a6))).map Grid.toRows)
private def box8145_13_gram8_run32 : Option (Grid 12) := box8145_13_gram8_run32Rows.map Grid.ofRows
private theorem box8145_13_gram8_run32_eq : (box8145_13_gram8_run0.bind (run row8145Orientation.signs 32 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152a43285b18651b4519251854143212130321086b9b1a891a881a6a18461842184a392a152a432965186519251854143212130321086b991a8938782a681a69265a165a18461842184b154a3928342a461965186519251854143212130321086b9b1a996b891a8938782a681a6b4659265a165a184618421848342a46196518651854143212130321086b996b891a882a681a696518651a35185412130321091a8b598a38781a6a165a1846184218483429142a46186518541934182415321432121304310321081a6a165a18461842184a4618651854153418241402121304310321082a681a6a165a18461842184a46186518541824140212130321082a681a6)) = box8145_13_gram8_run32 := by decide +kernel

private def box8145_13_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram8_run32.bind (run row8145Orientation.signs 32 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152a43285b18651b4519251854143212130321086b9b1a891a881a6a18461842184a392a152a432965186519251854143212130321086b991a8938782a681a69265a165a18461842184b154a3928342a461965186519251854143212130321086b9b1a996b891a8938782a681a6b4659265a165a184618421848342a46196518651854143212130321086b996b891a882a681a696518651a35185412130321091a8b598a38781a6a165a1846184218483429142a461865185419341824153214321))).map Grid.toRows)
private def box8145_13_gram8_run64 : Option (Grid 12) := box8145_13_gram8_run64Rows.map Grid.ofRows
private theorem box8145_13_gram8_run64_eq : (box8145_13_gram8_run32.bind (run row8145Orientation.signs 32 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152a43285b18651b4519251854143212130321086b9b1a891a881a6a18461842184a392a152a432965186519251854143212130321086b991a8938782a681a69265a165a18461842184b154a3928342a461965186519251854143212130321086b9b1a996b891a8938782a681a6b4659265a165a184618421848342a46196518651854143212130321086b996b891a882a681a696518651a35185412130321091a8b598a38781a6a165a1846184218483429142a461865185419341824153214321)) = box8145_13_gram8_run64 := by decide +kernel

private def box8145_13_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram8_run64.bind (run row8145Orientation.signs 32 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152a43285b18651b4519251854143212130321086b9b1a891a881a6a18461842184a392a152a432965186519251854143212130321086b991a8938782a681a69265a165a18461842184b154a3928342a461965186519251854143212130321086b9b1a996b891a8938782a681a6b4659265a165a184618421848342a46196518651))).map Grid.toRows)
private def box8145_13_gram8_run96 : Option (Grid 12) := box8145_13_gram8_run96Rows.map Grid.ofRows
private theorem box8145_13_gram8_run96_eq : (box8145_13_gram8_run64.bind (run row8145Orientation.signs 32 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152a43285b18651b4519251854143212130321086b9b1a891a881a6a18461842184a392a152a432965186519251854143212130321086b991a8938782a681a69265a165a18461842184b154a3928342a461965186519251854143212130321086b9b1a996b891a8938782a681a6b4659265a165a184618421848342a46196518651)) = box8145_13_gram8_run96 := by decide +kernel

private def box8145_13_gram8_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram8_run96.bind (run row8145Orientation.signs 32 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152a43285b18651b4519251854143212130321086b9b1a891a881a6a18461842184a392a152a432965186519251854143212130321086b991a8938782a681a69265))).map Grid.toRows)
private def box8145_13_gram8_run128 : Option (Grid 12) := box8145_13_gram8_run128Rows.map Grid.ofRows
private theorem box8145_13_gram8_run128_eq : (box8145_13_gram8_run96.bind (run row8145Orientation.signs 32 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152a43285b18651b4519251854143212130321086b9b1a891a881a6a18461842184a392a152a432965186519251854143212130321086b991a8938782a681a69265)) = box8145_13_gram8_run128 := by decide +kernel

private def box8145_13_gram8_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram8_run128.bind (run row8145Orientation.signs 14 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152))).map Grid.toRows)
private def box8145_13_gram8_run160 : Option (Grid 12) := box8145_13_gram8_run160Rows.map Grid.ofRows
private theorem box8145_13_gram8_run160_eq : (box8145_13_gram8_run128.bind (run row8145Orientation.signs 14 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152)) = box8145_13_gram8_run160 := by decide +kernel

private theorem box8145_13_gram8_run : box8145_13_gram7_left.bind (run row8145Orientation.signs 174 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152a43285b18651b4519251854143212130321086b9b1a891a881a6a18461842184a392a152a432965186519251854143212130321086b991a8938782a681a69265a165a18461842184b154a3928342a461965186519251854143212130321086b9b1a996b891a8938782a681a6b4659265a165a184618421848342a46196518651854143212130321086b996b891a882a681a696518651a35185412130321091a8b598a38781a6a165a1846184218483429142a46186518541934182415321432121304310321081a6a165a18461842184a4618651854153418241402121304310321082a681a6a165a18461842184a46186518541824140212130321082a681a6a165a184618421848254a461865185412130321082a681a6a165a184618421848254a4618651854182a681a6a165a184618486518165b19491542154a1528651) = box8145_13_gram8_run160 :=
  run_from_eq row8145Orientation.signs 32 142 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152a43285b18651b4519251854143212130321086b9b1a891a881a6a18461842184a392a152a432965186519251854143212130321086b991a8938782a681a69265a165a18461842184b154a3928342a461965186519251854143212130321086b9b1a996b891a8938782a681a6b4659265a165a184618421848342a46196518651854143212130321086b996b891a882a681a696518651a35185412130321091a8b598a38781a6a165a1846184218483429142a46186518541934182415321432121304310321081a6a165a18461842184a4618651854153418241402121304310321082a681a6a165a18461842184a46186518541824140212130321082a681a6a165a184618421848254a461865185412130321082a681a6a165a184618421848254a4618651854182a681a6a165a184618486518165b19491542154a1528651 box8145_13_gram8_run0_eq (run_from_eq row8145Orientation.signs 32 110 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152a43285b18651b4519251854143212130321086b9b1a891a881a6a18461842184a392a152a432965186519251854143212130321086b991a8938782a681a69265a165a18461842184b154a3928342a461965186519251854143212130321086b9b1a996b891a8938782a681a6b4659265a165a184618421848342a46196518651854143212130321086b996b891a882a681a696518651a35185412130321091a8b598a38781a6a165a1846184218483429142a46186518541934182415321432121304310321081a6a165a18461842184a4618651854153418241402121304310321082a681a6a165a18461842184a46186518541824140212130321082a681a6 box8145_13_gram8_run32_eq (run_from_eq row8145Orientation.signs 32 78 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152a43285b18651b4519251854143212130321086b9b1a891a881a6a18461842184a392a152a432965186519251854143212130321086b991a8938782a681a69265a165a18461842184b154a3928342a461965186519251854143212130321086b9b1a996b891a8938782a681a6b4659265a165a184618421848342a46196518651854143212130321086b996b891a882a681a696518651a35185412130321091a8b598a38781a6a165a1846184218483429142a461865185419341824153214321 box8145_13_gram8_run64_eq (run_from_eq row8145Orientation.signs 32 46 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152a43285b18651b4519251854143212130321086b9b1a891a881a6a18461842184a392a152a432965186519251854143212130321086b991a8938782a681a69265a165a18461842184b154a3928342a461965186519251854143212130321086b9b1a996b891a8938782a681a6b4659265a165a184618421848342a46196518651 box8145_13_gram8_run96_eq (run_from_eq row8145Orientation.signs 32 14 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152a43285b18651b4519251854143212130321086b9b1a891a881a6a18461842184a392a152a432965186519251854143212130321086b991a8938782a681a69265 box8145_13_gram8_run128_eq (box8145_13_gram8_run160_eq)))))

private def box8145_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram8_run160 0 0 4 5 (58927669996647) false).map Grid.toRows)
private def box8145_13_gram8_left : Option (Grid 12) := box8145_13_gram8_leftRows.map Grid.ofRows
private theorem box8145_13_gram8_left_eq : splitChild? row8145Orientation.signs box8145_13_gram8_run160 0 0 4 5 (58927669996647) false = box8145_13_gram8_left := by decide +kernel

private def box8145_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram8_run160 0 0 4 5 (58927669996647) true).map Grid.toRows)
private def box8145_13_gram8_right : Option (Grid 12) := box8145_13_gram8_rightRows.map Grid.ofRows
private theorem box8145_13_gram8_right_eq : splitChild? row8145Orientation.signs box8145_13_gram8_run160 0 0 4 5 (58927669996647) true = box8145_13_gram8_right := by decide +kernel

private def box8145_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram8_left.bind (run row8145Orientation.signs 12 0x7263724363a24382a362743263514351a251823163215321))).map Grid.toRows)
private def box8145_13_gram9_run0 : Option (Grid 12) := box8145_13_gram9_run0Rows.map Grid.ofRows
private theorem box8145_13_gram9_run0_eq : (box8145_13_gram8_left.bind (run row8145Orientation.signs 12 0x7263724363a24382a362743263514351a251823163215321)) = box8145_13_gram9_run0 := by decide +kernel

private theorem box8145_13_gram9_run : box8145_13_gram8_left.bind (run row8145Orientation.signs 12 0x7263724363a24382a362743263514351a251823163215321) = box8145_13_gram9_run0 :=
  box8145_13_gram9_run0_eq

def box8145_13_gram9 : Tree 12 := .close 12 0x7263724363a24382a362743263514351a251823163215321
private theorem box8145_13_gram9_checked : box8145_13_gram9.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box8145_13_gram9_run (by decide +kernel)

private def box8145_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram8_right.bind (run row8145Orientation.signs 12 0x7263724363a243826342743263a163514351a25142515321))).map Grid.toRows)
private def box8145_13_gram10_run0 : Option (Grid 12) := box8145_13_gram10_run0Rows.map Grid.ofRows
private theorem box8145_13_gram10_run0_eq : (box8145_13_gram8_right.bind (run row8145Orientation.signs 12 0x7263724363a243826342743263a163514351a25142515321)) = box8145_13_gram10_run0 := by decide +kernel

private theorem box8145_13_gram10_run : box8145_13_gram8_right.bind (run row8145Orientation.signs 12 0x7263724363a243826342743263a163514351a25142515321) = box8145_13_gram10_run0 :=
  box8145_13_gram10_run0_eq

def box8145_13_gram10 : Tree 12 := .close 12 0x7263724363a243826342743263a163514351a25142515321
private theorem box8145_13_gram10_checked : box8145_13_gram10.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box8145_13_gram10_run (by decide +kernel)

def box8145_13_gram8 : Tree 12 := .split 174 0x72a976b874b87298a198538781a6728686a582a5a18461846352a152a43285b18651b4519251854143212130321086b9b1a891a881a6a18461842184a392a152a432965186519251854143212130321086b991a8938782a681a69265a165a18461842184b154a3928342a461965186519251854143212130321086b9b1a996b891a8938782a681a6b4659265a165a184618421848342a46196518651854143212130321086b996b891a882a681a696518651a35185412130321091a8b598a38781a6a165a1846184218483429142a46186518541934182415321432121304310321081a6a165a18461842184a4618651854153418241402121304310321082a681a6a165a18461842184a46186518541824140212130321082a681a6a165a184618421848254a461865185412130321082a681a6a165a184618421848254a4618651854182a681a6a165a184618486518165b19491542154a1528651 4 5 (58927669996647) box8145_13_gram9 box8145_13_gram10
private theorem box8145_13_gram8_checked : box8145_13_gram8.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box8145_13_gram8_run box8145_13_gram8_left_eq box8145_13_gram8_right_eq box8145_13_gram9_checked box8145_13_gram10_checked

private def box8145_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram7_right.bind (run row8145Orientation.signs 2 0x8165a152))).map Grid.toRows)
private def box8145_13_gram11_run0 : Option (Grid 12) := box8145_13_gram11_run0Rows.map Grid.ofRows
private theorem box8145_13_gram11_run0_eq : (box8145_13_gram7_right.bind (run row8145Orientation.signs 2 0x8165a152)) = box8145_13_gram11_run0 := by decide +kernel

private theorem box8145_13_gram11_run : box8145_13_gram7_right.bind (run row8145Orientation.signs 2 0x8165a152) = box8145_13_gram11_run0 :=
  box8145_13_gram11_run0_eq

private def box8145_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram11_run0 0 0 4 5 (58927669996647) false).map Grid.toRows)
private def box8145_13_gram11_left : Option (Grid 12) := box8145_13_gram11_leftRows.map Grid.ofRows
private theorem box8145_13_gram11_left_eq : splitChild? row8145Orientation.signs box8145_13_gram11_run0 0 0 4 5 (58927669996647) false = box8145_13_gram11_left := by decide +kernel

private def box8145_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram11_run0 0 0 4 5 (58927669996647) true).map Grid.toRows)
private def box8145_13_gram11_right : Option (Grid 12) := box8145_13_gram11_rightRows.map Grid.ofRows
private theorem box8145_13_gram11_right_eq : splitChild? row8145Orientation.signs box8145_13_gram11_run0 0 0 4 5 (58927669996647) true = box8145_13_gram11_right := by decide +kernel

private def box8145_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram11_left.bind (run row8145Orientation.signs 32 0x746274327240723032102184726470434382834240518241502121304310321074b882a5b4652184405185418241502121303210b59882a5816521848654825485412130321086b982a5816521849654865482548541))).map Grid.toRows)
private def box8145_13_gram12_run0 : Option (Grid 12) := box8145_13_gram12_run0Rows.map Grid.ofRows
private theorem box8145_13_gram12_run0_eq : (box8145_13_gram11_left.bind (run row8145Orientation.signs 32 0x746274327240723032102184726470434382834240518241502121304310321074b882a5b4652184405185418241502121303210b59882a5816521848654825485412130321086b982a5816521849654865482548541)) = box8145_13_gram12_run0 := by decide +kernel

private def box8145_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram12_run0.bind (run row8145Orientation.signs 11 0x74627432724072303210218472647043438283424051))).map Grid.toRows)
private def box8145_13_gram12_run32 : Option (Grid 12) := box8145_13_gram12_run32Rows.map Grid.ofRows
private theorem box8145_13_gram12_run32_eq : (box8145_13_gram12_run0.bind (run row8145Orientation.signs 11 0x74627432724072303210218472647043438283424051)) = box8145_13_gram12_run32 := by decide +kernel

private theorem box8145_13_gram12_run : box8145_13_gram11_left.bind (run row8145Orientation.signs 43 0x746274327240723032102184726470434382834240518241502121304310321074b882a5b4652184405185418241502121303210b59882a5816521848654825485412130321086b982a5816521849654865482548541) = box8145_13_gram12_run32 :=
  run_from_eq row8145Orientation.signs 32 11 0x746274327240723032102184726470434382834240518241502121304310321074b882a5b4652184405185418241502121303210b59882a5816521848654825485412130321086b982a5816521849654865482548541 box8145_13_gram12_run0_eq (box8145_13_gram12_run32_eq)

def box8145_13_gram12 : Tree 12 := .close 43 0x746274327240723032102184726470434382834240518241502121304310321074b882a5b4652184405185418241502121303210b59882a5816521848654825485412130321086b982a5816521849654865482548541
private theorem box8145_13_gram12_checked : box8145_13_gram12.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box8145_13_gram12_run (by decide +kernel)

private def box8145_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram11_right.bind (run row8145Orientation.signs 14 0x21842173321082a972a971a9729872a5a18421847564925482549154))).map Grid.toRows)
private def box8145_13_gram13_run0 : Option (Grid 12) := box8145_13_gram13_run0Rows.map Grid.ofRows
private theorem box8145_13_gram13_run0_eq : (box8145_13_gram11_right.bind (run row8145Orientation.signs 14 0x21842173321082a972a971a9729872a5a18421847564925482549154)) = box8145_13_gram13_run0 := by decide +kernel

private theorem box8145_13_gram13_run : box8145_13_gram11_right.bind (run row8145Orientation.signs 14 0x21842173321082a972a971a9729872a5a18421847564925482549154) = box8145_13_gram13_run0 :=
  box8145_13_gram13_run0_eq

def box8145_13_gram13 : Tree 12 := .close 14 0x21842173321082a972a971a9729872a5a18421847564925482549154
private theorem box8145_13_gram13_checked : box8145_13_gram13.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box8145_13_gram13_run (by decide +kernel)

def box8145_13_gram11 : Tree 12 := .split 2 0x8165a152 4 5 (58927669996647) box8145_13_gram12 box8145_13_gram13
private theorem box8145_13_gram11_checked : box8145_13_gram11.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box8145_13_gram11_run box8145_13_gram11_left_eq box8145_13_gram11_right_eq box8145_13_gram12_checked box8145_13_gram13_checked

def box8145_13_gram7 : Tree 12 := .split 4 0xa4b8b465a2658654 1 5 (36569077282185) box8145_13_gram8 box8145_13_gram11
private theorem box8145_13_gram7_checked : box8145_13_gram7.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box8145_13_gram7_run box8145_13_gram7_left_eq box8145_13_gram7_right_eq box8145_13_gram8_checked box8145_13_gram11_checked

def box8145_13_gram5 : Tree 12 := .split 0 0x0 5 6 (64557391203728) box8145_13_gram6 box8145_13_gram7
private theorem box8145_13_gram5_checked : box8145_13_gram5.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box8145_13_gram5_run box8145_13_gram5_left_eq box8145_13_gram5_right_eq box8145_13_gram6_checked box8145_13_gram7_checked

private def box8145_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram4_right.bind (run row8145Orientation.signs 19 0x218421738152321082a972a971a9729872a59285a18421847564825491542154a452a1528542))).map Grid.toRows)
private def box8145_13_gram14_run0 : Option (Grid 12) := box8145_13_gram14_run0Rows.map Grid.ofRows
private theorem box8145_13_gram14_run0_eq : (box8145_13_gram4_right.bind (run row8145Orientation.signs 19 0x218421738152321082a972a971a9729872a59285a18421847564825491542154a452a1528542)) = box8145_13_gram14_run0 := by decide +kernel

private theorem box8145_13_gram14_run : box8145_13_gram4_right.bind (run row8145Orientation.signs 19 0x218421738152321082a972a971a9729872a59285a18421847564825491542154a452a1528542) = box8145_13_gram14_run0 :=
  box8145_13_gram14_run0_eq

def box8145_13_gram14 : Tree 12 := .close 19 0x218421738152321082a972a971a9729872a59285a18421847564825491542154a452a1528542
private theorem box8145_13_gram14_checked : box8145_13_gram14.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box8145_13_gram14_run (by decide +kernel)

def box8145_13_gram4 : Tree 12 := .split 2 0x81655461 4 5 (90173047890966) box8145_13_gram5 box8145_13_gram14
private theorem box8145_13_gram4_checked : box8145_13_gram4.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box8145_13_gram4_run box8145_13_gram4_left_eq box8145_13_gram4_right_eq box8145_13_gram5_checked box8145_13_gram14_checked

def box8145_13_gram2 : Tree 12 := .split 4 0x82a992a582a5a265 1 5 (2090895571508) box8145_13_gram3 box8145_13_gram4
private theorem box8145_13_gram2_checked : box8145_13_gram2.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box8145_13_gram2_run box8145_13_gram2_left_eq box8145_13_gram2_right_eq box8145_13_gram3_checked box8145_13_gram4_checked

private def box8145_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram1_right.bind (run row8145Orientation.signs 29 0x421021a661a5a265a16565a151a6a1522130321051a6a1842184825482a642a681b5a195b194b18491648654a254915454b9a4b896a5b4655164))).map Grid.toRows)
private def box8145_13_gram15_run0 : Option (Grid 12) := box8145_13_gram15_run0Rows.map Grid.ofRows
private theorem box8145_13_gram15_run0_eq : (box8145_13_gram1_right.bind (run row8145Orientation.signs 29 0x421021a661a5a265a16565a151a6a1522130321051a6a1842184825482a642a681b5a195b194b18491648654a254915454b9a4b896a5b4655164)) = box8145_13_gram15_run0 := by decide +kernel

private theorem box8145_13_gram15_run : box8145_13_gram1_right.bind (run row8145Orientation.signs 29 0x421021a661a5a265a16565a151a6a1522130321051a6a1842184825482a642a681b5a195b194b18491648654a254915454b9a4b896a5b4655164) = box8145_13_gram15_run0 :=
  box8145_13_gram15_run0_eq

def box8145_13_gram15 : Tree 12 := .close 29 0x421021a661a5a265a16565a151a6a1522130321051a6a1842184825482a642a681b5a195b194b18491648654a254915454b9a4b896a5b4655164
private theorem box8145_13_gram15_checked : box8145_13_gram15.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box8145_13_gram15_run (by decide +kernel)

def box8145_13_gram1 : Tree 12 := .split 0 0x0 5 6 (101432490305128) box8145_13_gram2 box8145_13_gram15
private theorem box8145_13_gram1_checked : box8145_13_gram1.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box8145_13_gram1_run box8145_13_gram1_left_eq box8145_13_gram1_right_eq box8145_13_gram2_checked box8145_13_gram15_checked

private theorem box8145_13_gram16_run : box8145_13_gram0_right.bind (run row8145Orientation.signs 0 0x0) = box8145_13_gram0_right :=
  run_from_zero row8145Orientation.signs 0 box8145_13_gram0_right

private def box8145_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram0_right 0 0 4 5 (102401907564464) false).map Grid.toRows)
private def box8145_13_gram16_left : Option (Grid 12) := box8145_13_gram16_leftRows.map Grid.ofRows
private theorem box8145_13_gram16_left_eq : splitChild? row8145Orientation.signs box8145_13_gram0_right 0 0 4 5 (102401907564464) false = box8145_13_gram16_left := by decide +kernel

private def box8145_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram0_right 0 0 4 5 (102401907564464) true).map Grid.toRows)
private def box8145_13_gram16_right : Option (Grid 12) := box8145_13_gram16_rightRows.map Grid.ofRows
private theorem box8145_13_gram16_right_eq : splitChild? row8145Orientation.signs box8145_13_gram0_right 0 0 4 5 (102401907564464) true = box8145_13_gram16_right := by decide +kernel

private theorem box8145_13_gram17_run : box8145_13_gram16_left.bind (run row8145Orientation.signs 0 0x0) = box8145_13_gram16_left :=
  run_from_zero row8145Orientation.signs 0 box8145_13_gram16_left

private def box8145_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram16_left 0 0 5 6 (101432490305128) false).map Grid.toRows)
private def box8145_13_gram17_left : Option (Grid 12) := box8145_13_gram17_leftRows.map Grid.ofRows
private theorem box8145_13_gram17_left_eq : splitChild? row8145Orientation.signs box8145_13_gram16_left 0 0 5 6 (101432490305128) false = box8145_13_gram17_left := by decide +kernel

private def box8145_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram16_left 0 0 5 6 (101432490305128) true).map Grid.toRows)
private def box8145_13_gram17_right : Option (Grid 12) := box8145_13_gram17_rightRows.map Grid.ofRows
private theorem box8145_13_gram17_right_eq : splitChild? row8145Orientation.signs box8145_13_gram16_left 0 0 5 6 (101432490305128) true = box8145_13_gram17_right := by decide +kernel

private def box8145_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram17_left.bind (run row8145Orientation.signs 2 0x82a5a265))).map Grid.toRows)
private def box8145_13_gram18_run0 : Option (Grid 12) := box8145_13_gram18_run0Rows.map Grid.ofRows
private theorem box8145_13_gram18_run0_eq : (box8145_13_gram17_left.bind (run row8145Orientation.signs 2 0x82a5a265)) = box8145_13_gram18_run0 := by decide +kernel

private theorem box8145_13_gram18_run : box8145_13_gram17_left.bind (run row8145Orientation.signs 2 0x82a5a265) = box8145_13_gram18_run0 :=
  box8145_13_gram18_run0_eq

private def box8145_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram18_run0 0 0 1 5 (140003622414218) false).map Grid.toRows)
private def box8145_13_gram18_left : Option (Grid 12) := box8145_13_gram18_leftRows.map Grid.ofRows
private theorem box8145_13_gram18_left_eq : splitChild? row8145Orientation.signs box8145_13_gram18_run0 0 0 1 5 (140003622414218) false = box8145_13_gram18_left := by decide +kernel

private def box8145_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram18_run0 0 0 1 5 (140003622414218) true).map Grid.toRows)
private def box8145_13_gram18_right : Option (Grid 12) := box8145_13_gram18_rightRows.map Grid.ofRows
private theorem box8145_13_gram18_right_eq : splitChild? row8145Orientation.signs box8145_13_gram18_run0 0 0 1 5 (140003622414218) true = box8145_13_gram18_right := by decide +kernel

private theorem box8145_13_gram19_run : box8145_13_gram18_left.bind (run row8145Orientation.signs 0 0x0) = box8145_13_gram18_left :=
  run_from_zero row8145Orientation.signs 0 box8145_13_gram18_left

private def box8145_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram18_left 0 0 4 5 (65042099833396) false).map Grid.toRows)
private def box8145_13_gram19_left : Option (Grid 12) := box8145_13_gram19_leftRows.map Grid.ofRows
private theorem box8145_13_gram19_left_eq : splitChild? row8145Orientation.signs box8145_13_gram18_left 0 0 4 5 (65042099833396) false = box8145_13_gram19_left := by decide +kernel

private def box8145_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram18_left 0 0 4 5 (65042099833396) true).map Grid.toRows)
private def box8145_13_gram19_right : Option (Grid 12) := box8145_13_gram19_rightRows.map Grid.ofRows
private theorem box8145_13_gram19_right_eq : splitChild? row8145Orientation.signs box8145_13_gram18_left 0 0 4 5 (65042099833396) true = box8145_13_gram19_right := by decide +kernel

private def box8145_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram19_left.bind (run row8145Orientation.signs 3 0x925482545041))).map Grid.toRows)
private def box8145_13_gram20_run0 : Option (Grid 12) := box8145_13_gram20_run0Rows.map Grid.ofRows
private theorem box8145_13_gram20_run0_eq : (box8145_13_gram19_left.bind (run row8145Orientation.signs 3 0x925482545041)) = box8145_13_gram20_run0 := by decide +kernel

private theorem box8145_13_gram20_run : box8145_13_gram19_left.bind (run row8145Orientation.signs 3 0x925482545041) = box8145_13_gram20_run0 :=
  box8145_13_gram20_run0_eq

private def box8145_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram20_run0 0 0 5 6 (64557391203728) false).map Grid.toRows)
private def box8145_13_gram20_left : Option (Grid 12) := box8145_13_gram20_leftRows.map Grid.ofRows
private theorem box8145_13_gram20_left_eq : splitChild? row8145Orientation.signs box8145_13_gram20_run0 0 0 5 6 (64557391203728) false = box8145_13_gram20_left := by decide +kernel

private def box8145_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram20_run0 0 0 5 6 (64557391203728) true).map Grid.toRows)
private def box8145_13_gram20_right : Option (Grid 12) := box8145_13_gram20_rightRows.map Grid.ofRows
private theorem box8145_13_gram20_right_eq : splitChild? row8145Orientation.signs box8145_13_gram20_run0 0 0 5 6 (64557391203728) true = box8145_13_gram20_right := by decide +kernel

private def box8145_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram20_left.bind (run row8145Orientation.signs 1 0xa652))).map Grid.toRows)
private def box8145_13_gram21_run0 : Option (Grid 12) := box8145_13_gram21_run0Rows.map Grid.ofRows
private theorem box8145_13_gram21_run0_eq : (box8145_13_gram20_left.bind (run row8145Orientation.signs 1 0xa652)) = box8145_13_gram21_run0 := by decide +kernel

private theorem box8145_13_gram21_run : box8145_13_gram20_left.bind (run row8145Orientation.signs 1 0xa652) = box8145_13_gram21_run0 :=
  box8145_13_gram21_run0_eq

def box8145_13_gram21 : Tree 12 := .close 1 0xa652
private theorem box8145_13_gram21_checked : box8145_13_gram21.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box8145_13_gram21_run (by decide +kernel)

private def box8145_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram20_right.bind (run row8145Orientation.signs 2 0x82a9a265))).map Grid.toRows)
private def box8145_13_gram22_run0 : Option (Grid 12) := box8145_13_gram22_run0Rows.map Grid.ofRows
private theorem box8145_13_gram22_run0_eq : (box8145_13_gram20_right.bind (run row8145Orientation.signs 2 0x82a9a265)) = box8145_13_gram22_run0 := by decide +kernel

private theorem box8145_13_gram22_run : box8145_13_gram20_right.bind (run row8145Orientation.signs 2 0x82a9a265) = box8145_13_gram22_run0 :=
  box8145_13_gram22_run0_eq

private def box8145_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram22_run0 0 0 1 5 (105525440703540) false).map Grid.toRows)
private def box8145_13_gram22_left : Option (Grid 12) := box8145_13_gram22_leftRows.map Grid.ofRows
private theorem box8145_13_gram22_left_eq : splitChild? row8145Orientation.signs box8145_13_gram22_run0 0 0 1 5 (105525440703540) false = box8145_13_gram22_left := by decide +kernel

private def box8145_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram22_run0 0 0 1 5 (105525440703540) true).map Grid.toRows)
private def box8145_13_gram22_right : Option (Grid 12) := box8145_13_gram22_rightRows.map Grid.ofRows
private theorem box8145_13_gram22_right_eq : splitChild? row8145Orientation.signs box8145_13_gram22_run0 0 0 1 5 (105525440703540) true = box8145_13_gram22_right := by decide +kernel

private def box8145_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram22_left.bind (run row8145Orientation.signs 20 0x40515042405150424051214050424051504240515042405150424051504240512154a15250424051))).map Grid.toRows)
private def box8145_13_gram23_run0 : Option (Grid 12) := box8145_13_gram23_run0Rows.map Grid.ofRows
private theorem box8145_13_gram23_run0_eq : (box8145_13_gram22_left.bind (run row8145Orientation.signs 20 0x40515042405150424051214050424051504240515042405150424051504240512154a15250424051)) = box8145_13_gram23_run0 := by decide +kernel

private theorem box8145_13_gram23_run : box8145_13_gram22_left.bind (run row8145Orientation.signs 20 0x40515042405150424051214050424051504240515042405150424051504240512154a15250424051) = box8145_13_gram23_run0 :=
  box8145_13_gram23_run0_eq

private def box8145_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram23_run0 0 0 4 5 (46362195967862) false).map Grid.toRows)
private def box8145_13_gram23_left : Option (Grid 12) := box8145_13_gram23_leftRows.map Grid.ofRows
private theorem box8145_13_gram23_left_eq : splitChild? row8145Orientation.signs box8145_13_gram23_run0 0 0 4 5 (46362195967862) false = box8145_13_gram23_left := by decide +kernel

private def box8145_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram23_run0 0 0 4 5 (46362195967862) true).map Grid.toRows)
private def box8145_13_gram23_right : Option (Grid 12) := box8145_13_gram23_rightRows.map Grid.ofRows
private theorem box8145_13_gram23_right_eq : splitChild? row8145Orientation.signs box8145_13_gram23_run0 0 0 4 5 (46362195967862) true = box8145_13_gram23_right := by decide +kernel

private def box8145_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram23_left.bind (run row8145Orientation.signs 26 0xa39797a3a97393a2a3929382a362932163212130321082a993b763b7a387b3859254915421548342934153415340531043103210))).map Grid.toRows)
private def box8145_13_gram24_run0 : Option (Grid 12) := box8145_13_gram24_run0Rows.map Grid.ofRows
private theorem box8145_13_gram24_run0_eq : (box8145_13_gram23_left.bind (run row8145Orientation.signs 26 0xa39797a3a97393a2a3929382a362932163212130321082a993b763b7a387b3859254915421548342934153415340531043103210)) = box8145_13_gram24_run0 := by decide +kernel

private theorem box8145_13_gram24_run : box8145_13_gram23_left.bind (run row8145Orientation.signs 26 0xa39797a3a97393a2a3929382a362932163212130321082a993b763b7a387b3859254915421548342934153415340531043103210) = box8145_13_gram24_run0 :=
  box8145_13_gram24_run0_eq

def box8145_13_gram24 : Tree 12 := .close 26 0xa39797a3a97393a2a3929382a362932163212130321082a993b763b7a387b3859254915421548342934153415340531043103210
private theorem box8145_13_gram24_checked : box8145_13_gram24.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box8145_13_gram24_run (by decide +kernel)

private def box8145_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram23_right.bind (run row8145Orientation.signs 24 0xa39797a3a973a3929382a35193215310321082a993b7a387b38592549154215483425042405193415341531043103210))).map Grid.toRows)
private def box8145_13_gram25_run0 : Option (Grid 12) := box8145_13_gram25_run0Rows.map Grid.ofRows
private theorem box8145_13_gram25_run0_eq : (box8145_13_gram23_right.bind (run row8145Orientation.signs 24 0xa39797a3a973a3929382a35193215310321082a993b7a387b38592549154215483425042405193415341531043103210)) = box8145_13_gram25_run0 := by decide +kernel

private theorem box8145_13_gram25_run : box8145_13_gram23_right.bind (run row8145Orientation.signs 24 0xa39797a3a973a3929382a35193215310321082a993b7a387b38592549154215483425042405193415341531043103210) = box8145_13_gram25_run0 :=
  box8145_13_gram25_run0_eq

def box8145_13_gram25 : Tree 12 := .close 24 0xa39797a3a973a3929382a35193215310321082a993b7a387b38592549154215483425042405193415341531043103210
private theorem box8145_13_gram25_checked : box8145_13_gram25.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box8145_13_gram25_run (by decide +kernel)

def box8145_13_gram23 : Tree 12 := .split 20 0x40515042405150424051214050424051504240515042405150424051504240512154a15250424051 4 5 (46362195967862) box8145_13_gram24 box8145_13_gram25
private theorem box8145_13_gram23_checked : box8145_13_gram23.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box8145_13_gram23_run box8145_13_gram23_left_eq box8145_13_gram23_right_eq box8145_13_gram24_checked box8145_13_gram25_checked

private def box8145_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram22_right.bind (run row8145Orientation.signs 32 0xa09890a770a3a0738073a35253417041713053104310321070a990a7a392a0525042905140519341504170317130a32070a993b7b387b3858065a0526052834250428032905160514051504153104310a3878342504240518241504121304310321081925042405190412130321091542154504240515041))).map Grid.toRows)
private def box8145_13_gram26_run0 : Option (Grid 12) := box8145_13_gram26_run0Rows.map Grid.ofRows
private theorem box8145_13_gram26_run0_eq : (box8145_13_gram22_right.bind (run row8145Orientation.signs 32 0xa09890a770a3a0738073a35253417041713053104310321070a990a7a392a0525042905140519341504170317130a32070a993b7b387b3858065a0526052834250428032905160514051504153104310a3878342504240518241504121304310321081925042405190412130321091542154504240515041)) = box8145_13_gram26_run0 := by decide +kernel

private def box8145_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram26_run0.bind (run row8145Orientation.signs 28 0xa09890a770a3a0738073a35253417041713053104310321070a990a7a392a0525042905140519341504170317130a32070a993b7b387b385))).map Grid.toRows)
private def box8145_13_gram26_run32 : Option (Grid 12) := box8145_13_gram26_run32Rows.map Grid.ofRows
private theorem box8145_13_gram26_run32_eq : (box8145_13_gram26_run0.bind (run row8145Orientation.signs 28 0xa09890a770a3a0738073a35253417041713053104310321070a990a7a392a0525042905140519341504170317130a32070a993b7b387b385)) = box8145_13_gram26_run32 := by decide +kernel

private theorem box8145_13_gram26_run : box8145_13_gram22_right.bind (run row8145Orientation.signs 60 0xa09890a770a3a0738073a35253417041713053104310321070a990a7a392a0525042905140519341504170317130a32070a993b7b387b3858065a0526052834250428032905160514051504153104310a3878342504240518241504121304310321081925042405190412130321091542154504240515041) = box8145_13_gram26_run32 :=
  run_from_eq row8145Orientation.signs 32 28 0xa09890a770a3a0738073a35253417041713053104310321070a990a7a392a0525042905140519341504170317130a32070a993b7b387b3858065a0526052834250428032905160514051504153104310a3878342504240518241504121304310321081925042405190412130321091542154504240515041 box8145_13_gram26_run0_eq (box8145_13_gram26_run32_eq)

def box8145_13_gram26 : Tree 12 := .close 60 0xa09890a770a3a0738073a35253417041713053104310321070a990a7a392a0525042905140519341504170317130a32070a993b7b387b3858065a0526052834250428032905160514051504153104310a3878342504240518241504121304310321081925042405190412130321091542154504240515041
private theorem box8145_13_gram26_checked : box8145_13_gram26.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box8145_13_gram26_run (by decide +kernel)

def box8145_13_gram22 : Tree 12 := .split 2 0x82a9a265 1 5 (105525440703540) box8145_13_gram23 box8145_13_gram26
private theorem box8145_13_gram22_checked : box8145_13_gram22.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box8145_13_gram22_run box8145_13_gram22_left_eq box8145_13_gram22_right_eq box8145_13_gram23_checked box8145_13_gram26_checked

def box8145_13_gram20 : Tree 12 := .split 3 0x925482545041 5 6 (64557391203728) box8145_13_gram21 box8145_13_gram22
private theorem box8145_13_gram20_checked : box8145_13_gram20.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box8145_13_gram20_run box8145_13_gram20_left_eq box8145_13_gram20_right_eq box8145_13_gram21_checked box8145_13_gram22_checked

private def box8145_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram19_right.bind (run row8145Orientation.signs 32 0x32b7b38572434382532153203210b298729853878342824143215021213043103210218481922130321072a975a8218472648192854282a974b8b465925482549154))).map Grid.toRows)
private def box8145_13_gram27_run0 : Option (Grid 12) := box8145_13_gram27_run0Rows.map Grid.ofRows
private theorem box8145_13_gram27_run0_eq : (box8145_13_gram19_right.bind (run row8145Orientation.signs 32 0x32b7b38572434382532153203210b298729853878342824143215021213043103210218481922130321072a975a8218472648192854282a974b8b465925482549154)) = box8145_13_gram27_run0 := by decide +kernel

private def box8145_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram27_run0.bind (run row8145Orientation.signs 1 0x32b7))).map Grid.toRows)
private def box8145_13_gram27_run32 : Option (Grid 12) := box8145_13_gram27_run32Rows.map Grid.ofRows
private theorem box8145_13_gram27_run32_eq : (box8145_13_gram27_run0.bind (run row8145Orientation.signs 1 0x32b7)) = box8145_13_gram27_run32 := by decide +kernel

private theorem box8145_13_gram27_run : box8145_13_gram19_right.bind (run row8145Orientation.signs 33 0x32b7b38572434382532153203210b298729853878342824143215021213043103210218481922130321072a975a8218472648192854282a974b8b465925482549154) = box8145_13_gram27_run32 :=
  run_from_eq row8145Orientation.signs 32 1 0x32b7b38572434382532153203210b298729853878342824143215021213043103210218481922130321072a975a8218472648192854282a974b8b465925482549154 box8145_13_gram27_run0_eq (box8145_13_gram27_run32_eq)

def box8145_13_gram27 : Tree 12 := .close 33 0x32b7b38572434382532153203210b298729853878342824143215021213043103210218481922130321072a975a8218472648192854282a974b8b465925482549154
private theorem box8145_13_gram27_checked : box8145_13_gram27.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box8145_13_gram27_run (by decide +kernel)

def box8145_13_gram19 : Tree 12 := .split 0 0x0 4 5 (65042099833396) box8145_13_gram20 box8145_13_gram27
private theorem box8145_13_gram19_checked : box8145_13_gram19.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box8145_13_gram19_run box8145_13_gram19_left_eq box8145_13_gram19_right_eq box8145_13_gram20_checked box8145_13_gram27_checked

private def box8145_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram18_right.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_13_gram28_run0 : Option (Grid 12) := box8145_13_gram28_run0Rows.map Grid.ofRows
private theorem box8145_13_gram28_run0_eq : (box8145_13_gram18_right.bind (run row8145Orientation.signs 1 0x5041)) = box8145_13_gram28_run0 := by decide +kernel

private theorem box8145_13_gram28_run : box8145_13_gram18_right.bind (run row8145Orientation.signs 1 0x5041) = box8145_13_gram28_run0 :=
  box8145_13_gram28_run0_eq

private def box8145_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram28_run0 0 0 4 5 (65042099833396) false).map Grid.toRows)
private def box8145_13_gram28_left : Option (Grid 12) := box8145_13_gram28_leftRows.map Grid.ofRows
private theorem box8145_13_gram28_left_eq : splitChild? row8145Orientation.signs box8145_13_gram28_run0 0 0 4 5 (65042099833396) false = box8145_13_gram28_left := by decide +kernel

private def box8145_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram28_run0 0 0 4 5 (65042099833396) true).map Grid.toRows)
private def box8145_13_gram28_right : Option (Grid 12) := box8145_13_gram28_rightRows.map Grid.ofRows
private theorem box8145_13_gram28_right_eq : splitChild? row8145Orientation.signs box8145_13_gram28_run0 0 0 4 5 (65042099833396) true = box8145_13_gram28_right := by decide +kernel

private def box8145_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram28_left.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_13_gram29_run0 : Option (Grid 12) := box8145_13_gram29_run0Rows.map Grid.ofRows
private theorem box8145_13_gram29_run0_eq : (box8145_13_gram28_left.bind (run row8145Orientation.signs 1 0x5041)) = box8145_13_gram29_run0 := by decide +kernel

private theorem box8145_13_gram29_run : box8145_13_gram28_left.bind (run row8145Orientation.signs 1 0x5041) = box8145_13_gram29_run0 :=
  box8145_13_gram29_run0_eq

private def box8145_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram29_run0 0 0 5 6 (64557391203728) false).map Grid.toRows)
private def box8145_13_gram29_left : Option (Grid 12) := box8145_13_gram29_leftRows.map Grid.ofRows
private theorem box8145_13_gram29_left_eq : splitChild? row8145Orientation.signs box8145_13_gram29_run0 0 0 5 6 (64557391203728) false = box8145_13_gram29_left := by decide +kernel

private def box8145_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram29_run0 0 0 5 6 (64557391203728) true).map Grid.toRows)
private def box8145_13_gram29_right : Option (Grid 12) := box8145_13_gram29_rightRows.map Grid.ofRows
private theorem box8145_13_gram29_right_eq : splitChild? row8145Orientation.signs box8145_13_gram29_run0 0 0 5 6 (64557391203728) true = box8145_13_gram29_right := by decide +kernel

private def box8145_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram29_left.bind (run row8145Orientation.signs 1 0xa652))).map Grid.toRows)
private def box8145_13_gram30_run0 : Option (Grid 12) := box8145_13_gram30_run0Rows.map Grid.ofRows
private theorem box8145_13_gram30_run0_eq : (box8145_13_gram29_left.bind (run row8145Orientation.signs 1 0xa652)) = box8145_13_gram30_run0 := by decide +kernel

private theorem box8145_13_gram30_run : box8145_13_gram29_left.bind (run row8145Orientation.signs 1 0xa652) = box8145_13_gram30_run0 :=
  box8145_13_gram30_run0_eq

def box8145_13_gram30 : Tree 12 := .close 1 0xa652
private theorem box8145_13_gram30_checked : box8145_13_gram30.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box8145_13_gram30_run (by decide +kernel)

private theorem box8145_13_gram31_run : box8145_13_gram29_right.bind (run row8145Orientation.signs 0 0x0) = box8145_13_gram29_right :=
  run_from_zero row8145Orientation.signs 0 box8145_13_gram29_right

private def box8145_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram29_right 0 0 1 5 (174481804124895) false).map Grid.toRows)
private def box8145_13_gram31_left : Option (Grid 12) := box8145_13_gram31_leftRows.map Grid.ofRows
private theorem box8145_13_gram31_left_eq : splitChild? row8145Orientation.signs box8145_13_gram29_right 0 0 1 5 (174481804124895) false = box8145_13_gram31_left := by decide +kernel

private def box8145_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram29_right 0 0 1 5 (174481804124895) true).map Grid.toRows)
private def box8145_13_gram31_right : Option (Grid 12) := box8145_13_gram31_rightRows.map Grid.ofRows
private theorem box8145_13_gram31_right_eq : splitChild? row8145Orientation.signs box8145_13_gram29_right 0 0 1 5 (174481804124895) true = box8145_13_gram31_right := by decide +kernel

private def box8145_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram31_left.bind (run row8145Orientation.signs 7 0x5410405250424051504150424051))).map Grid.toRows)
private def box8145_13_gram32_run0 : Option (Grid 12) := box8145_13_gram32_run0Rows.map Grid.ofRows
private theorem box8145_13_gram32_run0_eq : (box8145_13_gram31_left.bind (run row8145Orientation.signs 7 0x5410405250424051504150424051)) = box8145_13_gram32_run0 := by decide +kernel

private theorem box8145_13_gram32_run : box8145_13_gram31_left.bind (run row8145Orientation.signs 7 0x5410405250424051504150424051) = box8145_13_gram32_run0 :=
  box8145_13_gram32_run0_eq

def box8145_13_gram32 : Tree 12 := .close 7 0x5410405250424051504150424051
private theorem box8145_13_gram32_checked : box8145_13_gram32.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box8145_13_gram32_run (by decide +kernel)

private def box8145_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram31_right.bind (run row8145Orientation.signs 3 0x541040525041))).map Grid.toRows)
private def box8145_13_gram33_run0 : Option (Grid 12) := box8145_13_gram33_run0Rows.map Grid.ofRows
private theorem box8145_13_gram33_run0_eq : (box8145_13_gram31_right.bind (run row8145Orientation.signs 3 0x541040525041)) = box8145_13_gram33_run0 := by decide +kernel

private theorem box8145_13_gram33_run : box8145_13_gram31_right.bind (run row8145Orientation.signs 3 0x541040525041) = box8145_13_gram33_run0 :=
  box8145_13_gram33_run0_eq

def box8145_13_gram33 : Tree 12 := .close 3 0x541040525041
private theorem box8145_13_gram33_checked : box8145_13_gram33.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box8145_13_gram33_run (by decide +kernel)

def box8145_13_gram31 : Tree 12 := .split 0 0x0 1 5 (174481804124895) box8145_13_gram32 box8145_13_gram33
private theorem box8145_13_gram31_checked : box8145_13_gram31.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box8145_13_gram31_run box8145_13_gram31_left_eq box8145_13_gram31_right_eq box8145_13_gram32_checked box8145_13_gram33_checked

def box8145_13_gram29 : Tree 12 := .split 1 0x5041 5 6 (64557391203728) box8145_13_gram30 box8145_13_gram31
private theorem box8145_13_gram29_checked : box8145_13_gram29.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box8145_13_gram29_run box8145_13_gram29_left_eq box8145_13_gram29_right_eq box8145_13_gram30_checked box8145_13_gram31_checked

private def box8145_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram28_right.bind (run row8145Orientation.signs 1 0x8254))).map Grid.toRows)
private def box8145_13_gram34_run0 : Option (Grid 12) := box8145_13_gram34_run0Rows.map Grid.ofRows
private theorem box8145_13_gram34_run0_eq : (box8145_13_gram28_right.bind (run row8145Orientation.signs 1 0x8254)) = box8145_13_gram34_run0 := by decide +kernel

private theorem box8145_13_gram34_run : box8145_13_gram28_right.bind (run row8145Orientation.signs 1 0x8254) = box8145_13_gram34_run0 :=
  box8145_13_gram34_run0_eq

private def box8145_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram34_run0 0 0 5 6 (64557391203728) false).map Grid.toRows)
private def box8145_13_gram34_left : Option (Grid 12) := box8145_13_gram34_leftRows.map Grid.ofRows
private theorem box8145_13_gram34_left_eq : splitChild? row8145Orientation.signs box8145_13_gram34_run0 0 0 5 6 (64557391203728) false = box8145_13_gram34_left := by decide +kernel

private def box8145_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram34_run0 0 0 5 6 (64557391203728) true).map Grid.toRows)
private def box8145_13_gram34_right : Option (Grid 12) := box8145_13_gram34_rightRows.map Grid.ofRows
private theorem box8145_13_gram34_right_eq : splitChild? row8145Orientation.signs box8145_13_gram34_run0 0 0 5 6 (64557391203728) true = box8145_13_gram34_right := by decide +kernel

private def box8145_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram34_left.bind (run row8145Orientation.signs 1 0xa652))).map Grid.toRows)
private def box8145_13_gram35_run0 : Option (Grid 12) := box8145_13_gram35_run0Rows.map Grid.ofRows
private theorem box8145_13_gram35_run0_eq : (box8145_13_gram34_left.bind (run row8145Orientation.signs 1 0xa652)) = box8145_13_gram35_run0 := by decide +kernel

private theorem box8145_13_gram35_run : box8145_13_gram34_left.bind (run row8145Orientation.signs 1 0xa652) = box8145_13_gram35_run0 :=
  box8145_13_gram35_run0_eq

def box8145_13_gram35 : Tree 12 := .close 1 0xa652
private theorem box8145_13_gram35_checked : box8145_13_gram35.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box8145_13_gram35_run (by decide +kernel)

private def box8145_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram34_right.bind (run row8145Orientation.signs 19 0x42a6a45242a6a45242a6a45242a6a45242a6a45242a6a45242a6a45242a6a452a4b8b465a265))).map Grid.toRows)
private def box8145_13_gram36_run0 : Option (Grid 12) := box8145_13_gram36_run0Rows.map Grid.ofRows
private theorem box8145_13_gram36_run0_eq : (box8145_13_gram34_right.bind (run row8145Orientation.signs 19 0x42a6a45242a6a45242a6a45242a6a45242a6a45242a6a45242a6a45242a6a452a4b8b465a265)) = box8145_13_gram36_run0 := by decide +kernel

private theorem box8145_13_gram36_run : box8145_13_gram34_right.bind (run row8145Orientation.signs 19 0x42a6a45242a6a45242a6a45242a6a45242a6a45242a6a45242a6a45242a6a452a4b8b465a265) = box8145_13_gram36_run0 :=
  box8145_13_gram36_run0_eq

private def box8145_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram36_run0 0 0 1 5 (174481804124895) false).map Grid.toRows)
private def box8145_13_gram36_left : Option (Grid 12) := box8145_13_gram36_leftRows.map Grid.ofRows
private theorem box8145_13_gram36_left_eq : splitChild? row8145Orientation.signs box8145_13_gram36_run0 0 0 1 5 (174481804124895) false = box8145_13_gram36_left := by decide +kernel

private def box8145_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram36_run0 0 0 1 5 (174481804124895) true).map Grid.toRows)
private def box8145_13_gram36_right : Option (Grid 12) := box8145_13_gram36_rightRows.map Grid.ofRows
private theorem box8145_13_gram36_right_eq : splitChild? row8145Orientation.signs box8145_13_gram36_run0 0 0 1 5 (174481804124895) true = box8145_13_gram36_right := by decide +kernel

private def box8145_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram36_left.bind (run row8145Orientation.signs 32 0x983293212130321093a793872184a3928192a3628342934121306320321093872184819221303210218481926052834221304310321021848192405121303210a38742a621848192a45283425042405121304310321082a992549154215450424051))).map Grid.toRows)
private def box8145_13_gram37_run0 : Option (Grid 12) := box8145_13_gram37_run0Rows.map Grid.ofRows
private theorem box8145_13_gram37_run0_eq : (box8145_13_gram36_left.bind (run row8145Orientation.signs 32 0x983293212130321093a793872184a3928192a3628342934121306320321093872184819221303210218481926052834221304310321021848192405121303210a38742a621848192a45283425042405121304310321082a992549154215450424051)) = box8145_13_gram37_run0 := by decide +kernel

private def box8145_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram37_run0.bind (run row8145Orientation.signs 17 0x983293212130321093a793872184a3928192a3628342934121306320321093872184))).map Grid.toRows)
private def box8145_13_gram37_run32 : Option (Grid 12) := box8145_13_gram37_run32Rows.map Grid.ofRows
private theorem box8145_13_gram37_run32_eq : (box8145_13_gram37_run0.bind (run row8145Orientation.signs 17 0x983293212130321093a793872184a3928192a3628342934121306320321093872184)) = box8145_13_gram37_run32 := by decide +kernel

private theorem box8145_13_gram37_run : box8145_13_gram36_left.bind (run row8145Orientation.signs 49 0x983293212130321093a793872184a3928192a3628342934121306320321093872184819221303210218481926052834221304310321021848192405121303210a38742a621848192a45283425042405121304310321082a992549154215450424051) = box8145_13_gram37_run32 :=
  run_from_eq row8145Orientation.signs 32 17 0x983293212130321093a793872184a3928192a3628342934121306320321093872184819221303210218481926052834221304310321021848192405121303210a38742a621848192a45283425042405121304310321082a992549154215450424051 box8145_13_gram37_run0_eq (box8145_13_gram37_run32_eq)

def box8145_13_gram37 : Tree 12 := .close 49 0x983293212130321093a793872184a3928192a3628342934121306320321093872184819221303210218481926052834221304310321021848192405121303210a38742a621848192a45283425042405121304310321082a992549154215450424051
private theorem box8145_13_gram37_checked : box8145_13_gram37.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box8145_13_gram37_run (by decide +kernel)

private def box8145_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram36_right.bind (run row8145Orientation.signs 31 0x93a2938293212130321093ba93a7a3872184a3928192a36283429341932121306320431032108352605285424051504121305310321082a9925491542154))).map Grid.toRows)
private def box8145_13_gram38_run0 : Option (Grid 12) := box8145_13_gram38_run0Rows.map Grid.ofRows
private theorem box8145_13_gram38_run0_eq : (box8145_13_gram36_right.bind (run row8145Orientation.signs 31 0x93a2938293212130321093ba93a7a3872184a3928192a36283429341932121306320431032108352605285424051504121305310321082a9925491542154)) = box8145_13_gram38_run0 := by decide +kernel

private theorem box8145_13_gram38_run : box8145_13_gram36_right.bind (run row8145Orientation.signs 31 0x93a2938293212130321093ba93a7a3872184a3928192a36283429341932121306320431032108352605285424051504121305310321082a9925491542154) = box8145_13_gram38_run0 :=
  box8145_13_gram38_run0_eq

def box8145_13_gram38 : Tree 12 := .close 31 0x93a2938293212130321093ba93a7a3872184a3928192a36283429341932121306320431032108352605285424051504121305310321082a9925491542154
private theorem box8145_13_gram38_checked : box8145_13_gram38.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box8145_13_gram38_run (by decide +kernel)

def box8145_13_gram36 : Tree 12 := .split 19 0x42a6a45242a6a45242a6a45242a6a45242a6a45242a6a45242a6a45242a6a452a4b8b465a265 1 5 (174481804124895) box8145_13_gram37 box8145_13_gram38
private theorem box8145_13_gram36_checked : box8145_13_gram36.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box8145_13_gram36_run box8145_13_gram36_left_eq box8145_13_gram36_right_eq box8145_13_gram37_checked box8145_13_gram38_checked

def box8145_13_gram34 : Tree 12 := .split 1 0x8254 5 6 (64557391203728) box8145_13_gram35 box8145_13_gram36
private theorem box8145_13_gram34_checked : box8145_13_gram34.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box8145_13_gram34_run box8145_13_gram34_left_eq box8145_13_gram34_right_eq box8145_13_gram35_checked box8145_13_gram36_checked

def box8145_13_gram28 : Tree 12 := .split 1 0x5041 4 5 (65042099833396) box8145_13_gram29 box8145_13_gram34
private theorem box8145_13_gram28_checked : box8145_13_gram28.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box8145_13_gram28_run box8145_13_gram28_left_eq box8145_13_gram28_right_eq box8145_13_gram29_checked box8145_13_gram34_checked

def box8145_13_gram18 : Tree 12 := .split 2 0x82a5a265 1 5 (140003622414218) box8145_13_gram19 box8145_13_gram28
private theorem box8145_13_gram18_checked : box8145_13_gram18.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box8145_13_gram18_run box8145_13_gram18_left_eq box8145_13_gram18_right_eq box8145_13_gram19_checked box8145_13_gram28_checked

private def box8145_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram17_right.bind (run row8145Orientation.signs 6 0x96b8a4b874b8b46575648654))).map Grid.toRows)
private def box8145_13_gram39_run0 : Option (Grid 12) := box8145_13_gram39_run0Rows.map Grid.ofRows
private theorem box8145_13_gram39_run0_eq : (box8145_13_gram17_right.bind (run row8145Orientation.signs 6 0x96b8a4b874b8b46575648654)) = box8145_13_gram39_run0 := by decide +kernel

private theorem box8145_13_gram39_run : box8145_13_gram17_right.bind (run row8145Orientation.signs 6 0x96b8a4b874b8b46575648654) = box8145_13_gram39_run0 :=
  box8145_13_gram39_run0_eq

private def box8145_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram39_run0 0 0 1 5 (140003622414218) false).map Grid.toRows)
private def box8145_13_gram39_left : Option (Grid 12) := box8145_13_gram39_leftRows.map Grid.ofRows
private theorem box8145_13_gram39_left_eq : splitChild? row8145Orientation.signs box8145_13_gram39_run0 0 0 1 5 (140003622414218) false = box8145_13_gram39_left := by decide +kernel

private def box8145_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram39_run0 0 0 1 5 (140003622414218) true).map Grid.toRows)
private def box8145_13_gram39_right : Option (Grid 12) := box8145_13_gram39_rightRows.map Grid.ofRows
private theorem box8145_13_gram39_right_eq : splitChild? row8145Orientation.signs box8145_13_gram39_run0 0 0 1 5 (140003622414218) true = box8145_13_gram39_right := by decide +kernel

private theorem box8145_13_gram40_run : box8145_13_gram39_left.bind (run row8145Orientation.signs 0 0x0) = box8145_13_gram39_left :=
  run_from_zero row8145Orientation.signs 0 box8145_13_gram39_left

private def box8145_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram39_left 0 0 5 6 (138307589406528) false).map Grid.toRows)
private def box8145_13_gram40_left : Option (Grid 12) := box8145_13_gram40_leftRows.map Grid.ofRows
private theorem box8145_13_gram40_left_eq : splitChild? row8145Orientation.signs box8145_13_gram39_left 0 0 5 6 (138307589406528) false = box8145_13_gram40_left := by decide +kernel

private def box8145_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram39_left 0 0 5 6 (138307589406528) true).map Grid.toRows)
private def box8145_13_gram40_right : Option (Grid 12) := box8145_13_gram40_rightRows.map Grid.ofRows
private theorem box8145_13_gram40_right_eq : splitChild? row8145Orientation.signs box8145_13_gram39_left 0 0 5 6 (138307589406528) true = box8145_13_gram40_right := by decide +kernel

private def box8145_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram40_left.bind (run row8145Orientation.signs 6 0x82a686b942a696a572a5a265))).map Grid.toRows)
private def box8145_13_gram41_run0 : Option (Grid 12) := box8145_13_gram41_run0Rows.map Grid.ofRows
private theorem box8145_13_gram41_run0_eq : (box8145_13_gram40_left.bind (run row8145Orientation.signs 6 0x82a686b942a696a572a5a265)) = box8145_13_gram41_run0 := by decide +kernel

private theorem box8145_13_gram41_run : box8145_13_gram40_left.bind (run row8145Orientation.signs 6 0x82a686b942a696a572a5a265) = box8145_13_gram41_run0 :=
  box8145_13_gram41_run0_eq

private def box8145_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram41_run0 0 0 1 5 (105525440703540) false).map Grid.toRows)
private def box8145_13_gram41_left : Option (Grid 12) := box8145_13_gram41_leftRows.map Grid.ofRows
private theorem box8145_13_gram41_left_eq : splitChild? row8145Orientation.signs box8145_13_gram41_run0 0 0 1 5 (105525440703540) false = box8145_13_gram41_left := by decide +kernel

private def box8145_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram41_run0 0 0 1 5 (105525440703540) true).map Grid.toRows)
private def box8145_13_gram41_right : Option (Grid 12) := box8145_13_gram41_rightRows.map Grid.ofRows
private theorem box8145_13_gram41_right_eq : splitChild? row8145Orientation.signs box8145_13_gram41_run0 0 0 1 5 (105525440703540) true = box8145_13_gram41_right := by decide +kernel

private def box8145_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram41_left.bind (run row8145Orientation.signs 13 0x2073724370434382834282414321402121304310321081652165))).map Grid.toRows)
private def box8145_13_gram42_run0 : Option (Grid 12) := box8145_13_gram42_run0Rows.map Grid.ofRows
private theorem box8145_13_gram42_run0_eq : (box8145_13_gram41_left.bind (run row8145Orientation.signs 13 0x2073724370434382834282414321402121304310321081652165)) = box8145_13_gram42_run0 := by decide +kernel

private theorem box8145_13_gram42_run : box8145_13_gram41_left.bind (run row8145Orientation.signs 13 0x2073724370434382834282414321402121304310321081652165) = box8145_13_gram42_run0 :=
  box8145_13_gram42_run0_eq

def box8145_13_gram42 : Tree 12 := .close 13 0x2073724370434382834282414321402121304310321081652165
private theorem box8145_13_gram42_checked : box8145_13_gram42.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box8145_13_gram42_run (by decide +kernel)

private def box8145_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram41_right.bind (run row8145Orientation.signs 16 0x2073724370434382834240518241432121304310321081b5b1652165b1949154))).map Grid.toRows)
private def box8145_13_gram43_run0 : Option (Grid 12) := box8145_13_gram43_run0Rows.map Grid.ofRows
private theorem box8145_13_gram43_run0_eq : (box8145_13_gram41_right.bind (run row8145Orientation.signs 16 0x2073724370434382834240518241432121304310321081b5b1652165b1949154)) = box8145_13_gram43_run0 := by decide +kernel

private theorem box8145_13_gram43_run : box8145_13_gram41_right.bind (run row8145Orientation.signs 16 0x2073724370434382834240518241432121304310321081b5b1652165b1949154) = box8145_13_gram43_run0 :=
  box8145_13_gram43_run0_eq

def box8145_13_gram43 : Tree 12 := .close 16 0x2073724370434382834240518241432121304310321081b5b1652165b1949154
private theorem box8145_13_gram43_checked : box8145_13_gram43.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box8145_13_gram43_run (by decide +kernel)

def box8145_13_gram41 : Tree 12 := .split 6 0x82a686b942a696a572a5a265 1 5 (105525440703540) box8145_13_gram42 box8145_13_gram43
private theorem box8145_13_gram41_checked : box8145_13_gram41.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box8145_13_gram41_run box8145_13_gram41_left_eq box8145_13_gram41_right_eq box8145_13_gram42_checked box8145_13_gram43_checked

private def box8145_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram40_right.bind (run row8145Orientation.signs 1 0x9065))).map Grid.toRows)
private def box8145_13_gram44_run0 : Option (Grid 12) := box8145_13_gram44_run0Rows.map Grid.ofRows
private theorem box8145_13_gram44_run0_eq : (box8145_13_gram40_right.bind (run row8145Orientation.signs 1 0x9065)) = box8145_13_gram44_run0 := by decide +kernel

private theorem box8145_13_gram44_run : box8145_13_gram40_right.bind (run row8145Orientation.signs 1 0x9065) = box8145_13_gram44_run0 :=
  box8145_13_gram44_run0_eq

def box8145_13_gram44 : Tree 12 := .close 1 0x9065
private theorem box8145_13_gram44_checked : box8145_13_gram44.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box8145_13_gram44_run (by decide +kernel)

def box8145_13_gram40 : Tree 12 := .split 0 0x0 5 6 (138307589406528) box8145_13_gram41 box8145_13_gram44
private theorem box8145_13_gram40_checked : box8145_13_gram40.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box8145_13_gram40_run box8145_13_gram40_left_eq box8145_13_gram40_right_eq box8145_13_gram41_checked box8145_13_gram44_checked

private theorem box8145_13_gram45_run : box8145_13_gram39_right.bind (run row8145Orientation.signs 0 0x0) = box8145_13_gram39_right :=
  run_from_zero row8145Orientation.signs 0 box8145_13_gram39_right

private def box8145_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram39_right 0 0 5 6 (138307589406528) false).map Grid.toRows)
private def box8145_13_gram45_left : Option (Grid 12) := box8145_13_gram45_leftRows.map Grid.ofRows
private theorem box8145_13_gram45_left_eq : splitChild? row8145Orientation.signs box8145_13_gram39_right 0 0 5 6 (138307589406528) false = box8145_13_gram45_left := by decide +kernel

private def box8145_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram39_right 0 0 5 6 (138307589406528) true).map Grid.toRows)
private def box8145_13_gram45_right : Option (Grid 12) := box8145_13_gram45_rightRows.map Grid.ofRows
private theorem box8145_13_gram45_right_eq : splitChild? row8145Orientation.signs box8145_13_gram39_right 0 0 5 6 (138307589406528) true = box8145_13_gram45_right := by decide +kernel

private def box8145_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram45_left.bind (run row8145Orientation.signs 4 0x54a682a642a6a265))).map Grid.toRows)
private def box8145_13_gram46_run0 : Option (Grid 12) := box8145_13_gram46_run0Rows.map Grid.ofRows
private theorem box8145_13_gram46_run0_eq : (box8145_13_gram45_left.bind (run row8145Orientation.signs 4 0x54a682a642a6a265)) = box8145_13_gram46_run0 := by decide +kernel

private theorem box8145_13_gram46_run : box8145_13_gram45_left.bind (run row8145Orientation.signs 4 0x54a682a642a6a265) = box8145_13_gram46_run0 :=
  box8145_13_gram46_run0_eq

private def box8145_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram46_run0 0 0 4 5 (61442426527592) false).map Grid.toRows)
private def box8145_13_gram46_left : Option (Grid 12) := box8145_13_gram46_leftRows.map Grid.ofRows
private theorem box8145_13_gram46_left_eq : splitChild? row8145Orientation.signs box8145_13_gram46_run0 0 0 4 5 (61442426527592) false = box8145_13_gram46_left := by decide +kernel

private def box8145_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_13_gram46_run0 0 0 4 5 (61442426527592) true).map Grid.toRows)
private def box8145_13_gram46_right : Option (Grid 12) := box8145_13_gram46_rightRows.map Grid.ofRows
private theorem box8145_13_gram46_right_eq : splitChild? row8145Orientation.signs box8145_13_gram46_run0 0 0 4 5 (61442426527592) true = box8145_13_gram46_right := by decide +kernel

private def box8145_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram46_left.bind (run row8145Orientation.signs 5 0x42102154405251425041))).map Grid.toRows)
private def box8145_13_gram47_run0 : Option (Grid 12) := box8145_13_gram47_run0Rows.map Grid.ofRows
private theorem box8145_13_gram47_run0_eq : (box8145_13_gram46_left.bind (run row8145Orientation.signs 5 0x42102154405251425041)) = box8145_13_gram47_run0 := by decide +kernel

private theorem box8145_13_gram47_run : box8145_13_gram46_left.bind (run row8145Orientation.signs 5 0x42102154405251425041) = box8145_13_gram47_run0 :=
  box8145_13_gram47_run0_eq

def box8145_13_gram47 : Tree 12 := .close 5 0x42102154405251425041
private theorem box8145_13_gram47_checked : box8145_13_gram47.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box8145_13_gram47_run (by decide +kernel)

private def box8145_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram46_right.bind (run row8145Orientation.signs 5 0x85b685a686a586548542))).map Grid.toRows)
private def box8145_13_gram48_run0 : Option (Grid 12) := box8145_13_gram48_run0Rows.map Grid.ofRows
private theorem box8145_13_gram48_run0_eq : (box8145_13_gram46_right.bind (run row8145Orientation.signs 5 0x85b685a686a586548542)) = box8145_13_gram48_run0 := by decide +kernel

private theorem box8145_13_gram48_run : box8145_13_gram46_right.bind (run row8145Orientation.signs 5 0x85b685a686a586548542) = box8145_13_gram48_run0 :=
  box8145_13_gram48_run0_eq

def box8145_13_gram48 : Tree 12 := .close 5 0x85b685a686a586548542
private theorem box8145_13_gram48_checked : box8145_13_gram48.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box8145_13_gram48_run (by decide +kernel)

def box8145_13_gram46 : Tree 12 := .split 4 0x54a682a642a6a265 4 5 (61442426527592) box8145_13_gram47 box8145_13_gram48
private theorem box8145_13_gram46_checked : box8145_13_gram46.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box8145_13_gram46_run box8145_13_gram46_left_eq box8145_13_gram46_right_eq box8145_13_gram47_checked box8145_13_gram48_checked

private def box8145_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram45_right.bind (run row8145Orientation.signs 1 0x9065))).map Grid.toRows)
private def box8145_13_gram49_run0 : Option (Grid 12) := box8145_13_gram49_run0Rows.map Grid.ofRows
private theorem box8145_13_gram49_run0_eq : (box8145_13_gram45_right.bind (run row8145Orientation.signs 1 0x9065)) = box8145_13_gram49_run0 := by decide +kernel

private theorem box8145_13_gram49_run : box8145_13_gram45_right.bind (run row8145Orientation.signs 1 0x9065) = box8145_13_gram49_run0 :=
  box8145_13_gram49_run0_eq

def box8145_13_gram49 : Tree 12 := .close 1 0x9065
private theorem box8145_13_gram49_checked : box8145_13_gram49.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box8145_13_gram49_run (by decide +kernel)

def box8145_13_gram45 : Tree 12 := .split 0 0x0 5 6 (138307589406528) box8145_13_gram46 box8145_13_gram49
private theorem box8145_13_gram45_checked : box8145_13_gram45.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box8145_13_gram45_run box8145_13_gram45_left_eq box8145_13_gram45_right_eq box8145_13_gram46_checked box8145_13_gram49_checked

def box8145_13_gram39 : Tree 12 := .split 6 0x96b8a4b874b8b46575648654 1 5 (140003622414218) box8145_13_gram40 box8145_13_gram45
private theorem box8145_13_gram39_checked : box8145_13_gram39.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box8145_13_gram39_run box8145_13_gram39_left_eq box8145_13_gram39_right_eq box8145_13_gram40_checked box8145_13_gram45_checked

def box8145_13_gram17 : Tree 12 := .split 0 0x0 5 6 (101432490305128) box8145_13_gram18 box8145_13_gram39
private theorem box8145_13_gram17_checked : box8145_13_gram17.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box8145_13_gram17_run box8145_13_gram17_left_eq box8145_13_gram17_right_eq box8145_13_gram18_checked box8145_13_gram39_checked

private def box8145_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_13_gram16_right.bind (run row8145Orientation.signs 11 0x52a882a5a285a2548542a4b882a6b4658654a2548254))).map Grid.toRows)
private def box8145_13_gram50_run0 : Option (Grid 12) := box8145_13_gram50_run0Rows.map Grid.ofRows
private theorem box8145_13_gram50_run0_eq : (box8145_13_gram16_right.bind (run row8145Orientation.signs 11 0x52a882a5a285a2548542a4b882a6b4658654a2548254)) = box8145_13_gram50_run0 := by decide +kernel

private theorem box8145_13_gram50_run : box8145_13_gram16_right.bind (run row8145Orientation.signs 11 0x52a882a5a285a2548542a4b882a6b4658654a2548254) = box8145_13_gram50_run0 :=
  box8145_13_gram50_run0_eq

def box8145_13_gram50 : Tree 12 := .close 11 0x52a882a5a285a2548542a4b882a6b4658654a2548254
private theorem box8145_13_gram50_checked : box8145_13_gram50.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box8145_13_gram50_run (by decide +kernel)

def box8145_13_gram16 : Tree 12 := .split 0 0x0 4 5 (102401907564464) box8145_13_gram17 box8145_13_gram50
private theorem box8145_13_gram16_checked : box8145_13_gram16.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box8145_13_gram16_run box8145_13_gram16_left_eq box8145_13_gram16_right_eq box8145_13_gram17_checked box8145_13_gram50_checked

def box8145_13_gram0 : Tree 12 := .split 49 0xa4b8a798b598b46597ba85ba75ba65ba75b986a985a9a9b8a7b897b896b8a798b59898ba97ba86ba85bab8a9b5a9a9b8b4a8ba98a798b598a498214098ba97ba85bab8a9a9b8ba98a798b5984021214098ba97ba85bab8a9ba98a798b598a9855142 1 5 (71047258992863) box8145_13_gram1 box8145_13_gram16
private theorem box8145_13_gram0_checked : box8145_13_gram0.checkToFrom row8145Orientation.signs (fun _ => false) box8145_13_start = true :=
  Tree.checkToFrom_split_eq box8145_13_gram0_run box8145_13_gram0_left_eq box8145_13_gram0_right_eq box8145_13_gram1_checked box8145_13_gram16_checked

def box8145_13 : CoherenceTree 12 := .box box8145_13_gram0

theorem box8145_13_checked : box8145_13.withAngles row8145Pattern row8145Orientation.signs row8145Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8145Pattern) (s := row8145Orientation.signs) (cuts := row8145Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box8145_13_gram0)
    box8145_13_start_eq box8145_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
