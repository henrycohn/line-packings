module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box09.Bounds

/-! # Gram checks for row 17549 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17549_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram0_right.bind (run row17549Orientation.signs 2 0x64b24265))).map Grid.toRows)
private def box17549_9_gram4_run0 : Option (Grid 12) := box17549_9_gram4_run0Rows.map Grid.ofRows
private theorem box17549_9_gram4_run0_eq : (box17549_9_gram0_right.bind (run row17549Orientation.signs 2 0x64b24265)) = box17549_9_gram4_run0 := by decide +kernel

private theorem box17549_9_gram4_run : box17549_9_gram0_right.bind (run row17549Orientation.signs 2 0x64b24265) = box17549_9_gram4_run0 :=
  box17549_9_gram4_run0_eq

private def box17549_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram4_run0 0 0 1 2 (88332935587362) false).map Grid.toRows)
private def box17549_9_gram4_left : Option (Grid 12) := box17549_9_gram4_leftRows.map Grid.ofRows
private theorem box17549_9_gram4_left_eq : splitChild? row17549Orientation.signs box17549_9_gram4_run0 0 0 1 2 (88332935587362) false = box17549_9_gram4_left := by decide +kernel

private def box17549_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram4_run0 0 0 1 2 (88332935587362) true).map Grid.toRows)
private def box17549_9_gram4_right : Option (Grid 12) := box17549_9_gram4_rightRows.map Grid.ofRows
private theorem box17549_9_gram4_right_eq : splitChild? row17549Orientation.signs box17549_9_gram4_run0 0 0 1 2 (88332935587362) true = box17549_9_gram4_right := by decide +kernel

private def box17549_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram4_left.bind (run row17549Orientation.signs 2 0x42653241))).map Grid.toRows)
private def box17549_9_gram5_run0 : Option (Grid 12) := box17549_9_gram5_run0Rows.map Grid.ofRows
private theorem box17549_9_gram5_run0_eq : (box17549_9_gram4_left.bind (run row17549Orientation.signs 2 0x42653241)) = box17549_9_gram5_run0 := by decide +kernel

private theorem box17549_9_gram5_run : box17549_9_gram4_left.bind (run row17549Orientation.signs 2 0x42653241) = box17549_9_gram5_run0 :=
  box17549_9_gram5_run0_eq

private def box17549_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram5_run0 0 0 1 5 (162505405643904) false).map Grid.toRows)
private def box17549_9_gram5_left : Option (Grid 12) := box17549_9_gram5_leftRows.map Grid.ofRows
private theorem box17549_9_gram5_left_eq : splitChild? row17549Orientation.signs box17549_9_gram5_run0 0 0 1 5 (162505405643904) false = box17549_9_gram5_left := by decide +kernel

private def box17549_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram5_run0 0 0 1 5 (162505405643904) true).map Grid.toRows)
private def box17549_9_gram5_right : Option (Grid 12) := box17549_9_gram5_rightRows.map Grid.ofRows
private theorem box17549_9_gram5_right_eq : splitChild? row17549Orientation.signs box17549_9_gram5_run0 0 0 1 5 (162505405643904) true = box17549_9_gram5_right := by decide +kernel

private def box17549_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram5_left.bind (run row17549Orientation.signs 1 0x5310))).map Grid.toRows)
private def box17549_9_gram6_run0 : Option (Grid 12) := box17549_9_gram6_run0Rows.map Grid.ofRows
private theorem box17549_9_gram6_run0_eq : (box17549_9_gram5_left.bind (run row17549Orientation.signs 1 0x5310)) = box17549_9_gram6_run0 := by decide +kernel

private theorem box17549_9_gram6_run : box17549_9_gram5_left.bind (run row17549Orientation.signs 1 0x5310) = box17549_9_gram6_run0 :=
  box17549_9_gram6_run0_eq

private def box17549_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram6_run0 0 0 1 2 (55825171224638) false).map Grid.toRows)
private def box17549_9_gram6_left : Option (Grid 12) := box17549_9_gram6_leftRows.map Grid.ofRows
private theorem box17549_9_gram6_left_eq : splitChild? row17549Orientation.signs box17549_9_gram6_run0 0 0 1 2 (55825171224638) false = box17549_9_gram6_left := by decide +kernel

private def box17549_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram6_run0 0 0 1 2 (55825171224638) true).map Grid.toRows)
private def box17549_9_gram6_right : Option (Grid 12) := box17549_9_gram6_rightRows.map Grid.ofRows
private theorem box17549_9_gram6_right_eq : splitChild? row17549Orientation.signs box17549_9_gram6_run0 0 0 1 2 (55825171224638) true = box17549_9_gram6_right := by decide +kernel

private def box17549_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram6_left.bind (run row17549Orientation.signs 32 0x73b84031b321432132404210a39553414031432132404210403143214210b1544031b52143214210803282b1b26140314321b15461523241b521532143214021))).map Grid.toRows)
private def box17549_9_gram7_run0 : Option (Grid 12) := box17549_9_gram7_run0Rows.map Grid.ofRows
private theorem box17549_9_gram7_run0_eq : (box17549_9_gram6_left.bind (run row17549Orientation.signs 32 0x73b84031b321432132404210a39553414031432132404210403143214210b1544031b52143214210803282b1b26140314321b15461523241b521532143214021)) = box17549_9_gram7_run0 := by decide +kernel

private theorem box17549_9_gram7_run : box17549_9_gram6_left.bind (run row17549Orientation.signs 32 0x73b84031b321432132404210a39553414031432132404210403143214210b1544031b52143214210803282b1b26140314321b15461523241b521532143214021) = box17549_9_gram7_run0 :=
  box17549_9_gram7_run0_eq

private def box17549_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram7_run0 0 0 1 5 (140016987361936) false).map Grid.toRows)
private def box17549_9_gram7_left : Option (Grid 12) := box17549_9_gram7_leftRows.map Grid.ofRows
private theorem box17549_9_gram7_left_eq : splitChild? row17549Orientation.signs box17549_9_gram7_run0 0 0 1 5 (140016987361936) false = box17549_9_gram7_left := by decide +kernel

private def box17549_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram7_run0 0 0 1 5 (140016987361936) true).map Grid.toRows)
private def box17549_9_gram7_right : Option (Grid 12) := box17549_9_gram7_rightRows.map Grid.ofRows
private theorem box17549_9_gram7_right_eq : splitChild? row17549Orientation.signs box17549_9_gram7_run0 0 0 1 5 (140016987361936) true = box17549_9_gram7_right := by decide +kernel

private def box17549_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram7_left.bind (run row17549Orientation.signs 30 0x32a7328773a5a3957385a543a243753285b182b15341852143213240421082a773a5a895a3957385b1549853a5438543a24385b15341b52185218430))).map Grid.toRows)
private def box17549_9_gram8_run0 : Option (Grid 12) := box17549_9_gram8_run0Rows.map Grid.ofRows
private theorem box17549_9_gram8_run0_eq : (box17549_9_gram7_left.bind (run row17549Orientation.signs 30 0x32a7328773a5a3957385a543a243753285b182b15341852143213240421082a773a5a895a3957385b1549853a5438543a24385b15341b52185218430)) = box17549_9_gram8_run0 := by decide +kernel

private theorem box17549_9_gram8_run : box17549_9_gram7_left.bind (run row17549Orientation.signs 30 0x32a7328773a5a3957385a543a243753285b182b15341852143213240421082a773a5a895a3957385b1549853a5438543a24385b15341b52185218430) = box17549_9_gram8_run0 :=
  box17549_9_gram8_run0_eq

def box17549_9_gram8 : Tree 12 := .close 30 0x32a7328773a5a3957385a543a243753285b182b15341852143213240421082a773a5a895a3957385b1549853a5438543a24385b15341b52185218430
private theorem box17549_9_gram8_checked : box17549_9_gram8.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box17549_9_gram8_run (by decide +kernel)

private def box17549_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram7_right.bind (run row17549Orientation.signs 32 0x215442a3a273a372a24173b8a1b7a287a3957395ba7571a4ba74a85397534253a543753274327132b78185715341b721b3214321324073b897a5a395a37573a471a44253a543a37275327432713253414031b7214321324073b8a395a17571a44253a24375327432713253414031b721b3214321324073b871a44253a1437432713253414031b721b32143213240a395738571a442538543a1437142743285b182b1534140314321324084307385b1544253854385b153414031852153214321324084304210))).map Grid.toRows)
private def box17549_9_gram9_run0 : Option (Grid 12) := box17549_9_gram9_run0Rows.map Grid.ofRows
private theorem box17549_9_gram9_run0_eq : (box17549_9_gram7_right.bind (run row17549Orientation.signs 32 0x215442a3a273a372a24173b8a1b7a287a3957395ba7571a4ba74a85397534253a543753274327132b78185715341b721b3214321324073b897a5a395a37573a471a44253a543a37275327432713253414031b7214321324073b8a395a17571a44253a24375327432713253414031b721b3214321324073b871a44253a1437432713253414031b721b32143213240a395738571a442538543a1437142743285b182b1534140314321324084307385b1544253854385b153414031852153214321324084304210)) = box17549_9_gram9_run0 := by decide +kernel

private def box17549_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram9_run0.bind (run row17549Orientation.signs 32 0x215442a3a273a372a24173b8a1b7a287a3957395ba7571a4ba74a85397534253a543753274327132b78185715341b721b3214321324073b897a5a395a37573a471a44253a543a37275327432713253414031b7214321324073b8a395a17571a44253a24375327432713253414031b721b3214321324073b871a44253a1437432713253414031))).map Grid.toRows)
private def box17549_9_gram9_run32 : Option (Grid 12) := box17549_9_gram9_run32Rows.map Grid.ofRows
private theorem box17549_9_gram9_run32_eq : (box17549_9_gram9_run0.bind (run row17549Orientation.signs 32 0x215442a3a273a372a24173b8a1b7a287a3957395ba7571a4ba74a85397534253a543753274327132b78185715341b721b3214321324073b897a5a395a37573a471a44253a543a37275327432713253414031b7214321324073b8a395a17571a44253a24375327432713253414031b721b3214321324073b871a44253a1437432713253414031)) = box17549_9_gram9_run32 := by decide +kernel

private def box17549_9_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram9_run32.bind (run row17549Orientation.signs 32 0x215442a3a273a372a24173b8a1b7a287a3957395ba7571a4ba74a85397534253a543753274327132b78185715341b721b3214321324073b897a5a395a37573a471a44253a543))).map Grid.toRows)
private def box17549_9_gram9_run64 : Option (Grid 12) := box17549_9_gram9_run64Rows.map Grid.ofRows
private theorem box17549_9_gram9_run64_eq : (box17549_9_gram9_run32.bind (run row17549Orientation.signs 32 0x215442a3a273a372a24173b8a1b7a287a3957395ba7571a4ba74a85397534253a543753274327132b78185715341b721b3214321324073b897a5a395a37573a471a44253a543)) = box17549_9_gram9_run64 := by decide +kernel

private def box17549_9_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram9_run64.bind (run row17549Orientation.signs 3 0x215442a3a273))).map Grid.toRows)
private def box17549_9_gram9_run96 : Option (Grid 12) := box17549_9_gram9_run96Rows.map Grid.ofRows
private theorem box17549_9_gram9_run96_eq : (box17549_9_gram9_run64.bind (run row17549Orientation.signs 3 0x215442a3a273)) = box17549_9_gram9_run96 := by decide +kernel

private theorem box17549_9_gram9_run : box17549_9_gram7_right.bind (run row17549Orientation.signs 99 0x215442a3a273a372a24173b8a1b7a287a3957395ba7571a4ba74a85397534253a543753274327132b78185715341b721b3214321324073b897a5a395a37573a471a44253a543a37275327432713253414031b7214321324073b8a395a17571a44253a24375327432713253414031b721b3214321324073b871a44253a1437432713253414031b721b32143213240a395738571a442538543a1437142743285b182b1534140314321324084307385b1544253854385b153414031852153214321324084304210) = box17549_9_gram9_run96 :=
  run_from_eq row17549Orientation.signs 32 67 0x215442a3a273a372a24173b8a1b7a287a3957395ba7571a4ba74a85397534253a543753274327132b78185715341b721b3214321324073b897a5a395a37573a471a44253a543a37275327432713253414031b7214321324073b8a395a17571a44253a24375327432713253414031b721b3214321324073b871a44253a1437432713253414031b721b32143213240a395738571a442538543a1437142743285b182b1534140314321324084307385b1544253854385b153414031852153214321324084304210 box17549_9_gram9_run0_eq (run_from_eq row17549Orientation.signs 32 35 0x215442a3a273a372a24173b8a1b7a287a3957395ba7571a4ba74a85397534253a543753274327132b78185715341b721b3214321324073b897a5a395a37573a471a44253a543a37275327432713253414031b7214321324073b8a395a17571a44253a24375327432713253414031b721b3214321324073b871a44253a1437432713253414031 box17549_9_gram9_run32_eq (run_from_eq row17549Orientation.signs 32 3 0x215442a3a273a372a24173b8a1b7a287a3957395ba7571a4ba74a85397534253a543753274327132b78185715341b721b3214321324073b897a5a395a37573a471a44253a543 box17549_9_gram9_run64_eq (box17549_9_gram9_run96_eq)))

def box17549_9_gram9 : Tree 12 := .close 99 0x215442a3a273a372a24173b8a1b7a287a3957395ba7571a4ba74a85397534253a543753274327132b78185715341b721b3214321324073b897a5a395a37573a471a44253a543a37275327432713253414031b7214321324073b8a395a17571a44253a24375327432713253414031b721b3214321324073b871a44253a1437432713253414031b721b32143213240a395738571a442538543a1437142743285b182b1534140314321324084307385b1544253854385b153414031852153214321324084304210
private theorem box17549_9_gram9_checked : box17549_9_gram9.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box17549_9_gram9_run (by decide +kernel)

def box17549_9_gram7 : Tree 12 := .split 32 0x73b84031b321432132404210a39553414031432132404210403143214210b1544031b52143214210803282b1b26140314321b15461523241b521532143214021 1 5 (140016987361936) box17549_9_gram8 box17549_9_gram9
private theorem box17549_9_gram7_checked : box17549_9_gram7.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box17549_9_gram7_run box17549_9_gram7_left_eq box17549_9_gram7_right_eq box17549_9_gram8_checked box17549_9_gram9_checked

private def box17549_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram6_right.bind (run row17549Orientation.signs 26 0x426564b26452426564b26452426564b26452426564b2645242656452803282b1b261b1546152a34185318231b521532143213210))).map Grid.toRows)
private def box17549_9_gram10_run0 : Option (Grid 12) := box17549_9_gram10_run0Rows.map Grid.ofRows
private theorem box17549_9_gram10_run0_eq : (box17549_9_gram6_right.bind (run row17549Orientation.signs 26 0x426564b26452426564b26452426564b26452426564b2645242656452803282b1b261b1546152a34185318231b521532143213210)) = box17549_9_gram10_run0 := by decide +kernel

private theorem box17549_9_gram10_run : box17549_9_gram6_right.bind (run row17549Orientation.signs 26 0x426564b26452426564b26452426564b26452426564b2645242656452803282b1b261b1546152a34185318231b521532143213210) = box17549_9_gram10_run0 :=
  box17549_9_gram10_run0_eq

private def box17549_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram10_run0 0 0 1 5 (140016987361936) false).map Grid.toRows)
private def box17549_9_gram10_left : Option (Grid 12) := box17549_9_gram10_leftRows.map Grid.ofRows
private theorem box17549_9_gram10_left_eq : splitChild? row17549Orientation.signs box17549_9_gram10_run0 0 0 1 5 (140016987361936) false = box17549_9_gram10_left := by decide +kernel

private def box17549_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram10_run0 0 0 1 5 (140016987361936) true).map Grid.toRows)
private def box17549_9_gram10_right : Option (Grid 12) := box17549_9_gram10_rightRows.map Grid.ofRows
private theorem box17549_9_gram10_right_eq : splitChild? row17549Orientation.signs box17549_9_gram10_run0 0 0 1 5 (140016987361936) true = box17549_9_gram10_right := by decide +kernel

private def box17549_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram10_left.bind (run row17549Orientation.signs 32 0xa283a273a853a54353b273a2a3827382a87282b1b2618521b3215321321082a7a28721b5a895a395b1549853a543a24353b2b562615285b182b1b261b321532143218590321021b6a3954265b154985364b26452615285b1b521852153215021))).map Grid.toRows)
private def box17549_9_gram11_run0 : Option (Grid 12) := box17549_9_gram11_run0Rows.map Grid.ofRows
private theorem box17549_9_gram11_run0_eq : (box17549_9_gram10_left.bind (run row17549Orientation.signs 32 0xa283a273a853a54353b273a2a3827382a87282b1b2618521b3215321321082a7a28721b5a895a395b1549853a543a24353b2b562615285b182b1b261b321532143218590321021b6a3954265b154985364b26452615285b1b521852153215021)) = box17549_9_gram11_run0 := by decide +kernel

private def box17549_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram11_run0.bind (run row17549Orientation.signs 16 0xa283a273a853a54353b273a2a3827382a87282b1b2618521b3215321321082a7))).map Grid.toRows)
private def box17549_9_gram11_run32 : Option (Grid 12) := box17549_9_gram11_run32Rows.map Grid.ofRows
private theorem box17549_9_gram11_run32_eq : (box17549_9_gram11_run0.bind (run row17549Orientation.signs 16 0xa283a273a853a54353b273a2a3827382a87282b1b2618521b3215321321082a7)) = box17549_9_gram11_run32 := by decide +kernel

private theorem box17549_9_gram11_run : box17549_9_gram10_left.bind (run row17549Orientation.signs 48 0xa283a273a853a54353b273a2a3827382a87282b1b2618521b3215321321082a7a28721b5a895a395b1549853a543a24353b2b562615285b182b1b261b321532143218590321021b6a3954265b154985364b26452615285b1b521852153215021) = box17549_9_gram11_run32 :=
  run_from_eq row17549Orientation.signs 32 16 0xa283a273a853a54353b273a2a3827382a87282b1b2618521b3215321321082a7a28721b5a895a395b1549853a543a24353b2b562615285b182b1b261b321532143218590321021b6a3954265b154985364b26452615285b1b521852153215021 box17549_9_gram11_run0_eq (box17549_9_gram11_run32_eq)

def box17549_9_gram11 : Tree 12 := .close 48 0xa283a273a853a54353b273a2a3827382a87282b1b2618521b3215321321082a7a28721b5a895a395b1549853a543a24353b2b562615285b182b1b261b321532143218590321021b6a3954265b154985364b26452615285b1b521852153215021
private theorem box17549_9_gram11_checked : box17549_9_gram11.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box17549_9_gram11_run (by decide +kernel)

private def box17549_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram10_right.bind (run row17549Orientation.signs 8 0x7385738285b1b521a395b15485215321))).map Grid.toRows)
private def box17549_9_gram12_run0 : Option (Grid 12) := box17549_9_gram12_run0Rows.map Grid.ofRows
private theorem box17549_9_gram12_run0_eq : (box17549_9_gram10_right.bind (run row17549Orientation.signs 8 0x7385738285b1b521a395b15485215321)) = box17549_9_gram12_run0 := by decide +kernel

private theorem box17549_9_gram12_run : box17549_9_gram10_right.bind (run row17549Orientation.signs 8 0x7385738285b1b521a395b15485215321) = box17549_9_gram12_run0 :=
  box17549_9_gram12_run0_eq

private def box17549_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram12_run0 0 0 1 2 (72079053406000) false).map Grid.toRows)
private def box17549_9_gram12_left : Option (Grid 12) := box17549_9_gram12_leftRows.map Grid.ofRows
private theorem box17549_9_gram12_left_eq : splitChild? row17549Orientation.signs box17549_9_gram12_run0 0 0 1 2 (72079053406000) false = box17549_9_gram12_left := by decide +kernel

private def box17549_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram12_run0 0 0 1 2 (72079053406000) true).map Grid.toRows)
private def box17549_9_gram12_right : Option (Grid 12) := box17549_9_gram12_rightRows.map Grid.ofRows
private theorem box17549_9_gram12_right_eq : splitChild? row17549Orientation.signs box17549_9_gram12_run0 0 0 1 2 (72079053406000) true = box17549_9_gram12_right := by decide +kernel

private def box17549_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram12_left.bind (run row17549Orientation.signs 12 0x328773a4743282b14321a39573854253a543532143213210))).map Grid.toRows)
private def box17549_9_gram13_run0 : Option (Grid 12) := box17549_9_gram13_run0Rows.map Grid.ofRows
private theorem box17549_9_gram13_run0_eq : (box17549_9_gram12_left.bind (run row17549Orientation.signs 12 0x328773a4743282b14321a39573854253a543532143213210)) = box17549_9_gram13_run0 := by decide +kernel

private theorem box17549_9_gram13_run : box17549_9_gram12_left.bind (run row17549Orientation.signs 12 0x328773a4743282b14321a39573854253a543532143213210) = box17549_9_gram13_run0 :=
  box17549_9_gram13_run0_eq

def box17549_9_gram13 : Tree 12 := .close 12 0x328773a4743282b14321a39573854253a543532143213210
private theorem box17549_9_gram13_checked : box17549_9_gram13.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box17549_9_gram13_run (by decide +kernel)

private def box17549_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram12_right.bind (run row17549Orientation.signs 10 0x3120328773a5a395a543753282b1532143213210))).map Grid.toRows)
private def box17549_9_gram14_run0 : Option (Grid 12) := box17549_9_gram14_run0Rows.map Grid.ofRows
private theorem box17549_9_gram14_run0_eq : (box17549_9_gram12_right.bind (run row17549Orientation.signs 10 0x3120328773a5a395a543753282b1532143213210)) = box17549_9_gram14_run0 := by decide +kernel

private theorem box17549_9_gram14_run : box17549_9_gram12_right.bind (run row17549Orientation.signs 10 0x3120328773a5a395a543753282b1532143213210) = box17549_9_gram14_run0 :=
  box17549_9_gram14_run0_eq

def box17549_9_gram14 : Tree 12 := .close 10 0x3120328773a5a395a543753282b1532143213210
private theorem box17549_9_gram14_checked : box17549_9_gram14.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box17549_9_gram14_run (by decide +kernel)

def box17549_9_gram12 : Tree 12 := .split 8 0x7385738285b1b521a395b15485215321 1 2 (72079053406000) box17549_9_gram13 box17549_9_gram14
private theorem box17549_9_gram12_checked : box17549_9_gram12.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box17549_9_gram12_run box17549_9_gram12_left_eq box17549_9_gram12_right_eq box17549_9_gram13_checked box17549_9_gram14_checked

def box17549_9_gram10 : Tree 12 := .split 26 0x426564b26452426564b26452426564b26452426564b2645242656452803282b1b261b1546152a34185318231b521532143213210 1 5 (140016987361936) box17549_9_gram11 box17549_9_gram12
private theorem box17549_9_gram10_checked : box17549_9_gram10.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box17549_9_gram10_run box17549_9_gram10_left_eq box17549_9_gram10_right_eq box17549_9_gram11_checked box17549_9_gram12_checked

def box17549_9_gram6 : Tree 12 := .split 1 0x5310 1 2 (55825171224638) box17549_9_gram7 box17549_9_gram10
private theorem box17549_9_gram6_checked : box17549_9_gram6.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box17549_9_gram6_run box17549_9_gram6_left_eq box17549_9_gram6_right_eq box17549_9_gram7_checked box17549_9_gram10_checked

private theorem box17549_9_gram15_run : box17549_9_gram5_right.bind (run row17549Orientation.signs 0 0x0) = box17549_9_gram5_right :=
  run_from_zero row17549Orientation.signs 0 box17549_9_gram5_right

private def box17549_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram5_right 0 0 1 2 (58044268984045) false).map Grid.toRows)
private def box17549_9_gram15_left : Option (Grid 12) := box17549_9_gram15_leftRows.map Grid.ofRows
private theorem box17549_9_gram15_left_eq : splitChild? row17549Orientation.signs box17549_9_gram5_right 0 0 1 2 (58044268984045) false = box17549_9_gram15_left := by decide +kernel

private def box17549_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram5_right 0 0 1 2 (58044268984045) true).map Grid.toRows)
private def box17549_9_gram15_right : Option (Grid 12) := box17549_9_gram15_rightRows.map Grid.ofRows
private theorem box17549_9_gram15_right_eq : splitChild? row17549Orientation.signs box17549_9_gram5_right 0 0 1 2 (58044268984045) true = box17549_9_gram15_right := by decide +kernel

private def box17549_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram15_left.bind (run row17549Orientation.signs 32 0x4253b142514253415321432132402154425353414031432132405142403143214021215442535321432121544253532143215310215432414321502161205120))).map Grid.toRows)
private def box17549_9_gram16_run0 : Option (Grid 12) := box17549_9_gram16_run0Rows.map Grid.ofRows
private theorem box17549_9_gram16_run0_eq : (box17549_9_gram15_left.bind (run row17549Orientation.signs 32 0x4253b142514253415321432132402154425353414031432132405142403143214021215442535321432121544253532143215310215432414321502161205120)) = box17549_9_gram16_run0 := by decide +kernel

private theorem box17549_9_gram16_run : box17549_9_gram15_left.bind (run row17549Orientation.signs 32 0x4253b142514253415321432132402154425353414031432132405142403143214021215442535321432121544253532143215310215432414321502161205120) = box17549_9_gram16_run0 :=
  box17549_9_gram16_run0_eq

private def box17549_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram16_run0 0 0 1 2 (43911630801623) false).map Grid.toRows)
private def box17549_9_gram16_left : Option (Grid 12) := box17549_9_gram16_leftRows.map Grid.ofRows
private theorem box17549_9_gram16_left_eq : splitChild? row17549Orientation.signs box17549_9_gram16_run0 0 0 1 2 (43911630801623) false = box17549_9_gram16_left := by decide +kernel

private def box17549_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram16_run0 0 0 1 2 (43911630801623) true).map Grid.toRows)
private def box17549_9_gram16_right : Option (Grid 12) := box17549_9_gram16_rightRows.map Grid.ofRows
private theorem box17549_9_gram16_right_eq : splitChild? row17549Orientation.signs box17549_9_gram16_run0 0 0 1 2 (43911630801623) true = box17549_9_gram16_right := by decide +kernel

private def box17549_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram16_left.bind (run row17549Orientation.signs 2 0x31203241))).map Grid.toRows)
private def box17549_9_gram17_run0 : Option (Grid 12) := box17549_9_gram17_run0Rows.map Grid.ofRows
private theorem box17549_9_gram17_run0_eq : (box17549_9_gram16_left.bind (run row17549Orientation.signs 2 0x31203241)) = box17549_9_gram17_run0 := by decide +kernel

private theorem box17549_9_gram17_run : box17549_9_gram16_left.bind (run row17549Orientation.signs 2 0x31203241) = box17549_9_gram17_run0 :=
  box17549_9_gram17_run0_eq

def box17549_9_gram17 : Tree 12 := .close 2 0x31203241
private theorem box17549_9_gram17_checked : box17549_9_gram17.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box17549_9_gram17_run (by decide +kernel)

private def box17549_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram16_right.bind (run row17549Orientation.signs 32 0x906494a390a3649394739753a043a37264526352634274323271a241732194a0946073b8a1b797a5a39571a4ba744253a243a04390437182a3726452b342b1427532743282b1b781b28182715341a241b7217321946073b8a39571a44253a243a143904364526052b342b1425142b7327432713282b1b2615341b7215021946073b871a4425364526052b342b14251427432b2615341a0414031b721432174207120a3954253a143b142514271327032b261534140315321432140213210))).map Grid.toRows)
private def box17549_9_gram18_run0 : Option (Grid 12) := box17549_9_gram18_run0Rows.map Grid.ofRows
private theorem box17549_9_gram18_run0_eq : (box17549_9_gram16_right.bind (run row17549Orientation.signs 32 0x906494a390a3649394739753a043a37264526352634274323271a241732194a0946073b8a1b797a5a39571a4ba744253a243a04390437182a3726452b342b1427532743282b1b781b28182715341a241b7217321946073b8a39571a44253a243a143904364526052b342b1425142b7327432713282b1b2615341b7215021946073b871a4425364526052b342b14251427432b2615341a0414031b721432174207120a3954253a143b142514271327032b261534140315321432140213210)) = box17549_9_gram18_run0 := by decide +kernel

private def box17549_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram18_run0.bind (run row17549Orientation.signs 32 0x906494a390a3649394739753a043a37264526352634274323271a241732194a0946073b8a1b797a5a39571a4ba744253a243a04390437182a3726452b342b1427532743282b1b781b28182715341a241b7217321946073b8a39571a44253a243a143904364526052b342b1425142b7327432713282b1b2615341b7215021))).map Grid.toRows)
private def box17549_9_gram18_run32 : Option (Grid 12) := box17549_9_gram18_run32Rows.map Grid.ofRows
private theorem box17549_9_gram18_run32_eq : (box17549_9_gram18_run0.bind (run row17549Orientation.signs 32 0x906494a390a3649394739753a043a37264526352634274323271a241732194a0946073b8a1b797a5a39571a4ba744253a243a04390437182a3726452b342b1427532743282b1b781b28182715341a241b7217321946073b8a39571a44253a243a143904364526052b342b1425142b7327432713282b1b2615341b7215021)) = box17549_9_gram18_run32 := by decide +kernel

private def box17549_9_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram18_run32.bind (run row17549Orientation.signs 31 0x906494a390a3649394739753a043a37264526352634274323271a241732194a0946073b8a1b797a5a39571a4ba744253a243a04390437182a3726452b342))).map Grid.toRows)
private def box17549_9_gram18_run64 : Option (Grid 12) := box17549_9_gram18_run64Rows.map Grid.ofRows
private theorem box17549_9_gram18_run64_eq : (box17549_9_gram18_run32.bind (run row17549Orientation.signs 31 0x906494a390a3649394739753a043a37264526352634274323271a241732194a0946073b8a1b797a5a39571a4ba744253a243a04390437182a3726452b342)) = box17549_9_gram18_run64 := by decide +kernel

private theorem box17549_9_gram18_run : box17549_9_gram16_right.bind (run row17549Orientation.signs 95 0x906494a390a3649394739753a043a37264526352634274323271a241732194a0946073b8a1b797a5a39571a4ba744253a243a04390437182a3726452b342b1427532743282b1b781b28182715341a241b7217321946073b8a39571a44253a243a143904364526052b342b1425142b7327432713282b1b2615341b7215021946073b871a4425364526052b342b14251427432b2615341a0414031b721432174207120a3954253a143b142514271327032b261534140315321432140213210) = box17549_9_gram18_run64 :=
  run_from_eq row17549Orientation.signs 32 63 0x906494a390a3649394739753a043a37264526352634274323271a241732194a0946073b8a1b797a5a39571a4ba744253a243a04390437182a3726452b342b1427532743282b1b781b28182715341a241b7217321946073b8a39571a44253a243a143904364526052b342b1425142b7327432713282b1b2615341b7215021946073b871a4425364526052b342b14251427432b2615341a0414031b721432174207120a3954253a143b142514271327032b261534140315321432140213210 box17549_9_gram18_run0_eq (run_from_eq row17549Orientation.signs 32 31 0x906494a390a3649394739753a043a37264526352634274323271a241732194a0946073b8a1b797a5a39571a4ba744253a243a04390437182a3726452b342b1427532743282b1b781b28182715341a241b7217321946073b8a39571a44253a243a143904364526052b342b1425142b7327432713282b1b2615341b7215021 box17549_9_gram18_run32_eq (box17549_9_gram18_run64_eq))

def box17549_9_gram18 : Tree 12 := .close 95 0x906494a390a3649394739753a043a37264526352634274323271a241732194a0946073b8a1b797a5a39571a4ba744253a243a04390437182a3726452b342b1427532743282b1b781b28182715341a241b7217321946073b8a39571a44253a243a143904364526052b342b1425142b7327432713282b1b2615341b7215021946073b871a4425364526052b342b14251427432b2615341a0414031b721432174207120a3954253a143b142514271327032b261534140315321432140213210
private theorem box17549_9_gram18_checked : box17549_9_gram18.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box17549_9_gram18_run (by decide +kernel)

def box17549_9_gram16 : Tree 12 := .split 32 0x4253b142514253415321432132402154425353414031432132405142403143214021215442535321432121544253532143215310215432414321502161205120 1 2 (43911630801623) box17549_9_gram17 box17549_9_gram18
private theorem box17549_9_gram16_checked : box17549_9_gram16.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box17549_9_gram16_run box17549_9_gram16_left_eq box17549_9_gram16_right_eq box17549_9_gram17_checked box17549_9_gram18_checked

private def box17549_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram15_right.bind (run row17549Orientation.signs 8 0x43214253713270325341532143213210))).map Grid.toRows)
private def box17549_9_gram19_run0 : Option (Grid 12) := box17549_9_gram19_run0Rows.map Grid.ofRows
private theorem box17549_9_gram19_run0_eq : (box17549_9_gram15_right.bind (run row17549Orientation.signs 8 0x43214253713270325341532143213210)) = box17549_9_gram19_run0 := by decide +kernel

private theorem box17549_9_gram19_run : box17549_9_gram15_right.bind (run row17549Orientation.signs 8 0x43214253713270325341532143213210) = box17549_9_gram19_run0 :=
  box17549_9_gram19_run0_eq

private def box17549_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram19_run0 0 0 1 5 (184993823925872) false).map Grid.toRows)
private def box17549_9_gram19_left : Option (Grid 12) := box17549_9_gram19_leftRows.map Grid.ofRows
private theorem box17549_9_gram19_left_eq : splitChild? row17549Orientation.signs box17549_9_gram19_run0 0 0 1 5 (184993823925872) false = box17549_9_gram19_left := by decide +kernel

private def box17549_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram19_run0 0 0 1 5 (184993823925872) true).map Grid.toRows)
private def box17549_9_gram19_right : Option (Grid 12) := box17549_9_gram19_rightRows.map Grid.ofRows
private theorem box17549_9_gram19_right_eq : splitChild? row17549Orientation.signs box17549_9_gram19_run0 0 0 1 5 (184993823925872) true = box17549_9_gram19_right := by decide +kernel

private def box17549_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram19_left.bind (run row17549Orientation.signs 4 0xb1544253b5215321))).map Grid.toRows)
private def box17549_9_gram20_run0 : Option (Grid 12) := box17549_9_gram20_run0Rows.map Grid.ofRows
private theorem box17549_9_gram20_run0_eq : (box17549_9_gram19_left.bind (run row17549Orientation.signs 4 0xb1544253b5215321)) = box17549_9_gram20_run0 := by decide +kernel

private theorem box17549_9_gram20_run : box17549_9_gram19_left.bind (run row17549Orientation.signs 4 0xb1544253b5215321) = box17549_9_gram20_run0 :=
  box17549_9_gram20_run0_eq

private def box17549_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram20_run0 0 0 1 2 (73188602285703) false).map Grid.toRows)
private def box17549_9_gram20_left : Option (Grid 12) := box17549_9_gram20_leftRows.map Grid.ofRows
private theorem box17549_9_gram20_left_eq : splitChild? row17549Orientation.signs box17549_9_gram20_run0 0 0 1 2 (73188602285703) false = box17549_9_gram20_left := by decide +kernel

private def box17549_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram20_run0 0 0 1 2 (73188602285703) true).map Grid.toRows)
private def box17549_9_gram20_right : Option (Grid 12) := box17549_9_gram20_rightRows.map Grid.ofRows
private theorem box17549_9_gram20_right_eq : splitChild? row17549Orientation.signs box17549_9_gram20_run0 0 0 1 2 (73188602285703) true = box17549_9_gram20_right := by decide +kernel

private def box17549_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram20_left.bind (run row17549Orientation.signs 32 0x9173916363a973b8917697a5a675a37573a471a47532743276b1b781b721762173b873a471a474327132b72173b871a4a1437182b342b142b732743282b173b8a395b765425363526152b3428231b721b521b3215321432171203210))).map Grid.toRows)
private def box17549_9_gram21_run0 : Option (Grid 12) := box17549_9_gram21_run0Rows.map Grid.ofRows
private theorem box17549_9_gram21_run0_eq : (box17549_9_gram20_left.bind (run row17549Orientation.signs 32 0x9173916363a973b8917697a5a675a37573a471a47532743276b1b781b721762173b873a471a474327132b72173b871a4a1437182b342b142b732743282b173b8a395b765425363526152b3428231b721b521b3215321432171203210)) = box17549_9_gram21_run0 := by decide +kernel

private def box17549_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram21_run0.bind (run row17549Orientation.signs 14 0x9173916363a973b8917697a5a675a37573a471a47532743276b1b781))).map Grid.toRows)
private def box17549_9_gram21_run32 : Option (Grid 12) := box17549_9_gram21_run32Rows.map Grid.ofRows
private theorem box17549_9_gram21_run32_eq : (box17549_9_gram21_run0.bind (run row17549Orientation.signs 14 0x9173916363a973b8917697a5a675a37573a471a47532743276b1b781)) = box17549_9_gram21_run32 := by decide +kernel

private theorem box17549_9_gram21_run : box17549_9_gram20_left.bind (run row17549Orientation.signs 46 0x9173916363a973b8917697a5a675a37573a471a47532743276b1b781b721762173b873a471a474327132b72173b871a4a1437182b342b142b732743282b173b8a395b765425363526152b3428231b721b521b3215321432171203210) = box17549_9_gram21_run32 :=
  run_from_eq row17549Orientation.signs 32 14 0x9173916363a973b8917697a5a675a37573a471a47532743276b1b781b721762173b873a471a474327132b72173b871a4a1437182b342b142b732743282b173b8a395b765425363526152b3428231b721b521b3215321432171203210 box17549_9_gram21_run0_eq (box17549_9_gram21_run32_eq)

def box17549_9_gram21 : Tree 12 := .close 46 0x9173916363a973b8917697a5a675a37573a471a47532743276b1b781b721762173b873a471a474327132b72173b871a4a1437182b342b142b732743282b173b8a395b765425363526152b3428231b721b521b3215321432171203210
private theorem box17549_9_gram21_checked : box17549_9_gram21.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box17549_9_gram21_run (by decide +kernel)

private def box17549_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram20_right.bind (run row17549Orientation.signs 25 0x328773a5a395539494a3a543a372753282b173b8a395a543a243b342b7328132a39542537382b34282b18231532143213210))).map Grid.toRows)
private def box17549_9_gram22_run0 : Option (Grid 12) := box17549_9_gram22_run0Rows.map Grid.ofRows
private theorem box17549_9_gram22_run0_eq : (box17549_9_gram20_right.bind (run row17549Orientation.signs 25 0x328773a5a395539494a3a543a372753282b173b8a395a543a243b342b7328132a39542537382b34282b18231532143213210)) = box17549_9_gram22_run0 := by decide +kernel

private theorem box17549_9_gram22_run : box17549_9_gram20_right.bind (run row17549Orientation.signs 25 0x328773a5a395539494a3a543a372753282b173b8a395a543a243b342b7328132a39542537382b34282b18231532143213210) = box17549_9_gram22_run0 :=
  box17549_9_gram22_run0_eq

def box17549_9_gram22 : Tree 12 := .close 25 0x328773a5a395539494a3a543a372753282b173b8a395a543a243b342b7328132a39542537382b34282b18231532143213210
private theorem box17549_9_gram22_checked : box17549_9_gram22.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box17549_9_gram22_run (by decide +kernel)

def box17549_9_gram20 : Tree 12 := .split 4 0xb1544253b5215321 1 2 (73188602285703) box17549_9_gram21 box17549_9_gram22
private theorem box17549_9_gram20_checked : box17549_9_gram20.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box17549_9_gram20_run box17549_9_gram20_left_eq box17549_9_gram20_right_eq box17549_9_gram21_checked box17549_9_gram22_checked

private def box17549_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram19_right.bind (run row17549Orientation.signs 5 0xb1424253531053215021))).map Grid.toRows)
private def box17549_9_gram23_run0 : Option (Grid 12) := box17549_9_gram23_run0Rows.map Grid.ofRows
private theorem box17549_9_gram23_run0_eq : (box17549_9_gram19_right.bind (run row17549Orientation.signs 5 0xb1424253531053215021)) = box17549_9_gram23_run0 := by decide +kernel

private theorem box17549_9_gram23_run : box17549_9_gram19_right.bind (run row17549Orientation.signs 5 0xb1424253531053215021) = box17549_9_gram23_run0 :=
  box17549_9_gram23_run0_eq

private def box17549_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram23_run0 0 0 1 2 (73188602285703) false).map Grid.toRows)
private def box17549_9_gram23_left : Option (Grid 12) := box17549_9_gram23_leftRows.map Grid.ofRows
private theorem box17549_9_gram23_left_eq : splitChild? row17549Orientation.signs box17549_9_gram23_run0 0 0 1 2 (73188602285703) false = box17549_9_gram23_left := by decide +kernel

private def box17549_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram23_run0 0 0 1 2 (73188602285703) true).map Grid.toRows)
private def box17549_9_gram23_right : Option (Grid 12) := box17549_9_gram23_rightRows.map Grid.ofRows
private theorem box17549_9_gram23_right_eq : splitChild? row17549Orientation.signs box17549_9_gram23_run0 0 0 1 2 (73188602285703) true = box17549_9_gram23_right := by decide +kernel

private def box17549_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram23_left.bind (run row17549Orientation.signs 32 0x53a953a7a396957697a5a693a672a372976263526342753276b1b781b761a2419231762153214321321073b8a39571a421544253916264526152b342b1425142b73274327132b781b26153214321321073b871a421544253a2439243a1436152b342b1425142b7327432b7614251b3215321321073b8a3952154945342536152b3425142b7215321432171203210))).map Grid.toRows)
private def box17549_9_gram24_run0 : Option (Grid 12) := box17549_9_gram24_run0Rows.map Grid.ofRows
private theorem box17549_9_gram24_run0_eq : (box17549_9_gram23_left.bind (run row17549Orientation.signs 32 0x53a953a7a396957697a5a693a672a372976263526342753276b1b781b761a2419231762153214321321073b8a39571a421544253916264526152b342b1425142b73274327132b781b26153214321321073b871a421544253a2439243a1436152b342b1425142b7327432b7614251b3215321321073b8a3952154945342536152b3425142b7215321432171203210)) = box17549_9_gram24_run0 := by decide +kernel

private def box17549_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram24_run0.bind (run row17549Orientation.signs 32 0x53a953a7a396957697a5a693a672a372976263526342753276b1b781b761a2419231762153214321321073b8a39571a421544253916264526152b342b1425142b73274327132b781b26153214321))).map Grid.toRows)
private def box17549_9_gram24_run32 : Option (Grid 12) := box17549_9_gram24_run32Rows.map Grid.ofRows
private theorem box17549_9_gram24_run32_eq : (box17549_9_gram24_run0.bind (run row17549Orientation.signs 32 0x53a953a7a396957697a5a693a672a372976263526342753276b1b781b761a2419231762153214321321073b8a39571a421544253916264526152b342b1425142b73274327132b781b26153214321)) = box17549_9_gram24_run32 := by decide +kernel

private def box17549_9_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram24_run32.bind (run row17549Orientation.signs 7 0x53a953a7a396957697a5a693a672))).map Grid.toRows)
private def box17549_9_gram24_run64 : Option (Grid 12) := box17549_9_gram24_run64Rows.map Grid.ofRows
private theorem box17549_9_gram24_run64_eq : (box17549_9_gram24_run32.bind (run row17549Orientation.signs 7 0x53a953a7a396957697a5a693a672)) = box17549_9_gram24_run64 := by decide +kernel

private theorem box17549_9_gram24_run : box17549_9_gram23_left.bind (run row17549Orientation.signs 71 0x53a953a7a396957697a5a693a672a372976263526342753276b1b781b761a2419231762153214321321073b8a39571a421544253916264526152b342b1425142b73274327132b781b26153214321321073b871a421544253a2439243a1436152b342b1425142b7327432b7614251b3215321321073b8a3952154945342536152b3425142b7215321432171203210) = box17549_9_gram24_run64 :=
  run_from_eq row17549Orientation.signs 32 39 0x53a953a7a396957697a5a693a672a372976263526342753276b1b781b761a2419231762153214321321073b8a39571a421544253916264526152b342b1425142b73274327132b781b26153214321321073b871a421544253a2439243a1436152b342b1425142b7327432b7614251b3215321321073b8a3952154945342536152b3425142b7215321432171203210 box17549_9_gram24_run0_eq (run_from_eq row17549Orientation.signs 32 7 0x53a953a7a396957697a5a693a672a372976263526342753276b1b781b761a2419231762153214321321073b8a39571a421544253916264526152b342b1425142b73274327132b781b26153214321 box17549_9_gram24_run32_eq (box17549_9_gram24_run64_eq))

def box17549_9_gram24 : Tree 12 := .close 71 0x53a953a7a396957697a5a693a672a372976263526342753276b1b781b761a2419231762153214321321073b8a39571a421544253916264526152b342b1425142b73274327132b781b26153214321321073b871a421544253a2439243a1436152b342b1425142b7327432b7614251b3215321321073b8a3952154945342536152b3425142b7215321432171203210
private theorem box17549_9_gram24_checked : box17549_9_gram24.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box17549_9_gram24_run (by decide +kernel)

private def box17549_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram23_right.bind (run row17549Orientation.signs 32 0xb17676936342b73276327132613276b1b78163a973b897a5a675a37571a46452b342b142b7327532743276b1b781762173b871a497534253a143a372b73274327132a241532173b8a2436152b342b1425142b7324253a14373826352b34282b182315321432171203210))).map Grid.toRows)
private def box17549_9_gram25_run0 : Option (Grid 12) := box17549_9_gram25_run0Rows.map Grid.ofRows
private theorem box17549_9_gram25_run0_eq : (box17549_9_gram23_right.bind (run row17549Orientation.signs 32 0xb17676936342b73276327132613276b1b78163a973b897a5a675a37571a46452b342b142b7327532743276b1b781762173b871a497534253a143a372b73274327132a241532173b8a2436152b342b1425142b7324253a14373826352b34282b182315321432171203210)) = box17549_9_gram25_run0 := by decide +kernel

private def box17549_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram25_run0.bind (run row17549Orientation.signs 21 0xb17676936342b73276327132613276b1b78163a973b897a5a675a37571a46452b342b142b73275327432))).map Grid.toRows)
private def box17549_9_gram25_run32 : Option (Grid 12) := box17549_9_gram25_run32Rows.map Grid.ofRows
private theorem box17549_9_gram25_run32_eq : (box17549_9_gram25_run0.bind (run row17549Orientation.signs 21 0xb17676936342b73276327132613276b1b78163a973b897a5a675a37571a46452b342b142b73275327432)) = box17549_9_gram25_run32 := by decide +kernel

private theorem box17549_9_gram25_run : box17549_9_gram23_right.bind (run row17549Orientation.signs 53 0xb17676936342b73276327132613276b1b78163a973b897a5a675a37571a46452b342b142b7327532743276b1b781762173b871a497534253a143a372b73274327132a241532173b8a2436152b342b1425142b7324253a14373826352b34282b182315321432171203210) = box17549_9_gram25_run32 :=
  run_from_eq row17549Orientation.signs 32 21 0xb17676936342b73276327132613276b1b78163a973b897a5a675a37571a46452b342b142b7327532743276b1b781762173b871a497534253a143a372b73274327132a241532173b8a2436152b342b1425142b7324253a14373826352b34282b182315321432171203210 box17549_9_gram25_run0_eq (box17549_9_gram25_run32_eq)

def box17549_9_gram25 : Tree 12 := .close 53 0xb17676936342b73276327132613276b1b78163a973b897a5a675a37571a46452b342b142b7327532743276b1b781762173b871a497534253a143a372b73274327132a241532173b8a2436152b342b1425142b7324253a14373826352b34282b182315321432171203210
private theorem box17549_9_gram25_checked : box17549_9_gram25.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box17549_9_gram25_run (by decide +kernel)

def box17549_9_gram23 : Tree 12 := .split 5 0xb1424253531053215021 1 2 (73188602285703) box17549_9_gram24 box17549_9_gram25
private theorem box17549_9_gram23_checked : box17549_9_gram23.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box17549_9_gram23_run box17549_9_gram23_left_eq box17549_9_gram23_right_eq box17549_9_gram24_checked box17549_9_gram25_checked

def box17549_9_gram19 : Tree 12 := .split 8 0x43214253713270325341532143213210 1 5 (184993823925872) box17549_9_gram20 box17549_9_gram23
private theorem box17549_9_gram19_checked : box17549_9_gram19.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box17549_9_gram19_run box17549_9_gram19_left_eq box17549_9_gram19_right_eq box17549_9_gram20_checked box17549_9_gram23_checked

def box17549_9_gram15 : Tree 12 := .split 0 0x0 1 2 (58044268984045) box17549_9_gram16 box17549_9_gram19
private theorem box17549_9_gram15_checked : box17549_9_gram15.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box17549_9_gram15_run box17549_9_gram15_left_eq box17549_9_gram15_right_eq box17549_9_gram16_checked box17549_9_gram19_checked

def box17549_9_gram5 : Tree 12 := .split 2 0x42653241 1 5 (162505405643904) box17549_9_gram6 box17549_9_gram15
private theorem box17549_9_gram5_checked : box17549_9_gram5.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box17549_9_gram5_run box17549_9_gram5_left_eq box17549_9_gram5_right_eq box17549_9_gram6_checked box17549_9_gram15_checked

private def box17549_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram4_right.bind (run row17549Orientation.signs 32 0x73b8b732813282b18231b321432121303210b281802121303210426585b464b273826452813282b18231b52184212130321042658231213071203210213053203210))).map Grid.toRows)
private def box17549_9_gram26_run0 : Option (Grid 12) := box17549_9_gram26_run0Rows.map Grid.ofRows
private theorem box17549_9_gram26_run0_eq : (box17549_9_gram4_right.bind (run row17549Orientation.signs 32 0x73b8b732813282b18231b321432121303210b281802121303210426585b464b273826452813282b18231b52184212130321042658231213071203210213053203210)) = box17549_9_gram26_run0 := by decide +kernel

private def box17549_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram26_run0.bind (run row17549Orientation.signs 1 0x73b8))).map Grid.toRows)
private def box17549_9_gram26_run32 : Option (Grid 12) := box17549_9_gram26_run32Rows.map Grid.ofRows
private theorem box17549_9_gram26_run32_eq : (box17549_9_gram26_run0.bind (run row17549Orientation.signs 1 0x73b8)) = box17549_9_gram26_run32 := by decide +kernel

private theorem box17549_9_gram26_run : box17549_9_gram4_right.bind (run row17549Orientation.signs 33 0x73b8b732813282b18231b321432121303210b281802121303210426585b464b273826452813282b18231b52184212130321042658231213071203210213053203210) = box17549_9_gram26_run32 :=
  run_from_eq row17549Orientation.signs 32 1 0x73b8b732813282b18231b321432121303210b281802121303210426585b464b273826452813282b18231b52184212130321042658231213071203210213053203210 box17549_9_gram26_run0_eq (box17549_9_gram26_run32_eq)

private def box17549_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram26_run32 0 0 1 5 (168151325622323) false).map Grid.toRows)
private def box17549_9_gram26_left : Option (Grid 12) := box17549_9_gram26_leftRows.map Grid.ofRows
private theorem box17549_9_gram26_left_eq : splitChild? row17549Orientation.signs box17549_9_gram26_run32 0 0 1 5 (168151325622323) false = box17549_9_gram26_left := by decide +kernel

private def box17549_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_9_gram26_run32 0 0 1 5 (168151325622323) true).map Grid.toRows)
private def box17549_9_gram26_right : Option (Grid 12) := box17549_9_gram26_rightRows.map Grid.ofRows
private theorem box17549_9_gram26_right_eq : splitChild? row17549Orientation.signs box17549_9_gram26_run32 0 0 1 5 (168151325622323) true = box17549_9_gram26_right := by decide +kernel

private def box17549_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram26_left.bind (run row17549Orientation.signs 10 0xb182b162615282b1b2818231321021b8b154b521))).map Grid.toRows)
private def box17549_9_gram27_run0 : Option (Grid 12) := box17549_9_gram27_run0Rows.map Grid.ofRows
private theorem box17549_9_gram27_run0_eq : (box17549_9_gram26_left.bind (run row17549Orientation.signs 10 0xb182b162615282b1b2818231321021b8b154b521)) = box17549_9_gram27_run0 := by decide +kernel

private theorem box17549_9_gram27_run : box17549_9_gram26_left.bind (run row17549Orientation.signs 10 0xb182b162615282b1b2818231321021b8b154b521) = box17549_9_gram27_run0 :=
  box17549_9_gram27_run0_eq

def box17549_9_gram27 : Tree 12 := .close 10 0xb182b162615282b1b2818231321021b8b154b521
private theorem box17549_9_gram27_checked : box17549_9_gram27.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box17549_9_gram27_run (by decide +kernel)

private def box17549_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram26_right.bind (run row17549Orientation.signs 32 0x52b6b596b283b97395739753b382b562b732753282b1b781b96073b8539797a57395b983b0839753b342b142b73275328132713282b173b897a5987585b4b28384b2b382b342b142b73275328432813282b173b897a5b283b382b342b142b7327532842173b84253b73285215321))).map Grid.toRows)
private def box17549_9_gram28_run0 : Option (Grid 12) := box17549_9_gram28_run0Rows.map Grid.ofRows
private theorem box17549_9_gram28_run0_eq : (box17549_9_gram26_right.bind (run row17549Orientation.signs 32 0x52b6b596b283b97395739753b382b562b732753282b1b781b96073b8539797a57395b983b0839753b342b142b73275328132713282b173b897a5987585b4b28384b2b382b342b142b73275328432813282b173b897a5b283b382b342b142b7327532842173b84253b73285215321)) = box17549_9_gram28_run0 := by decide +kernel

private def box17549_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_9_gram28_run0.bind (run row17549Orientation.signs 23 0x52b6b596b283b97395739753b382b562b732753282b1b781b96073b8539797a57395b983b0839753b342b142b732))).map Grid.toRows)
private def box17549_9_gram28_run32 : Option (Grid 12) := box17549_9_gram28_run32Rows.map Grid.ofRows
private theorem box17549_9_gram28_run32_eq : (box17549_9_gram28_run0.bind (run row17549Orientation.signs 23 0x52b6b596b283b97395739753b382b562b732753282b1b781b96073b8539797a57395b983b0839753b342b142b732)) = box17549_9_gram28_run32 := by decide +kernel

private theorem box17549_9_gram28_run : box17549_9_gram26_right.bind (run row17549Orientation.signs 55 0x52b6b596b283b97395739753b382b562b732753282b1b781b96073b8539797a57395b983b0839753b342b142b73275328132713282b173b897a5987585b4b28384b2b382b342b142b73275328432813282b173b897a5b283b382b342b142b7327532842173b84253b73285215321) = box17549_9_gram28_run32 :=
  run_from_eq row17549Orientation.signs 32 23 0x52b6b596b283b97395739753b382b562b732753282b1b781b96073b8539797a57395b983b0839753b342b142b73275328132713282b173b897a5987585b4b28384b2b382b342b142b73275328432813282b173b897a5b283b382b342b142b7327532842173b84253b73285215321 box17549_9_gram28_run0_eq (box17549_9_gram28_run32_eq)

def box17549_9_gram28 : Tree 12 := .close 55 0x52b6b596b283b97395739753b382b562b732753282b1b781b96073b8539797a57395b983b0839753b342b142b73275328132713282b173b897a5987585b4b28384b2b382b342b142b73275328432813282b173b897a5b283b382b342b142b7327532842173b84253b73285215321
private theorem box17549_9_gram28_checked : box17549_9_gram28.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box17549_9_gram28_run (by decide +kernel)

def box17549_9_gram26 : Tree 12 := .split 33 0x73b8b732813282b18231b321432121303210b281802121303210426585b464b273826452813282b18231b52184212130321042658231213071203210213053203210 1 5 (168151325622323) box17549_9_gram27 box17549_9_gram28
private theorem box17549_9_gram26_checked : box17549_9_gram26.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box17549_9_gram26_run box17549_9_gram26_left_eq box17549_9_gram26_right_eq box17549_9_gram27_checked box17549_9_gram28_checked

def box17549_9_gram4 : Tree 12 := .split 2 0x64b24265 1 2 (88332935587362) box17549_9_gram5 box17549_9_gram26
theorem box17549_9_gram4_checked : box17549_9_gram4.checkToFrom row17549Orientation.signs (fun _ => false) box17549_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box17549_9_gram4_run box17549_9_gram4_left_eq box17549_9_gram4_right_eq box17549_9_gram5_checked box17549_9_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
