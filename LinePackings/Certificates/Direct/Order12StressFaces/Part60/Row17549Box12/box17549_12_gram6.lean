module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box12.Bounds

/-! # Gram checks for row 17549 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17549_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram5_left.bind (run row17549Orientation.signs 1 0x5310))).map Grid.toRows)
private def box17549_12_gram6_run0 : Option (Grid 12) := box17549_12_gram6_run0Rows.map Grid.ofRows
private theorem box17549_12_gram6_run0_eq : (box17549_12_gram5_left.bind (run row17549Orientation.signs 1 0x5310)) = box17549_12_gram6_run0 := by decide +kernel

private theorem box17549_12_gram6_run : box17549_12_gram5_left.bind (run row17549Orientation.signs 1 0x5310) = box17549_12_gram6_run0 :=
  box17549_12_gram6_run0_eq

private def box17549_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram6_run0 0 0 1 2 (58688933045736) false).map Grid.toRows)
private def box17549_12_gram6_left : Option (Grid 12) := box17549_12_gram6_leftRows.map Grid.ofRows
private theorem box17549_12_gram6_left_eq : splitChild? row17549Orientation.signs box17549_12_gram6_run0 0 0 1 2 (58688933045736) false = box17549_12_gram6_left := by decide +kernel

private def box17549_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram6_run0 0 0 1 2 (58688933045736) true).map Grid.toRows)
private def box17549_12_gram6_right : Option (Grid 12) := box17549_12_gram6_rightRows.map Grid.ofRows
private theorem box17549_12_gram6_right_eq : splitChild? row17549Orientation.signs box17549_12_gram6_run0 0 0 1 2 (58688933045736) true = box17549_12_gram6_right := by decide +kernel

private def box17549_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram6_left.bind (run row17549Orientation.signs 29 0x73b84031b32143214210b15482b14031b52143214210403143214210b154803282b1b2614031b52143214210b154615232414031b52143214021))).map Grid.toRows)
private def box17549_12_gram7_run0 : Option (Grid 12) := box17549_12_gram7_run0Rows.map Grid.ofRows
private theorem box17549_12_gram7_run0_eq : (box17549_12_gram6_left.bind (run row17549Orientation.signs 29 0x73b84031b32143214210b15482b14031b52143214210403143214210b154803282b1b2614031b52143214210b154615232414031b52143214021)) = box17549_12_gram7_run0 := by decide +kernel

private theorem box17549_12_gram7_run : box17549_12_gram6_left.bind (run row17549Orientation.signs 29 0x73b84031b32143214210b15482b14031b52143214210403143214210b154803282b1b2614031b52143214210b154615232414031b52143214021) = box17549_12_gram7_run0 :=
  box17549_12_gram7_run0_eq

private def box17549_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram7_run0 0 0 1 5 (141863825270063) false).map Grid.toRows)
private def box17549_12_gram7_left : Option (Grid 12) := box17549_12_gram7_leftRows.map Grid.ofRows
private theorem box17549_12_gram7_left_eq : splitChild? row17549Orientation.signs box17549_12_gram7_run0 0 0 1 5 (141863825270063) false = box17549_12_gram7_left := by decide +kernel

private def box17549_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram7_run0 0 0 1 5 (141863825270063) true).map Grid.toRows)
private def box17549_12_gram7_right : Option (Grid 12) := box17549_12_gram7_rightRows.map Grid.ofRows
private theorem box17549_12_gram7_right_eq : splitChild? row17549Orientation.signs box17549_12_gram7_run0 0 0 1 5 (141863825270063) true = box17549_12_gram7_right := by decide +kernel

private def box17549_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram7_left.bind (run row17549Orientation.signs 32 0x32a4327474a342a3a273a372432121b03240421073b8a287a39573a4a8537453a543a243b0626052743285b182b1b261534150414031b7218521b3215321432121b03240421082a771a5a3957385a185a87573a471a4b154a853a543a243b0626152605275327432713285b1b261534150414031b52153214321b021402121b0859032404210a3957385a543a1439043b062605271427532743285b1b2615341504140314321b021859032404210a3957385b1548093985394538543615285b1534150414031b5218521532143215021324084304210))).map Grid.toRows)
private def box17549_12_gram8_run0 : Option (Grid 12) := box17549_12_gram8_run0Rows.map Grid.ofRows
private theorem box17549_12_gram8_run0_eq : (box17549_12_gram7_left.bind (run row17549Orientation.signs 32 0x32a4327474a342a3a273a372432121b03240421073b8a287a39573a4a8537453a543a243b0626052743285b182b1b261534150414031b7218521b3215321432121b03240421082a771a5a3957385a185a87573a471a4b154a853a543a243b0626152605275327432713285b1b261534150414031b52153214321b021402121b0859032404210a3957385a543a1439043b062605271427532743285b1b2615341504140314321b021859032404210a3957385b1548093985394538543615285b1534150414031b5218521532143215021324084304210)) = box17549_12_gram8_run0 := by decide +kernel

private def box17549_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram8_run0.bind (run row17549Orientation.signs 32 0x32a4327474a342a3a273a372432121b03240421073b8a287a39573a4a8537453a543a243b0626052743285b182b1b261534150414031b7218521b3215321432121b03240421082a771a5a3957385a185a87573a471a4b154a853a543a243b0626152605275327432713285b1b261534150414031b52153214321b021402121b0859032404210a3957385a543a1439043b06260527142))).map Grid.toRows)
private def box17549_12_gram8_run32 : Option (Grid 12) := box17549_12_gram8_run32Rows.map Grid.ofRows
private theorem box17549_12_gram8_run32_eq : (box17549_12_gram8_run0.bind (run row17549Orientation.signs 32 0x32a4327474a342a3a273a372432121b03240421073b8a287a39573a4a8537453a543a243b0626052743285b182b1b261534150414031b7218521b3215321432121b03240421082a771a5a3957385a185a87573a471a4b154a853a543a243b0626152605275327432713285b1b261534150414031b52153214321b021402121b0859032404210a3957385a543a1439043b06260527142)) = box17549_12_gram8_run32 := by decide +kernel

private def box17549_12_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram8_run32.bind (run row17549Orientation.signs 32 0x32a4327474a342a3a273a372432121b03240421073b8a287a39573a4a8537453a543a243b0626052743285b182b1b261534150414031b7218521b3215321432121b03240421082a771a5a3957385a185a87573a471a4))).map Grid.toRows)
private def box17549_12_gram8_run64 : Option (Grid 12) := box17549_12_gram8_run64Rows.map Grid.ofRows
private theorem box17549_12_gram8_run64_eq : (box17549_12_gram8_run32.bind (run row17549Orientation.signs 32 0x32a4327474a342a3a273a372432121b03240421073b8a287a39573a4a8537453a543a243b0626052743285b182b1b261534150414031b7218521b3215321432121b03240421082a771a5a3957385a185a87573a471a4)) = box17549_12_gram8_run64 := by decide +kernel

private def box17549_12_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram8_run64.bind (run row17549Orientation.signs 11 0x32a4327474a342a3a273a372432121b03240421073b8))).map Grid.toRows)
private def box17549_12_gram8_run96 : Option (Grid 12) := box17549_12_gram8_run96Rows.map Grid.ofRows
private theorem box17549_12_gram8_run96_eq : (box17549_12_gram8_run64.bind (run row17549Orientation.signs 11 0x32a4327474a342a3a273a372432121b03240421073b8)) = box17549_12_gram8_run96 := by decide +kernel

private theorem box17549_12_gram8_run : box17549_12_gram7_left.bind (run row17549Orientation.signs 107 0x32a4327474a342a3a273a372432121b03240421073b8a287a39573a4a8537453a543a243b0626052743285b182b1b261534150414031b7218521b3215321432121b03240421082a771a5a3957385a185a87573a471a4b154a853a543a243b0626152605275327432713285b1b261534150414031b52153214321b021402121b0859032404210a3957385a543a1439043b062605271427532743285b1b2615341504140314321b021859032404210a3957385b1548093985394538543615285b1534150414031b5218521532143215021324084304210) = box17549_12_gram8_run96 :=
  run_from_eq row17549Orientation.signs 32 75 0x32a4327474a342a3a273a372432121b03240421073b8a287a39573a4a8537453a543a243b0626052743285b182b1b261534150414031b7218521b3215321432121b03240421082a771a5a3957385a185a87573a471a4b154a853a543a243b0626152605275327432713285b1b261534150414031b52153214321b021402121b0859032404210a3957385a543a1439043b062605271427532743285b1b2615341504140314321b021859032404210a3957385b1548093985394538543615285b1534150414031b5218521532143215021324084304210 box17549_12_gram8_run0_eq (run_from_eq row17549Orientation.signs 32 43 0x32a4327474a342a3a273a372432121b03240421073b8a287a39573a4a8537453a543a243b0626052743285b182b1b261534150414031b7218521b3215321432121b03240421082a771a5a3957385a185a87573a471a4b154a853a543a243b0626152605275327432713285b1b261534150414031b52153214321b021402121b0859032404210a3957385a543a1439043b06260527142 box17549_12_gram8_run32_eq (run_from_eq row17549Orientation.signs 32 11 0x32a4327474a342a3a273a372432121b03240421073b8a287a39573a4a8537453a543a243b0626052743285b182b1b261534150414031b7218521b3215321432121b03240421082a771a5a3957385a185a87573a471a4 box17549_12_gram8_run64_eq (box17549_12_gram8_run96_eq)))

def box17549_12_gram8 : Tree 12 := .close 107 0x32a4327474a342a3a273a372432121b03240421073b8a287a39573a4a8537453a543a243b0626052743285b182b1b261534150414031b7218521b3215321432121b03240421082a771a5a3957385a185a87573a471a4b154a853a543a243b0626152605275327432713285b1b261534150414031b52153214321b021402121b0859032404210a3957385a543a1439043b062605271427532743285b1b2615341504140314321b021859032404210a3957385b1548093985394538543615285b1534150414031b5218521532143215021324084304210
private theorem box17549_12_gram8_checked : box17549_12_gram8.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box17549_12_gram8_run (by decide +kernel)

private def box17549_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram7_right.bind (run row17549Orientation.signs 4 0x85b1b521b1548521))).map Grid.toRows)
private def box17549_12_gram9_run0 : Option (Grid 12) := box17549_12_gram9_run0Rows.map Grid.ofRows
private theorem box17549_12_gram9_run0_eq : (box17549_12_gram7_right.bind (run row17549Orientation.signs 4 0x85b1b521b1548521)) = box17549_12_gram9_run0 := by decide +kernel

private theorem box17549_12_gram9_run : box17549_12_gram7_right.bind (run row17549Orientation.signs 4 0x85b1b521b1548521) = box17549_12_gram9_run0 :=
  box17549_12_gram9_run0_eq

private def box17549_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram9_run0 0 0 1 2 (42638547265097) false).map Grid.toRows)
private def box17549_12_gram9_left : Option (Grid 12) := box17549_12_gram9_leftRows.map Grid.ofRows
private theorem box17549_12_gram9_left_eq : splitChild? row17549Orientation.signs box17549_12_gram9_run0 0 0 1 2 (42638547265097) false = box17549_12_gram9_left := by decide +kernel

private def box17549_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram9_run0 0 0 1 2 (42638547265097) true).map Grid.toRows)
private def box17549_12_gram9_right : Option (Grid 12) := box17549_12_gram9_rightRows.map Grid.ofRows
private theorem box17549_12_gram9_right_eq : splitChild? row17549Orientation.signs box17549_12_gram9_run0 0 0 1 2 (42638547265097) true = box17549_12_gram9_right := by decide +kernel

private def box17549_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram9_left.bind (run row17549Orientation.signs 4 0x4031432140214210))).map Grid.toRows)
private def box17549_12_gram10_run0 : Option (Grid 12) := box17549_12_gram10_run0Rows.map Grid.ofRows
private theorem box17549_12_gram10_run0_eq : (box17549_12_gram9_left.bind (run row17549Orientation.signs 4 0x4031432140214210)) = box17549_12_gram10_run0 := by decide +kernel

private theorem box17549_12_gram10_run : box17549_12_gram9_left.bind (run row17549Orientation.signs 4 0x4031432140214210) = box17549_12_gram10_run0 :=
  box17549_12_gram10_run0_eq

def box17549_12_gram10 : Tree 12 := .close 4 0x4031432140214210
private theorem box17549_12_gram10_checked : box17549_12_gram10.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box17549_12_gram10_run (by decide +kernel)

private def box17549_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram9_right.bind (run row17549Orientation.signs 32 0xa395a37573a45394537494a374a3a543a372753274325341a2414321324073b8a395a17573a471a44253a543a243a3727532743271325341a2414031b721b3214321324073b8a395a17571a494534253a543a243a3727532743271325341a2414031b721b3214321324073b8a39571a44253a543a2437432713253414031b72143213240a395738571a44253a543a14375327432713253414031b32143213240a39573854253b26153414031852153214321402171203210))).map Grid.toRows)
private def box17549_12_gram11_run0 : Option (Grid 12) := box17549_12_gram11_run0Rows.map Grid.ofRows
private theorem box17549_12_gram11_run0_eq : (box17549_12_gram9_right.bind (run row17549Orientation.signs 32 0xa395a37573a45394537494a374a3a543a372753274325341a2414321324073b8a395a17573a471a44253a543a243a3727532743271325341a2414031b721b3214321324073b8a395a17571a494534253a543a243a3727532743271325341a2414031b721b3214321324073b8a39571a44253a543a2437432713253414031b72143213240a395738571a44253a543a14375327432713253414031b32143213240a39573854253b26153414031852153214321402171203210)) = box17549_12_gram11_run0 := by decide +kernel

private def box17549_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram11_run0.bind (run row17549Orientation.signs 32 0xa395a37573a45394537494a374a3a543a372753274325341a2414321324073b8a395a17573a471a44253a543a243a3727532743271325341a2414031b721b3214321324073b8a395a17571a494534253a543a243a3727532743271325341a2414031b721b3214321324073b8a39571a44253a543a2437432))).map Grid.toRows)
private def box17549_12_gram11_run32 : Option (Grid 12) := box17549_12_gram11_run32Rows.map Grid.ofRows
private theorem box17549_12_gram11_run32_eq : (box17549_12_gram11_run0.bind (run row17549Orientation.signs 32 0xa395a37573a45394537494a374a3a543a372753274325341a2414321324073b8a395a17573a471a44253a543a243a3727532743271325341a2414031b721b3214321324073b8a395a17571a494534253a543a243a3727532743271325341a2414031b721b3214321324073b8a39571a44253a543a2437432)) = box17549_12_gram11_run32 := by decide +kernel

private def box17549_12_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram11_run32.bind (run row17549Orientation.signs 28 0xa395a37573a45394537494a374a3a543a372753274325341a2414321324073b8a395a17573a471a44253a543a243a3727532743271325341))).map Grid.toRows)
private def box17549_12_gram11_run64 : Option (Grid 12) := box17549_12_gram11_run64Rows.map Grid.ofRows
private theorem box17549_12_gram11_run64_eq : (box17549_12_gram11_run32.bind (run row17549Orientation.signs 28 0xa395a37573a45394537494a374a3a543a372753274325341a2414321324073b8a395a17573a471a44253a543a243a3727532743271325341)) = box17549_12_gram11_run64 := by decide +kernel

private theorem box17549_12_gram11_run : box17549_12_gram9_right.bind (run row17549Orientation.signs 92 0xa395a37573a45394537494a374a3a543a372753274325341a2414321324073b8a395a17573a471a44253a543a243a3727532743271325341a2414031b721b3214321324073b8a395a17571a494534253a543a243a3727532743271325341a2414031b721b3214321324073b8a39571a44253a543a2437432713253414031b72143213240a395738571a44253a543a14375327432713253414031b32143213240a39573854253b26153414031852153214321402171203210) = box17549_12_gram11_run64 :=
  run_from_eq row17549Orientation.signs 32 60 0xa395a37573a45394537494a374a3a543a372753274325341a2414321324073b8a395a17573a471a44253a543a243a3727532743271325341a2414031b721b3214321324073b8a395a17571a494534253a543a243a3727532743271325341a2414031b721b3214321324073b8a39571a44253a543a2437432713253414031b72143213240a395738571a44253a543a14375327432713253414031b32143213240a39573854253b26153414031852153214321402171203210 box17549_12_gram11_run0_eq (run_from_eq row17549Orientation.signs 32 28 0xa395a37573a45394537494a374a3a543a372753274325341a2414321324073b8a395a17573a471a44253a543a243a3727532743271325341a2414031b721b3214321324073b8a395a17571a494534253a543a243a3727532743271325341a2414031b721b3214321324073b8a39571a44253a543a2437432 box17549_12_gram11_run32_eq (box17549_12_gram11_run64_eq))

def box17549_12_gram11 : Tree 12 := .close 92 0xa395a37573a45394537494a374a3a543a372753274325341a2414321324073b8a395a17573a471a44253a543a243a3727532743271325341a2414031b721b3214321324073b8a395a17571a494534253a543a243a3727532743271325341a2414031b721b3214321324073b8a39571a44253a543a2437432713253414031b72143213240a395738571a44253a543a14375327432713253414031b32143213240a39573854253b26153414031852153214321402171203210
private theorem box17549_12_gram11_checked : box17549_12_gram11.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box17549_12_gram11_run (by decide +kernel)

def box17549_12_gram9 : Tree 12 := .split 4 0x85b1b521b1548521 1 2 (42638547265097) box17549_12_gram10 box17549_12_gram11
private theorem box17549_12_gram9_checked : box17549_12_gram9.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box17549_12_gram9_run box17549_12_gram9_left_eq box17549_12_gram9_right_eq box17549_12_gram10_checked box17549_12_gram11_checked

def box17549_12_gram7 : Tree 12 := .split 29 0x73b84031b32143214210b15482b14031b52143214210403143214210b154803282b1b2614031b52143214210b154615232414031b52143214021 1 5 (141863825270063) box17549_12_gram8 box17549_12_gram9
private theorem box17549_12_gram7_checked : box17549_12_gram7.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box17549_12_gram7_run box17549_12_gram7_left_eq box17549_12_gram7_right_eq box17549_12_gram8_checked box17549_12_gram9_checked

private def box17549_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram6_right.bind (run row17549Orientation.signs 19 0x426564b26452426564b26452426564b261b2645282b1b261b1546152a3418231b52143213210))).map Grid.toRows)
private def box17549_12_gram12_run0 : Option (Grid 12) := box17549_12_gram12_run0Rows.map Grid.ofRows
private theorem box17549_12_gram12_run0_eq : (box17549_12_gram6_right.bind (run row17549Orientation.signs 19 0x426564b26452426564b26452426564b261b2645282b1b261b1546152a3418231b52143213210)) = box17549_12_gram12_run0 := by decide +kernel

private theorem box17549_12_gram12_run : box17549_12_gram6_right.bind (run row17549Orientation.signs 19 0x426564b26452426564b26452426564b261b2645282b1b261b1546152a3418231b52143213210) = box17549_12_gram12_run0 :=
  box17549_12_gram12_run0_eq

private def box17549_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram12_run0 0 0 1 5 (141863825270063) false).map Grid.toRows)
private def box17549_12_gram12_left : Option (Grid 12) := box17549_12_gram12_leftRows.map Grid.ofRows
private theorem box17549_12_gram12_left_eq : splitChild? row17549Orientation.signs box17549_12_gram12_run0 0 0 1 5 (141863825270063) false = box17549_12_gram12_left := by decide +kernel

private def box17549_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram12_run0 0 0 1 5 (141863825270063) true).map Grid.toRows)
private def box17549_12_gram12_right : Option (Grid 12) := box17549_12_gram12_rightRows.map Grid.ofRows
private theorem box17549_12_gram12_right_eq : splitChild? row17549Orientation.signs box17549_12_gram12_run0 0 0 1 5 (141863825270063) true = box17549_12_gram12_right := by decide +kernel

private def box17549_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram12_left.bind (run row17549Orientation.signs 32 0x738573a474a3a3727532743285b1b521852153214321321082a721b673a5a39573854265b154a8534253a543a24364b253b251b26152753285b1b261b5218521b32153214321321064b521b5a39573854265b1544253a54364b253b27382b562615285b182b1b26185216421b32153214321321021b6a3954265b15464b26452615285b1b5215321))).map Grid.toRows)
private def box17549_12_gram13_run0 : Option (Grid 12) := box17549_12_gram13_run0Rows.map Grid.ofRows
private theorem box17549_12_gram13_run0_eq : (box17549_12_gram12_left.bind (run row17549Orientation.signs 32 0x738573a474a3a3727532743285b1b521852153214321321082a721b673a5a39573854265b154a8534253a543a24364b253b251b26152753285b1b261b5218521b32153214321321064b521b5a39573854265b1544253a54364b253b27382b562615285b182b1b26185216421b32153214321321021b6a3954265b15464b26452615285b1b5215321)) = box17549_12_gram13_run0 := by decide +kernel

private def box17549_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram13_run0.bind (run row17549Orientation.signs 32 0x738573a474a3a3727532743285b1b521852153214321321082a721b673a5a39573854265b154a8534253a543a24364b253b251b26152753285b1b261b5218521b321532143213210))).map Grid.toRows)
private def box17549_12_gram13_run32 : Option (Grid 12) := box17549_12_gram13_run32Rows.map Grid.ofRows
private theorem box17549_12_gram13_run32_eq : (box17549_12_gram13_run0.bind (run row17549Orientation.signs 32 0x738573a474a3a3727532743285b1b521852153214321321082a721b673a5a39573854265b154a8534253a543a24364b253b251b26152753285b1b261b5218521b321532143213210)) = box17549_12_gram13_run32 := by decide +kernel

private def box17549_12_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram13_run32.bind (run row17549Orientation.signs 4 0x738573a474a3a372))).map Grid.toRows)
private def box17549_12_gram13_run64 : Option (Grid 12) := box17549_12_gram13_run64Rows.map Grid.ofRows
private theorem box17549_12_gram13_run64_eq : (box17549_12_gram13_run32.bind (run row17549Orientation.signs 4 0x738573a474a3a372)) = box17549_12_gram13_run64 := by decide +kernel

private theorem box17549_12_gram13_run : box17549_12_gram12_left.bind (run row17549Orientation.signs 68 0x738573a474a3a3727532743285b1b521852153214321321082a721b673a5a39573854265b154a8534253a543a24364b253b251b26152753285b1b261b5218521b32153214321321064b521b5a39573854265b1544253a54364b253b27382b562615285b182b1b26185216421b32153214321321021b6a3954265b15464b26452615285b1b5215321) = box17549_12_gram13_run64 :=
  run_from_eq row17549Orientation.signs 32 36 0x738573a474a3a3727532743285b1b521852153214321321082a721b673a5a39573854265b154a8534253a543a24364b253b251b26152753285b1b261b5218521b32153214321321064b521b5a39573854265b1544253a54364b253b27382b562615285b182b1b26185216421b32153214321321021b6a3954265b15464b26452615285b1b5215321 box17549_12_gram13_run0_eq (run_from_eq row17549Orientation.signs 32 4 0x738573a474a3a3727532743285b1b521852153214321321082a721b673a5a39573854265b154a8534253a543a24364b253b251b26152753285b1b261b5218521b321532143213210 box17549_12_gram13_run32_eq (box17549_12_gram13_run64_eq))

def box17549_12_gram13 : Tree 12 := .close 68 0x738573a474a3a3727532743285b1b521852153214321321082a721b673a5a39573854265b154a8534253a543a24364b253b251b26152753285b1b261b5218521b32153214321321064b521b5a39573854265b1544253a54364b253b27382b562615285b182b1b26185216421b32153214321321021b6a3954265b15464b26452615285b1b5215321
private theorem box17549_12_gram13_checked : box17549_12_gram13.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box17549_12_gram13_run (by decide +kernel)

private def box17549_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram12_right.bind (run row17549Orientation.signs 10 0x738585b1852173b885b686b1b521b321b1545321))).map Grid.toRows)
private def box17549_12_gram14_run0 : Option (Grid 12) := box17549_12_gram14_run0Rows.map Grid.ofRows
private theorem box17549_12_gram14_run0_eq : (box17549_12_gram12_right.bind (run row17549Orientation.signs 10 0x738585b1852173b885b686b1b521b321b1545321)) = box17549_12_gram14_run0 := by decide +kernel

private theorem box17549_12_gram14_run : box17549_12_gram12_right.bind (run row17549Orientation.signs 10 0x738585b1852173b885b686b1b521b321b1545321) = box17549_12_gram14_run0 :=
  box17549_12_gram14_run0_eq

private def box17549_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram14_run0 0 0 1 2 (74739318826375) false).map Grid.toRows)
private def box17549_12_gram14_left : Option (Grid 12) := box17549_12_gram14_leftRows.map Grid.ofRows
private theorem box17549_12_gram14_left_eq : splitChild? row17549Orientation.signs box17549_12_gram14_run0 0 0 1 2 (74739318826375) false = box17549_12_gram14_left := by decide +kernel

private def box17549_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_12_gram14_run0 0 0 1 2 (74739318826375) true).map Grid.toRows)
private def box17549_12_gram14_right : Option (Grid 12) := box17549_12_gram14_rightRows.map Grid.ofRows
private theorem box17549_12_gram14_right_eq : splitChild? row17549Orientation.signs box17549_12_gram14_run0 0 0 1 2 (74739318826375) true = box17549_12_gram14_right := by decide +kernel

private def box17549_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram14_left.bind (run row17549Orientation.signs 32 0x976276b1b78197a5926571a474a395739753a5439243a143a37275327432713273b897a5a39573a471a4a543a372b7327532743273b894a797a5a39573a49753a543a243a372b7327532743273b873a5a395a543a243b342b7327532b32173b8a3954253a543b342b732b261432173b8a39542536152b732b321532143213210))).map Grid.toRows)
private def box17549_12_gram15_run0 : Option (Grid 12) := box17549_12_gram15_run0Rows.map Grid.ofRows
private theorem box17549_12_gram15_run0_eq : (box17549_12_gram14_left.bind (run row17549Orientation.signs 32 0x976276b1b78197a5926571a474a395739753a5439243a143a37275327432713273b897a5a39573a471a4a543a372b7327532743273b894a797a5a39573a49753a543a243a372b7327532743273b873a5a395a543a243b342b7327532b32173b8a3954253a543b342b732b261432173b8a39542536152b732b321532143213210)) = box17549_12_gram15_run0 := by decide +kernel

private def box17549_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram15_run0.bind (run row17549Orientation.signs 32 0x976276b1b78197a5926571a474a395739753a5439243a143a37275327432713273b897a5a39573a471a4a543a372b7327532743273b894a797a5a39573a49753))).map Grid.toRows)
private def box17549_12_gram15_run32 : Option (Grid 12) := box17549_12_gram15_run32Rows.map Grid.ofRows
private theorem box17549_12_gram15_run32_eq : (box17549_12_gram15_run0.bind (run row17549Orientation.signs 32 0x976276b1b78197a5926571a474a395739753a5439243a143a37275327432713273b897a5a39573a471a4a543a372b7327532743273b894a797a5a39573a49753)) = box17549_12_gram15_run32 := by decide +kernel

private theorem box17549_12_gram15_run : box17549_12_gram14_left.bind (run row17549Orientation.signs 64 0x976276b1b78197a5926571a474a395739753a5439243a143a37275327432713273b897a5a39573a471a4a543a372b7327532743273b894a797a5a39573a49753a543a243a372b7327532743273b873a5a395a543a243b342b7327532b32173b8a3954253a543b342b732b261432173b8a39542536152b732b321532143213210) = box17549_12_gram15_run32 :=
  run_from_eq row17549Orientation.signs 32 32 0x976276b1b78197a5926571a474a395739753a5439243a143a37275327432713273b897a5a39573a471a4a543a372b7327532743273b894a797a5a39573a49753a543a243a372b7327532743273b873a5a395a543a243b342b7327532b32173b8a3954253a543b342b732b261432173b8a39542536152b732b321532143213210 box17549_12_gram15_run0_eq (box17549_12_gram15_run32_eq)

def box17549_12_gram15 : Tree 12 := .close 64 0x976276b1b78197a5926571a474a395739753a5439243a143a37275327432713273b897a5a39573a471a4a543a372b7327532743273b894a797a5a39573a49753a543a243a372b7327532743273b873a5a395a543a243b342b7327532b32173b8a3954253a543b342b732b261432173b8a39542536152b732b321532143213210
private theorem box17549_12_gram15_checked : box17549_12_gram15.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box17549_12_gram15_run (by decide +kernel)

private def box17549_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_12_gram14_right.bind (run row17549Orientation.signs 32 0x328773a5a395a543a372753282b1a287958673a5a3957385a8539853a543a243753286b185b18521a3957385425361b285327532813282b18231532143213210))).map Grid.toRows)
private def box17549_12_gram16_run0 : Option (Grid 12) := box17549_12_gram16_run0Rows.map Grid.ofRows
private theorem box17549_12_gram16_run0_eq : (box17549_12_gram14_right.bind (run row17549Orientation.signs 32 0x328773a5a395a543a372753282b1a287958673a5a3957385a8539853a543a243753286b185b18521a3957385425361b285327532813282b18231532143213210)) = box17549_12_gram16_run0 := by decide +kernel

private theorem box17549_12_gram16_run : box17549_12_gram14_right.bind (run row17549Orientation.signs 32 0x328773a5a395a543a372753282b1a287958673a5a3957385a8539853a543a243753286b185b18521a3957385425361b285327532813282b18231532143213210) = box17549_12_gram16_run0 :=
  box17549_12_gram16_run0_eq

def box17549_12_gram16 : Tree 12 := .close 32 0x328773a5a395a543a372753282b1a287958673a5a3957385a8539853a543a243753286b185b18521a3957385425361b285327532813282b18231532143213210
private theorem box17549_12_gram16_checked : box17549_12_gram16.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box17549_12_gram16_run (by decide +kernel)

def box17549_12_gram14 : Tree 12 := .split 10 0x738585b1852173b885b686b1b521b321b1545321 1 2 (74739318826375) box17549_12_gram15 box17549_12_gram16
private theorem box17549_12_gram14_checked : box17549_12_gram14.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box17549_12_gram14_run box17549_12_gram14_left_eq box17549_12_gram14_right_eq box17549_12_gram15_checked box17549_12_gram16_checked

def box17549_12_gram12 : Tree 12 := .split 19 0x426564b26452426564b26452426564b261b2645282b1b261b1546152a3418231b52143213210 1 5 (141863825270063) box17549_12_gram13 box17549_12_gram14
private theorem box17549_12_gram12_checked : box17549_12_gram12.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box17549_12_gram12_run box17549_12_gram12_left_eq box17549_12_gram12_right_eq box17549_12_gram13_checked box17549_12_gram14_checked

def box17549_12_gram6 : Tree 12 := .split 1 0x5310 1 2 (58688933045736) box17549_12_gram7 box17549_12_gram12
theorem box17549_12_gram6_checked : box17549_12_gram6.checkToFrom row17549Orientation.signs (fun _ => false) box17549_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box17549_12_gram6_run box17549_12_gram6_left_eq box17549_12_gram6_right_eq box17549_12_gram7_checked box17549_12_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
