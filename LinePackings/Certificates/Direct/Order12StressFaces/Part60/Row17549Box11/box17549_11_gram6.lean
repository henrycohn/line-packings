module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box11.Bounds

/-! # Gram checks for row 17549 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17549_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram5_left.bind (run row17549Orientation.signs 1 0x5310))).map Grid.toRows)
private def box17549_11_gram6_run0 : Option (Grid 12) := box17549_11_gram6_run0Rows.map Grid.ofRows
private theorem box17549_11_gram6_run0_eq : (box17549_11_gram5_left.bind (run row17549Orientation.signs 1 0x5310)) = box17549_11_gram6_run0 := by decide +kernel

private theorem box17549_11_gram6_run : box17549_11_gram5_left.bind (run row17549Orientation.signs 1 0x5310) = box17549_11_gram6_run0 :=
  box17549_11_gram6_run0_eq

private def box17549_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_11_gram6_run0 0 0 1 2 (57732647687771) false).map Grid.toRows)
private def box17549_11_gram6_left : Option (Grid 12) := box17549_11_gram6_leftRows.map Grid.ofRows
private theorem box17549_11_gram6_left_eq : splitChild? row17549Orientation.signs box17549_11_gram6_run0 0 0 1 2 (57732647687771) false = box17549_11_gram6_left := by decide +kernel

private def box17549_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_11_gram6_run0 0 0 1 2 (57732647687771) true).map Grid.toRows)
private def box17549_11_gram6_right : Option (Grid 12) := box17549_11_gram6_rightRows.map Grid.ofRows
private theorem box17549_11_gram6_right_eq : splitChild? row17549Orientation.signs box17549_11_gram6_run0 0 0 1 2 (57732647687771) true = box17549_11_gram6_right := by decide +kernel

private def box17549_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram6_left.bind (run row17549Orientation.signs 21 0x40314321421073b8403143214210803282b1b2614031b32143214210b15432414031b521432140216120))).map Grid.toRows)
private def box17549_11_gram7_run0 : Option (Grid 12) := box17549_11_gram7_run0Rows.map Grid.ofRows
private theorem box17549_11_gram7_run0_eq : (box17549_11_gram6_left.bind (run row17549Orientation.signs 21 0x40314321421073b8403143214210803282b1b2614031b32143214210b15432414031b521432140216120)) = box17549_11_gram7_run0 := by decide +kernel

private theorem box17549_11_gram7_run : box17549_11_gram6_left.bind (run row17549Orientation.signs 21 0x40314321421073b8403143214210803282b1b2614031b32143214210b15432414031b521432140216120) = box17549_11_gram7_run0 :=
  box17549_11_gram7_run0_eq

private def box17549_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_11_gram7_run0 0 0 1 5 (141247229609602) false).map Grid.toRows)
private def box17549_11_gram7_left : Option (Grid 12) := box17549_11_gram7_leftRows.map Grid.ofRows
private theorem box17549_11_gram7_left_eq : splitChild? row17549Orientation.signs box17549_11_gram7_run0 0 0 1 5 (141247229609602) false = box17549_11_gram7_left := by decide +kernel

private def box17549_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_11_gram7_run0 0 0 1 5 (141247229609602) true).map Grid.toRows)
private def box17549_11_gram7_right : Option (Grid 12) := box17549_11_gram7_rightRows.map Grid.ofRows
private theorem box17549_11_gram7_right_eq : splitChild? row17549Orientation.signs box17549_11_gram7_run0 0 0 1 5 (141247229609602) true = box17549_11_gram7_right := by decide +kernel

private def box17549_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram7_left.bind (run row17549Orientation.signs 32 0xa283a273a853a543a872a372853282b1b28173b832b882a7a287a39573a4b154a853a543a243743285b182b15341b721b5218521b3215321432121b03240421082a771a5a3957385a1857185a87571a4b154a8537453a543a243b0626052714275327432a13285b1b261534150414031b5214321b021859032404210a3957385b15480939853a2538543615285b1534150414031b5218521532143215021324084304210))).map Grid.toRows)
private def box17549_11_gram8_run0 : Option (Grid 12) := box17549_11_gram8_run0Rows.map Grid.ofRows
private theorem box17549_11_gram8_run0_eq : (box17549_11_gram7_left.bind (run row17549Orientation.signs 32 0xa283a273a853a543a872a372853282b1b28173b832b882a7a287a39573a4b154a853a543a243743285b182b15341b721b5218521b3215321432121b03240421082a771a5a3957385a1857185a87571a4b154a8537453a543a243b0626052714275327432a13285b1b261534150414031b5214321b021859032404210a3957385b15480939853a2538543615285b1534150414031b5218521532143215021324084304210)) = box17549_11_gram8_run0 := by decide +kernel

private def box17549_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram8_run0.bind (run row17549Orientation.signs 32 0xa283a273a853a543a872a372853282b1b28173b832b882a7a287a39573a4b154a853a543a243743285b182b15341b721b5218521b3215321432121b03240421082a771a5a3957385a1857185a87571a4b154a8537453a543a243b0626052714275327432))).map Grid.toRows)
private def box17549_11_gram8_run32 : Option (Grid 12) := box17549_11_gram8_run32Rows.map Grid.ofRows
private theorem box17549_11_gram8_run32_eq : (box17549_11_gram8_run0.bind (run row17549Orientation.signs 32 0xa283a273a853a543a872a372853282b1b28173b832b882a7a287a39573a4b154a853a543a243743285b182b15341b721b5218521b3215321432121b03240421082a771a5a3957385a1857185a87571a4b154a8537453a543a243b0626052714275327432)) = box17549_11_gram8_run32 := by decide +kernel

private def box17549_11_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram8_run32.bind (run row17549Orientation.signs 18 0xa283a273a853a543a872a372853282b1b28173b832b882a7a287a39573a4b154a853a543))).map Grid.toRows)
private def box17549_11_gram8_run64 : Option (Grid 12) := box17549_11_gram8_run64Rows.map Grid.ofRows
private theorem box17549_11_gram8_run64_eq : (box17549_11_gram8_run32.bind (run row17549Orientation.signs 18 0xa283a273a853a543a872a372853282b1b28173b832b882a7a287a39573a4b154a853a543)) = box17549_11_gram8_run64 := by decide +kernel

private theorem box17549_11_gram8_run : box17549_11_gram7_left.bind (run row17549Orientation.signs 82 0xa283a273a853a543a872a372853282b1b28173b832b882a7a287a39573a4b154a853a543a243743285b182b15341b721b5218521b3215321432121b03240421082a771a5a3957385a1857185a87571a4b154a8537453a543a243b0626052714275327432a13285b1b261534150414031b5214321b021859032404210a3957385b15480939853a2538543615285b1534150414031b5218521532143215021324084304210) = box17549_11_gram8_run64 :=
  run_from_eq row17549Orientation.signs 32 50 0xa283a273a853a543a872a372853282b1b28173b832b882a7a287a39573a4b154a853a543a243743285b182b15341b721b5218521b3215321432121b03240421082a771a5a3957385a1857185a87571a4b154a8537453a543a243b0626052714275327432a13285b1b261534150414031b5214321b021859032404210a3957385b15480939853a2538543615285b1534150414031b5218521532143215021324084304210 box17549_11_gram8_run0_eq (run_from_eq row17549Orientation.signs 32 18 0xa283a273a853a543a872a372853282b1b28173b832b882a7a287a39573a4b154a853a543a243743285b182b15341b721b5218521b3215321432121b03240421082a771a5a3957385a1857185a87571a4b154a8537453a543a243b0626052714275327432 box17549_11_gram8_run32_eq (box17549_11_gram8_run64_eq))

def box17549_11_gram8 : Tree 12 := .close 82 0xa283a273a853a543a872a372853282b1b28173b832b882a7a287a39573a4b154a853a543a243743285b182b15341b721b5218521b3215321432121b03240421082a771a5a3957385a1857185a87571a4b154a8537453a543a243b0626052714275327432a13285b1b261534150414031b5214321b021859032404210a3957385b15480939853a2538543615285b1534150414031b5218521532143215021324084304210
private theorem box17549_11_gram8_checked : box17549_11_gram8.checkToFrom row17549Orientation.signs (fun _ => false) box17549_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box17549_11_gram8_run (by decide +kernel)

private def box17549_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram7_right.bind (run row17549Orientation.signs 20 0x73854253854385b153414031b521432132408430b154425371525341403185215321432132404210))).map Grid.toRows)
private def box17549_11_gram9_run0 : Option (Grid 12) := box17549_11_gram9_run0Rows.map Grid.ofRows
private theorem box17549_11_gram9_run0_eq : (box17549_11_gram7_right.bind (run row17549Orientation.signs 20 0x73854253854385b153414031b521432132408430b154425371525341403185215321432132404210)) = box17549_11_gram9_run0 := by decide +kernel

private theorem box17549_11_gram9_run : box17549_11_gram7_right.bind (run row17549Orientation.signs 20 0x73854253854385b153414031b521432132408430b154425371525341403185215321432132404210) = box17549_11_gram9_run0 :=
  box17549_11_gram9_run0_eq

private def box17549_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_11_gram9_run0 0 0 1 2 (41614309046434) false).map Grid.toRows)
private def box17549_11_gram9_left : Option (Grid 12) := box17549_11_gram9_leftRows.map Grid.ofRows
private theorem box17549_11_gram9_left_eq : splitChild? row17549Orientation.signs box17549_11_gram9_run0 0 0 1 2 (41614309046434) false = box17549_11_gram9_left := by decide +kernel

private def box17549_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_11_gram9_run0 0 0 1 2 (41614309046434) true).map Grid.toRows)
private def box17549_11_gram9_right : Option (Grid 12) := box17549_11_gram9_rightRows.map Grid.ofRows
private theorem box17549_11_gram9_right_eq : splitChild? row17549Orientation.signs box17549_11_gram9_run0 0 0 1 2 (41614309046434) true = box17549_11_gram9_right := by decide +kernel

private def box17549_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram9_left.bind (run row17549Orientation.signs 4 0x4031432140214210))).map Grid.toRows)
private def box17549_11_gram10_run0 : Option (Grid 12) := box17549_11_gram10_run0Rows.map Grid.ofRows
private theorem box17549_11_gram10_run0_eq : (box17549_11_gram9_left.bind (run row17549Orientation.signs 4 0x4031432140214210)) = box17549_11_gram10_run0 := by decide +kernel

private theorem box17549_11_gram10_run : box17549_11_gram9_left.bind (run row17549Orientation.signs 4 0x4031432140214210) = box17549_11_gram10_run0 :=
  box17549_11_gram10_run0_eq

def box17549_11_gram10 : Tree 12 := .close 4 0x4031432140214210
private theorem box17549_11_gram10_checked : box17549_11_gram10.checkToFrom row17549Orientation.signs (fun _ => false) box17549_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box17549_11_gram10_run (by decide +kernel)

private def box17549_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram9_right.bind (run row17549Orientation.signs 32 0xa3723271a24173b8b3873287a395a17573a471a474a3a273a543a243a37274327132b781a241b7214321324073b873a5a395a17571a44253a543a243a3727532743271325341a2414031b721b3214321324073b8a39571a44253a543a243a1437432713282b1b26153414031b721b32143213240a395738571a44253a14361527532743271325341403153214321402132403210))).map Grid.toRows)
private def box17549_11_gram11_run0 : Option (Grid 12) := box17549_11_gram11_run0Rows.map Grid.ofRows
private theorem box17549_11_gram11_run0_eq : (box17549_11_gram9_right.bind (run row17549Orientation.signs 32 0xa3723271a24173b8b3873287a395a17573a471a474a3a273a543a243a37274327132b781a241b7214321324073b873a5a395a17571a44253a543a243a3727532743271325341a2414031b721b3214321324073b8a39571a44253a543a243a1437432713282b1b26153414031b721b32143213240a395738571a44253a14361527532743271325341403153214321402132403210)) = box17549_11_gram11_run0 := by decide +kernel

private def box17549_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram11_run0.bind (run row17549Orientation.signs 32 0xa3723271a24173b8b3873287a395a17573a471a474a3a273a543a243a37274327132b781a241b7214321324073b873a5a395a17571a44253a543a243a3727532743271325341a2414031b721b3214321324073b8))).map Grid.toRows)
private def box17549_11_gram11_run32 : Option (Grid 12) := box17549_11_gram11_run32Rows.map Grid.ofRows
private theorem box17549_11_gram11_run32_eq : (box17549_11_gram11_run0.bind (run row17549Orientation.signs 32 0xa3723271a24173b8b3873287a395a17573a471a474a3a273a543a243a37274327132b781a241b7214321324073b873a5a395a17571a44253a543a243a3727532743271325341a2414031b721b3214321324073b8)) = box17549_11_gram11_run32 := by decide +kernel

private def box17549_11_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram11_run32.bind (run row17549Orientation.signs 10 0xa3723271a24173b8b3873287a395a17573a471a4))).map Grid.toRows)
private def box17549_11_gram11_run64 : Option (Grid 12) := box17549_11_gram11_run64Rows.map Grid.ofRows
private theorem box17549_11_gram11_run64_eq : (box17549_11_gram11_run32.bind (run row17549Orientation.signs 10 0xa3723271a24173b8b3873287a395a17573a471a4)) = box17549_11_gram11_run64 := by decide +kernel

private theorem box17549_11_gram11_run : box17549_11_gram9_right.bind (run row17549Orientation.signs 74 0xa3723271a24173b8b3873287a395a17573a471a474a3a273a543a243a37274327132b781a241b7214321324073b873a5a395a17571a44253a543a243a3727532743271325341a2414031b721b3214321324073b8a39571a44253a543a243a1437432713282b1b26153414031b721b32143213240a395738571a44253a14361527532743271325341403153214321402132403210) = box17549_11_gram11_run64 :=
  run_from_eq row17549Orientation.signs 32 42 0xa3723271a24173b8b3873287a395a17573a471a474a3a273a543a243a37274327132b781a241b7214321324073b873a5a395a17571a44253a543a243a3727532743271325341a2414031b721b3214321324073b8a39571a44253a543a243a1437432713282b1b26153414031b721b32143213240a395738571a44253a14361527532743271325341403153214321402132403210 box17549_11_gram11_run0_eq (run_from_eq row17549Orientation.signs 32 10 0xa3723271a24173b8b3873287a395a17573a471a474a3a273a543a243a37274327132b781a241b7214321324073b873a5a395a17571a44253a543a243a3727532743271325341a2414031b721b3214321324073b8 box17549_11_gram11_run32_eq (box17549_11_gram11_run64_eq))

def box17549_11_gram11 : Tree 12 := .close 74 0xa3723271a24173b8b3873287a395a17573a471a474a3a273a543a243a37274327132b781a241b7214321324073b873a5a395a17571a44253a543a243a3727532743271325341a2414031b721b3214321324073b8a39571a44253a543a243a1437432713282b1b26153414031b721b32143213240a395738571a44253a14361527532743271325341403153214321402132403210
private theorem box17549_11_gram11_checked : box17549_11_gram11.checkToFrom row17549Orientation.signs (fun _ => false) box17549_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box17549_11_gram11_run (by decide +kernel)

def box17549_11_gram9 : Tree 12 := .split 20 0x73854253854385b153414031b521432132408430b154425371525341403185215321432132404210 1 2 (41614309046434) box17549_11_gram10 box17549_11_gram11
private theorem box17549_11_gram9_checked : box17549_11_gram9.checkToFrom row17549Orientation.signs (fun _ => false) box17549_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box17549_11_gram9_run box17549_11_gram9_left_eq box17549_11_gram9_right_eq box17549_11_gram10_checked box17549_11_gram11_checked

def box17549_11_gram7 : Tree 12 := .split 21 0x40314321421073b8403143214210803282b1b2614031b32143214210b15432414031b521432140216120 1 5 (141247229609602) box17549_11_gram8 box17549_11_gram9
private theorem box17549_11_gram7_checked : box17549_11_gram7.checkToFrom row17549Orientation.signs (fun _ => false) box17549_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box17549_11_gram7_run box17549_11_gram7_left_eq box17549_11_gram7_right_eq box17549_11_gram8_checked box17549_11_gram9_checked

private def box17549_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram6_right.bind (run row17549Orientation.signs 28 0x426564b26452426564b26452426564b26452426564b26452426564b261b282b1b261a041b1546152a34182314031b5214321402173203210))).map Grid.toRows)
private def box17549_11_gram12_run0 : Option (Grid 12) := box17549_11_gram12_run0Rows.map Grid.ofRows
private theorem box17549_11_gram12_run0_eq : (box17549_11_gram6_right.bind (run row17549Orientation.signs 28 0x426564b26452426564b26452426564b26452426564b26452426564b261b282b1b261a041b1546152a34182314031b5214321402173203210)) = box17549_11_gram12_run0 := by decide +kernel

private theorem box17549_11_gram12_run : box17549_11_gram6_right.bind (run row17549Orientation.signs 28 0x426564b26452426564b26452426564b26452426564b26452426564b261b282b1b261a041b1546152a34182314031b5214321402173203210) = box17549_11_gram12_run0 :=
  box17549_11_gram12_run0_eq

private def box17549_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_11_gram12_run0 0 0 1 5 (141247229609602) false).map Grid.toRows)
private def box17549_11_gram12_left : Option (Grid 12) := box17549_11_gram12_leftRows.map Grid.ofRows
private theorem box17549_11_gram12_left_eq : splitChild? row17549Orientation.signs box17549_11_gram12_run0 0 0 1 5 (141247229609602) false = box17549_11_gram12_left := by decide +kernel

private def box17549_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_11_gram12_run0 0 0 1 5 (141247229609602) true).map Grid.toRows)
private def box17549_11_gram12_right : Option (Grid 12) := box17549_11_gram12_rightRows.map Grid.ofRows
private theorem box17549_11_gram12_right_eq : splitChild? row17549Orientation.signs box17549_11_gram12_run0 0 0 1 5 (141247229609602) true = box17549_11_gram12_right := by decide +kernel

private def box17549_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram12_left.bind (run row17549Orientation.signs 32 0xa962a652a2419231a621a690423021303210a287328721b6918673a5a395a685a185a875a8539853a543a243a04353b261b261526052753286b185b182b1b2614031b5218521b321532143215021321021b5a39573854265b1544253a54364b253b261b2b562615285b182b1b261b52185216421b32153214321321021b6a3954265b15464b26452615285b1b5215321))).map Grid.toRows)
private def box17549_11_gram13_run0 : Option (Grid 12) := box17549_11_gram13_run0Rows.map Grid.ofRows
private theorem box17549_11_gram13_run0_eq : (box17549_11_gram12_left.bind (run row17549Orientation.signs 32 0xa962a652a2419231a621a690423021303210a287328721b6918673a5a395a685a185a875a8539853a543a243a04353b261b261526052753286b185b182b1b2614031b5218521b321532143215021321021b5a39573854265b1544253a54364b253b261b2b562615285b182b1b261b52185216421b32153214321321021b6a3954265b15464b26452615285b1b5215321)) = box17549_11_gram13_run0 := by decide +kernel

private def box17549_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram13_run0.bind (run row17549Orientation.signs 32 0xa962a652a2419231a621a690423021303210a287328721b6918673a5a395a685a185a875a8539853a543a243a04353b261b261526052753286b185b182b1b2614031b5218521b3215321432150213210))).map Grid.toRows)
private def box17549_11_gram13_run32 : Option (Grid 12) := box17549_11_gram13_run32Rows.map Grid.ofRows
private theorem box17549_11_gram13_run32_eq : (box17549_11_gram13_run0.bind (run row17549Orientation.signs 32 0xa962a652a2419231a621a690423021303210a287328721b6918673a5a395a685a185a875a8539853a543a243a04353b261b261526052753286b185b182b1b2614031b5218521b3215321432150213210)) = box17549_11_gram13_run32 := by decide +kernel

private def box17549_11_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram13_run32.bind (run row17549Orientation.signs 8 0xa962a652a2419231a621a69042302130))).map Grid.toRows)
private def box17549_11_gram13_run64 : Option (Grid 12) := box17549_11_gram13_run64Rows.map Grid.ofRows
private theorem box17549_11_gram13_run64_eq : (box17549_11_gram13_run32.bind (run row17549Orientation.signs 8 0xa962a652a2419231a621a69042302130)) = box17549_11_gram13_run64 := by decide +kernel

private theorem box17549_11_gram13_run : box17549_11_gram12_left.bind (run row17549Orientation.signs 72 0xa962a652a2419231a621a690423021303210a287328721b6918673a5a395a685a185a875a8539853a543a243a04353b261b261526052753286b185b182b1b2614031b5218521b321532143215021321021b5a39573854265b1544253a54364b253b261b2b562615285b182b1b261b52185216421b32153214321321021b6a3954265b15464b26452615285b1b5215321) = box17549_11_gram13_run64 :=
  run_from_eq row17549Orientation.signs 32 40 0xa962a652a2419231a621a690423021303210a287328721b6918673a5a395a685a185a875a8539853a543a243a04353b261b261526052753286b185b182b1b2614031b5218521b321532143215021321021b5a39573854265b1544253a54364b253b261b2b562615285b182b1b261b52185216421b32153214321321021b6a3954265b15464b26452615285b1b5215321 box17549_11_gram13_run0_eq (run_from_eq row17549Orientation.signs 32 8 0xa962a652a2419231a621a690423021303210a287328721b6918673a5a395a685a185a875a8539853a543a243a04353b261b261526052753286b185b182b1b2614031b5218521b3215321432150213210 box17549_11_gram13_run32_eq (box17549_11_gram13_run64_eq))

def box17549_11_gram13 : Tree 12 := .close 72 0xa962a652a2419231a621a690423021303210a287328721b6918673a5a395a685a185a875a8539853a543a243a04353b261b261526052753286b185b182b1b2614031b5218521b321532143215021321021b5a39573854265b1544253a54364b253b261b2b562615285b182b1b261b52185216421b32153214321321021b6a3954265b15464b26452615285b1b5215321
private theorem box17549_11_gram13_checked : box17549_11_gram13.checkToFrom row17549Orientation.signs (fun _ => false) box17549_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box17549_11_gram13_run (by decide +kernel)

private def box17549_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram12_right.bind (run row17549Orientation.signs 11 0x738585b1852173b885b686b1b521b321a395b1545321))).map Grid.toRows)
private def box17549_11_gram14_run0 : Option (Grid 12) := box17549_11_gram14_run0Rows.map Grid.ofRows
private theorem box17549_11_gram14_run0_eq : (box17549_11_gram12_right.bind (run row17549Orientation.signs 11 0x738585b1852173b885b686b1b521b321a395b1545321)) = box17549_11_gram14_run0 := by decide +kernel

private theorem box17549_11_gram14_run : box17549_11_gram12_right.bind (run row17549Orientation.signs 11 0x738585b1852173b885b686b1b521b321a395b1545321) = box17549_11_gram14_run0 :=
  box17549_11_gram14_run0_eq

private def box17549_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_11_gram14_run0 0 0 1 2 (73850986329107) false).map Grid.toRows)
private def box17549_11_gram14_left : Option (Grid 12) := box17549_11_gram14_leftRows.map Grid.ofRows
private theorem box17549_11_gram14_left_eq : splitChild? row17549Orientation.signs box17549_11_gram14_run0 0 0 1 2 (73850986329107) false = box17549_11_gram14_left := by decide +kernel

private def box17549_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_11_gram14_run0 0 0 1 2 (73850986329107) true).map Grid.toRows)
private def box17549_11_gram14_right : Option (Grid 12) := box17549_11_gram14_rightRows.map Grid.ofRows
private theorem box17549_11_gram14_right_eq : splitChild? row17549Orientation.signs box17549_11_gram14_run0 0 0 1 2 (73850986329107) true = box17549_11_gram14_right := by decide +kernel

private def box17549_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram14_left.bind (run row17549Orientation.signs 32 0x215442a3a273a37273b8a287a39573a4a853a543a243a372b732743282b18521b32173b873a5a395a543a243b342b7327532b261432173b8a3954253a5436152b732b3215321432182303210))).map Grid.toRows)
private def box17549_11_gram15_run0 : Option (Grid 12) := box17549_11_gram15_run0Rows.map Grid.ofRows
private theorem box17549_11_gram15_run0_eq : (box17549_11_gram14_left.bind (run row17549Orientation.signs 32 0x215442a3a273a37273b8a287a39573a4a853a543a243a372b732743282b18521b32173b873a5a395a543a243b342b7327532b261432173b8a3954253a5436152b732b3215321432182303210)) = box17549_11_gram15_run0 := by decide +kernel

private def box17549_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram15_run0.bind (run row17549Orientation.signs 6 0x215442a3a273a37273b8a287))).map Grid.toRows)
private def box17549_11_gram15_run32 : Option (Grid 12) := box17549_11_gram15_run32Rows.map Grid.ofRows
private theorem box17549_11_gram15_run32_eq : (box17549_11_gram15_run0.bind (run row17549Orientation.signs 6 0x215442a3a273a37273b8a287)) = box17549_11_gram15_run32 := by decide +kernel

private theorem box17549_11_gram15_run : box17549_11_gram14_left.bind (run row17549Orientation.signs 38 0x215442a3a273a37273b8a287a39573a4a853a543a243a372b732743282b18521b32173b873a5a395a543a243b342b7327532b261432173b8a3954253a5436152b732b3215321432182303210) = box17549_11_gram15_run32 :=
  run_from_eq row17549Orientation.signs 32 6 0x215442a3a273a37273b8a287a39573a4a853a543a243a372b732743282b18521b32173b873a5a395a543a243b342b7327532b261432173b8a3954253a5436152b732b3215321432182303210 box17549_11_gram15_run0_eq (box17549_11_gram15_run32_eq)

def box17549_11_gram15 : Tree 12 := .close 38 0x215442a3a273a37273b8a287a39573a4a853a543a243a372b732743282b18521b32173b873a5a395a543a243b342b7327532b261432173b8a3954253a5436152b732b3215321432182303210
private theorem box17549_11_gram15_checked : box17549_11_gram15.checkToFrom row17549Orientation.signs (fun _ => false) box17549_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box17549_11_gram15_run (by decide +kernel)

private def box17549_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_11_gram14_right.bind (run row17549Orientation.signs 15 0x21b882a7a853a543a24385b18521a3954253a54381328231532143213210))).map Grid.toRows)
private def box17549_11_gram16_run0 : Option (Grid 12) := box17549_11_gram16_run0Rows.map Grid.ofRows
private theorem box17549_11_gram16_run0_eq : (box17549_11_gram14_right.bind (run row17549Orientation.signs 15 0x21b882a7a853a543a24385b18521a3954253a54381328231532143213210)) = box17549_11_gram16_run0 := by decide +kernel

private theorem box17549_11_gram16_run : box17549_11_gram14_right.bind (run row17549Orientation.signs 15 0x21b882a7a853a543a24385b18521a3954253a54381328231532143213210) = box17549_11_gram16_run0 :=
  box17549_11_gram16_run0_eq

def box17549_11_gram16 : Tree 12 := .close 15 0x21b882a7a853a543a24385b18521a3954253a54381328231532143213210
private theorem box17549_11_gram16_checked : box17549_11_gram16.checkToFrom row17549Orientation.signs (fun _ => false) box17549_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box17549_11_gram16_run (by decide +kernel)

def box17549_11_gram14 : Tree 12 := .split 11 0x738585b1852173b885b686b1b521b321a395b1545321 1 2 (73850986329107) box17549_11_gram15 box17549_11_gram16
private theorem box17549_11_gram14_checked : box17549_11_gram14.checkToFrom row17549Orientation.signs (fun _ => false) box17549_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box17549_11_gram14_run box17549_11_gram14_left_eq box17549_11_gram14_right_eq box17549_11_gram15_checked box17549_11_gram16_checked

def box17549_11_gram12 : Tree 12 := .split 28 0x426564b26452426564b26452426564b26452426564b26452426564b261b282b1b261a041b1546152a34182314031b5214321402173203210 1 5 (141247229609602) box17549_11_gram13 box17549_11_gram14
private theorem box17549_11_gram12_checked : box17549_11_gram12.checkToFrom row17549Orientation.signs (fun _ => false) box17549_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box17549_11_gram12_run box17549_11_gram12_left_eq box17549_11_gram12_right_eq box17549_11_gram13_checked box17549_11_gram14_checked

def box17549_11_gram6 : Tree 12 := .split 1 0x5310 1 2 (57732647687771) box17549_11_gram7 box17549_11_gram12
theorem box17549_11_gram6_checked : box17549_11_gram6.checkToFrom row17549Orientation.signs (fun _ => false) box17549_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box17549_11_gram6_run box17549_11_gram6_left_eq box17549_11_gram6_right_eq box17549_11_gram7_checked box17549_11_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
