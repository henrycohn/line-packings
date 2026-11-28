module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box10.Bounds

/-! # Gram checks for row 17549 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17549_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram4_left.bind (run row17549Orientation.signs 4 0x426564b242653241))).map Grid.toRows)
private def box17549_10_gram5_run0 : Option (Grid 12) := box17549_10_gram5_run0Rows.map Grid.ofRows
private theorem box17549_10_gram5_run0_eq : (box17549_10_gram4_left.bind (run row17549Orientation.signs 4 0x426564b242653241)) = box17549_10_gram5_run0 := by decide +kernel

private theorem box17549_10_gram5_run : box17549_10_gram4_left.bind (run row17549Orientation.signs 4 0x426564b242653241) = box17549_10_gram5_run0 :=
  box17549_10_gram5_run0_eq

private def box17549_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram5_run0 0 0 1 5 (163038303686166) false).map Grid.toRows)
private def box17549_10_gram5_left : Option (Grid 12) := box17549_10_gram5_leftRows.map Grid.ofRows
private theorem box17549_10_gram5_left_eq : splitChild? row17549Orientation.signs box17549_10_gram5_run0 0 0 1 5 (163038303686166) false = box17549_10_gram5_left := by decide +kernel

private def box17549_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram5_run0 0 0 1 5 (163038303686166) true).map Grid.toRows)
private def box17549_10_gram5_right : Option (Grid 12) := box17549_10_gram5_rightRows.map Grid.ofRows
private theorem box17549_10_gram5_right_eq : splitChild? row17549Orientation.signs box17549_10_gram5_run0 0 0 1 5 (163038303686166) true = box17549_10_gram5_right := by decide +kernel

private def box17549_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram5_left.bind (run row17549Orientation.signs 1 0x5310))).map Grid.toRows)
private def box17549_10_gram6_run0 : Option (Grid 12) := box17549_10_gram6_run0Rows.map Grid.ofRows
private theorem box17549_10_gram6_run0_eq : (box17549_10_gram5_left.bind (run row17549Orientation.signs 1 0x5310)) = box17549_10_gram6_run0 := by decide +kernel

private theorem box17549_10_gram6_run : box17549_10_gram5_left.bind (run row17549Orientation.signs 1 0x5310) = box17549_10_gram6_run0 :=
  box17549_10_gram6_run0_eq

private def box17549_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram6_run0 0 0 1 2 (56778060745488) false).map Grid.toRows)
private def box17549_10_gram6_left : Option (Grid 12) := box17549_10_gram6_leftRows.map Grid.ofRows
private theorem box17549_10_gram6_left_eq : splitChild? row17549Orientation.signs box17549_10_gram6_run0 0 0 1 2 (56778060745488) false = box17549_10_gram6_left := by decide +kernel

private def box17549_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram6_run0 0 0 1 2 (56778060745488) true).map Grid.toRows)
private def box17549_10_gram6_right : Option (Grid 12) := box17549_10_gram6_rightRows.map Grid.ofRows
private theorem box17549_10_gram6_right_eq : splitChild? row17549Orientation.signs box17549_10_gram6_run0 0 0 1 2 (56778060745488) true = box17549_10_gram6_right := by decide +kernel

private def box17549_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram6_left.bind (run row17549Orientation.signs 30 0x73b84031b321432132404210a395b15453414031b52143214210403143214210803282b1b261403143214210b154615232414031b521532143214021))).map Grid.toRows)
private def box17549_10_gram7_run0 : Option (Grid 12) := box17549_10_gram7_run0Rows.map Grid.ofRows
private theorem box17549_10_gram7_run0_eq : (box17549_10_gram6_left.bind (run row17549Orientation.signs 30 0x73b84031b321432132404210a395b15453414031b52143214210403143214210803282b1b261403143214210b154615232414031b521532143214021)) = box17549_10_gram7_run0 := by decide +kernel

private theorem box17549_10_gram7_run : box17549_10_gram6_left.bind (run row17549Orientation.signs 30 0x73b84031b321432132404210a395b15453414031b52143214210403143214210803282b1b261403143214210b154615232414031b521532143214021) = box17549_10_gram7_run0 :=
  box17549_10_gram7_run0_eq

private def box17549_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram7_run0 0 0 1 5 (140631616471862) false).map Grid.toRows)
private def box17549_10_gram7_left : Option (Grid 12) := box17549_10_gram7_leftRows.map Grid.ofRows
private theorem box17549_10_gram7_left_eq : splitChild? row17549Orientation.signs box17549_10_gram7_run0 0 0 1 5 (140631616471862) false = box17549_10_gram7_left := by decide +kernel

private def box17549_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram7_run0 0 0 1 5 (140631616471862) true).map Grid.toRows)
private def box17549_10_gram7_right : Option (Grid 12) := box17549_10_gram7_rightRows.map Grid.ofRows
private theorem box17549_10_gram7_right_eq : splitChild? row17549Orientation.signs box17549_10_gram7_run0 0 0 1 5 (140631616471862) true = box17549_10_gram7_right := by decide +kernel

private def box17549_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram7_left.bind (run row17549Orientation.signs 32 0x218771a474a382a3a853a543a243a143a382a8728532743282b1432121b03240421082a7a28773a5a3957385b154a853a543a243b0626052753285b182b1b261534150414031b5214321b021859032404210a3957385b15480939853a5438543615285b1534150414031b521852143215021324084304210))).map Grid.toRows)
private def box17549_10_gram8_run0 : Option (Grid 12) := box17549_10_gram8_run0Rows.map Grid.ofRows
private theorem box17549_10_gram8_run0_eq : (box17549_10_gram7_left.bind (run row17549Orientation.signs 32 0x218771a474a382a3a853a543a243a143a382a8728532743282b1432121b03240421082a7a28773a5a3957385b154a853a543a243b0626052753285b182b1b261534150414031b5214321b021859032404210a3957385b15480939853a5438543615285b1534150414031b521852143215021324084304210)) = box17549_10_gram8_run0 := by decide +kernel

private def box17549_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram8_run0.bind (run row17549Orientation.signs 28 0x218771a474a382a3a853a543a243a143a382a8728532743282b1432121b03240421082a7a28773a5a3957385b154a853a543a243b0626052))).map Grid.toRows)
private def box17549_10_gram8_run32 : Option (Grid 12) := box17549_10_gram8_run32Rows.map Grid.ofRows
private theorem box17549_10_gram8_run32_eq : (box17549_10_gram8_run0.bind (run row17549Orientation.signs 28 0x218771a474a382a3a853a543a243a143a382a8728532743282b1432121b03240421082a7a28773a5a3957385b154a853a543a243b0626052)) = box17549_10_gram8_run32 := by decide +kernel

private theorem box17549_10_gram8_run : box17549_10_gram7_left.bind (run row17549Orientation.signs 60 0x218771a474a382a3a853a543a243a143a382a8728532743282b1432121b03240421082a7a28773a5a3957385b154a853a543a243b0626052753285b182b1b261534150414031b5214321b021859032404210a3957385b15480939853a5438543615285b1534150414031b521852143215021324084304210) = box17549_10_gram8_run32 :=
  run_from_eq row17549Orientation.signs 32 28 0x218771a474a382a3a853a543a243a143a382a8728532743282b1432121b03240421082a7a28773a5a3957385b154a853a543a243b0626052753285b182b1b261534150414031b5214321b021859032404210a3957385b15480939853a5438543615285b1534150414031b521852143215021324084304210 box17549_10_gram8_run0_eq (box17549_10_gram8_run32_eq)

def box17549_10_gram8 : Tree 12 := .close 60 0x218771a474a382a3a853a543a243a143a382a8728532743282b1432121b03240421082a7a28773a5a3957385b154a853a543a243b0626052753285b182b1b261534150414031b5214321b021859032404210a3957385b15480939853a5438543615285b1534150414031b521852143215021324084304210
private theorem box17549_10_gram8_checked : box17549_10_gram8.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box17549_10_gram8_run (by decide +kernel)

private def box17549_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram7_right.bind (run row17549Orientation.signs 32 0xb172b78171a474a3743273b8a3957395a375975342537532b7214321324073b897a571a475327432713253414031b721432173b871a4425374327132b721b3214321324073b8a17571a44253a14375327432713253414031b7214321324073b871a44253743253414031b721b32143213240a395738571a44253a143743271325341403143213240a3957385425385437142743285b1534140314321324084307385b1544253854385b153414031b521852153214321324084304210))).map Grid.toRows)
private def box17549_10_gram9_run0 : Option (Grid 12) := box17549_10_gram9_run0Rows.map Grid.ofRows
private theorem box17549_10_gram9_run0_eq : (box17549_10_gram7_right.bind (run row17549Orientation.signs 32 0xb172b78171a474a3743273b8a3957395a375975342537532b7214321324073b897a571a475327432713253414031b721432173b871a4425374327132b721b3214321324073b8a17571a44253a14375327432713253414031b7214321324073b871a44253743253414031b721b32143213240a395738571a44253a143743271325341403143213240a3957385425385437142743285b1534140314321324084307385b1544253854385b153414031b521852153214321324084304210)) = box17549_10_gram9_run0 := by decide +kernel

private def box17549_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram9_run0.bind (run row17549Orientation.signs 32 0xb172b78171a474a3743273b8a3957395a375975342537532b7214321324073b897a571a475327432713253414031b721432173b871a4425374327132b721b3214321324073b8a17571a44253a14375327432713253414031b7214321324073b871a44253743253414031b721b32143213240a395738571a44253a143))).map Grid.toRows)
private def box17549_10_gram9_run32 : Option (Grid 12) := box17549_10_gram9_run32Rows.map Grid.ofRows
private theorem box17549_10_gram9_run32_eq : (box17549_10_gram9_run0.bind (run row17549Orientation.signs 32 0xb172b78171a474a3743273b8a3957395a375975342537532b7214321324073b897a571a475327432713253414031b721432173b871a4425374327132b721b3214321324073b8a17571a44253a14375327432713253414031b7214321324073b871a44253743253414031b721b32143213240a395738571a44253a143)) = box17549_10_gram9_run32 := by decide +kernel

private def box17549_10_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram9_run32.bind (run row17549Orientation.signs 30 0xb172b78171a474a3743273b8a3957395a375975342537532b7214321324073b897a571a475327432713253414031b721432173b871a4425374327132))).map Grid.toRows)
private def box17549_10_gram9_run64 : Option (Grid 12) := box17549_10_gram9_run64Rows.map Grid.ofRows
private theorem box17549_10_gram9_run64_eq : (box17549_10_gram9_run32.bind (run row17549Orientation.signs 30 0xb172b78171a474a3743273b8a3957395a375975342537532b7214321324073b897a571a475327432713253414031b721432173b871a4425374327132)) = box17549_10_gram9_run64 := by decide +kernel

private theorem box17549_10_gram9_run : box17549_10_gram7_right.bind (run row17549Orientation.signs 94 0xb172b78171a474a3743273b8a3957395a375975342537532b7214321324073b897a571a475327432713253414031b721432173b871a4425374327132b721b3214321324073b8a17571a44253a14375327432713253414031b7214321324073b871a44253743253414031b721b32143213240a395738571a44253a143743271325341403143213240a3957385425385437142743285b1534140314321324084307385b1544253854385b153414031b521852153214321324084304210) = box17549_10_gram9_run64 :=
  run_from_eq row17549Orientation.signs 32 62 0xb172b78171a474a3743273b8a3957395a375975342537532b7214321324073b897a571a475327432713253414031b721432173b871a4425374327132b721b3214321324073b8a17571a44253a14375327432713253414031b7214321324073b871a44253743253414031b721b32143213240a395738571a44253a143743271325341403143213240a3957385425385437142743285b1534140314321324084307385b1544253854385b153414031b521852153214321324084304210 box17549_10_gram9_run0_eq (run_from_eq row17549Orientation.signs 32 30 0xb172b78171a474a3743273b8a3957395a375975342537532b7214321324073b897a571a475327432713253414031b721432173b871a4425374327132b721b3214321324073b8a17571a44253a14375327432713253414031b7214321324073b871a44253743253414031b721b32143213240a395738571a44253a143 box17549_10_gram9_run32_eq (box17549_10_gram9_run64_eq))

def box17549_10_gram9 : Tree 12 := .close 94 0xb172b78171a474a3743273b8a3957395a375975342537532b7214321324073b897a571a475327432713253414031b721432173b871a4425374327132b721b3214321324073b8a17571a44253a14375327432713253414031b7214321324073b871a44253743253414031b721b32143213240a395738571a44253a143743271325341403143213240a3957385425385437142743285b1534140314321324084307385b1544253854385b153414031b521852153214321324084304210
private theorem box17549_10_gram9_checked : box17549_10_gram9.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box17549_10_gram9_run (by decide +kernel)

def box17549_10_gram7 : Tree 12 := .split 30 0x73b84031b321432132404210a395b15453414031b52143214210403143214210803282b1b261403143214210b154615232414031b521532143214021 1 5 (140631616471862) box17549_10_gram8 box17549_10_gram9
private theorem box17549_10_gram7_checked : box17549_10_gram7.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box17549_10_gram7_run box17549_10_gram7_left_eq box17549_10_gram7_right_eq box17549_10_gram8_checked box17549_10_gram9_checked

private def box17549_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram6_right.bind (run row17549Orientation.signs 11 0x85b686b161b2738282b1b261b15461528231b5213210))).map Grid.toRows)
private def box17549_10_gram10_run0 : Option (Grid 12) := box17549_10_gram10_run0Rows.map Grid.ofRows
private theorem box17549_10_gram10_run0_eq : (box17549_10_gram6_right.bind (run row17549Orientation.signs 11 0x85b686b161b2738282b1b261b15461528231b5213210)) = box17549_10_gram10_run0 := by decide +kernel

private theorem box17549_10_gram10_run : box17549_10_gram6_right.bind (run row17549Orientation.signs 11 0x85b686b161b2738282b1b261b15461528231b5213210) = box17549_10_gram10_run0 :=
  box17549_10_gram10_run0_eq

private def box17549_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram10_run0 0 0 1 5 (140631616471862) false).map Grid.toRows)
private def box17549_10_gram10_left : Option (Grid 12) := box17549_10_gram10_leftRows.map Grid.ofRows
private theorem box17549_10_gram10_left_eq : splitChild? row17549Orientation.signs box17549_10_gram10_run0 0 0 1 5 (140631616471862) false = box17549_10_gram10_left := by decide +kernel

private def box17549_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram10_run0 0 0 1 5 (140631616471862) true).map Grid.toRows)
private def box17549_10_gram10_right : Option (Grid 12) := box17549_10_gram10_rightRows.map Grid.ofRows
private theorem box17549_10_gram10_right_eq : splitChild? row17549Orientation.signs box17549_10_gram10_run0 0 0 1 5 (140631616471862) true = box17549_10_gram10_right := by decide +kernel

private def box17549_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram10_left.bind (run row17549Orientation.signs 32 0x328773a5a395a54353b2753282b1b261b32153214321321021b5a39573854265b15464b253b2b562615285b1b261b3215321321021b664b54265b15464b264526152b5218521))).map Grid.toRows)
private def box17549_10_gram11_run0 : Option (Grid 12) := box17549_10_gram11_run0Rows.map Grid.ofRows
private theorem box17549_10_gram11_run0_eq : (box17549_10_gram10_left.bind (run row17549Orientation.signs 32 0x328773a5a395a54353b2753282b1b261b32153214321321021b5a39573854265b15464b253b2b562615285b1b261b3215321321021b664b54265b15464b264526152b5218521)) = box17549_10_gram11_run0 := by decide +kernel

private def box17549_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram11_run0.bind (run row17549Orientation.signs 3 0x328773a5a395))).map Grid.toRows)
private def box17549_10_gram11_run32 : Option (Grid 12) := box17549_10_gram11_run32Rows.map Grid.ofRows
private theorem box17549_10_gram11_run32_eq : (box17549_10_gram11_run0.bind (run row17549Orientation.signs 3 0x328773a5a395)) = box17549_10_gram11_run32 := by decide +kernel

private theorem box17549_10_gram11_run : box17549_10_gram10_left.bind (run row17549Orientation.signs 35 0x328773a5a395a54353b2753282b1b261b32153214321321021b5a39573854265b15464b253b2b562615285b1b261b3215321321021b664b54265b15464b264526152b5218521) = box17549_10_gram11_run32 :=
  run_from_eq row17549Orientation.signs 32 3 0x328773a5a395a54353b2753282b1b261b32153214321321021b5a39573854265b15464b253b2b562615285b1b261b3215321321021b664b54265b15464b264526152b5218521 box17549_10_gram11_run0_eq (box17549_10_gram11_run32_eq)

def box17549_10_gram11 : Tree 12 := .close 35 0x328773a5a395a54353b2753282b1b261b32153214321321021b5a39573854265b15464b253b2b562615285b1b261b3215321321021b664b54265b15464b264526152b5218521
private theorem box17549_10_gram11_checked : box17549_10_gram11.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box17549_10_gram11_run (by decide +kernel)

private def box17549_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram10_right.bind (run row17549Orientation.signs 9 0x7132738585b1b521a395b154425185215321))).map Grid.toRows)
private def box17549_10_gram12_run0 : Option (Grid 12) := box17549_10_gram12_run0Rows.map Grid.ofRows
private theorem box17549_10_gram12_run0_eq : (box17549_10_gram10_right.bind (run row17549Orientation.signs 9 0x7132738585b1b521a395b154425185215321)) = box17549_10_gram12_run0 := by decide +kernel

private theorem box17549_10_gram12_run : box17549_10_gram10_right.bind (run row17549Orientation.signs 9 0x7132738585b1b521a395b154425185215321) = box17549_10_gram12_run0 :=
  box17549_10_gram12_run0_eq

private def box17549_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram12_run0 0 0 1 2 (72964231686107) false).map Grid.toRows)
private def box17549_10_gram12_left : Option (Grid 12) := box17549_10_gram12_leftRows.map Grid.ofRows
private theorem box17549_10_gram12_left_eq : splitChild? row17549Orientation.signs box17549_10_gram12_run0 0 0 1 2 (72964231686107) false = box17549_10_gram12_left := by decide +kernel

private def box17549_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram12_run0 0 0 1 2 (72964231686107) true).map Grid.toRows)
private def box17549_10_gram12_right : Option (Grid 12) := box17549_10_gram12_rightRows.map Grid.ofRows
private theorem box17549_10_gram12_right_eq : splitChild? row17549Orientation.signs box17549_10_gram12_run0 0 0 1 2 (72964231686107) true = box17549_10_gram12_right := by decide +kernel

private def box17549_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram12_left.bind (run row17549Orientation.signs 22 0x3120328773a5a395a543a372753282b1a241432173b8a3954253a543a243a143b732b721b321532143213210))).map Grid.toRows)
private def box17549_10_gram13_run0 : Option (Grid 12) := box17549_10_gram13_run0Rows.map Grid.ofRows
private theorem box17549_10_gram13_run0_eq : (box17549_10_gram12_left.bind (run row17549Orientation.signs 22 0x3120328773a5a395a543a372753282b1a241432173b8a3954253a543a243a143b732b721b321532143213210)) = box17549_10_gram13_run0 := by decide +kernel

private theorem box17549_10_gram13_run : box17549_10_gram12_left.bind (run row17549Orientation.signs 22 0x3120328773a5a395a543a372753282b1a241432173b8a3954253a543a243a143b732b721b321532143213210) = box17549_10_gram13_run0 :=
  box17549_10_gram13_run0_eq

def box17549_10_gram13 : Tree 12 := .close 22 0x3120328773a5a395a543a372753282b1a241432173b8a3954253a543a243a143b732b721b321532143213210
private theorem box17549_10_gram13_checked : box17549_10_gram13.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box17549_10_gram13_run (by decide +kernel)

private def box17549_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram12_right.bind (run row17549Orientation.signs 11 0x328773a5a395a543753282b1a3957385532143213210))).map Grid.toRows)
private def box17549_10_gram14_run0 : Option (Grid 12) := box17549_10_gram14_run0Rows.map Grid.ofRows
private theorem box17549_10_gram14_run0_eq : (box17549_10_gram12_right.bind (run row17549Orientation.signs 11 0x328773a5a395a543753282b1a3957385532143213210)) = box17549_10_gram14_run0 := by decide +kernel

private theorem box17549_10_gram14_run : box17549_10_gram12_right.bind (run row17549Orientation.signs 11 0x328773a5a395a543753282b1a3957385532143213210) = box17549_10_gram14_run0 :=
  box17549_10_gram14_run0_eq

def box17549_10_gram14 : Tree 12 := .close 11 0x328773a5a395a543753282b1a3957385532143213210
private theorem box17549_10_gram14_checked : box17549_10_gram14.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box17549_10_gram14_run (by decide +kernel)

def box17549_10_gram12 : Tree 12 := .split 9 0x7132738585b1b521a395b154425185215321 1 2 (72964231686107) box17549_10_gram13 box17549_10_gram14
private theorem box17549_10_gram12_checked : box17549_10_gram12.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box17549_10_gram12_run box17549_10_gram12_left_eq box17549_10_gram12_right_eq box17549_10_gram13_checked box17549_10_gram14_checked

def box17549_10_gram10 : Tree 12 := .split 11 0x85b686b161b2738282b1b261b15461528231b5213210 1 5 (140631616471862) box17549_10_gram11 box17549_10_gram12
private theorem box17549_10_gram10_checked : box17549_10_gram10.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box17549_10_gram10_run box17549_10_gram10_left_eq box17549_10_gram10_right_eq box17549_10_gram11_checked box17549_10_gram12_checked

def box17549_10_gram6 : Tree 12 := .split 1 0x5310 1 2 (56778060745488) box17549_10_gram7 box17549_10_gram10
private theorem box17549_10_gram6_checked : box17549_10_gram6.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box17549_10_gram6_run box17549_10_gram6_left_eq box17549_10_gram6_right_eq box17549_10_gram7_checked box17549_10_gram10_checked

private theorem box17549_10_gram15_run : box17549_10_gram5_right.bind (run row17549Orientation.signs 0 0x0) = box17549_10_gram5_right :=
  run_from_zero row17549Orientation.signs 0 box17549_10_gram5_right

private def box17549_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram5_right 0 0 1 2 (58851745973837) false).map Grid.toRows)
private def box17549_10_gram15_left : Option (Grid 12) := box17549_10_gram15_leftRows.map Grid.ofRows
private theorem box17549_10_gram15_left_eq : splitChild? row17549Orientation.signs box17549_10_gram5_right 0 0 1 2 (58851745973837) false = box17549_10_gram15_left := by decide +kernel

private def box17549_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram5_right 0 0 1 2 (58851745973837) true).map Grid.toRows)
private def box17549_10_gram15_right : Option (Grid 12) := box17549_10_gram15_rightRows.map Grid.ofRows
private theorem box17549_10_gram15_right_eq : splitChild? row17549Orientation.signs box17549_10_gram5_right 0 0 1 2 (58851745973837) true = box17549_10_gram15_right := by decide +kernel

private def box17549_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram15_left.bind (run row17549Orientation.signs 32 0x4253b1425142b26153415321432132402154425351425341403153214321402132402154425351425341403153214321324021544253514253414031532143214021324021544253534140315321432132405142403143214021215442534321215442534321531042103241403153214321502161205120))).map Grid.toRows)
private def box17549_10_gram16_run0 : Option (Grid 12) := box17549_10_gram16_run0Rows.map Grid.ofRows
private theorem box17549_10_gram16_run0_eq : (box17549_10_gram15_left.bind (run row17549Orientation.signs 32 0x4253b1425142b26153415321432132402154425351425341403153214321402132402154425351425341403153214321324021544253514253414031532143214021324021544253534140315321432132405142403143214021215442534321215442534321531042103241403153214321502161205120)) = box17549_10_gram16_run0 := by decide +kernel

private def box17549_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram16_run0.bind (run row17549Orientation.signs 28 0x4253b1425142b261534153214321324021544253514253414031532143214021324021544253514253414031532143213240215442535142))).map Grid.toRows)
private def box17549_10_gram16_run32 : Option (Grid 12) := box17549_10_gram16_run32Rows.map Grid.ofRows
private theorem box17549_10_gram16_run32_eq : (box17549_10_gram16_run0.bind (run row17549Orientation.signs 28 0x4253b1425142b261534153214321324021544253514253414031532143214021324021544253514253414031532143213240215442535142)) = box17549_10_gram16_run32 := by decide +kernel

private theorem box17549_10_gram16_run : box17549_10_gram15_left.bind (run row17549Orientation.signs 60 0x4253b1425142b26153415321432132402154425351425341403153214321402132402154425351425341403153214321324021544253514253414031532143214021324021544253534140315321432132405142403143214021215442534321215442534321531042103241403153214321502161205120) = box17549_10_gram16_run32 :=
  run_from_eq row17549Orientation.signs 32 28 0x4253b1425142b26153415321432132402154425351425341403153214321402132402154425351425341403153214321324021544253514253414031532143214021324021544253534140315321432132405142403143214021215442534321215442534321531042103241403153214321502161205120 box17549_10_gram16_run0_eq (box17549_10_gram16_run32_eq)

private def box17549_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram16_run32 0 0 1 2 (44708521315580) false).map Grid.toRows)
private def box17549_10_gram16_left : Option (Grid 12) := box17549_10_gram16_leftRows.map Grid.ofRows
private theorem box17549_10_gram16_left_eq : splitChild? row17549Orientation.signs box17549_10_gram16_run32 0 0 1 2 (44708521315580) false = box17549_10_gram16_left := by decide +kernel

private def box17549_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram16_run32 0 0 1 2 (44708521315580) true).map Grid.toRows)
private def box17549_10_gram16_right : Option (Grid 12) := box17549_10_gram16_rightRows.map Grid.ofRows
private theorem box17549_10_gram16_right_eq : splitChild? row17549Orientation.signs box17549_10_gram16_run32 0 0 1 2 (44708521315580) true = box17549_10_gram16_right := by decide +kernel

private def box17549_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram16_left.bind (run row17549Orientation.signs 2 0x31203241))).map Grid.toRows)
private def box17549_10_gram17_run0 : Option (Grid 12) := box17549_10_gram17_run0Rows.map Grid.ofRows
private theorem box17549_10_gram17_run0_eq : (box17549_10_gram16_left.bind (run row17549Orientation.signs 2 0x31203241)) = box17549_10_gram17_run0 := by decide +kernel

private theorem box17549_10_gram17_run : box17549_10_gram16_left.bind (run row17549Orientation.signs 2 0x31203241) = box17549_10_gram17_run0 :=
  box17549_10_gram17_run0_eq

def box17549_10_gram17 : Tree 12 := .close 2 0x31203241
private theorem box17549_10_gram17_checked : box17549_10_gram17.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box17549_10_gram17_run (by decide +kernel)

private def box17549_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram16_right.bind (run row17549Orientation.signs 32 0x649394739463975364526342743264323271732163a973b897a5a675a37571a442536452b3427532743276b1b781b2615341b7217621732173b871a442537182b342b1425142743282b182715341b72173b871a44253b342b1425142b73274327132b261534173b84253b342b1425142b2615341b721b321432171204253a1436152b142514271327032b2615341532143213210))).map Grid.toRows)
private def box17549_10_gram18_run0 : Option (Grid 12) := box17549_10_gram18_run0Rows.map Grid.ofRows
private theorem box17549_10_gram18_run0_eq : (box17549_10_gram16_right.bind (run row17549Orientation.signs 32 0x649394739463975364526342743264323271732163a973b897a5a675a37571a442536452b3427532743276b1b781b2615341b7217621732173b871a442537182b342b1425142743282b182715341b72173b871a44253b342b1425142b73274327132b261534173b84253b342b1425142b2615341b721b321432171204253a1436152b142514271327032b2615341532143213210)) = box17549_10_gram18_run0 := by decide +kernel

private def box17549_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram18_run0.bind (run row17549Orientation.signs 32 0x649394739463975364526342743264323271732163a973b897a5a675a37571a442536452b3427532743276b1b781b2615341b7217621732173b871a442537182b342b1425142743282b182715341b72173b871a4))).map Grid.toRows)
private def box17549_10_gram18_run32 : Option (Grid 12) := box17549_10_gram18_run32Rows.map Grid.ofRows
private theorem box17549_10_gram18_run32_eq : (box17549_10_gram18_run0.bind (run row17549Orientation.signs 32 0x649394739463975364526342743264323271732163a973b897a5a675a37571a442536452b3427532743276b1b781b2615341b7217621732173b871a442537182b342b1425142743282b182715341b72173b871a4)) = box17549_10_gram18_run32 := by decide +kernel

private def box17549_10_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram18_run32.bind (run row17549Orientation.signs 10 0x6493947394639753645263427432643232717321))).map Grid.toRows)
private def box17549_10_gram18_run64 : Option (Grid 12) := box17549_10_gram18_run64Rows.map Grid.ofRows
private theorem box17549_10_gram18_run64_eq : (box17549_10_gram18_run32.bind (run row17549Orientation.signs 10 0x6493947394639753645263427432643232717321)) = box17549_10_gram18_run64 := by decide +kernel

private theorem box17549_10_gram18_run : box17549_10_gram16_right.bind (run row17549Orientation.signs 74 0x649394739463975364526342743264323271732163a973b897a5a675a37571a442536452b3427532743276b1b781b2615341b7217621732173b871a442537182b342b1425142743282b182715341b72173b871a44253b342b1425142b73274327132b261534173b84253b342b1425142b2615341b721b321432171204253a1436152b142514271327032b2615341532143213210) = box17549_10_gram18_run64 :=
  run_from_eq row17549Orientation.signs 32 42 0x649394739463975364526342743264323271732163a973b897a5a675a37571a442536452b3427532743276b1b781b2615341b7217621732173b871a442537182b342b1425142743282b182715341b72173b871a44253b342b1425142b73274327132b261534173b84253b342b1425142b2615341b721b321432171204253a1436152b142514271327032b2615341532143213210 box17549_10_gram18_run0_eq (run_from_eq row17549Orientation.signs 32 10 0x649394739463975364526342743264323271732163a973b897a5a675a37571a442536452b3427532743276b1b781b2615341b7217621732173b871a442537182b342b1425142743282b182715341b72173b871a4 box17549_10_gram18_run32_eq (box17549_10_gram18_run64_eq))

def box17549_10_gram18 : Tree 12 := .close 74 0x649394739463975364526342743264323271732163a973b897a5a675a37571a442536452b3427532743276b1b781b2615341b7217621732173b871a442537182b342b1425142743282b182715341b72173b871a44253b342b1425142b73274327132b261534173b84253b342b1425142b2615341b721b321432171204253a1436152b142514271327032b2615341532143213210
private theorem box17549_10_gram18_checked : box17549_10_gram18.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box17549_10_gram18_run (by decide +kernel)

def box17549_10_gram16 : Tree 12 := .split 60 0x4253b1425142b26153415321432132402154425351425341403153214321402132402154425351425341403153214321324021544253514253414031532143214021324021544253534140315321432132405142403143214021215442534321215442534321531042103241403153214321502161205120 1 2 (44708521315580) box17549_10_gram17 box17549_10_gram18
private theorem box17549_10_gram16_checked : box17549_10_gram16.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box17549_10_gram16_run box17549_10_gram16_left_eq box17549_10_gram16_right_eq box17549_10_gram17_checked box17549_10_gram18_checked

private def box17549_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram15_right.bind (run row17549Orientation.signs 4 0x4321703253203210))).map Grid.toRows)
private def box17549_10_gram19_run0 : Option (Grid 12) := box17549_10_gram19_run0Rows.map Grid.ofRows
private theorem box17549_10_gram19_run0_eq : (box17549_10_gram15_right.bind (run row17549Orientation.signs 4 0x4321703253203210)) = box17549_10_gram19_run0 := by decide +kernel

private theorem box17549_10_gram19_run : box17549_10_gram15_right.bind (run row17549Orientation.signs 4 0x4321703253203210) = box17549_10_gram19_run0 :=
  box17549_10_gram19_run0_eq

private def box17549_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram19_run0 0 0 1 5 (185444990900470) false).map Grid.toRows)
private def box17549_10_gram19_left : Option (Grid 12) := box17549_10_gram19_leftRows.map Grid.ofRows
private theorem box17549_10_gram19_left_eq : splitChild? row17549Orientation.signs box17549_10_gram19_run0 0 0 1 5 (185444990900470) false = box17549_10_gram19_left := by decide +kernel

private def box17549_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram19_run0 0 0 1 5 (185444990900470) true).map Grid.toRows)
private def box17549_10_gram19_right : Option (Grid 12) := box17549_10_gram19_rightRows.map Grid.ofRows
private theorem box17549_10_gram19_right_eq : splitChild? row17549Orientation.signs box17549_10_gram19_run0 0 0 1 5 (185444990900470) true = box17549_10_gram19_right := by decide +kernel

private def box17549_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram19_left.bind (run row17549Orientation.signs 5 0xb15442536152b5215321))).map Grid.toRows)
private def box17549_10_gram20_run0 : Option (Grid 12) := box17549_10_gram20_run0Rows.map Grid.ofRows
private theorem box17549_10_gram20_run0_eq : (box17549_10_gram19_left.bind (run row17549Orientation.signs 5 0xb15442536152b5215321)) = box17549_10_gram20_run0 := by decide +kernel

private theorem box17549_10_gram20_run : box17549_10_gram19_left.bind (run row17549Orientation.signs 5 0xb15442536152b5215321) = box17549_10_gram20_run0 :=
  box17549_10_gram20_run0_eq

private def box17549_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram20_run0 0 0 1 2 (74001074300281) false).map Grid.toRows)
private def box17549_10_gram20_left : Option (Grid 12) := box17549_10_gram20_leftRows.map Grid.ofRows
private theorem box17549_10_gram20_left_eq : splitChild? row17549Orientation.signs box17549_10_gram20_run0 0 0 1 2 (74001074300281) false = box17549_10_gram20_left := by decide +kernel

private def box17549_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram20_run0 0 0 1 2 (74001074300281) true).map Grid.toRows)
private def box17549_10_gram20_right : Option (Grid 12) := box17549_10_gram20_rightRows.map Grid.ofRows
private theorem box17549_10_gram20_right_eq : splitChild? row17549Orientation.signs box17549_10_gram20_run0 0 0 1 2 (74001074300281) true = box17549_10_gram20_right := by decide +kernel

private def box17549_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram20_left.bind (run row17549Orientation.signs 32 0x6154649361939473917363a973b8917697a576a5a675a37573a471a494a3a6939753a37275327432713276b1b781a241b721762173b873a471a4a243a143a372b342b14274327132b261a241b72173b871a4a243a143b7327432713273b86452b342b142b721a3954253718263526152713282b1b26182315321432171203210))).map Grid.toRows)
private def box17549_10_gram21_run0 : Option (Grid 12) := box17549_10_gram21_run0Rows.map Grid.ofRows
private theorem box17549_10_gram21_run0_eq : (box17549_10_gram20_left.bind (run row17549Orientation.signs 32 0x6154649361939473917363a973b8917697a576a5a675a37573a471a494a3a6939753a37275327432713276b1b781a241b721762173b873a471a4a243a143a372b342b14274327132b261a241b72173b871a4a243a143b7327432713273b86452b342b142b721a3954253718263526152713282b1b26182315321432171203210)) = box17549_10_gram21_run0 := by decide +kernel

private def box17549_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram21_run0.bind (run row17549Orientation.signs 32 0x6154649361939473917363a973b8917697a576a5a675a37573a471a494a3a6939753a37275327432713276b1b781a241b721762173b873a471a4a243a143a372))).map Grid.toRows)
private def box17549_10_gram21_run32 : Option (Grid 12) := box17549_10_gram21_run32Rows.map Grid.ofRows
private theorem box17549_10_gram21_run32_eq : (box17549_10_gram21_run0.bind (run row17549Orientation.signs 32 0x6154649361939473917363a973b8917697a576a5a675a37573a471a494a3a6939753a37275327432713276b1b781a241b721762173b873a471a4a243a143a372)) = box17549_10_gram21_run32 := by decide +kernel

private theorem box17549_10_gram21_run : box17549_10_gram20_left.bind (run row17549Orientation.signs 64 0x6154649361939473917363a973b8917697a576a5a675a37573a471a494a3a6939753a37275327432713276b1b781a241b721762173b873a471a4a243a143a372b342b14274327132b261a241b72173b871a4a243a143b7327432713273b86452b342b142b721a3954253718263526152713282b1b26182315321432171203210) = box17549_10_gram21_run32 :=
  run_from_eq row17549Orientation.signs 32 32 0x6154649361939473917363a973b8917697a576a5a675a37573a471a494a3a6939753a37275327432713276b1b781a241b721762173b873a471a4a243a143a372b342b14274327132b261a241b72173b871a4a243a143b7327432713273b86452b342b142b721a3954253718263526152713282b1b26182315321432171203210 box17549_10_gram21_run0_eq (box17549_10_gram21_run32_eq)

def box17549_10_gram21 : Tree 12 := .close 64 0x6154649361939473917363a973b8917697a576a5a675a37573a471a494a3a6939753a37275327432713276b1b781a241b721762173b873a471a4a243a143a372b342b14274327132b261a241b72173b871a4a243a143b7327432713273b86452b342b142b721a3954253718263526152713282b1b26182315321432171203210
private theorem box17549_10_gram21_checked : box17549_10_gram21.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box17549_10_gram21_run (by decide +kernel)

private def box17549_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram20_right.bind (run row17549Orientation.signs 32 0x976276b1b78197a5926571a474a395739753a5439243a143a37275327432713273b894a797a573a5a395a543a372b7327532743273b873a59753a243b342b7327532b261a395425373826152b34282b1b261425182315321432171203210))).map Grid.toRows)
private def box17549_10_gram22_run0 : Option (Grid 12) := box17549_10_gram22_run0Rows.map Grid.ofRows
private theorem box17549_10_gram22_run0_eq : (box17549_10_gram20_right.bind (run row17549Orientation.signs 32 0x976276b1b78197a5926571a474a395739753a5439243a143a37275327432713273b894a797a573a5a395a543a372b7327532743273b873a59753a243b342b7327532b261a395425373826152b34282b1b261425182315321432171203210)) = box17549_10_gram22_run0 := by decide +kernel

private def box17549_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram22_run0.bind (run row17549Orientation.signs 15 0x976276b1b78197a5926571a474a395739753a5439243a143a37275327432))).map Grid.toRows)
private def box17549_10_gram22_run32 : Option (Grid 12) := box17549_10_gram22_run32Rows.map Grid.ofRows
private theorem box17549_10_gram22_run32_eq : (box17549_10_gram22_run0.bind (run row17549Orientation.signs 15 0x976276b1b78197a5926571a474a395739753a5439243a143a37275327432)) = box17549_10_gram22_run32 := by decide +kernel

private theorem box17549_10_gram22_run : box17549_10_gram20_right.bind (run row17549Orientation.signs 47 0x976276b1b78197a5926571a474a395739753a5439243a143a37275327432713273b894a797a573a5a395a543a372b7327532743273b873a59753a243b342b7327532b261a395425373826152b34282b1b261425182315321432171203210) = box17549_10_gram22_run32 :=
  run_from_eq row17549Orientation.signs 32 15 0x976276b1b78197a5926571a474a395739753a5439243a143a37275327432713273b894a797a573a5a395a543a372b7327532743273b873a59753a243b342b7327532b261a395425373826152b34282b1b261425182315321432171203210 box17549_10_gram22_run0_eq (box17549_10_gram22_run32_eq)

def box17549_10_gram22 : Tree 12 := .close 47 0x976276b1b78197a5926571a474a395739753a5439243a143a37275327432713273b894a797a573a5a395a543a372b7327532743273b873a59753a243b342b7327532b261a395425373826152b34282b1b261425182315321432171203210
private theorem box17549_10_gram22_checked : box17549_10_gram22.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box17549_10_gram22_run (by decide +kernel)

def box17549_10_gram20 : Tree 12 := .split 5 0xb15442536152b5215321 1 2 (74001074300281) box17549_10_gram21 box17549_10_gram22
private theorem box17549_10_gram20_checked : box17549_10_gram20.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box17549_10_gram20_run box17549_10_gram20_left_eq box17549_10_gram20_right_eq box17549_10_gram21_checked box17549_10_gram22_checked

private def box17549_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram19_right.bind (run row17549Orientation.signs 7 0xb142425343215310425353215021))).map Grid.toRows)
private def box17549_10_gram23_run0 : Option (Grid 12) := box17549_10_gram23_run0Rows.map Grid.ofRows
private theorem box17549_10_gram23_run0_eq : (box17549_10_gram19_right.bind (run row17549Orientation.signs 7 0xb142425343215310425353215021)) = box17549_10_gram23_run0 := by decide +kernel

private theorem box17549_10_gram23_run : box17549_10_gram19_right.bind (run row17549Orientation.signs 7 0xb142425343215310425353215021) = box17549_10_gram23_run0 :=
  box17549_10_gram23_run0_eq

private def box17549_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram23_run0 0 0 1 2 (74001074300281) false).map Grid.toRows)
private def box17549_10_gram23_left : Option (Grid 12) := box17549_10_gram23_leftRows.map Grid.ofRows
private theorem box17549_10_gram23_left_eq : splitChild? row17549Orientation.signs box17549_10_gram23_run0 0 0 1 2 (74001074300281) false = box17549_10_gram23_left := by decide +kernel

private def box17549_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram23_run0 0 0 1 2 (74001074300281) true).map Grid.toRows)
private def box17549_10_gram23_right : Option (Grid 12) := box17549_10_gram23_rightRows.map Grid.ofRows
private theorem box17549_10_gram23_right_eq : splitChild? row17549Orientation.signs box17549_10_gram23_run0 0 0 1 2 (74001074300281) true = box17549_10_gram23_right := by decide +kernel

private def box17549_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram23_left.bind (run row17549Orientation.signs 32 0xa396a693a672a3726352634276b1b781b761a24173b8a39571a442536152b342b142514274327132b761b26176215321321073b871a421544253a243a14364526152b342b1425142b7327432713253214321321073b821544253b34251424251b72153217120b14251427132703243213210))).map Grid.toRows)
private def box17549_10_gram24_run0 : Option (Grid 12) := box17549_10_gram24_run0Rows.map Grid.ofRows
private theorem box17549_10_gram24_run0_eq : (box17549_10_gram23_left.bind (run row17549Orientation.signs 32 0xa396a693a672a3726352634276b1b781b761a24173b8a39571a442536152b342b142514274327132b761b26176215321321073b871a421544253a243a14364526152b342b1425142b7327432713253214321321073b821544253b34251424251b72153217120b14251427132703243213210)) = box17549_10_gram24_run0 := by decide +kernel

private def box17549_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram24_run0.bind (run row17549Orientation.signs 25 0xa396a693a672a3726352634276b1b781b761a24173b8a39571a442536152b342b142514274327132b761b261762153213210))).map Grid.toRows)
private def box17549_10_gram24_run32 : Option (Grid 12) := box17549_10_gram24_run32Rows.map Grid.ofRows
private theorem box17549_10_gram24_run32_eq : (box17549_10_gram24_run0.bind (run row17549Orientation.signs 25 0xa396a693a672a3726352634276b1b781b761a24173b8a39571a442536152b342b142514274327132b761b261762153213210)) = box17549_10_gram24_run32 := by decide +kernel

private theorem box17549_10_gram24_run : box17549_10_gram23_left.bind (run row17549Orientation.signs 57 0xa396a693a672a3726352634276b1b781b761a24173b8a39571a442536152b342b142514274327132b761b26176215321321073b871a421544253a243a14364526152b342b1425142b7327432713253214321321073b821544253b34251424251b72153217120b14251427132703243213210) = box17549_10_gram24_run32 :=
  run_from_eq row17549Orientation.signs 32 25 0xa396a693a672a3726352634276b1b781b761a24173b8a39571a442536152b342b142514274327132b761b26176215321321073b871a421544253a243a14364526152b342b1425142b7327432713253214321321073b821544253b34251424251b72153217120b14251427132703243213210 box17549_10_gram24_run0_eq (box17549_10_gram24_run32_eq)

def box17549_10_gram24 : Tree 12 := .close 57 0xa396a693a672a3726352634276b1b781b761a24173b8a39571a442536152b342b142514274327132b761b26176215321321073b871a421544253a243a14364526152b342b1425142b7327432713253214321321073b821544253b34251424251b72153217120b14251427132703243213210
private theorem box17549_10_gram24_checked : box17549_10_gram24.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box17549_10_gram24_run (by decide +kernel)

private def box17549_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram23_right.bind (run row17549Orientation.signs 32 0x3120328773968296927697a5987576939863924363428632853263975397957697a57395947397534253763263a973b894a75397957697a5a675a3756342b7327632753286b176b182b1b781532163a973b8957697a5a675a37571a4b342b1425142b732753274328132713276b182b1b7818571762173b8957697a571a497534253b732753274328132713276b1b7817621532173b871a4a143a37264526152b342b1425142b73274327132a24173b84253b732532173b885b4b3425142b73284324253a1437382b34282b18231b5215321432171203210))).map Grid.toRows)
private def box17549_10_gram25_run0 : Option (Grid 12) := box17549_10_gram25_run0Rows.map Grid.ofRows
private theorem box17549_10_gram25_run0_eq : (box17549_10_gram23_right.bind (run row17549Orientation.signs 32 0x3120328773968296927697a5987576939863924363428632853263975397957697a57395947397534253763263a973b894a75397957697a5a675a3756342b7327632753286b176b182b1b781532163a973b8957697a5a675a37571a4b342b1425142b732753274328132713276b182b1b7818571762173b8957697a571a497534253b732753274328132713276b1b7817621532173b871a4a143a37264526152b342b1425142b73274327132a24173b84253b732532173b885b4b3425142b73284324253a1437382b34282b18231b5215321432171203210)) = box17549_10_gram25_run0 := by decide +kernel

private def box17549_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram25_run0.bind (run row17549Orientation.signs 32 0x3120328773968296927697a5987576939863924363428632853263975397957697a57395947397534253763263a973b894a75397957697a5a675a3756342b7327632753286b176b182b1b781532163a973b8957697a5a675a37571a4b342b1425142b732753274328132713276b182b1b7818571762173b8957697a571a497534253b732753274328132713276b1b7817621532173b871a4))).map Grid.toRows)
private def box17549_10_gram25_run32 : Option (Grid 12) := box17549_10_gram25_run32Rows.map Grid.ofRows
private theorem box17549_10_gram25_run32_eq : (box17549_10_gram25_run0.bind (run row17549Orientation.signs 32 0x3120328773968296927697a5987576939863924363428632853263975397957697a57395947397534253763263a973b894a75397957697a5a675a3756342b7327632753286b176b182b1b781532163a973b8957697a5a675a37571a4b342b1425142b732753274328132713276b182b1b7818571762173b8957697a571a497534253b732753274328132713276b1b7817621532173b871a4)) = box17549_10_gram25_run32 := by decide +kernel

private def box17549_10_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram25_run32.bind (run row17549Orientation.signs 32 0x3120328773968296927697a5987576939863924363428632853263975397957697a57395947397534253763263a973b894a75397957697a5a675a3756342b7327632753286b176b182b1b781532163a973b8957697a5a675))).map Grid.toRows)
private def box17549_10_gram25_run64 : Option (Grid 12) := box17549_10_gram25_run64Rows.map Grid.ofRows
private theorem box17549_10_gram25_run64_eq : (box17549_10_gram25_run32.bind (run row17549Orientation.signs 32 0x3120328773968296927697a5987576939863924363428632853263975397957697a57395947397534253763263a973b894a75397957697a5a675a3756342b7327632753286b176b182b1b781532163a973b8957697a5a675)) = box17549_10_gram25_run64 := by decide +kernel

private def box17549_10_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_10_gram25_run64.bind (run row17549Orientation.signs 12 0x3120328773968296927697a5987576939863924363428632))).map Grid.toRows)
private def box17549_10_gram25_run96 : Option (Grid 12) := box17549_10_gram25_run96Rows.map Grid.ofRows
private theorem box17549_10_gram25_run96_eq : (box17549_10_gram25_run64.bind (run row17549Orientation.signs 12 0x3120328773968296927697a5987576939863924363428632)) = box17549_10_gram25_run96 := by decide +kernel

private theorem box17549_10_gram25_run : box17549_10_gram23_right.bind (run row17549Orientation.signs 108 0x3120328773968296927697a5987576939863924363428632853263975397957697a57395947397534253763263a973b894a75397957697a5a675a3756342b7327632753286b176b182b1b781532163a973b8957697a5a675a37571a4b342b1425142b732753274328132713276b182b1b7818571762173b8957697a571a497534253b732753274328132713276b1b7817621532173b871a4a143a37264526152b342b1425142b73274327132a24173b84253b732532173b885b4b3425142b73284324253a1437382b34282b18231b5215321432171203210) = box17549_10_gram25_run96 :=
  run_from_eq row17549Orientation.signs 32 76 0x3120328773968296927697a5987576939863924363428632853263975397957697a57395947397534253763263a973b894a75397957697a5a675a3756342b7327632753286b176b182b1b781532163a973b8957697a5a675a37571a4b342b1425142b732753274328132713276b182b1b7818571762173b8957697a571a497534253b732753274328132713276b1b7817621532173b871a4a143a37264526152b342b1425142b73274327132a24173b84253b732532173b885b4b3425142b73284324253a1437382b34282b18231b5215321432171203210 box17549_10_gram25_run0_eq (run_from_eq row17549Orientation.signs 32 44 0x3120328773968296927697a5987576939863924363428632853263975397957697a57395947397534253763263a973b894a75397957697a5a675a3756342b7327632753286b176b182b1b781532163a973b8957697a5a675a37571a4b342b1425142b732753274328132713276b182b1b7818571762173b8957697a571a497534253b732753274328132713276b1b7817621532173b871a4 box17549_10_gram25_run32_eq (run_from_eq row17549Orientation.signs 32 12 0x3120328773968296927697a5987576939863924363428632853263975397957697a57395947397534253763263a973b894a75397957697a5a675a3756342b7327632753286b176b182b1b781532163a973b8957697a5a675 box17549_10_gram25_run64_eq (box17549_10_gram25_run96_eq)))

def box17549_10_gram25 : Tree 12 := .close 108 0x3120328773968296927697a5987576939863924363428632853263975397957697a57395947397534253763263a973b894a75397957697a5a675a3756342b7327632753286b176b182b1b781532163a973b8957697a5a675a37571a4b342b1425142b732753274328132713276b182b1b7818571762173b8957697a571a497534253b732753274328132713276b1b7817621532173b871a4a143a37264526152b342b1425142b73274327132a24173b84253b732532173b885b4b3425142b73284324253a1437382b34282b18231b5215321432171203210
private theorem box17549_10_gram25_checked : box17549_10_gram25.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box17549_10_gram25_run (by decide +kernel)

def box17549_10_gram23 : Tree 12 := .split 7 0xb142425343215310425353215021 1 2 (74001074300281) box17549_10_gram24 box17549_10_gram25
private theorem box17549_10_gram23_checked : box17549_10_gram23.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box17549_10_gram23_run box17549_10_gram23_left_eq box17549_10_gram23_right_eq box17549_10_gram24_checked box17549_10_gram25_checked

def box17549_10_gram19 : Tree 12 := .split 4 0x4321703253203210 1 5 (185444990900470) box17549_10_gram20 box17549_10_gram23
private theorem box17549_10_gram19_checked : box17549_10_gram19.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box17549_10_gram19_run box17549_10_gram19_left_eq box17549_10_gram19_right_eq box17549_10_gram20_checked box17549_10_gram23_checked

def box17549_10_gram15 : Tree 12 := .split 0 0x0 1 2 (58851745973837) box17549_10_gram16 box17549_10_gram19
private theorem box17549_10_gram15_checked : box17549_10_gram15.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box17549_10_gram15_run box17549_10_gram15_left_eq box17549_10_gram15_right_eq box17549_10_gram16_checked box17549_10_gram19_checked

def box17549_10_gram5 : Tree 12 := .split 4 0x426564b242653241 1 5 (163038303686166) box17549_10_gram6 box17549_10_gram15
theorem box17549_10_gram5_checked : box17549_10_gram5.checkToFrom row17549Orientation.signs (fun _ => false) box17549_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box17549_10_gram5_run box17549_10_gram5_left_eq box17549_10_gram5_right_eq box17549_10_gram6_checked box17549_10_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
