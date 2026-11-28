module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box07.Bounds

/-! # Gram checks for row 23830 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram5_left.bind (run row23830Orientation.signs 2 0x845154b1))).map Grid.toRows)
private def box23830_7_gram6_run0 : Option (Grid 12) := box23830_7_gram6_run0Rows.map Grid.ofRows
private theorem box23830_7_gram6_run0_eq : (box23830_7_gram5_left.bind (run row23830Orientation.signs 2 0x845154b1)) = box23830_7_gram6_run0 := by decide +kernel

private theorem box23830_7_gram6_run : box23830_7_gram5_left.bind (run row23830Orientation.signs 2 0x845154b1) = box23830_7_gram6_run0 :=
  box23830_7_gram6_run0_eq

private def box23830_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram6_run0 0 0 0 5 (185233882200497) false).map Grid.toRows)
private def box23830_7_gram6_left : Option (Grid 12) := box23830_7_gram6_leftRows.map Grid.ofRows
private theorem box23830_7_gram6_left_eq : splitChild? row23830Orientation.signs box23830_7_gram6_run0 0 0 0 5 (185233882200497) false = box23830_7_gram6_left := by decide +kernel

private def box23830_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram6_run0 0 0 0 5 (185233882200497) true).map Grid.toRows)
private def box23830_7_gram6_right : Option (Grid 12) := box23830_7_gram6_rightRows.map Grid.ofRows
private theorem box23830_7_gram6_right_eq : splitChild? row23830Orientation.signs box23830_7_gram6_run0 0 0 0 5 (185233882200497) true = box23830_7_gram6_right := by decide +kernel

private def box23830_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram6_left.bind (run row23830Orientation.signs 12 0x213071203210715370532130321073857032325021505310))).map Grid.toRows)
private def box23830_7_gram7_run0 : Option (Grid 12) := box23830_7_gram7_run0Rows.map Grid.ofRows
private theorem box23830_7_gram7_run0_eq : (box23830_7_gram6_left.bind (run row23830Orientation.signs 12 0x213071203210715370532130321073857032325021505310)) = box23830_7_gram7_run0 := by decide +kernel

private theorem box23830_7_gram7_run : box23830_7_gram6_left.bind (run row23830Orientation.signs 12 0x213071203210715370532130321073857032325021505310) = box23830_7_gram7_run0 :=
  box23830_7_gram7_run0_eq

private def box23830_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram7_run0 0 0 1 11 (78672653416310) false).map Grid.toRows)
private def box23830_7_gram7_left : Option (Grid 12) := box23830_7_gram7_leftRows.map Grid.ofRows
private theorem box23830_7_gram7_left_eq : splitChild? row23830Orientation.signs box23830_7_gram7_run0 0 0 1 11 (78672653416310) false = box23830_7_gram7_left := by decide +kernel

private def box23830_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram7_run0 0 0 1 11 (78672653416310) true).map Grid.toRows)
private def box23830_7_gram7_right : Option (Grid 12) := box23830_7_gram7_rightRows.map Grid.ofRows
private theorem box23830_7_gram7_right_eq : splitChild? row23830Orientation.signs box23830_7_gram7_run0 0 0 1 11 (78672653416310) true = box23830_7_gram7_right := by decide +kernel

private def box23830_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram7_left.bind (run row23830Orientation.signs 21 0x7385753232407385425375323240425394b03240431086b94253435140514321b690425354b1b751b051))).map Grid.toRows)
private def box23830_7_gram8_run0 : Option (Grid 12) := box23830_7_gram8_run0Rows.map Grid.ofRows
private theorem box23830_7_gram8_run0_eq : (box23830_7_gram7_left.bind (run row23830Orientation.signs 21 0x7385753232407385425375323240425394b03240431086b94253435140514321b690425354b1b751b051)) = box23830_7_gram8_run0 := by decide +kernel

private theorem box23830_7_gram8_run : box23830_7_gram7_left.bind (run row23830Orientation.signs 21 0x7385753232407385425375323240425394b03240431086b94253435140514321b690425354b1b751b051) = box23830_7_gram8_run0 :=
  box23830_7_gram8_run0_eq

private def box23830_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram8_run0 0 0 0 5 (174479138103757) false).map Grid.toRows)
private def box23830_7_gram8_left : Option (Grid 12) := box23830_7_gram8_leftRows.map Grid.ofRows
private theorem box23830_7_gram8_left_eq : splitChild? row23830Orientation.signs box23830_7_gram8_run0 0 0 0 5 (174479138103757) false = box23830_7_gram8_left := by decide +kernel

private def box23830_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram8_run0 0 0 0 5 (174479138103757) true).map Grid.toRows)
private def box23830_7_gram8_right : Option (Grid 12) := box23830_7_gram8_rightRows.map Grid.ofRows
private theorem box23830_7_gram8_right_eq : splitChild? row23830Orientation.signs box23830_7_gram8_run0 0 0 0 5 (174479138103757) true = box23830_7_gram8_right := by decide +kernel

private def box23830_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram8_left.bind (run row23830Orientation.signs 32 0x9064904360727042432194b064b0b6902130321064a774a67685867576a44253904365b286727532743286b176b1b781b251432194b064b061b0b690213074207120321073858253425371537053904375324351b051405121505310))).map Grid.toRows)
private def box23830_7_gram9_run0 : Option (Grid 12) := box23830_7_gram9_run0Rows.map Grid.ofRows
private theorem box23830_7_gram9_run0_eq : (box23830_7_gram8_left.bind (run row23830Orientation.signs 32 0x9064904360727042432194b064b0b6902130321064a774a67685867576a44253904365b286727532743286b176b1b781b251432194b064b061b0b690213074207120321073858253425371537053904375324351b051405121505310)) = box23830_7_gram9_run0 := by decide +kernel

private def box23830_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram9_run0.bind (run row23830Orientation.signs 14 0x9064904360727042432194b064b0b6902130321064a774a676858675))).map Grid.toRows)
private def box23830_7_gram9_run32 : Option (Grid 12) := box23830_7_gram9_run32Rows.map Grid.ofRows
private theorem box23830_7_gram9_run32_eq : (box23830_7_gram9_run0.bind (run row23830Orientation.signs 14 0x9064904360727042432194b064b0b6902130321064a774a676858675)) = box23830_7_gram9_run32 := by decide +kernel

private theorem box23830_7_gram9_run : box23830_7_gram8_left.bind (run row23830Orientation.signs 46 0x9064904360727042432194b064b0b6902130321064a774a67685867576a44253904365b286727532743286b176b1b781b251432194b064b061b0b690213074207120321073858253425371537053904375324351b051405121505310) = box23830_7_gram9_run32 :=
  run_from_eq row23830Orientation.signs 32 14 0x9064904360727042432194b064b0b6902130321064a774a67685867576a44253904365b286727532743286b176b1b781b251432194b064b061b0b690213074207120321073858253425371537053904375324351b051405121505310 box23830_7_gram9_run0_eq (box23830_7_gram9_run32_eq)

def box23830_7_gram9 : Tree 12 := .close 46 0x9064904360727042432194b064b0b6902130321064a774a67685867576a44253904365b286727532743286b176b1b781b251432194b064b061b0b690213074207120321073858253425371537053904375324351b051405121505310
private theorem box23830_7_gram9_checked : box23830_7_gram9.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box23830_7_gram9_run (by decide +kernel)

private def box23830_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram8_right.bind (run row23830Orientation.signs 32 0x867576a486726572753286b165b176b064b061b0b690742064a770b674a6738576a4825342539043764275327432b78194b064b0b69064903240742071207385425371537053904375324351b051405121505310))).map Grid.toRows)
private def box23830_7_gram10_run0 : Option (Grid 12) := box23830_7_gram10_run0Rows.map Grid.ofRows
private theorem box23830_7_gram10_run0_eq : (box23830_7_gram8_right.bind (run row23830Orientation.signs 32 0x867576a486726572753286b165b176b064b061b0b690742064a770b674a6738576a4825342539043764275327432b78194b064b0b69064903240742071207385425371537053904375324351b051405121505310)) = box23830_7_gram10_run0 := by decide +kernel

private def box23830_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram10_run0.bind (run row23830Orientation.signs 10 0x867576a486726572753286b165b176b064b061b0))).map Grid.toRows)
private def box23830_7_gram10_run32 : Option (Grid 12) := box23830_7_gram10_run32Rows.map Grid.ofRows
private theorem box23830_7_gram10_run32_eq : (box23830_7_gram10_run0.bind (run row23830Orientation.signs 10 0x867576a486726572753286b165b176b064b061b0)) = box23830_7_gram10_run32 := by decide +kernel

private theorem box23830_7_gram10_run : box23830_7_gram8_right.bind (run row23830Orientation.signs 42 0x867576a486726572753286b165b176b064b061b0b690742064a770b674a6738576a4825342539043764275327432b78194b064b0b69064903240742071207385425371537053904375324351b051405121505310) = box23830_7_gram10_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0x867576a486726572753286b165b176b064b061b0b690742064a770b674a6738576a4825342539043764275327432b78194b064b0b69064903240742071207385425371537053904375324351b051405121505310 box23830_7_gram10_run0_eq (box23830_7_gram10_run32_eq)

def box23830_7_gram10 : Tree 12 := .close 42 0x867576a486726572753286b165b176b064b061b0b690742064a770b674a6738576a4825342539043764275327432b78194b064b0b69064903240742071207385425371537053904375324351b051405121505310
private theorem box23830_7_gram10_checked : box23830_7_gram10.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box23830_7_gram10_run (by decide +kernel)

def box23830_7_gram8 : Tree 12 := .split 21 0x7385753232407385425375323240425394b03240431086b94253435140514321b690425354b1b751b051 0 5 (174479138103757) box23830_7_gram9 box23830_7_gram10
private theorem box23830_7_gram8_checked : box23830_7_gram8.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box23830_7_gram8_run box23830_7_gram8_left_eq box23830_7_gram8_right_eq box23830_7_gram9_checked box23830_7_gram10_checked

private def box23830_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram7_right.bind (run row23830Orientation.signs 6 0x7385753294b0405154b1b051))).map Grid.toRows)
private def box23830_7_gram11_run0 : Option (Grid 12) := box23830_7_gram11_run0Rows.map Grid.ofRows
private theorem box23830_7_gram11_run0_eq : (box23830_7_gram7_right.bind (run row23830Orientation.signs 6 0x7385753294b0405154b1b051)) = box23830_7_gram11_run0 := by decide +kernel

private theorem box23830_7_gram11_run : box23830_7_gram7_right.bind (run row23830Orientation.signs 6 0x7385753294b0405154b1b051) = box23830_7_gram11_run0 :=
  box23830_7_gram11_run0_eq

private def box23830_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram11_run0 0 0 0 5 (174479138103757) false).map Grid.toRows)
private def box23830_7_gram11_left : Option (Grid 12) := box23830_7_gram11_leftRows.map Grid.ofRows
private theorem box23830_7_gram11_left_eq : splitChild? row23830Orientation.signs box23830_7_gram11_run0 0 0 0 5 (174479138103757) false = box23830_7_gram11_left := by decide +kernel

private def box23830_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram11_run0 0 0 0 5 (174479138103757) true).map Grid.toRows)
private def box23830_7_gram11_right : Option (Grid 12) := box23830_7_gram11_rightRows.map Grid.ofRows
private theorem box23830_7_gram11_right_eq : splitChild? row23830Orientation.signs box23830_7_gram11_run0 0 0 0 5 (174479138103757) true = box23830_7_gram11_right := by decide +kernel

private def box23830_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram11_left.bind (run row23830Orientation.signs 32 0x76a464b0b690742064a774a67685867576a4425365b2867265726072753286b1b251425176b021307420321086b9738576a482534253705361b27532b781b251425164b061b0b6902130b72074203210738542537153705375324351b251b0514051325021505310))).map Grid.toRows)
private def box23830_7_gram12_run0 : Option (Grid 12) := box23830_7_gram12_run0Rows.map Grid.ofRows
private theorem box23830_7_gram12_run0_eq : (box23830_7_gram11_left.bind (run row23830Orientation.signs 32 0x76a464b0b690742064a774a67685867576a4425365b2867265726072753286b1b251425176b021307420321086b9738576a482534253705361b27532b781b251425164b061b0b6902130b72074203210738542537153705375324351b251b0514051325021505310)) = box23830_7_gram12_run0 := by decide +kernel

private def box23830_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram12_run0.bind (run row23830Orientation.signs 20 0x76a464b0b690742064a774a67685867576a4425365b2867265726072753286b1b251425176b02130))).map Grid.toRows)
private def box23830_7_gram12_run32 : Option (Grid 12) := box23830_7_gram12_run32Rows.map Grid.ofRows
private theorem box23830_7_gram12_run32_eq : (box23830_7_gram12_run0.bind (run row23830Orientation.signs 20 0x76a464b0b690742064a774a67685867576a4425365b2867265726072753286b1b251425176b02130)) = box23830_7_gram12_run32 := by decide +kernel

private theorem box23830_7_gram12_run : box23830_7_gram11_left.bind (run row23830Orientation.signs 52 0x76a464b0b690742064a774a67685867576a4425365b2867265726072753286b1b251425176b021307420321086b9738576a482534253705361b27532b781b251425164b061b0b6902130b72074203210738542537153705375324351b251b0514051325021505310) = box23830_7_gram12_run32 :=
  run_from_eq row23830Orientation.signs 32 20 0x76a464b0b690742064a774a67685867576a4425365b2867265726072753286b1b251425176b021307420321086b9738576a482534253705361b27532b781b251425164b061b0b6902130b72074203210738542537153705375324351b251b0514051325021505310 box23830_7_gram12_run0_eq (box23830_7_gram12_run32_eq)

def box23830_7_gram12 : Tree 12 := .close 52 0x76a464b0b690742064a774a67685867576a4425365b2867265726072753286b1b251425176b021307420321086b9738576a482534253705361b27532b781b251425164b061b0b6902130b72074203210738542537153705375324351b251b0514051325021505310
private theorem box23830_7_gram12_checked : box23830_7_gram12.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box23830_7_gram12_run (by decide +kernel)

private def box23830_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram11_right.bind (run row23830Orientation.signs 32 0x867576a46572753286b1654164b0b69064a774a676857385867576a49043867265726172753286b1654194b064b061b0b690742086b9738576a4825342537153705390437642753294b064b0b69074203210738542537053904375324351b0514051325021505310))).map Grid.toRows)
private def box23830_7_gram13_run0 : Option (Grid 12) := box23830_7_gram13_run0Rows.map Grid.ofRows
private theorem box23830_7_gram13_run0_eq : (box23830_7_gram11_right.bind (run row23830Orientation.signs 32 0x867576a46572753286b1654164b0b69064a774a676857385867576a49043867265726172753286b1654194b064b061b0b690742086b9738576a4825342537153705390437642753294b064b0b69074203210738542537053904375324351b0514051325021505310)) = box23830_7_gram13_run0 := by decide +kernel

private def box23830_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram13_run0.bind (run row23830Orientation.signs 20 0x867576a46572753286b1654164b0b69064a774a676857385867576a49043867265726172753286b1))).map Grid.toRows)
private def box23830_7_gram13_run32 : Option (Grid 12) := box23830_7_gram13_run32Rows.map Grid.ofRows
private theorem box23830_7_gram13_run32_eq : (box23830_7_gram13_run0.bind (run row23830Orientation.signs 20 0x867576a46572753286b1654164b0b69064a774a676857385867576a49043867265726172753286b1)) = box23830_7_gram13_run32 := by decide +kernel

private theorem box23830_7_gram13_run : box23830_7_gram11_right.bind (run row23830Orientation.signs 52 0x867576a46572753286b1654164b0b69064a774a676857385867576a49043867265726172753286b1654194b064b061b0b690742086b9738576a4825342537153705390437642753294b064b0b69074203210738542537053904375324351b0514051325021505310) = box23830_7_gram13_run32 :=
  run_from_eq row23830Orientation.signs 32 20 0x867576a46572753286b1654164b0b69064a774a676857385867576a49043867265726172753286b1654194b064b061b0b690742086b9738576a4825342537153705390437642753294b064b0b69074203210738542537053904375324351b0514051325021505310 box23830_7_gram13_run0_eq (box23830_7_gram13_run32_eq)

def box23830_7_gram13 : Tree 12 := .close 52 0x867576a46572753286b1654164b0b69064a774a676857385867576a49043867265726172753286b1654194b064b061b0b690742086b9738576a4825342537153705390437642753294b064b0b69074203210738542537053904375324351b0514051325021505310
private theorem box23830_7_gram13_checked : box23830_7_gram13.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box23830_7_gram13_run (by decide +kernel)

def box23830_7_gram11 : Tree 12 := .split 6 0x7385753294b0405154b1b051 0 5 (174479138103757) box23830_7_gram12 box23830_7_gram13
private theorem box23830_7_gram11_checked : box23830_7_gram11.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box23830_7_gram11_run box23830_7_gram11_left_eq box23830_7_gram11_right_eq box23830_7_gram12_checked box23830_7_gram13_checked

def box23830_7_gram7 : Tree 12 := .split 12 0x213071203210715370532130321073857032325021505310 1 11 (78672653416310) box23830_7_gram8 box23830_7_gram11
private theorem box23830_7_gram7_checked : box23830_7_gram7.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box23830_7_gram7_run box23830_7_gram7_left_eq box23830_7_gram7_right_eq box23830_7_gram8_checked box23830_7_gram11_checked

private def box23830_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram6_right.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23830_7_gram14_run0 : Option (Grid 12) := box23830_7_gram14_run0Rows.map Grid.ofRows
private theorem box23830_7_gram14_run0_eq : (box23830_7_gram6_right.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_7_gram14_run0 := by decide +kernel

private theorem box23830_7_gram14_run : box23830_7_gram6_right.bind (run row23830Orientation.signs 2 0x73855310) = box23830_7_gram14_run0 :=
  box23830_7_gram14_run0_eq

private def box23830_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram14_run0 0 0 1 11 (78672653416310) false).map Grid.toRows)
private def box23830_7_gram14_left : Option (Grid 12) := box23830_7_gram14_leftRows.map Grid.ofRows
private theorem box23830_7_gram14_left_eq : splitChild? row23830Orientation.signs box23830_7_gram14_run0 0 0 1 11 (78672653416310) false = box23830_7_gram14_left := by decide +kernel

private def box23830_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram14_run0 0 0 1 11 (78672653416310) true).map Grid.toRows)
private def box23830_7_gram14_right : Option (Grid 12) := box23830_7_gram14_rightRows.map Grid.ofRows
private theorem box23830_7_gram14_right_eq : splitChild? row23830Orientation.signs box23830_7_gram14_run0 0 0 1 11 (78672653416310) true = box23830_7_gram14_right := by decide +kernel

private def box23830_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram14_left.bind (run row23830Orientation.signs 15 0x703294b032404253904394b0324086b94253904343514051b69054b1b051))).map Grid.toRows)
private def box23830_7_gram15_run0 : Option (Grid 12) := box23830_7_gram15_run0Rows.map Grid.ofRows
private theorem box23830_7_gram15_run0_eq : (box23830_7_gram14_left.bind (run row23830Orientation.signs 15 0x703294b032404253904394b0324086b94253904343514051b69054b1b051)) = box23830_7_gram15_run0 := by decide +kernel

private theorem box23830_7_gram15_run : box23830_7_gram14_left.bind (run row23830Orientation.signs 15 0x703294b032404253904394b0324086b94253904343514051b69054b1b051) = box23830_7_gram15_run0 :=
  box23830_7_gram15_run0_eq

private def box23830_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram15_run0 0 0 0 5 (195988626297236) false).map Grid.toRows)
private def box23830_7_gram15_left : Option (Grid 12) := box23830_7_gram15_leftRows.map Grid.ofRows
private theorem box23830_7_gram15_left_eq : splitChild? row23830Orientation.signs box23830_7_gram15_run0 0 0 0 5 (195988626297236) false = box23830_7_gram15_left := by decide +kernel

private def box23830_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram15_run0 0 0 0 5 (195988626297236) true).map Grid.toRows)
private def box23830_7_gram15_right : Option (Grid 12) := box23830_7_gram15_rightRows.map Grid.ofRows
private theorem box23830_7_gram15_right_eq : splitChild? row23830Orientation.signs box23830_7_gram15_run0 0 0 0 5 (195988626297236) true = box23830_7_gram15_right := by decide +kernel

private def box23830_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram15_left.bind (run row23830Orientation.signs 32 0x74a67685867576a48672657286b165b164b061b0b690742064a774a676a482534253904376427432703294b064b0b6906490324074204253705390434351b05140515310))).map Grid.toRows)
private def box23830_7_gram16_run0 : Option (Grid 12) := box23830_7_gram16_run0Rows.map Grid.ofRows
private theorem box23830_7_gram16_run0_eq : (box23830_7_gram15_left.bind (run row23830Orientation.signs 32 0x74a67685867576a48672657286b165b164b061b0b690742064a774a676a482534253904376427432703294b064b0b6906490324074204253705390434351b05140515310)) = box23830_7_gram16_run0 := by decide +kernel

private def box23830_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram16_run0.bind (run row23830Orientation.signs 2 0x74a67685))).map Grid.toRows)
private def box23830_7_gram16_run32 : Option (Grid 12) := box23830_7_gram16_run32Rows.map Grid.ofRows
private theorem box23830_7_gram16_run32_eq : (box23830_7_gram16_run0.bind (run row23830Orientation.signs 2 0x74a67685)) = box23830_7_gram16_run32 := by decide +kernel

private theorem box23830_7_gram16_run : box23830_7_gram15_left.bind (run row23830Orientation.signs 34 0x74a67685867576a48672657286b165b164b061b0b690742064a774a676a482534253904376427432703294b064b0b6906490324074204253705390434351b05140515310) = box23830_7_gram16_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0x74a67685867576a48672657286b165b164b061b0b690742064a774a676a482534253904376427432703294b064b0b6906490324074204253705390434351b05140515310 box23830_7_gram16_run0_eq (box23830_7_gram16_run32_eq)

def box23830_7_gram16 : Tree 12 := .close 34 0x74a67685867576a48672657286b165b164b061b0b690742064a774a676a482534253904376427432703294b064b0b6906490324074204253705390434351b05140515310
private theorem box23830_7_gram16_checked : box23830_7_gram16.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box23830_7_gram16_run (by decide +kernel)

private def box23830_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram15_right.bind (run row23830Orientation.signs 32 0x649363b864a774a67685867576a48672657286b165b194b061b0b6906490742063b964a774a676a482534253904376527432703265b194b064b061b0b69064903240742086b9738598b342539043b3514351b05140515310))).map Grid.toRows)
private def box23830_7_gram17_run0 : Option (Grid 12) := box23830_7_gram17_run0Rows.map Grid.ofRows
private theorem box23830_7_gram17_run0_eq : (box23830_7_gram15_right.bind (run row23830Orientation.signs 32 0x649363b864a774a67685867576a48672657286b165b194b061b0b6906490742063b964a774a676a482534253904376527432703265b194b064b061b0b69064903240742086b9738598b342539043b3514351b05140515310)) = box23830_7_gram17_run0 := by decide +kernel

private def box23830_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram17_run0.bind (run row23830Orientation.signs 12 0x649363b864a774a67685867576a48672657286b165b194b0))).map Grid.toRows)
private def box23830_7_gram17_run32 : Option (Grid 12) := box23830_7_gram17_run32Rows.map Grid.ofRows
private theorem box23830_7_gram17_run32_eq : (box23830_7_gram17_run0.bind (run row23830Orientation.signs 12 0x649363b864a774a67685867576a48672657286b165b194b0)) = box23830_7_gram17_run32 := by decide +kernel

private theorem box23830_7_gram17_run : box23830_7_gram15_right.bind (run row23830Orientation.signs 44 0x649363b864a774a67685867576a48672657286b165b194b061b0b6906490742063b964a774a676a482534253904376527432703265b194b064b061b0b69064903240742086b9738598b342539043b3514351b05140515310) = box23830_7_gram17_run32 :=
  run_from_eq row23830Orientation.signs 32 12 0x649363b864a774a67685867576a48672657286b165b194b061b0b6906490742063b964a774a676a482534253904376527432703265b194b064b061b0b69064903240742086b9738598b342539043b3514351b05140515310 box23830_7_gram17_run0_eq (box23830_7_gram17_run32_eq)

def box23830_7_gram17 : Tree 12 := .close 44 0x649363b864a774a67685867576a48672657286b165b194b061b0b6906490742063b964a774a676a482534253904376527432703265b194b064b061b0b69064903240742086b9738598b342539043b3514351b05140515310
private theorem box23830_7_gram17_checked : box23830_7_gram17.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box23830_7_gram17_run (by decide +kernel)

def box23830_7_gram15 : Tree 12 := .split 15 0x703294b032404253904394b0324086b94253904343514051b69054b1b051 0 5 (195988626297236) box23830_7_gram16 box23830_7_gram17
private theorem box23830_7_gram15_checked : box23830_7_gram15.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box23830_7_gram15_run box23830_7_gram15_left_eq box23830_7_gram15_right_eq box23830_7_gram16_checked box23830_7_gram17_checked

private def box23830_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram14_right.bind (run row23830Orientation.signs 13 0x703294b03240904394b04253904394b04351405184b154b1b051))).map Grid.toRows)
private def box23830_7_gram18_run0 : Option (Grid 12) := box23830_7_gram18_run0Rows.map Grid.ofRows
private theorem box23830_7_gram18_run0_eq : (box23830_7_gram14_right.bind (run row23830Orientation.signs 13 0x703294b03240904394b04253904394b04351405184b154b1b051)) = box23830_7_gram18_run0 := by decide +kernel

private theorem box23830_7_gram18_run : box23830_7_gram14_right.bind (run row23830Orientation.signs 13 0x703294b03240904394b04253904394b04351405184b154b1b051) = box23830_7_gram18_run0 :=
  box23830_7_gram18_run0_eq

private def box23830_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram18_run0 0 0 0 5 (195988626297236) false).map Grid.toRows)
private def box23830_7_gram18_left : Option (Grid 12) := box23830_7_gram18_leftRows.map Grid.ofRows
private theorem box23830_7_gram18_left_eq : splitChild? row23830Orientation.signs box23830_7_gram18_run0 0 0 0 5 (195988626297236) false = box23830_7_gram18_left := by decide +kernel

private def box23830_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram18_run0 0 0 0 5 (195988626297236) true).map Grid.toRows)
private def box23830_7_gram18_right : Option (Grid 12) := box23830_7_gram18_rightRows.map Grid.ofRows
private theorem box23830_7_gram18_right_eq : splitChild? row23830Orientation.signs box23830_7_gram18_run0 0 0 0 5 (195988626297236) true = box23830_7_gram18_right := by decide +kernel

private def box23830_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram18_left.bind (run row23830Orientation.signs 32 0x608770b6b7867685867580b476a486b1654164b0b69064a774a67685867576a4904386726572765286b1654194b064b061b0b6906490742086b974a676a48253425390437652654194b064b061b0b69064903240b72074204253705390434351b251b051405121505310))).map Grid.toRows)
private def box23830_7_gram19_run0 : Option (Grid 12) := box23830_7_gram19_run0Rows.map Grid.ofRows
private theorem box23830_7_gram19_run0_eq : (box23830_7_gram18_left.bind (run row23830Orientation.signs 32 0x608770b6b7867685867580b476a486b1654164b0b69064a774a67685867576a4904386726572765286b1654194b064b061b0b6906490742086b974a676a48253425390437652654194b064b061b0b69064903240b72074204253705390434351b251b051405121505310)) = box23830_7_gram19_run0 := by decide +kernel

private def box23830_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram19_run0.bind (run row23830Orientation.signs 21 0x608770b6b7867685867580b476a486b1654164b0b69064a774a67685867576a4904386726572765286b1))).map Grid.toRows)
private def box23830_7_gram19_run32 : Option (Grid 12) := box23830_7_gram19_run32Rows.map Grid.ofRows
private theorem box23830_7_gram19_run32_eq : (box23830_7_gram19_run0.bind (run row23830Orientation.signs 21 0x608770b6b7867685867580b476a486b1654164b0b69064a774a67685867576a4904386726572765286b1)) = box23830_7_gram19_run32 := by decide +kernel

private theorem box23830_7_gram19_run : box23830_7_gram18_left.bind (run row23830Orientation.signs 53 0x608770b6b7867685867580b476a486b1654164b0b69064a774a67685867576a4904386726572765286b1654194b064b061b0b6906490742086b974a676a48253425390437652654194b064b061b0b69064903240b72074204253705390434351b251b051405121505310) = box23830_7_gram19_run32 :=
  run_from_eq row23830Orientation.signs 32 21 0x608770b6b7867685867580b476a486b1654164b0b69064a774a67685867576a4904386726572765286b1654194b064b061b0b6906490742086b974a676a48253425390437652654194b064b061b0b69064903240b72074204253705390434351b251b051405121505310 box23830_7_gram19_run0_eq (box23830_7_gram19_run32_eq)

def box23830_7_gram19 : Tree 12 := .close 53 0x608770b6b7867685867580b476a486b1654164b0b69064a774a67685867576a4904386726572765286b1654194b064b061b0b6906490742086b974a676a48253425390437652654194b064b061b0b69064903240b72074204253705390434351b251b051405121505310
private theorem box23830_7_gram19_checked : box23830_7_gram19.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box23830_7_gram19_run (by decide +kernel)

private def box23830_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram18_right.bind (run row23830Orientation.signs 32 0x946060b764a774a6b7867685867576a46572b762756286b1b2516541b69074906490b760976064a774a661b576a47094974390438672657297627652654194b064b061b0b6906490742074a676a48253425390437652654194b064b061b0b690649092403240742086b974a676a497834253904376527032654194b064b061b0b690649032407420738598b3425370539043b3514351b051405121505310))).map Grid.toRows)
private def box23830_7_gram20_run0 : Option (Grid 12) := box23830_7_gram20_run0Rows.map Grid.ofRows
private theorem box23830_7_gram20_run0_eq : (box23830_7_gram18_right.bind (run row23830Orientation.signs 32 0x946060b764a774a6b7867685867576a46572b762756286b1b2516541b69074906490b760976064a774a661b576a47094974390438672657297627652654194b064b061b0b6906490742074a676a48253425390437652654194b064b061b0b690649092403240742086b974a676a497834253904376527032654194b064b061b0b690649032407420738598b3425370539043b3514351b051405121505310)) = box23830_7_gram20_run0 := by decide +kernel

private def box23830_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram20_run0.bind (run row23830Orientation.signs 32 0x946060b764a774a6b7867685867576a46572b762756286b1b2516541b69074906490b760976064a774a661b576a47094974390438672657297627652654194b064b061b0b6906490742074a676a48253425390437652654194b064b061b0))).map Grid.toRows)
private def box23830_7_gram20_run32 : Option (Grid 12) := box23830_7_gram20_run32Rows.map Grid.ofRows
private theorem box23830_7_gram20_run32_eq : (box23830_7_gram20_run0.bind (run row23830Orientation.signs 32 0x946060b764a774a6b7867685867576a46572b762756286b1b2516541b69074906490b760976064a774a661b576a47094974390438672657297627652654194b064b061b0b6906490742074a676a48253425390437652654194b064b061b0)) = box23830_7_gram20_run32 := by decide +kernel

private def box23830_7_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram20_run32.bind (run row23830Orientation.signs 15 0x946060b764a774a6b7867685867576a46572b762756286b1b2516541b690))).map Grid.toRows)
private def box23830_7_gram20_run64 : Option (Grid 12) := box23830_7_gram20_run64Rows.map Grid.ofRows
private theorem box23830_7_gram20_run64_eq : (box23830_7_gram20_run32.bind (run row23830Orientation.signs 15 0x946060b764a774a6b7867685867576a46572b762756286b1b2516541b690)) = box23830_7_gram20_run64 := by decide +kernel

private theorem box23830_7_gram20_run : box23830_7_gram18_right.bind (run row23830Orientation.signs 79 0x946060b764a774a6b7867685867576a46572b762756286b1b2516541b69074906490b760976064a774a661b576a47094974390438672657297627652654194b064b061b0b6906490742074a676a48253425390437652654194b064b061b0b690649092403240742086b974a676a497834253904376527032654194b064b061b0b690649032407420738598b3425370539043b3514351b051405121505310) = box23830_7_gram20_run64 :=
  run_from_eq row23830Orientation.signs 32 47 0x946060b764a774a6b7867685867576a46572b762756286b1b2516541b69074906490b760976064a774a661b576a47094974390438672657297627652654194b064b061b0b6906490742074a676a48253425390437652654194b064b061b0b690649092403240742086b974a676a497834253904376527032654194b064b061b0b690649032407420738598b3425370539043b3514351b051405121505310 box23830_7_gram20_run0_eq (run_from_eq row23830Orientation.signs 32 15 0x946060b764a774a6b7867685867576a46572b762756286b1b2516541b69074906490b760976064a774a661b576a47094974390438672657297627652654194b064b061b0b6906490742074a676a48253425390437652654194b064b061b0 box23830_7_gram20_run32_eq (box23830_7_gram20_run64_eq))

def box23830_7_gram20 : Tree 12 := .close 79 0x946060b764a774a6b7867685867576a46572b762756286b1b2516541b69074906490b760976064a774a661b576a47094974390438672657297627652654194b064b061b0b6906490742074a676a48253425390437652654194b064b061b0b690649092403240742086b974a676a497834253904376527032654194b064b061b0b690649032407420738598b3425370539043b3514351b051405121505310
private theorem box23830_7_gram20_checked : box23830_7_gram20.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box23830_7_gram20_run (by decide +kernel)

def box23830_7_gram18 : Tree 12 := .split 13 0x703294b03240904394b04253904394b04351405184b154b1b051 0 5 (195988626297236) box23830_7_gram19 box23830_7_gram20
private theorem box23830_7_gram18_checked : box23830_7_gram18.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box23830_7_gram18_run box23830_7_gram18_left_eq box23830_7_gram18_right_eq box23830_7_gram19_checked box23830_7_gram20_checked

def box23830_7_gram14 : Tree 12 := .split 2 0x73855310 1 11 (78672653416310) box23830_7_gram15 box23830_7_gram18
private theorem box23830_7_gram14_checked : box23830_7_gram14.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box23830_7_gram14_run box23830_7_gram14_left_eq box23830_7_gram14_right_eq box23830_7_gram15_checked box23830_7_gram18_checked

def box23830_7_gram6 : Tree 12 := .split 2 0x845154b1 0 5 (185233882200497) box23830_7_gram7 box23830_7_gram14
theorem box23830_7_gram6_checked : box23830_7_gram6.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box23830_7_gram6_run box23830_7_gram6_left_eq box23830_7_gram6_right_eq box23830_7_gram7_checked box23830_7_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
