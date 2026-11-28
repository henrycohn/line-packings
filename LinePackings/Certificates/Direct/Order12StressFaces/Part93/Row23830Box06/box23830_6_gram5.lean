module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box06.Bounds

/-! # Gram checks for row 23830 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23830_6_gram5_run : box23830_6_gram1_right.bind (run row23830Orientation.signs 0 0x0) = box23830_6_gram1_right :=
  run_from_zero row23830Orientation.signs 0 box23830_6_gram1_right

private def box23830_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram1_right 0 0 0 5 (163333357039776) false).map Grid.toRows)
private def box23830_6_gram5_left : Option (Grid 12) := box23830_6_gram5_leftRows.map Grid.ofRows
private theorem box23830_6_gram5_left_eq : splitChild? row23830Orientation.signs box23830_6_gram1_right 0 0 0 5 (163333357039776) false = box23830_6_gram5_left := by decide +kernel

private def box23830_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram1_right 0 0 0 5 (163333357039776) true).map Grid.toRows)
private def box23830_6_gram5_right : Option (Grid 12) := box23830_6_gram5_rightRows.map Grid.ofRows
private theorem box23830_6_gram5_right_eq : splitChild? row23830Orientation.signs box23830_6_gram1_right 0 0 0 5 (163333357039776) true = box23830_6_gram5_right := by decide +kernel

private def box23830_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram5_left.bind (run row23830Orientation.signs 20 0x32512130532032102153532121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23830_6_gram6_run0 : Option (Grid 12) := box23830_6_gram6_run0Rows.map Grid.ofRows
private theorem box23830_6_gram6_run0_eq : (box23830_6_gram5_left.bind (run row23830Orientation.signs 20 0x32512130532032102153532121502130532032105021215021303210502121502130321050212150)) = box23830_6_gram6_run0 := by decide +kernel

private theorem box23830_6_gram6_run : box23830_6_gram5_left.bind (run row23830Orientation.signs 20 0x32512130532032102153532121502130532032105021215021303210502121502130321050212150) = box23830_6_gram6_run0 :=
  box23830_6_gram6_run0_eq

def box23830_6_gram6 : Tree 12 := .close 20 0x32512130532032102153532121502130532032105021215021303210502121502130321050212150
private theorem box23830_6_gram6_checked : box23830_6_gram6.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box23830_6_gram6_run (by decide +kernel)

private theorem box23830_6_gram7_run : box23830_6_gram5_right.bind (run row23830Orientation.signs 0 0x0) = box23830_6_gram5_right :=
  run_from_zero row23830Orientation.signs 0 box23830_6_gram5_right

private def box23830_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram5_right 0 0 1 11 (89815473589112) false).map Grid.toRows)
private def box23830_6_gram7_left : Option (Grid 12) := box23830_6_gram7_leftRows.map Grid.ofRows
private theorem box23830_6_gram7_left_eq : splitChild? row23830Orientation.signs box23830_6_gram5_right 0 0 1 11 (89815473589112) false = box23830_6_gram7_left := by decide +kernel

private def box23830_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram5_right 0 0 1 11 (89815473589112) true).map Grid.toRows)
private def box23830_6_gram7_right : Option (Grid 12) := box23830_6_gram7_rightRows.map Grid.ofRows
private theorem box23830_6_gram7_right_eq : splitChild? row23830Orientation.signs box23830_6_gram5_right 0 0 1 11 (89815473589112) true = box23830_6_gram7_right := by decide +kernel

private theorem box23830_6_gram8_run : box23830_6_gram7_left.bind (run row23830Orientation.signs 0 0x0) = box23830_6_gram7_left :=
  run_from_zero row23830Orientation.signs 0 box23830_6_gram7_left

private def box23830_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram7_left 0 0 0 5 (184853645763409) false).map Grid.toRows)
private def box23830_6_gram8_left : Option (Grid 12) := box23830_6_gram8_leftRows.map Grid.ofRows
private theorem box23830_6_gram8_left_eq : splitChild? row23830Orientation.signs box23830_6_gram7_left 0 0 0 5 (184853645763409) false = box23830_6_gram8_left := by decide +kernel

private def box23830_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram7_left 0 0 0 5 (184853645763409) true).map Grid.toRows)
private def box23830_6_gram8_right : Option (Grid 12) := box23830_6_gram8_rightRows.map Grid.ofRows
private theorem box23830_6_gram8_right_eq : splitChild? row23830Orientation.signs box23830_6_gram7_left 0 0 0 5 (184853645763409) true = box23830_6_gram8_right := by decide +kernel

private def box23830_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram8_left.bind (run row23830Orientation.signs 2 0x21505310))).map Grid.toRows)
private def box23830_6_gram9_run0 : Option (Grid 12) := box23830_6_gram9_run0Rows.map Grid.ofRows
private theorem box23830_6_gram9_run0_eq : (box23830_6_gram8_left.bind (run row23830Orientation.signs 2 0x21505310)) = box23830_6_gram9_run0 := by decide +kernel

private theorem box23830_6_gram9_run : box23830_6_gram8_left.bind (run row23830Orientation.signs 2 0x21505310) = box23830_6_gram9_run0 :=
  box23830_6_gram9_run0_eq

private def box23830_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram9_run0 0 0 1 11 (78190246005256) false).map Grid.toRows)
private def box23830_6_gram9_left : Option (Grid 12) := box23830_6_gram9_leftRows.map Grid.ofRows
private theorem box23830_6_gram9_left_eq : splitChild? row23830Orientation.signs box23830_6_gram9_run0 0 0 1 11 (78190246005256) false = box23830_6_gram9_left := by decide +kernel

private def box23830_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram9_run0 0 0 1 11 (78190246005256) true).map Grid.toRows)
private def box23830_6_gram9_right : Option (Grid 12) := box23830_6_gram9_rightRows.map Grid.ofRows
private theorem box23830_6_gram9_right_eq : splitChild? row23830Orientation.signs box23830_6_gram9_run0 0 0 1 11 (78190246005256) true = box23830_6_gram9_right := by decide +kernel

private def box23830_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram9_left.bind (run row23830Orientation.signs 15 0x7385753294b064b03240431086b97385425340514321b690425354b1b051))).map Grid.toRows)
private def box23830_6_gram10_run0 : Option (Grid 12) := box23830_6_gram10_run0Rows.map Grid.ofRows
private theorem box23830_6_gram10_run0_eq : (box23830_6_gram9_left.bind (run row23830Orientation.signs 15 0x7385753294b064b03240431086b97385425340514321b690425354b1b051)) = box23830_6_gram10_run0 := by decide +kernel

private theorem box23830_6_gram10_run : box23830_6_gram9_left.bind (run row23830Orientation.signs 15 0x7385753294b064b03240431086b97385425340514321b690425354b1b051) = box23830_6_gram10_run0 :=
  box23830_6_gram10_run0_eq

private def box23830_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram10_run0 0 0 0 5 (174093501401592) false).map Grid.toRows)
private def box23830_6_gram10_left : Option (Grid 12) := box23830_6_gram10_leftRows.map Grid.ofRows
private theorem box23830_6_gram10_left_eq : splitChild? row23830Orientation.signs box23830_6_gram10_run0 0 0 0 5 (174093501401592) false = box23830_6_gram10_left := by decide +kernel

private def box23830_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram10_run0 0 0 0 5 (174093501401592) true).map Grid.toRows)
private def box23830_6_gram10_right : Option (Grid 12) := box23830_6_gram10_rightRows.map Grid.ofRows
private theorem box23830_6_gram10_right_eq : splitChild? row23830Orientation.signs box23830_6_gram10_run0 0 0 0 5 (174093501401592) true = box23830_6_gram10_right := by decide +kernel

private def box23830_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram10_left.bind (run row23830Orientation.signs 30 0x64a774a67685867576a465b28672753286b176b1b781b25164b061b0b69021307420712032107385825342537153705390434351b051405121505310))).map Grid.toRows)
private def box23830_6_gram11_run0 : Option (Grid 12) := box23830_6_gram11_run0Rows.map Grid.ofRows
private theorem box23830_6_gram11_run0_eq : (box23830_6_gram10_left.bind (run row23830Orientation.signs 30 0x64a774a67685867576a465b28672753286b176b1b781b25164b061b0b69021307420712032107385825342537153705390434351b051405121505310)) = box23830_6_gram11_run0 := by decide +kernel

private theorem box23830_6_gram11_run : box23830_6_gram10_left.bind (run row23830Orientation.signs 30 0x64a774a67685867576a465b28672753286b176b1b781b25164b061b0b69021307420712032107385825342537153705390434351b051405121505310) = box23830_6_gram11_run0 :=
  box23830_6_gram11_run0_eq

def box23830_6_gram11 : Tree 12 := .close 30 0x64a774a67685867576a465b28672753286b176b1b781b25164b061b0b69021307420712032107385825342537153705390434351b051405121505310
private theorem box23830_6_gram11_checked : box23830_6_gram11.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box23830_6_gram11_run (by decide +kernel)

private def box23830_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram10_right.bind (run row23830Orientation.signs 27 0x64a774a67685867576a486727652753286b165b164b061b0b69032407420738576a47453825342537053904375324351b05140515310))).map Grid.toRows)
private def box23830_6_gram12_run0 : Option (Grid 12) := box23830_6_gram12_run0Rows.map Grid.ofRows
private theorem box23830_6_gram12_run0_eq : (box23830_6_gram10_right.bind (run row23830Orientation.signs 27 0x64a774a67685867576a486727652753286b165b164b061b0b69032407420738576a47453825342537053904375324351b05140515310)) = box23830_6_gram12_run0 := by decide +kernel

private theorem box23830_6_gram12_run : box23830_6_gram10_right.bind (run row23830Orientation.signs 27 0x64a774a67685867576a486727652753286b165b164b061b0b69032407420738576a47453825342537053904375324351b05140515310) = box23830_6_gram12_run0 :=
  box23830_6_gram12_run0_eq

def box23830_6_gram12 : Tree 12 := .close 27 0x64a774a67685867576a486727652753286b165b164b061b0b69032407420738576a47453825342537053904375324351b05140515310
private theorem box23830_6_gram12_checked : box23830_6_gram12.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box23830_6_gram12_run (by decide +kernel)

def box23830_6_gram10 : Tree 12 := .split 15 0x7385753294b064b03240431086b97385425340514321b690425354b1b051 0 5 (174093501401592) box23830_6_gram11 box23830_6_gram12
private theorem box23830_6_gram10_checked : box23830_6_gram10.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box23830_6_gram10_run box23830_6_gram10_left_eq box23830_6_gram10_right_eq box23830_6_gram11_checked box23830_6_gram12_checked

private def box23830_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram9_right.bind (run row23830Orientation.signs 12 0x7385753294b086b9738575324051b690738554b1b0513210))).map Grid.toRows)
private def box23830_6_gram13_run0 : Option (Grid 12) := box23830_6_gram13_run0Rows.map Grid.ofRows
private theorem box23830_6_gram13_run0_eq : (box23830_6_gram9_right.bind (run row23830Orientation.signs 12 0x7385753294b086b9738575324051b690738554b1b0513210)) = box23830_6_gram13_run0 := by decide +kernel

private theorem box23830_6_gram13_run : box23830_6_gram9_right.bind (run row23830Orientation.signs 12 0x7385753294b086b9738575324051b690738554b1b0513210) = box23830_6_gram13_run0 :=
  box23830_6_gram13_run0_eq

private def box23830_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram13_run0 0 0 0 5 (174093501401592) false).map Grid.toRows)
private def box23830_6_gram13_left : Option (Grid 12) := box23830_6_gram13_leftRows.map Grid.ofRows
private theorem box23830_6_gram13_left_eq : splitChild? row23830Orientation.signs box23830_6_gram13_run0 0 0 0 5 (174093501401592) false = box23830_6_gram13_left := by decide +kernel

private def box23830_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram13_run0 0 0 0 5 (174093501401592) true).map Grid.toRows)
private def box23830_6_gram13_right : Option (Grid 12) := box23830_6_gram13_rightRows.map Grid.ofRows
private theorem box23830_6_gram13_right_eq : splitChild? row23830Orientation.signs box23830_6_gram13_run0 0 0 0 5 (174093501401592) true = box23830_6_gram13_right := by decide +kernel

private def box23830_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram13_left.bind (run row23830Orientation.signs 32 0x74a67685867576a465b26572753286b1b25121307420321064a774a6738576a4425386728642753276b185b184b1b781425164b061b0b690843021307420712032107385825342538153715380537053b76275324351b251b0514051325021505310))).map Grid.toRows)
private def box23830_6_gram14_run0 : Option (Grid 12) := box23830_6_gram14_run0Rows.map Grid.ofRows
private theorem box23830_6_gram14_run0_eq : (box23830_6_gram13_left.bind (run row23830Orientation.signs 32 0x74a67685867576a465b26572753286b1b25121307420321064a774a6738576a4425386728642753276b185b184b1b781425164b061b0b690843021307420712032107385825342538153715380537053b76275324351b251b0514051325021505310)) = box23830_6_gram14_run0 := by decide +kernel

private def box23830_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram14_run0.bind (run row23830Orientation.signs 17 0x74a67685867576a465b26572753286b1b25121307420321064a774a6738576a44253))).map Grid.toRows)
private def box23830_6_gram14_run32 : Option (Grid 12) := box23830_6_gram14_run32Rows.map Grid.ofRows
private theorem box23830_6_gram14_run32_eq : (box23830_6_gram14_run0.bind (run row23830Orientation.signs 17 0x74a67685867576a465b26572753286b1b25121307420321064a774a6738576a44253)) = box23830_6_gram14_run32 := by decide +kernel

private theorem box23830_6_gram14_run : box23830_6_gram13_left.bind (run row23830Orientation.signs 49 0x74a67685867576a465b26572753286b1b25121307420321064a774a6738576a4425386728642753276b185b184b1b781425164b061b0b690843021307420712032107385825342538153715380537053b76275324351b251b0514051325021505310) = box23830_6_gram14_run32 :=
  run_from_eq row23830Orientation.signs 32 17 0x74a67685867576a465b26572753286b1b25121307420321064a774a6738576a4425386728642753276b185b184b1b781425164b061b0b690843021307420712032107385825342538153715380537053b76275324351b251b0514051325021505310 box23830_6_gram14_run0_eq (box23830_6_gram14_run32_eq)

def box23830_6_gram14 : Tree 12 := .close 49 0x74a67685867576a465b26572753286b1b25121307420321064a774a6738576a4425386728642753276b185b184b1b781425164b061b0b690843021307420712032107385825342538153715380537053b76275324351b251b0514051325021505310
private theorem box23830_6_gram14_checked : box23830_6_gram14.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box23830_6_gram14_run (by decide +kernel)

private def box23830_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram13_right.bind (run row23830Orientation.signs 32 0x85767685867576a48672657286b1654164b061b0b69064a774a676a48253904376527532654194b064b061b0b69074203210738542537053904375324351b0514051325021505310))).map Grid.toRows)
private def box23830_6_gram15_run0 : Option (Grid 12) := box23830_6_gram15_run0Rows.map Grid.ofRows
private theorem box23830_6_gram15_run0_eq : (box23830_6_gram13_right.bind (run row23830Orientation.signs 32 0x85767685867576a48672657286b1654164b061b0b69064a774a676a48253904376527532654194b064b061b0b69074203210738542537053904375324351b0514051325021505310)) = box23830_6_gram15_run0 := by decide +kernel

private def box23830_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram15_run0.bind (run row23830Orientation.signs 4 0x85767685867576a4))).map Grid.toRows)
private def box23830_6_gram15_run32 : Option (Grid 12) := box23830_6_gram15_run32Rows.map Grid.ofRows
private theorem box23830_6_gram15_run32_eq : (box23830_6_gram15_run0.bind (run row23830Orientation.signs 4 0x85767685867576a4)) = box23830_6_gram15_run32 := by decide +kernel

private theorem box23830_6_gram15_run : box23830_6_gram13_right.bind (run row23830Orientation.signs 36 0x85767685867576a48672657286b1654164b061b0b69064a774a676a48253904376527532654194b064b061b0b69074203210738542537053904375324351b0514051325021505310) = box23830_6_gram15_run32 :=
  run_from_eq row23830Orientation.signs 32 4 0x85767685867576a48672657286b1654164b061b0b69064a774a676a48253904376527532654194b064b061b0b69074203210738542537053904375324351b0514051325021505310 box23830_6_gram15_run0_eq (box23830_6_gram15_run32_eq)

def box23830_6_gram15 : Tree 12 := .close 36 0x85767685867576a48672657286b1654164b061b0b69064a774a676a48253904376527532654194b064b061b0b69074203210738542537053904375324351b0514051325021505310
private theorem box23830_6_gram15_checked : box23830_6_gram15.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box23830_6_gram15_run (by decide +kernel)

def box23830_6_gram13 : Tree 12 := .split 12 0x7385753294b086b9738575324051b690738554b1b0513210 0 5 (174093501401592) box23830_6_gram14 box23830_6_gram15
private theorem box23830_6_gram13_checked : box23830_6_gram13.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box23830_6_gram13_run box23830_6_gram13_left_eq box23830_6_gram13_right_eq box23830_6_gram14_checked box23830_6_gram15_checked

def box23830_6_gram9 : Tree 12 := .split 2 0x21505310 1 11 (78190246005256) box23830_6_gram10 box23830_6_gram13
private theorem box23830_6_gram9_checked : box23830_6_gram9.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box23830_6_gram9_run box23830_6_gram9_left_eq box23830_6_gram9_right_eq box23830_6_gram10_checked box23830_6_gram13_checked

private def box23830_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram8_right.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23830_6_gram16_run0 : Option (Grid 12) := box23830_6_gram16_run0Rows.map Grid.ofRows
private theorem box23830_6_gram16_run0_eq : (box23830_6_gram8_right.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_6_gram16_run0 := by decide +kernel

private theorem box23830_6_gram16_run : box23830_6_gram8_right.bind (run row23830Orientation.signs 2 0x73855310) = box23830_6_gram16_run0 :=
  box23830_6_gram16_run0_eq

private def box23830_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram16_run0 0 0 1 11 (78190246005256) false).map Grid.toRows)
private def box23830_6_gram16_left : Option (Grid 12) := box23830_6_gram16_leftRows.map Grid.ofRows
private theorem box23830_6_gram16_left_eq : splitChild? row23830Orientation.signs box23830_6_gram16_run0 0 0 1 11 (78190246005256) false = box23830_6_gram16_left := by decide +kernel

private def box23830_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram16_run0 0 0 1 11 (78190246005256) true).map Grid.toRows)
private def box23830_6_gram16_right : Option (Grid 12) := box23830_6_gram16_rightRows.map Grid.ofRows
private theorem box23830_6_gram16_right_eq : splitChild? row23830Orientation.signs box23830_6_gram16_run0 0 0 1 11 (78190246005256) true = box23830_6_gram16_right := by decide +kernel

private def box23830_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram16_left.bind (run row23830Orientation.signs 18 0x32407032649086b94253904394b0b69032404253904394b090434351405194b054b1b051))).map Grid.toRows)
private def box23830_6_gram17_run0 : Option (Grid 12) := box23830_6_gram17_run0Rows.map Grid.ofRows
private theorem box23830_6_gram17_run0_eq : (box23830_6_gram16_left.bind (run row23830Orientation.signs 18 0x32407032649086b94253904394b0b69032404253904394b090434351405194b054b1b051)) = box23830_6_gram17_run0 := by decide +kernel

private theorem box23830_6_gram17_run : box23830_6_gram16_left.bind (run row23830Orientation.signs 18 0x32407032649086b94253904394b0b69032404253904394b090434351405194b054b1b051) = box23830_6_gram17_run0 :=
  box23830_6_gram17_run0_eq

private def box23830_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram17_run0 0 0 0 5 (195613790125226) false).map Grid.toRows)
private def box23830_6_gram17_left : Option (Grid 12) := box23830_6_gram17_leftRows.map Grid.ofRows
private theorem box23830_6_gram17_left_eq : splitChild? row23830Orientation.signs box23830_6_gram17_run0 0 0 0 5 (195613790125226) false = box23830_6_gram17_left := by decide +kernel

private def box23830_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram17_run0 0 0 0 5 (195613790125226) true).map Grid.toRows)
private def box23830_6_gram17_right : Option (Grid 12) := box23830_6_gram17_rightRows.map Grid.ofRows
private theorem box23830_6_gram17_right_eq : splitChild? row23830Orientation.signs box23830_6_gram17_run0 0 0 0 5 (195613790125226) true = box23830_6_gram17_right := by decide +kernel

private def box23830_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram17_left.bind (run row23830Orientation.signs 32 0x73a4a394a374a964a37294b064b0b690742064a774a6a2767685738576a44253904386727642703286b165b194b064b061b0b69064903240742076a4825342537053904374324351b05140515310))).map Grid.toRows)
private def box23830_6_gram18_run0 : Option (Grid 12) := box23830_6_gram18_run0Rows.map Grid.ofRows
private theorem box23830_6_gram18_run0_eq : (box23830_6_gram17_left.bind (run row23830Orientation.signs 32 0x73a4a394a374a964a37294b064b0b690742064a774a6a2767685738576a44253904386727642703286b165b194b064b061b0b69064903240742076a4825342537053904374324351b05140515310)) = box23830_6_gram18_run0 := by decide +kernel

private def box23830_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram18_run0.bind (run row23830Orientation.signs 7 0x73a4a394a374a964a37294b064b0))).map Grid.toRows)
private def box23830_6_gram18_run32 : Option (Grid 12) := box23830_6_gram18_run32Rows.map Grid.ofRows
private theorem box23830_6_gram18_run32_eq : (box23830_6_gram18_run0.bind (run row23830Orientation.signs 7 0x73a4a394a374a964a37294b064b0)) = box23830_6_gram18_run32 := by decide +kernel

private theorem box23830_6_gram18_run : box23830_6_gram17_left.bind (run row23830Orientation.signs 39 0x73a4a394a374a964a37294b064b0b690742064a774a6a2767685738576a44253904386727642703286b165b194b064b061b0b69064903240742076a4825342537053904374324351b05140515310) = box23830_6_gram18_run32 :=
  run_from_eq row23830Orientation.signs 32 7 0x73a4a394a374a964a37294b064b0b690742064a774a6a2767685738576a44253904386727642703286b165b194b064b061b0b69064903240742076a4825342537053904374324351b05140515310 box23830_6_gram18_run0_eq (box23830_6_gram18_run32_eq)

def box23830_6_gram18 : Tree 12 := .close 39 0x73a4a394a374a964a37294b064b0b690742064a774a6a2767685738576a44253904386727642703286b165b194b064b061b0b69064903240742076a4825342537053904374324351b05140515310
private theorem box23830_6_gram18_checked : box23830_6_gram18.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box23830_6_gram18_run (by decide +kernel)

private def box23830_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram17_right.bind (run row23830Orientation.signs 32 0x90767685867597a476a47094a964974390438672976264a774a676a47652743286b165b194b064b061b0b6906490924032408253425390434351b05140515310))).map Grid.toRows)
private def box23830_6_gram19_run0 : Option (Grid 12) := box23830_6_gram19_run0Rows.map Grid.ofRows
private theorem box23830_6_gram19_run0_eq : (box23830_6_gram17_right.bind (run row23830Orientation.signs 32 0x90767685867597a476a47094a964974390438672976264a774a676a47652743286b165b194b064b061b0b6906490924032408253425390434351b05140515310)) = box23830_6_gram19_run0 := by decide +kernel

private theorem box23830_6_gram19_run : box23830_6_gram17_right.bind (run row23830Orientation.signs 32 0x90767685867597a476a47094a964974390438672976264a774a676a47652743286b165b194b064b061b0b6906490924032408253425390434351b05140515310) = box23830_6_gram19_run0 :=
  box23830_6_gram19_run0_eq

def box23830_6_gram19 : Tree 12 := .close 32 0x90767685867597a476a47094a964974390438672976264a774a676a47652743286b165b194b064b061b0b6906490924032408253425390434351b05140515310
private theorem box23830_6_gram19_checked : box23830_6_gram19.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box23830_6_gram19_run (by decide +kernel)

def box23830_6_gram17 : Tree 12 := .split 18 0x32407032649086b94253904394b0b69032404253904394b090434351405194b054b1b051 0 5 (195613790125226) box23830_6_gram18 box23830_6_gram19
private theorem box23830_6_gram17_checked : box23830_6_gram17.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box23830_6_gram17_run box23830_6_gram17_left_eq box23830_6_gram17_right_eq box23830_6_gram18_checked box23830_6_gram19_checked

private def box23830_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram16_right.bind (run row23830Orientation.signs 11 0x703294b0b6903240425390434351405194b054b1b051))).map Grid.toRows)
private def box23830_6_gram20_run0 : Option (Grid 12) := box23830_6_gram20_run0Rows.map Grid.ofRows
private theorem box23830_6_gram20_run0_eq : (box23830_6_gram16_right.bind (run row23830Orientation.signs 11 0x703294b0b6903240425390434351405194b054b1b051)) = box23830_6_gram20_run0 := by decide +kernel

private theorem box23830_6_gram20_run : box23830_6_gram16_right.bind (run row23830Orientation.signs 11 0x703294b0b6903240425390434351405194b054b1b051) = box23830_6_gram20_run0 :=
  box23830_6_gram20_run0_eq

private def box23830_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram20_run0 0 0 0 5 (195613790125226) false).map Grid.toRows)
private def box23830_6_gram20_left : Option (Grid 12) := box23830_6_gram20_leftRows.map Grid.ofRows
private theorem box23830_6_gram20_left_eq : splitChild? row23830Orientation.signs box23830_6_gram20_run0 0 0 0 5 (195613790125226) false = box23830_6_gram20_left := by decide +kernel

private def box23830_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram20_run0 0 0 0 5 (195613790125226) true).map Grid.toRows)
private def box23830_6_gram20_right : Option (Grid 12) := box23830_6_gram20_rightRows.map Grid.ofRows
private theorem box23830_6_gram20_right_eq : splitChild? row23830Orientation.signs box23830_6_gram20_run0 0 0 0 5 (195613790125226) true = box23830_6_gram20_right := by decide +kernel

private def box23830_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram20_left.bind (run row23830Orientation.signs 32 0x64a774a67685867576a48672657286b1654164b0b6906490742086b974a676a48253425390437652654194b064b061b0b690742032104253705390434351b051405121505310))).map Grid.toRows)
private def box23830_6_gram21_run0 : Option (Grid 12) := box23830_6_gram21_run0Rows.map Grid.ofRows
private theorem box23830_6_gram21_run0_eq : (box23830_6_gram20_left.bind (run row23830Orientation.signs 32 0x64a774a67685867576a48672657286b1654164b0b6906490742086b974a676a48253425390437652654194b064b061b0b690742032104253705390434351b051405121505310)) = box23830_6_gram21_run0 := by decide +kernel

private def box23830_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram21_run0.bind (run row23830Orientation.signs 3 0x64a774a67685))).map Grid.toRows)
private def box23830_6_gram21_run32 : Option (Grid 12) := box23830_6_gram21_run32Rows.map Grid.ofRows
private theorem box23830_6_gram21_run32_eq : (box23830_6_gram21_run0.bind (run row23830Orientation.signs 3 0x64a774a67685)) = box23830_6_gram21_run32 := by decide +kernel

private theorem box23830_6_gram21_run : box23830_6_gram20_left.bind (run row23830Orientation.signs 35 0x64a774a67685867576a48672657286b1654164b0b6906490742086b974a676a48253425390437652654194b064b061b0b690742032104253705390434351b051405121505310) = box23830_6_gram21_run32 :=
  run_from_eq row23830Orientation.signs 32 3 0x64a774a67685867576a48672657286b1654164b0b6906490742086b974a676a48253425390437652654194b064b061b0b690742032104253705390434351b051405121505310 box23830_6_gram21_run0_eq (box23830_6_gram21_run32_eq)

def box23830_6_gram21 : Tree 12 := .close 35 0x64a774a67685867576a48672657286b1654164b0b6906490742086b974a676a48253425390437652654194b064b061b0b690742032104253705390434351b051405121505310
private theorem box23830_6_gram21_checked : box23830_6_gram21.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box23830_6_gram21_run (by decide +kernel)

private def box23830_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram20_right.bind (run row23830Orientation.signs 32 0xa974a96497646493974394b074909760634073b863b864a774a676858675b76576a470949743904386726572976286b1654194b064b061b0b6906490742074a676a4978382534253904376527032654194b064b061b0b690649092403240742086b9738598b3425370539043b3514351b05140515310))).map Grid.toRows)
private def box23830_6_gram22_run0 : Option (Grid 12) := box23830_6_gram22_run0Rows.map Grid.ofRows
private theorem box23830_6_gram22_run0_eq : (box23830_6_gram20_right.bind (run row23830Orientation.signs 32 0xa974a96497646493974394b074909760634073b863b864a774a676858675b76576a470949743904386726572976286b1654194b064b061b0b6906490742074a676a4978382534253904376527032654194b064b061b0b690649092403240742086b9738598b3425370539043b3514351b05140515310)) = box23830_6_gram22_run0 := by decide +kernel

private def box23830_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram22_run0.bind (run row23830Orientation.signs 27 0xa974a96497646493974394b074909760634073b863b864a774a676858675b76576a470949743904386726572976286b1654194b064b0))).map Grid.toRows)
private def box23830_6_gram22_run32 : Option (Grid 12) := box23830_6_gram22_run32Rows.map Grid.ofRows
private theorem box23830_6_gram22_run32_eq : (box23830_6_gram22_run0.bind (run row23830Orientation.signs 27 0xa974a96497646493974394b074909760634073b863b864a774a676858675b76576a470949743904386726572976286b1654194b064b0)) = box23830_6_gram22_run32 := by decide +kernel

private theorem box23830_6_gram22_run : box23830_6_gram20_right.bind (run row23830Orientation.signs 59 0xa974a96497646493974394b074909760634073b863b864a774a676858675b76576a470949743904386726572976286b1654194b064b061b0b6906490742074a676a4978382534253904376527032654194b064b061b0b690649092403240742086b9738598b3425370539043b3514351b05140515310) = box23830_6_gram22_run32 :=
  run_from_eq row23830Orientation.signs 32 27 0xa974a96497646493974394b074909760634073b863b864a774a676858675b76576a470949743904386726572976286b1654194b064b061b0b6906490742074a676a4978382534253904376527032654194b064b061b0b690649092403240742086b9738598b3425370539043b3514351b05140515310 box23830_6_gram22_run0_eq (box23830_6_gram22_run32_eq)

def box23830_6_gram22 : Tree 12 := .close 59 0xa974a96497646493974394b074909760634073b863b864a774a676858675b76576a470949743904386726572976286b1654194b064b061b0b6906490742074a676a4978382534253904376527032654194b064b061b0b690649092403240742086b9738598b3425370539043b3514351b05140515310
private theorem box23830_6_gram22_checked : box23830_6_gram22.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box23830_6_gram22_run (by decide +kernel)

def box23830_6_gram20 : Tree 12 := .split 11 0x703294b0b6903240425390434351405194b054b1b051 0 5 (195613790125226) box23830_6_gram21 box23830_6_gram22
private theorem box23830_6_gram20_checked : box23830_6_gram20.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box23830_6_gram20_run box23830_6_gram20_left_eq box23830_6_gram20_right_eq box23830_6_gram21_checked box23830_6_gram22_checked

def box23830_6_gram16 : Tree 12 := .split 2 0x73855310 1 11 (78190246005256) box23830_6_gram17 box23830_6_gram20
private theorem box23830_6_gram16_checked : box23830_6_gram16.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box23830_6_gram16_run box23830_6_gram16_left_eq box23830_6_gram16_right_eq box23830_6_gram17_checked box23830_6_gram20_checked

def box23830_6_gram8 : Tree 12 := .split 0 0x0 0 5 (184853645763409) box23830_6_gram9 box23830_6_gram16
private theorem box23830_6_gram8_checked : box23830_6_gram8.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box23830_6_gram8_run box23830_6_gram8_left_eq box23830_6_gram8_right_eq box23830_6_gram9_checked box23830_6_gram16_checked

private theorem box23830_6_gram23_run : box23830_6_gram7_right.bind (run row23830Orientation.signs 0 0x0) = box23830_6_gram7_right :=
  run_from_zero row23830Orientation.signs 0 box23830_6_gram7_right

private def box23830_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram7_right 0 0 0 5 (184853645763409) false).map Grid.toRows)
private def box23830_6_gram23_left : Option (Grid 12) := box23830_6_gram23_leftRows.map Grid.ofRows
private theorem box23830_6_gram23_left_eq : splitChild? row23830Orientation.signs box23830_6_gram7_right 0 0 0 5 (184853645763409) false = box23830_6_gram23_left := by decide +kernel

private def box23830_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram7_right 0 0 0 5 (184853645763409) true).map Grid.toRows)
private def box23830_6_gram23_right : Option (Grid 12) := box23830_6_gram23_rightRows.map Grid.ofRows
private theorem box23830_6_gram23_right_eq : splitChild? row23830Orientation.signs box23830_6_gram7_right 0 0 0 5 (184853645763409) true = box23830_6_gram23_right := by decide +kernel

private def box23830_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram23_left.bind (run row23830Orientation.signs 5 0x21303210703221505310))).map Grid.toRows)
private def box23830_6_gram24_run0 : Option (Grid 12) := box23830_6_gram24_run0Rows.map Grid.ofRows
private theorem box23830_6_gram24_run0_eq : (box23830_6_gram23_left.bind (run row23830Orientation.signs 5 0x21303210703221505310)) = box23830_6_gram24_run0 := by decide +kernel

private theorem box23830_6_gram24_run : box23830_6_gram23_left.bind (run row23830Orientation.signs 5 0x21303210703221505310) = box23830_6_gram24_run0 :=
  box23830_6_gram24_run0_eq

private def box23830_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram24_run0 0 0 1 11 (101440701172968) false).map Grid.toRows)
private def box23830_6_gram24_left : Option (Grid 12) := box23830_6_gram24_leftRows.map Grid.ofRows
private theorem box23830_6_gram24_left_eq : splitChild? row23830Orientation.signs box23830_6_gram24_run0 0 0 1 11 (101440701172968) false = box23830_6_gram24_left := by decide +kernel

private def box23830_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram24_run0 0 0 1 11 (101440701172968) true).map Grid.toRows)
private def box23830_6_gram24_right : Option (Grid 12) := box23830_6_gram24_rightRows.map Grid.ofRows
private theorem box23830_6_gram24_right_eq : splitChild? row23830Orientation.signs box23830_6_gram24_run0 0 0 1 11 (101440701172968) true = box23830_6_gram24_right := by decide +kernel

private def box23830_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram24_left.bind (run row23830Orientation.signs 22 0x738576a475327420738542537053753264b0431086b97385753243514051b690738554b1b051213071203210))).map Grid.toRows)
private def box23830_6_gram25_run0 : Option (Grid 12) := box23830_6_gram25_run0Rows.map Grid.ofRows
private theorem box23830_6_gram25_run0_eq : (box23830_6_gram24_left.bind (run row23830Orientation.signs 22 0x738576a475327420738542537053753264b0431086b97385753243514051b690738554b1b051213071203210)) = box23830_6_gram25_run0 := by decide +kernel

private theorem box23830_6_gram25_run : box23830_6_gram24_left.bind (run row23830Orientation.signs 22 0x738576a475327420738542537053753264b0431086b97385753243514051b690738554b1b051213071203210) = box23830_6_gram25_run0 :=
  box23830_6_gram25_run0_eq

private def box23830_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram25_run0 0 0 0 5 (174093501401592) false).map Grid.toRows)
private def box23830_6_gram25_left : Option (Grid 12) := box23830_6_gram25_leftRows.map Grid.ofRows
private theorem box23830_6_gram25_left_eq : splitChild? row23830Orientation.signs box23830_6_gram25_run0 0 0 0 5 (174093501401592) false = box23830_6_gram25_left := by decide +kernel

private def box23830_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram25_run0 0 0 0 5 (174093501401592) true).map Grid.toRows)
private def box23830_6_gram25_right : Option (Grid 12) := box23830_6_gram25_rightRows.map Grid.ofRows
private theorem box23830_6_gram25_right_eq : splitChild? row23830Orientation.signs box23830_6_gram25_run0 0 0 0 5 (174093501401592) true = box23830_6_gram25_right := by decide +kernel

private def box23830_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram25_left.bind (run row23830Orientation.signs 32 0x64a774a67685867576a465b2867265727642753286b185b18691b25164b091b0b690213074203210738598b382534253815361b2617275327132b3514351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_6_gram26_run0 : Option (Grid 12) := box23830_6_gram26_run0Rows.map Grid.ofRows
private theorem box23830_6_gram26_run0_eq : (box23830_6_gram25_left.bind (run row23830Orientation.signs 32 0x64a774a67685867576a465b2867265727642753286b185b18691b25164b091b0b690213074203210738598b382534253815361b2617275327132b3514351b2514251b0514051325021505310)) = box23830_6_gram26_run0 := by decide +kernel

private def box23830_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram26_run0.bind (run row23830Orientation.signs 6 0x64a774a67685867576a465b2))).map Grid.toRows)
private def box23830_6_gram26_run32 : Option (Grid 12) := box23830_6_gram26_run32Rows.map Grid.ofRows
private theorem box23830_6_gram26_run32_eq : (box23830_6_gram26_run0.bind (run row23830Orientation.signs 6 0x64a774a67685867576a465b2)) = box23830_6_gram26_run32 := by decide +kernel

private theorem box23830_6_gram26_run : box23830_6_gram25_left.bind (run row23830Orientation.signs 38 0x64a774a67685867576a465b2867265727642753286b185b18691b25164b091b0b690213074203210738598b382534253815361b2617275327132b3514351b2514251b0514051325021505310) = box23830_6_gram26_run32 :=
  run_from_eq row23830Orientation.signs 32 6 0x64a774a67685867576a465b2867265727642753286b185b18691b25164b091b0b690213074203210738598b382534253815361b2617275327132b3514351b2514251b0514051325021505310 box23830_6_gram26_run0_eq (box23830_6_gram26_run32_eq)

def box23830_6_gram26 : Tree 12 := .close 38 0x64a774a67685867576a465b2867265727642753286b185b18691b25164b091b0b690213074203210738598b382534253815361b2617275327132b3514351b2514251b0514051325021505310
private theorem box23830_6_gram26_checked : box23830_6_gram26.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box23830_6_gram26_run (by decide +kernel)

private def box23830_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram25_right.bind (run row23830Orientation.signs 32 0x40a6a07676a460a4a0947094a964a072976276527532654164b061b0b69064a774a6a276738576a49783904376527532654194b064b061b0924074203210738598b342537532b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_6_gram27_run0 : Option (Grid 12) := box23830_6_gram27_run0Rows.map Grid.ofRows
private theorem box23830_6_gram27_run0_eq : (box23830_6_gram25_right.bind (run row23830Orientation.signs 32 0x40a6a07676a460a4a0947094a964a072976276527532654164b061b0b69064a774a6a276738576a49783904376527532654194b064b061b0924074203210738598b342537532b3514351b0514051325021505310)) = box23830_6_gram27_run0 := by decide +kernel

private def box23830_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram27_run0.bind (run row23830Orientation.signs 10 0x40a6a07676a460a4a0947094a964a07297627652))).map Grid.toRows)
private def box23830_6_gram27_run32 : Option (Grid 12) := box23830_6_gram27_run32Rows.map Grid.ofRows
private theorem box23830_6_gram27_run32_eq : (box23830_6_gram27_run0.bind (run row23830Orientation.signs 10 0x40a6a07676a460a4a0947094a964a07297627652)) = box23830_6_gram27_run32 := by decide +kernel

private theorem box23830_6_gram27_run : box23830_6_gram25_right.bind (run row23830Orientation.signs 42 0x40a6a07676a460a4a0947094a964a072976276527532654164b061b0b69064a774a6a276738576a49783904376527532654194b064b061b0924074203210738598b342537532b3514351b0514051325021505310) = box23830_6_gram27_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0x40a6a07676a460a4a0947094a964a072976276527532654164b061b0b69064a774a6a276738576a49783904376527532654194b064b061b0924074203210738598b342537532b3514351b0514051325021505310 box23830_6_gram27_run0_eq (box23830_6_gram27_run32_eq)

def box23830_6_gram27 : Tree 12 := .close 42 0x40a6a07676a460a4a0947094a964a072976276527532654164b061b0b69064a774a6a276738576a49783904376527532654194b064b061b0924074203210738598b342537532b3514351b0514051325021505310
private theorem box23830_6_gram27_checked : box23830_6_gram27.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box23830_6_gram27_run (by decide +kernel)

def box23830_6_gram25 : Tree 12 := .split 22 0x738576a475327420738542537053753264b0431086b97385753243514051b690738554b1b051213071203210 0 5 (174093501401592) box23830_6_gram26 box23830_6_gram27
private theorem box23830_6_gram25_checked : box23830_6_gram25.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box23830_6_gram25_run box23830_6_gram25_left_eq box23830_6_gram25_right_eq box23830_6_gram26_checked box23830_6_gram27_checked

private def box23830_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram24_right.bind (run row23830Orientation.signs 24 0xa1b4ba40a072a27676a4a0417420ba94a1644253705394b064b042504351405161b0b690738554b1b051213071203210))).map Grid.toRows)
private def box23830_6_gram28_run0 : Option (Grid 12) := box23830_6_gram28_run0Rows.map Grid.ofRows
private theorem box23830_6_gram28_run0_eq : (box23830_6_gram24_right.bind (run row23830Orientation.signs 24 0xa1b4ba40a072a27676a4a0417420ba94a1644253705394b064b042504351405161b0b690738554b1b051213071203210)) = box23830_6_gram28_run0 := by decide +kernel

private theorem box23830_6_gram28_run : box23830_6_gram24_right.bind (run row23830Orientation.signs 24 0xa1b4ba40a072a27676a4a0417420ba94a1644253705394b064b042504351405161b0b690738554b1b051213071203210) = box23830_6_gram28_run0 :=
  box23830_6_gram28_run0_eq

private def box23830_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram28_run0 0 0 0 5 (174093501401592) false).map Grid.toRows)
private def box23830_6_gram28_left : Option (Grid 12) := box23830_6_gram28_leftRows.map Grid.ofRows
private theorem box23830_6_gram28_left_eq : splitChild? row23830Orientation.signs box23830_6_gram28_run0 0 0 0 5 (174093501401592) false = box23830_6_gram28_left := by decide +kernel

private def box23830_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram28_run0 0 0 0 5 (174093501401592) true).map Grid.toRows)
private def box23830_6_gram28_right : Option (Grid 12) := box23830_6_gram28_rightRows.map Grid.ofRows
private theorem box23830_6_gram28_right_eq : splitChild? row23830Orientation.signs box23830_6_gram28_run0 0 0 0 5 (174093501401592) true = box23830_6_gram28_right := by decide +kernel

private def box23830_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram28_left.bind (run row23830Orientation.signs 31 0x40a6a0b460a4a072ba626052a2b1a091a961b2516541a04164b091b0b690ba4021303210a16461b265726172764275327132b251b0514051325021505310))).map Grid.toRows)
private def box23830_6_gram29_run0 : Option (Grid 12) := box23830_6_gram29_run0Rows.map Grid.ofRows
private theorem box23830_6_gram29_run0_eq : (box23830_6_gram28_left.bind (run row23830Orientation.signs 31 0x40a6a0b460a4a072ba626052a2b1a091a961b2516541a04164b091b0b690ba4021303210a16461b265726172764275327132b251b0514051325021505310)) = box23830_6_gram29_run0 := by decide +kernel

private theorem box23830_6_gram29_run : box23830_6_gram28_left.bind (run row23830Orientation.signs 31 0x40a6a0b460a4a072ba626052a2b1a091a961b2516541a04164b091b0b690ba4021303210a16461b265726172764275327132b251b0514051325021505310) = box23830_6_gram29_run0 :=
  box23830_6_gram29_run0_eq

def box23830_6_gram29 : Tree 12 := .close 31 0x40a6a0b460a4a072ba626052a2b1a091a961b2516541a04164b091b0b690ba4021303210a16461b265726172764275327132b251b0514051325021505310
private theorem box23830_6_gram29_checked : box23830_6_gram29.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box23830_6_gram29_run (by decide +kernel)

private def box23830_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram28_right.bind (run row23830Orientation.signs 21 0x60a4a072a0b1a091a041a276a1b476a4a964a1646172713264b091b0ba40742061b2b2514251b0512150))).map Grid.toRows)
private def box23830_6_gram30_run0 : Option (Grid 12) := box23830_6_gram30_run0Rows.map Grid.ofRows
private theorem box23830_6_gram30_run0_eq : (box23830_6_gram28_right.bind (run row23830Orientation.signs 21 0x60a4a072a0b1a091a041a276a1b476a4a964a1646172713264b091b0ba40742061b2b2514251b0512150)) = box23830_6_gram30_run0 := by decide +kernel

private theorem box23830_6_gram30_run : box23830_6_gram28_right.bind (run row23830Orientation.signs 21 0x60a4a072a0b1a091a041a276a1b476a4a964a1646172713264b091b0ba40742061b2b2514251b0512150) = box23830_6_gram30_run0 :=
  box23830_6_gram30_run0_eq

def box23830_6_gram30 : Tree 12 := .close 21 0x60a4a072a0b1a091a041a276a1b476a4a964a1646172713264b091b0ba40742061b2b2514251b0512150
private theorem box23830_6_gram30_checked : box23830_6_gram30.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box23830_6_gram30_run (by decide +kernel)

def box23830_6_gram28 : Tree 12 := .split 24 0xa1b4ba40a072a27676a4a0417420ba94a1644253705394b064b042504351405161b0b690738554b1b051213071203210 0 5 (174093501401592) box23830_6_gram29 box23830_6_gram30
private theorem box23830_6_gram28_checked : box23830_6_gram28.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box23830_6_gram28_run box23830_6_gram28_left_eq box23830_6_gram28_right_eq box23830_6_gram29_checked box23830_6_gram30_checked

def box23830_6_gram24 : Tree 12 := .split 5 0x21303210703221505310 1 11 (101440701172968) box23830_6_gram25 box23830_6_gram28
private theorem box23830_6_gram24_checked : box23830_6_gram24.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box23830_6_gram24_run box23830_6_gram24_left_eq box23830_6_gram24_right_eq box23830_6_gram25_checked box23830_6_gram28_checked

private def box23830_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram23_right.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23830_6_gram31_run0 : Option (Grid 12) := box23830_6_gram31_run0Rows.map Grid.ofRows
private theorem box23830_6_gram31_run0_eq : (box23830_6_gram23_right.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_6_gram31_run0 := by decide +kernel

private theorem box23830_6_gram31_run : box23830_6_gram23_right.bind (run row23830Orientation.signs 2 0x73855310) = box23830_6_gram31_run0 :=
  box23830_6_gram31_run0_eq

private def box23830_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram31_run0 0 0 1 11 (101440701172968) false).map Grid.toRows)
private def box23830_6_gram31_left : Option (Grid 12) := box23830_6_gram31_leftRows.map Grid.ofRows
private theorem box23830_6_gram31_left_eq : splitChild? row23830Orientation.signs box23830_6_gram31_run0 0 0 1 11 (101440701172968) false = box23830_6_gram31_left := by decide +kernel

private def box23830_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram31_run0 0 0 1 11 (101440701172968) true).map Grid.toRows)
private def box23830_6_gram31_right : Option (Grid 12) := box23830_6_gram31_rightRows.map Grid.ofRows
private theorem box23830_6_gram31_right_eq : splitChild? row23830Orientation.signs box23830_6_gram31_run0 0 0 1 11 (101440701172968) true = box23830_6_gram31_right := by decide +kernel

private def box23830_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram31_left.bind (run row23830Orientation.signs 8 0x703294b0324042534351405154b1b051))).map Grid.toRows)
private def box23830_6_gram32_run0 : Option (Grid 12) := box23830_6_gram32_run0Rows.map Grid.ofRows
private theorem box23830_6_gram32_run0_eq : (box23830_6_gram31_left.bind (run row23830Orientation.signs 8 0x703294b0324042534351405154b1b051)) = box23830_6_gram32_run0 := by decide +kernel

private theorem box23830_6_gram32_run : box23830_6_gram31_left.bind (run row23830Orientation.signs 8 0x703294b0324042534351405154b1b051) = box23830_6_gram32_run0 :=
  box23830_6_gram32_run0_eq

private def box23830_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram32_run0 0 0 0 5 (195613790125226) false).map Grid.toRows)
private def box23830_6_gram32_left : Option (Grid 12) := box23830_6_gram32_leftRows.map Grid.ofRows
private theorem box23830_6_gram32_left_eq : splitChild? row23830Orientation.signs box23830_6_gram32_run0 0 0 0 5 (195613790125226) false = box23830_6_gram32_left := by decide +kernel

private def box23830_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram32_run0 0 0 0 5 (195613790125226) true).map Grid.toRows)
private def box23830_6_gram32_right : Option (Grid 12) := box23830_6_gram32_rightRows.map Grid.ofRows
private theorem box23830_6_gram32_right_eq : splitChild? row23830Orientation.signs box23830_6_gram32_run0 0 0 0 5 (195613790125226) true = box23830_6_gram32_right := by decide +kernel

private def box23830_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram32_left.bind (run row23830Orientation.signs 32 0xa974a96497649743742097b864a742a774a6a296a276738576a497627652654194b064b061b0b690b7609240742064a774a676a4425390437652654194b064b061b0b6907420321098b3425370539043b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_6_gram33_run0 : Option (Grid 12) := box23830_6_gram33_run0Rows.map Grid.ofRows
private theorem box23830_6_gram33_run0_eq : (box23830_6_gram32_left.bind (run row23830Orientation.signs 32 0xa974a96497649743742097b864a742a774a6a296a276738576a497627652654194b064b061b0b690b7609240742064a774a676a4425390437652654194b064b061b0b6907420321098b3425370539043b3514351b0514051325021505310)) = box23830_6_gram33_run0 := by decide +kernel

private def box23830_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram33_run0.bind (run row23830Orientation.signs 15 0xa974a96497649743742097b864a742a774a6a296a276738576a497627652))).map Grid.toRows)
private def box23830_6_gram33_run32 : Option (Grid 12) := box23830_6_gram33_run32Rows.map Grid.ofRows
private theorem box23830_6_gram33_run32_eq : (box23830_6_gram33_run0.bind (run row23830Orientation.signs 15 0xa974a96497649743742097b864a742a774a6a296a276738576a497627652)) = box23830_6_gram33_run32 := by decide +kernel

private theorem box23830_6_gram33_run : box23830_6_gram32_left.bind (run row23830Orientation.signs 47 0xa974a96497649743742097b864a742a774a6a296a276738576a497627652654194b064b061b0b690b7609240742064a774a676a4425390437652654194b064b061b0b6907420321098b3425370539043b3514351b0514051325021505310) = box23830_6_gram33_run32 :=
  run_from_eq row23830Orientation.signs 32 15 0xa974a96497649743742097b864a742a774a6a296a276738576a497627652654194b064b061b0b690b7609240742064a774a676a4425390437652654194b064b061b0b6907420321098b3425370539043b3514351b0514051325021505310 box23830_6_gram33_run0_eq (box23830_6_gram33_run32_eq)

def box23830_6_gram33 : Tree 12 := .close 47 0xa974a96497649743742097b864a742a774a6a296a276738576a497627652654194b064b061b0b690b7609240742064a774a676a4425390437652654194b064b061b0b6907420321098b3425370539043b3514351b0514051325021505310
private theorem box23830_6_gram33_checked : box23830_6_gram33.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box23830_6_gram33_run (by decide +kernel)

private def box23830_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram32_right.bind (run row23830Orientation.signs 32 0x907497649743704294b064b0b6907490976064a742a774a6a296a27676a470949743904397627652654194b064b061b0b6909240742064a774a676a497834253705390437652654194b064b061b0b690649074203210738598b34253215370539043b3514351b051405121505310))).map Grid.toRows)
private def box23830_6_gram34_run0 : Option (Grid 12) := box23830_6_gram34_run0Rows.map Grid.ofRows
private theorem box23830_6_gram34_run0_eq : (box23830_6_gram32_right.bind (run row23830Orientation.signs 32 0x907497649743704294b064b0b6907490976064a742a774a6a296a27676a470949743904397627652654194b064b061b0b6909240742064a774a676a497834253705390437652654194b064b061b0b690649074203210738598b34253215370539043b3514351b051405121505310)) = box23830_6_gram34_run0 := by decide +kernel

private def box23830_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram34_run0.bind (run row23830Orientation.signs 23 0x907497649743704294b064b0b6907490976064a742a774a6a296a27676a470949743904397627652654194b064b0))).map Grid.toRows)
private def box23830_6_gram34_run32 : Option (Grid 12) := box23830_6_gram34_run32Rows.map Grid.ofRows
private theorem box23830_6_gram34_run32_eq : (box23830_6_gram34_run0.bind (run row23830Orientation.signs 23 0x907497649743704294b064b0b6907490976064a742a774a6a296a27676a470949743904397627652654194b064b0)) = box23830_6_gram34_run32 := by decide +kernel

private theorem box23830_6_gram34_run : box23830_6_gram32_right.bind (run row23830Orientation.signs 55 0x907497649743704294b064b0b6907490976064a742a774a6a296a27676a470949743904397627652654194b064b061b0b6909240742064a774a676a497834253705390437652654194b064b061b0b690649074203210738598b34253215370539043b3514351b051405121505310) = box23830_6_gram34_run32 :=
  run_from_eq row23830Orientation.signs 32 23 0x907497649743704294b064b0b6907490976064a742a774a6a296a27676a470949743904397627652654194b064b061b0b6909240742064a774a676a497834253705390437652654194b064b061b0b690649074203210738598b34253215370539043b3514351b051405121505310 box23830_6_gram34_run0_eq (box23830_6_gram34_run32_eq)

def box23830_6_gram34 : Tree 12 := .close 55 0x907497649743704294b064b0b6907490976064a742a774a6a296a27676a470949743904397627652654194b064b061b0b6909240742064a774a676a497834253705390437652654194b064b061b0b690649074203210738598b34253215370539043b3514351b051405121505310
private theorem box23830_6_gram34_checked : box23830_6_gram34.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box23830_6_gram34_run (by decide +kernel)

def box23830_6_gram32 : Tree 12 := .split 8 0x703294b0324042534351405154b1b051 0 5 (195613790125226) box23830_6_gram33 box23830_6_gram34
private theorem box23830_6_gram32_checked : box23830_6_gram32.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box23830_6_gram32_run box23830_6_gram32_left_eq box23830_6_gram32_right_eq box23830_6_gram33_checked box23830_6_gram34_checked

private def box23830_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram31_right.bind (run row23830Orientation.signs 4 0x94b0405154b1b051))).map Grid.toRows)
private def box23830_6_gram35_run0 : Option (Grid 12) := box23830_6_gram35_run0Rows.map Grid.ofRows
private theorem box23830_6_gram35_run0_eq : (box23830_6_gram31_right.bind (run row23830Orientation.signs 4 0x94b0405154b1b051)) = box23830_6_gram35_run0 := by decide +kernel

private theorem box23830_6_gram35_run : box23830_6_gram31_right.bind (run row23830Orientation.signs 4 0x94b0405154b1b051) = box23830_6_gram35_run0 :=
  box23830_6_gram35_run0_eq

private def box23830_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram35_run0 0 0 0 5 (195613790125226) false).map Grid.toRows)
private def box23830_6_gram35_left : Option (Grid 12) := box23830_6_gram35_leftRows.map Grid.ofRows
private theorem box23830_6_gram35_left_eq : splitChild? row23830Orientation.signs box23830_6_gram35_run0 0 0 0 5 (195613790125226) false = box23830_6_gram35_left := by decide +kernel

private def box23830_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram35_run0 0 0 0 5 (195613790125226) true).map Grid.toRows)
private def box23830_6_gram35_right : Option (Grid 12) := box23830_6_gram35_rightRows.map Grid.ofRows
private theorem box23830_6_gram35_right_eq : splitChild? row23830Orientation.signs box23830_6_gram35_run0 0 0 0 5 (195613790125226) true = box23830_6_gram35_right := by decide +kernel

private def box23830_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram35_left.bind (run row23830Orientation.signs 17 0x94a6a940a072a27676a494b064b0b69074204253705370324351b051405132505310))).map Grid.toRows)
private def box23830_6_gram36_run0 : Option (Grid 12) := box23830_6_gram36_run0Rows.map Grid.ofRows
private theorem box23830_6_gram36_run0_eq : (box23830_6_gram35_left.bind (run row23830Orientation.signs 17 0x94a6a940a072a27676a494b064b0b69074204253705370324351b051405132505310)) = box23830_6_gram36_run0 := by decide +kernel

private theorem box23830_6_gram36_run : box23830_6_gram35_left.bind (run row23830Orientation.signs 17 0x94a6a940a072a27676a494b064b0b69074204253705370324351b051405132505310) = box23830_6_gram36_run0 :=
  box23830_6_gram36_run0_eq

def box23830_6_gram36 : Tree 12 := .close 17 0x94a6a940a072a27676a494b064b0b69074204253705370324351b051405132505310
private theorem box23830_6_gram36_checked : box23830_6_gram36.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box23830_6_gram36_run (by decide +kernel)

private def box23830_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram35_right.bind (run row23830Orientation.signs 24 0x94a664b0b690a9409043a072a27676a47453705376527032654194b064b061b0b6906490738590434351b05140515310))).map Grid.toRows)
private def box23830_6_gram37_run0 : Option (Grid 12) := box23830_6_gram37_run0Rows.map Grid.ofRows
private theorem box23830_6_gram37_run0_eq : (box23830_6_gram35_right.bind (run row23830Orientation.signs 24 0x94a664b0b690a9409043a072a27676a47453705376527032654194b064b061b0b6906490738590434351b05140515310)) = box23830_6_gram37_run0 := by decide +kernel

private theorem box23830_6_gram37_run : box23830_6_gram35_right.bind (run row23830Orientation.signs 24 0x94a664b0b690a9409043a072a27676a47453705376527032654194b064b061b0b6906490738590434351b05140515310) = box23830_6_gram37_run0 :=
  box23830_6_gram37_run0_eq

def box23830_6_gram37 : Tree 12 := .close 24 0x94a664b0b690a9409043a072a27676a47453705376527032654194b064b061b0b6906490738590434351b05140515310
private theorem box23830_6_gram37_checked : box23830_6_gram37.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box23830_6_gram37_run (by decide +kernel)

def box23830_6_gram35 : Tree 12 := .split 4 0x94b0405154b1b051 0 5 (195613790125226) box23830_6_gram36 box23830_6_gram37
private theorem box23830_6_gram35_checked : box23830_6_gram35.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box23830_6_gram35_run box23830_6_gram35_left_eq box23830_6_gram35_right_eq box23830_6_gram36_checked box23830_6_gram37_checked

def box23830_6_gram31 : Tree 12 := .split 2 0x73855310 1 11 (101440701172968) box23830_6_gram32 box23830_6_gram35
private theorem box23830_6_gram31_checked : box23830_6_gram31.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box23830_6_gram31_run box23830_6_gram31_left_eq box23830_6_gram31_right_eq box23830_6_gram32_checked box23830_6_gram35_checked

def box23830_6_gram23 : Tree 12 := .split 0 0x0 0 5 (184853645763409) box23830_6_gram24 box23830_6_gram31
private theorem box23830_6_gram23_checked : box23830_6_gram23.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box23830_6_gram23_run box23830_6_gram23_left_eq box23830_6_gram23_right_eq box23830_6_gram24_checked box23830_6_gram31_checked

def box23830_6_gram7 : Tree 12 := .split 0 0x0 1 11 (89815473589112) box23830_6_gram8 box23830_6_gram23
private theorem box23830_6_gram7_checked : box23830_6_gram7.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box23830_6_gram7_run box23830_6_gram7_left_eq box23830_6_gram7_right_eq box23830_6_gram8_checked box23830_6_gram23_checked

def box23830_6_gram5 : Tree 12 := .split 0 0x0 0 5 (163333357039776) box23830_6_gram6 box23830_6_gram7
theorem box23830_6_gram5_checked : box23830_6_gram5.checkToFrom row23830Orientation.signs (fun _ => false) box23830_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box23830_6_gram5_run box23830_6_gram5_left_eq box23830_6_gram5_right_eq box23830_6_gram6_checked box23830_6_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
