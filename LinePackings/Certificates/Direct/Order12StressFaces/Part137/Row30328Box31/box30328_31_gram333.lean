module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram332_left.bind (run row30328Orientation.signs 17 0x6372a172b271a05172b571a5a172b052b2713270712072b571a5a172b27172a07120))).map Grid.toRows)
private def box30328_31_gram333_run0 : Option (Grid 12) := box30328_31_gram333_run0Rows.map Grid.ofRows
private theorem box30328_31_gram333_run0_eq : (box30328_31_gram332_left.bind (run row30328Orientation.signs 17 0x6372a172b271a05172b571a5a172b052b2713270712072b571a5a172b27172a07120)) = box30328_31_gram333_run0 := by decide +kernel

private theorem box30328_31_gram333_run : box30328_31_gram332_left.bind (run row30328Orientation.signs 17 0x6372a172b271a05172b571a5a172b052b2713270712072b571a5a172b27172a07120) = box30328_31_gram333_run0 :=
  box30328_31_gram333_run0_eq

private def box30328_31_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram333_run0 0 0 5 7 (-199853574764677) false).map Grid.toRows)
private def box30328_31_gram333_left : Option (Grid 12) := box30328_31_gram333_leftRows.map Grid.ofRows
private theorem box30328_31_gram333_left_eq : splitChild? row30328Orientation.signs box30328_31_gram333_run0 0 0 5 7 (-199853574764677) false = box30328_31_gram333_left := by decide +kernel

private def box30328_31_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram333_run0 0 0 5 7 (-199853574764677) true).map Grid.toRows)
private def box30328_31_gram333_right : Option (Grid 12) := box30328_31_gram333_rightRows.map Grid.ofRows
private theorem box30328_31_gram333_right_eq : splitChild? row30328Orientation.signs box30328_31_gram333_run0 0 0 5 7 (-199853574764677) true = box30328_31_gram333_right := by decide +kernel

private def box30328_31_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram333_left.bind (run row30328Orientation.signs 13 0xb3a0a370a07272a0a07274b172a0a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_31_gram334_run0 : Option (Grid 12) := box30328_31_gram334_run0Rows.map Grid.ofRows
private theorem box30328_31_gram334_run0_eq : (box30328_31_gram333_left.bind (run row30328Orientation.signs 13 0xb3a0a370a07272a0a07274b172a0a8b572b5a0b571a5b0a5ba75)) = box30328_31_gram334_run0 := by decide +kernel

private theorem box30328_31_gram334_run : box30328_31_gram333_left.bind (run row30328Orientation.signs 13 0xb3a0a370a07272a0a07274b172a0a8b572b5a0b571a5b0a5ba75) = box30328_31_gram334_run0 :=
  box30328_31_gram334_run0_eq

private def box30328_31_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram334_run0 0 0 0 5 (125664754436259) false).map Grid.toRows)
private def box30328_31_gram334_left : Option (Grid 12) := box30328_31_gram334_leftRows.map Grid.ofRows
private theorem box30328_31_gram334_left_eq : splitChild? row30328Orientation.signs box30328_31_gram334_run0 0 0 0 5 (125664754436259) false = box30328_31_gram334_left := by decide +kernel

private def box30328_31_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram334_run0 0 0 0 5 (125664754436259) true).map Grid.toRows)
private def box30328_31_gram334_right : Option (Grid 12) := box30328_31_gram334_rightRows.map Grid.ofRows
private theorem box30328_31_gram334_right_eq : splitChild? row30328Orientation.signs box30328_31_gram334_run0 0 0 0 5 (125664754436259) true = box30328_31_gram334_right := by decide +kernel

private def box30328_31_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram334_left.bind (run row30328Orientation.signs 22 0x86baa853875343b8a3b753b731b7a6b065b0b370a6726172a0726072b071b3a0712031207210b052a0512150))).map Grid.toRows)
private def box30328_31_gram335_run0 : Option (Grid 12) := box30328_31_gram335_run0Rows.map Grid.ofRows
private theorem box30328_31_gram335_run0_eq : (box30328_31_gram334_left.bind (run row30328Orientation.signs 22 0x86baa853875343b8a3b753b731b7a6b065b0b370a6726172a0726072b071b3a0712031207210b052a0512150)) = box30328_31_gram335_run0 := by decide +kernel

private theorem box30328_31_gram335_run : box30328_31_gram334_left.bind (run row30328Orientation.signs 22 0x86baa853875343b8a3b753b731b7a6b065b0b370a6726172a0726072b071b3a0712031207210b052a0512150) = box30328_31_gram335_run0 :=
  box30328_31_gram335_run0_eq

private def box30328_31_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram335_run0 0 0 0 7 (80846566055897) false).map Grid.toRows)
private def box30328_31_gram335_left : Option (Grid 12) := box30328_31_gram335_leftRows.map Grid.ofRows
private theorem box30328_31_gram335_left_eq : splitChild? row30328Orientation.signs box30328_31_gram335_run0 0 0 0 7 (80846566055897) false = box30328_31_gram335_left := by decide +kernel

private def box30328_31_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram335_run0 0 0 0 7 (80846566055897) true).map Grid.toRows)
private def box30328_31_gram335_right : Option (Grid 12) := box30328_31_gram335_rightRows.map Grid.ofRows
private theorem box30328_31_gram335_right_eq : splitChild? row30328Orientation.signs box30328_31_gram335_run0 0 0 0 7 (80846566055897) true = box30328_31_gram335_right := by decide +kernel

private def box30328_31_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram335_left.bind (run row30328Orientation.signs 32 0x42a7a496a29692a4a694726442a37463426374a2a432643242714361748064a963b874838073a253a48243828672a3728052a8328732a43274b1427142314031a6b043b853b782b67483a8538653a2538253a3726372a0728732b07165b0b370a250b150b4105310321063b853b782b687b38653657263726172a0726072b271b0714031b37063703270317071207210))).map Grid.toRows)
private def box30328_31_gram336_run0 : Option (Grid 12) := box30328_31_gram336_run0Rows.map Grid.ofRows
private theorem box30328_31_gram336_run0_eq : (box30328_31_gram335_left.bind (run row30328Orientation.signs 32 0x42a7a496a29692a4a694726442a37463426374a2a432643242714361748064a963b874838073a253a48243828672a3728052a8328732a43274b1427142314031a6b043b853b782b67483a8538653a2538253a3726372a0728732b07165b0b370a250b150b4105310321063b853b782b687b38653657263726172a0726072b271b0714031b37063703270317071207210)) = box30328_31_gram336_run0 := by decide +kernel

private def box30328_31_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram336_run0.bind (run row30328Orientation.signs 32 0x42a7a496a29692a4a694726442a37463426374a2a432643242714361748064a963b874838073a253a48243828672a3728052a8328732a43274b1427142314031a6b043b853b782b67483a8538653a253))).map Grid.toRows)
private def box30328_31_gram336_run32 : Option (Grid 12) := box30328_31_gram336_run32Rows.map Grid.ofRows
private theorem box30328_31_gram336_run32_eq : (box30328_31_gram336_run0.bind (run row30328Orientation.signs 32 0x42a7a496a29692a4a694726442a37463426374a2a432643242714361748064a963b874838073a253a48243828672a3728052a8328732a43274b1427142314031a6b043b853b782b67483a8538653a253)) = box30328_31_gram336_run32 := by decide +kernel

private def box30328_31_gram336_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram336_run32.bind (run row30328Orientation.signs 8 0x42a7a496a29692a4a694726442a37463))).map Grid.toRows)
private def box30328_31_gram336_run64 : Option (Grid 12) := box30328_31_gram336_run64Rows.map Grid.ofRows
private theorem box30328_31_gram336_run64_eq : (box30328_31_gram336_run32.bind (run row30328Orientation.signs 8 0x42a7a496a29692a4a694726442a37463)) = box30328_31_gram336_run64 := by decide +kernel

private theorem box30328_31_gram336_run : box30328_31_gram335_left.bind (run row30328Orientation.signs 72 0x42a7a496a29692a4a694726442a37463426374a2a432643242714361748064a963b874838073a253a48243828672a3728052a8328732a43274b1427142314031a6b043b853b782b67483a8538653a2538253a3726372a0728732b07165b0b370a250b150b4105310321063b853b782b687b38653657263726172a0726072b271b0714031b37063703270317071207210) = box30328_31_gram336_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x42a7a496a29692a4a694726442a37463426374a2a432643242714361748064a963b874838073a253a48243828672a3728052a8328732a43274b1427142314031a6b043b853b782b67483a8538653a2538253a3726372a0728732b07165b0b370a250b150b4105310321063b853b782b687b38653657263726172a0726072b271b0714031b37063703270317071207210 box30328_31_gram336_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x42a7a496a29692a4a694726442a37463426374a2a432643242714361748064a963b874838073a253a48243828672a3728052a8328732a43274b1427142314031a6b043b853b782b67483a8538653a253 box30328_31_gram336_run32_eq (box30328_31_gram336_run64_eq))

def box30328_31_gram336 : Tree 12 := .close 72 0x42a7a496a29692a4a694726442a37463426374a2a432643242714361748064a963b874838073a253a48243828672a3728052a8328732a43274b1427142314031a6b043b853b782b67483a8538653a2538253a3726372a0728732b07165b0b370a250b150b4105310321063b853b782b687b38653657263726172a0726072b271b0714031b37063703270317071207210
private theorem box30328_31_gram336_checked : box30328_31_gram336.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram335_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram336_run (by decide +kernel)

private def box30328_31_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram335_right.bind (run row30328Orientation.signs 32 0x748243824271748282b67483a25343828672a3728732427182b674838672873282b686728732423143b882b68653825363728230b4105310321086ba53b78073a8534031b370a37063703170))).map Grid.toRows)
private def box30328_31_gram337_run0 : Option (Grid 12) := box30328_31_gram337_run0Rows.map Grid.ofRows
private theorem box30328_31_gram337_run0_eq : (box30328_31_gram335_right.bind (run row30328Orientation.signs 32 0x748243824271748282b67483a25343828672a3728732427182b674838672873282b686728732423143b882b68653825363728230b4105310321086ba53b78073a8534031b370a37063703170)) = box30328_31_gram337_run0 := by decide +kernel

private def box30328_31_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram337_run0.bind (run row30328Orientation.signs 6 0x748243824271748282b67483))).map Grid.toRows)
private def box30328_31_gram337_run32 : Option (Grid 12) := box30328_31_gram337_run32Rows.map Grid.ofRows
private theorem box30328_31_gram337_run32_eq : (box30328_31_gram337_run0.bind (run row30328Orientation.signs 6 0x748243824271748282b67483)) = box30328_31_gram337_run32 := by decide +kernel

private theorem box30328_31_gram337_run : box30328_31_gram335_right.bind (run row30328Orientation.signs 38 0x748243824271748282b67483a25343828672a3728732427182b674838672873282b686728732423143b882b68653825363728230b4105310321086ba53b78073a8534031b370a37063703170) = box30328_31_gram337_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x748243824271748282b67483a25343828672a3728732427182b674838672873282b686728732423143b882b68653825363728230b4105310321086ba53b78073a8534031b370a37063703170 box30328_31_gram337_run0_eq (box30328_31_gram337_run32_eq)

private def box30328_31_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram337_run32 0 0 5 7 (-204776216207058) false).map Grid.toRows)
private def box30328_31_gram337_left : Option (Grid 12) := box30328_31_gram337_leftRows.map Grid.ofRows
private theorem box30328_31_gram337_left_eq : splitChild? row30328Orientation.signs box30328_31_gram337_run32 0 0 5 7 (-204776216207058) false = box30328_31_gram337_left := by decide +kernel

private def box30328_31_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram337_run32 0 0 5 7 (-204776216207058) true).map Grid.toRows)
private def box30328_31_gram337_right : Option (Grid 12) := box30328_31_gram337_rightRows.map Grid.ofRows
private theorem box30328_31_gram337_right_eq : splitChild? row30328Orientation.signs box30328_31_gram337_run32 0 0 5 7 (-204776216207058) true = box30328_31_gram337_right := by decide +kernel

private def box30328_31_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram337_left.bind (run row30328Orientation.signs 26 0x74a2a4324271746164a972b571a5a253a3726172a43274b14271a6b0b250a15053b772b5a0b571a5b0a5ba754382427172507150))).map Grid.toRows)
private def box30328_31_gram338_run0 : Option (Grid 12) := box30328_31_gram338_run0Rows.map Grid.ofRows
private theorem box30328_31_gram338_run0_eq : (box30328_31_gram337_left.bind (run row30328Orientation.signs 26 0x74a2a4324271746164a972b571a5a253a3726172a43274b14271a6b0b250a15053b772b5a0b571a5b0a5ba754382427172507150)) = box30328_31_gram338_run0 := by decide +kernel

private theorem box30328_31_gram338_run : box30328_31_gram337_left.bind (run row30328Orientation.signs 26 0x74a2a4324271746164a972b571a5a253a3726172a43274b14271a6b0b250a15053b772b5a0b571a5b0a5ba754382427172507150) = box30328_31_gram338_run0 :=
  box30328_31_gram338_run0_eq

def box30328_31_gram338 : Tree 12 := .close 26 0x74a2a4324271746164a972b571a5a253a3726172a43274b14271a6b0b250a15053b772b5a0b571a5b0a5ba754382427172507150
private theorem box30328_31_gram338_checked : box30328_31_gram338.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram337_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram338_run (by decide +kernel)

private def box30328_31_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram337_right.bind (run row30328Orientation.signs 32 0xa4324361321064a963b84263a25343a243828672a37263726172a432643264714271a6b031707120721064a963b853b7827672b5a0b571a5b0a5ba758732a4324271))).map Grid.toRows)
private def box30328_31_gram339_run0 : Option (Grid 12) := box30328_31_gram339_run0Rows.map Grid.ofRows
private theorem box30328_31_gram339_run0_eq : (box30328_31_gram337_right.bind (run row30328Orientation.signs 32 0xa4324361321064a963b84263a25343a243828672a37263726172a432643264714271a6b031707120721064a963b853b7827672b5a0b571a5b0a5ba758732a4324271)) = box30328_31_gram339_run0 := by decide +kernel

private def box30328_31_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram339_run0.bind (run row30328Orientation.signs 1 0xa432))).map Grid.toRows)
private def box30328_31_gram339_run32 : Option (Grid 12) := box30328_31_gram339_run32Rows.map Grid.ofRows
private theorem box30328_31_gram339_run32_eq : (box30328_31_gram339_run0.bind (run row30328Orientation.signs 1 0xa432)) = box30328_31_gram339_run32 := by decide +kernel

private theorem box30328_31_gram339_run : box30328_31_gram337_right.bind (run row30328Orientation.signs 33 0xa4324361321064a963b84263a25343a243828672a37263726172a432643264714271a6b031707120721064a963b853b7827672b5a0b571a5b0a5ba758732a4324271) = box30328_31_gram339_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0xa4324361321064a963b84263a25343a243828672a37263726172a432643264714271a6b031707120721064a963b853b7827672b5a0b571a5b0a5ba758732a4324271 box30328_31_gram339_run0_eq (box30328_31_gram339_run32_eq)

def box30328_31_gram339 : Tree 12 := .close 33 0xa4324361321064a963b84263a25343a243828672a37263726172a432643264714271a6b031707120721064a963b853b7827672b5a0b571a5b0a5ba758732a4324271
private theorem box30328_31_gram339_checked : box30328_31_gram339.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram337_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram339_run (by decide +kernel)

def box30328_31_gram337 : Tree 12 := .split 38 0x748243824271748282b67483a25343828672a3728732427182b674838672873282b686728732423143b882b68653825363728230b4105310321086ba53b78073a8534031b370a37063703170 5 7 (-204776216207058) box30328_31_gram338 box30328_31_gram339
private theorem box30328_31_gram337_checked : box30328_31_gram337.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram335_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram337_run box30328_31_gram337_left_eq box30328_31_gram337_right_eq box30328_31_gram338_checked box30328_31_gram339_checked

def box30328_31_gram335 : Tree 12 := .split 22 0x86baa853875343b8a3b753b731b7a6b065b0b370a6726172a0726072b071b3a0712031207210b052a0512150 0 7 (80846566055897) box30328_31_gram336 box30328_31_gram337
private theorem box30328_31_gram335_checked : box30328_31_gram335.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram334_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram335_run box30328_31_gram335_left_eq box30328_31_gram335_right_eq box30328_31_gram336_checked box30328_31_gram337_checked

private def box30328_31_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram334_right.bind (run row30328Orientation.signs 19 0x86baa6b065b0a853607243b853b731b771a5b370a370b250a150b410a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_31_gram340_run0 : Option (Grid 12) := box30328_31_gram340_run0Rows.map Grid.ofRows
private theorem box30328_31_gram340_run0_eq : (box30328_31_gram334_right.bind (run row30328Orientation.signs 19 0x86baa6b065b0a853607243b853b731b771a5b370a370b250a150b410a0b5b0a5b052a0512150)) = box30328_31_gram340_run0 := by decide +kernel

private theorem box30328_31_gram340_run : box30328_31_gram334_right.bind (run row30328Orientation.signs 19 0x86baa6b065b0a853607243b853b731b771a5b370a370b250a150b410a0b5b0a5b052a0512150) = box30328_31_gram340_run0 :=
  box30328_31_gram340_run0_eq

private def box30328_31_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram340_run0 0 0 0 7 (80846566055897) false).map Grid.toRows)
private def box30328_31_gram340_left : Option (Grid 12) := box30328_31_gram340_leftRows.map Grid.ofRows
private theorem box30328_31_gram340_left_eq : splitChild? row30328Orientation.signs box30328_31_gram340_run0 0 0 0 7 (80846566055897) false = box30328_31_gram340_left := by decide +kernel

private def box30328_31_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram340_run0 0 0 0 7 (80846566055897) true).map Grid.toRows)
private def box30328_31_gram340_right : Option (Grid 12) := box30328_31_gram340_rightRows.map Grid.ofRows
private theorem box30328_31_gram340_right_eq : splitChild? row30328Orientation.signs box30328_31_gram340_run0 0 0 0 7 (80846566055897) true = box30328_31_gram340_right := by decide +kernel

private def box30328_31_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram340_left.bind (run row30328Orientation.signs 32 0x42a34263436164a9a4324271a6b074834382a372a07287324271b071643142313150741063b843b853b782b68653a2538253a372637265324031b370b1503150b4105310321063b853b782b68653657261726072b0714031b3706370317071207210))).map Grid.toRows)
private def box30328_31_gram341_run0 : Option (Grid 12) := box30328_31_gram341_run0Rows.map Grid.ofRows
private theorem box30328_31_gram341_run0_eq : (box30328_31_gram340_left.bind (run row30328Orientation.signs 32 0x42a34263436164a9a4324271a6b074834382a372a07287324271b071643142313150741063b843b853b782b68653a2538253a372637265324031b370b1503150b4105310321063b853b782b68653657261726072b0714031b3706370317071207210)) = box30328_31_gram341_run0 := by decide +kernel

private def box30328_31_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram341_run0.bind (run row30328Orientation.signs 17 0x42a34263436164a9a4324271a6b074834382a372a07287324271b071643142313150))).map Grid.toRows)
private def box30328_31_gram341_run32 : Option (Grid 12) := box30328_31_gram341_run32Rows.map Grid.ofRows
private theorem box30328_31_gram341_run32_eq : (box30328_31_gram341_run0.bind (run row30328Orientation.signs 17 0x42a34263436164a9a4324271a6b074834382a372a07287324271b071643142313150)) = box30328_31_gram341_run32 := by decide +kernel

private theorem box30328_31_gram341_run : box30328_31_gram340_left.bind (run row30328Orientation.signs 49 0x42a34263436164a9a4324271a6b074834382a372a07287324271b071643142313150741063b843b853b782b68653a2538253a372637265324031b370b1503150b4105310321063b853b782b68653657261726072b0714031b3706370317071207210) = box30328_31_gram341_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x42a34263436164a9a4324271a6b074834382a372a07287324271b071643142313150741063b843b853b782b68653a2538253a372637265324031b370b1503150b4105310321063b853b782b68653657261726072b0714031b3706370317071207210 box30328_31_gram341_run0_eq (box30328_31_gram341_run32_eq)

def box30328_31_gram341 : Tree 12 := .close 49 0x42a34263436164a9a4324271a6b074834382a372a07287324271b071643142313150741063b843b853b782b68653a2538253a372637265324031b370b1503150b4105310321063b853b782b68653657261726072b0714031b3706370317071207210
private theorem box30328_31_gram341_checked : box30328_31_gram341.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram340_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram341_run (by decide +kernel)

private def box30328_31_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram340_right.bind (run row30328Orientation.signs 32 0x64a97482a4324271643174807483807343824271403187b063b843b882b6748386536372805287326532a6b072a0b41063b843b882b6a2538672a37263726172873282b68653a25363b886538253a3724231403165b0637031508230b4105310321086ba43b853b780738753a672657260724031b370317072507150))).map Grid.toRows)
private def box30328_31_gram342_run0 : Option (Grid 12) := box30328_31_gram342_run0Rows.map Grid.ofRows
private theorem box30328_31_gram342_run0_eq : (box30328_31_gram340_right.bind (run row30328Orientation.signs 32 0x64a97482a4324271643174807483807343824271403187b063b843b882b6748386536372805287326532a6b072a0b41063b843b882b6a2538672a37263726172873282b68653a25363b886538253a3724231403165b0637031508230b4105310321086ba43b853b780738753a672657260724031b370317072507150)) = box30328_31_gram342_run0 := by decide +kernel

private def box30328_31_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram342_run0.bind (run row30328Orientation.signs 30 0x64a97482a4324271643174807483807343824271403187b063b843b882b6748386536372805287326532a6b072a0b41063b843b882b6a2538672a372))).map Grid.toRows)
private def box30328_31_gram342_run32 : Option (Grid 12) := box30328_31_gram342_run32Rows.map Grid.ofRows
private theorem box30328_31_gram342_run32_eq : (box30328_31_gram342_run0.bind (run row30328Orientation.signs 30 0x64a97482a4324271643174807483807343824271403187b063b843b882b6748386536372805287326532a6b072a0b41063b843b882b6a2538672a372)) = box30328_31_gram342_run32 := by decide +kernel

private theorem box30328_31_gram342_run : box30328_31_gram340_right.bind (run row30328Orientation.signs 62 0x64a97482a4324271643174807483807343824271403187b063b843b882b6748386536372805287326532a6b072a0b41063b843b882b6a2538672a37263726172873282b68653a25363b886538253a3724231403165b0637031508230b4105310321086ba43b853b780738753a672657260724031b370317072507150) = box30328_31_gram342_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x64a97482a4324271643174807483807343824271403187b063b843b882b6748386536372805287326532a6b072a0b41063b843b882b6a2538672a37263726172873282b68653a25363b886538253a3724231403165b0637031508230b4105310321086ba43b853b780738753a672657260724031b370317072507150 box30328_31_gram342_run0_eq (box30328_31_gram342_run32_eq)

private def box30328_31_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram342_run32 0 0 5 7 (-204776216207058) false).map Grid.toRows)
private def box30328_31_gram342_left : Option (Grid 12) := box30328_31_gram342_leftRows.map Grid.ofRows
private theorem box30328_31_gram342_left_eq : splitChild? row30328Orientation.signs box30328_31_gram342_run32 0 0 5 7 (-204776216207058) false = box30328_31_gram342_left := by decide +kernel

private def box30328_31_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram342_run32 0 0 5 7 (-204776216207058) true).map Grid.toRows)
private def box30328_31_gram342_right : Option (Grid 12) := box30328_31_gram342_rightRows.map Grid.ofRows
private theorem box30328_31_gram342_right_eq : splitChild? row30328Orientation.signs box30328_31_gram342_run32 0 0 5 7 (-204776216207058) true = box30328_31_gram342_right := by decide +kernel

private def box30328_31_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram342_left.bind (run row30328Orientation.signs 22 0xa4324361321064a9638542638653a25343826572a3726372617285326532a432427164315370317072507150))).map Grid.toRows)
private def box30328_31_gram343_run0 : Option (Grid 12) := box30328_31_gram343_run0Rows.map Grid.ofRows
private theorem box30328_31_gram343_run0_eq : (box30328_31_gram342_left.bind (run row30328Orientation.signs 22 0xa4324361321064a9638542638653a25343826572a3726372617285326532a432427164315370317072507150)) = box30328_31_gram343_run0 := by decide +kernel

private theorem box30328_31_gram343_run : box30328_31_gram342_left.bind (run row30328Orientation.signs 22 0xa4324361321064a9638542638653a25343826572a3726372617285326532a432427164315370317072507150) = box30328_31_gram343_run0 :=
  box30328_31_gram343_run0_eq

def box30328_31_gram343 : Tree 12 := .close 22 0xa4324361321064a9638542638653a25343826572a3726372617285326532a432427164315370317072507150
private theorem box30328_31_gram343_checked : box30328_31_gram343.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram342_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram343_run (by decide +kernel)

private def box30328_31_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram342_right.bind (run row30328Orientation.signs 32 0x43a2a372436242714361321064a963b84276a2538672a3728732a432643274b1427187b0a6b03170b1507120721064a972b5a0b571a5b0a5ba757463a2538253a43242715370))).map Grid.toRows)
private def box30328_31_gram344_run0 : Option (Grid 12) := box30328_31_gram344_run0Rows.map Grid.ofRows
private theorem box30328_31_gram344_run0_eq : (box30328_31_gram342_right.bind (run row30328Orientation.signs 32 0x43a2a372436242714361321064a963b84276a2538672a3728732a432643274b1427187b0a6b03170b1507120721064a972b5a0b571a5b0a5ba757463a2538253a43242715370)) = box30328_31_gram344_run0 := by decide +kernel

private def box30328_31_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram344_run0.bind (run row30328Orientation.signs 3 0x43a2a3724362))).map Grid.toRows)
private def box30328_31_gram344_run32 : Option (Grid 12) := box30328_31_gram344_run32Rows.map Grid.ofRows
private theorem box30328_31_gram344_run32_eq : (box30328_31_gram344_run0.bind (run row30328Orientation.signs 3 0x43a2a3724362)) = box30328_31_gram344_run32 := by decide +kernel

private theorem box30328_31_gram344_run : box30328_31_gram342_right.bind (run row30328Orientation.signs 35 0x43a2a372436242714361321064a963b84276a2538672a3728732a432643274b1427187b0a6b03170b1507120721064a972b5a0b571a5b0a5ba757463a2538253a43242715370) = box30328_31_gram344_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x43a2a372436242714361321064a963b84276a2538672a3728732a432643274b1427187b0a6b03170b1507120721064a972b5a0b571a5b0a5ba757463a2538253a43242715370 box30328_31_gram344_run0_eq (box30328_31_gram344_run32_eq)

def box30328_31_gram344 : Tree 12 := .close 35 0x43a2a372436242714361321064a963b84276a2538672a3728732a432643274b1427187b0a6b03170b1507120721064a972b5a0b571a5b0a5ba757463a2538253a43242715370
private theorem box30328_31_gram344_checked : box30328_31_gram344.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram342_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram344_run (by decide +kernel)

def box30328_31_gram342 : Tree 12 := .split 62 0x64a97482a4324271643174807483807343824271403187b063b843b882b6748386536372805287326532a6b072a0b41063b843b882b6a2538672a37263726172873282b68653a25363b886538253a3724231403165b0637031508230b4105310321086ba43b853b780738753a672657260724031b370317072507150 5 7 (-204776216207058) box30328_31_gram343 box30328_31_gram344
private theorem box30328_31_gram342_checked : box30328_31_gram342.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram340_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram342_run box30328_31_gram342_left_eq box30328_31_gram342_right_eq box30328_31_gram343_checked box30328_31_gram344_checked

def box30328_31_gram340 : Tree 12 := .split 19 0x86baa6b065b0a853607243b853b731b771a5b370a370b250a150b410a0b5b0a5b052a0512150 0 7 (80846566055897) box30328_31_gram341 box30328_31_gram342
private theorem box30328_31_gram340_checked : box30328_31_gram340.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram334_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram340_run box30328_31_gram340_left_eq box30328_31_gram340_right_eq box30328_31_gram341_checked box30328_31_gram342_checked

def box30328_31_gram334 : Tree 12 := .split 13 0xb3a0a370a07272a0a07274b172a0a8b572b5a0b571a5b0a5ba75 0 5 (125664754436259) box30328_31_gram335 box30328_31_gram340
private theorem box30328_31_gram334_checked : box30328_31_gram334.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram333_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram334_run box30328_31_gram334_left_eq box30328_31_gram334_right_eq box30328_31_gram335_checked box30328_31_gram340_checked

private def box30328_31_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram333_right.bind (run row30328Orientation.signs 32 0xa4324361315064a963b84263a253a482538243828672a372a8328732853264714271a6b0748064a963b8827674838073a853a2538253a482538243828672a372a07280526052a83287328532423140313150658782768765a853a2538253538286728732853265878276825353828672a3728732a43242718276876574838732653263b8658782768653a2538253a37287326532421063b882b68653637240316370321043b853b7605286b1a6b065b0b3703170b25061723172a072607274b1b071b3a0a37032707120b4107210a0b7b0a7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_31_gram345_run0 : Option (Grid 12) := box30328_31_gram345_run0Rows.map Grid.ofRows
private theorem box30328_31_gram345_run0_eq : (box30328_31_gram333_right.bind (run row30328Orientation.signs 32 0xa4324361315064a963b84263a253a482538243828672a372a8328732853264714271a6b0748064a963b8827674838073a853a2538253a482538243828672a372a07280526052a83287328532423140313150658782768765a853a2538253538286728732853265878276825353828672a3728732a43242718276876574838732653263b8658782768653a2538253a37287326532421063b882b68653637240316370321043b853b7605286b1a6b065b0b3703170b25061723172a072607274b1b071b3a0a37032707120b4107210a0b7b0a7a8b572b571a5ba75)) = box30328_31_gram345_run0 := by decide +kernel

private def box30328_31_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram345_run0.bind (run row30328Orientation.signs 32 0xa4324361315064a963b84263a253a482538243828672a372a8328732853264714271a6b0748064a963b8827674838073a853a2538253a482538243828672a372a07280526052a83287328532423140313150658782768765a853a2538253538286728732853265878276825353828672a3728732a43242718276876574838732653263b8658782768653a2538253a37287326532421063b882b6))).map Grid.toRows)
private def box30328_31_gram345_run32 : Option (Grid 12) := box30328_31_gram345_run32Rows.map Grid.ofRows
private theorem box30328_31_gram345_run32_eq : (box30328_31_gram345_run0.bind (run row30328Orientation.signs 32 0xa4324361315064a963b84263a253a482538243828672a372a8328732853264714271a6b0748064a963b8827674838073a853a2538253a482538243828672a372a07280526052a83287328532423140313150658782768765a853a2538253538286728732853265878276825353828672a3728732a43242718276876574838732653263b8658782768653a2538253a37287326532421063b882b6)) = box30328_31_gram345_run32 := by decide +kernel

private def box30328_31_gram345_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram345_run32.bind (run row30328Orientation.signs 32 0xa4324361315064a963b84263a253a482538243828672a372a8328732853264714271a6b0748064a963b8827674838073a853a2538253a482538243828672a372a07280526052a83287328532423140313150658782768765a853))).map Grid.toRows)
private def box30328_31_gram345_run64 : Option (Grid 12) := box30328_31_gram345_run64Rows.map Grid.ofRows
private theorem box30328_31_gram345_run64_eq : (box30328_31_gram345_run32.bind (run row30328Orientation.signs 32 0xa4324361315064a963b84263a253a482538243828672a372a8328732853264714271a6b0748064a963b8827674838073a853a2538253a482538243828672a372a07280526052a83287328532423140313150658782768765a853)) = box30328_31_gram345_run64 := by decide +kernel

private def box30328_31_gram345_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram345_run64.bind (run row30328Orientation.signs 13 0xa4324361315064a963b84263a253a482538243828672a372a832))).map Grid.toRows)
private def box30328_31_gram345_run96 : Option (Grid 12) := box30328_31_gram345_run96Rows.map Grid.ofRows
private theorem box30328_31_gram345_run96_eq : (box30328_31_gram345_run64.bind (run row30328Orientation.signs 13 0xa4324361315064a963b84263a253a482538243828672a372a832)) = box30328_31_gram345_run96 := by decide +kernel

private theorem box30328_31_gram345_run : box30328_31_gram333_right.bind (run row30328Orientation.signs 109 0xa4324361315064a963b84263a253a482538243828672a372a8328732853264714271a6b0748064a963b8827674838073a853a2538253a482538243828672a372a07280526052a83287328532423140313150658782768765a853a2538253538286728732853265878276825353828672a3728732a43242718276876574838732653263b8658782768653a2538253a37287326532421063b882b68653637240316370321043b853b7605286b1a6b065b0b3703170b25061723172a072607274b1b071b3a0a37032707120b4107210a0b7b0a7a8b572b571a5ba75) = box30328_31_gram345_run96 :=
  run_from_eq row30328Orientation.signs 32 77 0xa4324361315064a963b84263a253a482538243828672a372a8328732853264714271a6b0748064a963b8827674838073a853a2538253a482538243828672a372a07280526052a83287328532423140313150658782768765a853a2538253538286728732853265878276825353828672a3728732a43242718276876574838732653263b8658782768653a2538253a37287326532421063b882b68653637240316370321043b853b7605286b1a6b065b0b3703170b25061723172a072607274b1b071b3a0a37032707120b4107210a0b7b0a7a8b572b571a5ba75 box30328_31_gram345_run0_eq (run_from_eq row30328Orientation.signs 32 45 0xa4324361315064a963b84263a253a482538243828672a372a8328732853264714271a6b0748064a963b8827674838073a853a2538253a482538243828672a372a07280526052a83287328532423140313150658782768765a853a2538253538286728732853265878276825353828672a3728732a43242718276876574838732653263b8658782768653a2538253a37287326532421063b882b6 box30328_31_gram345_run32_eq (run_from_eq row30328Orientation.signs 32 13 0xa4324361315064a963b84263a253a482538243828672a372a8328732853264714271a6b0748064a963b8827674838073a853a2538253a482538243828672a372a07280526052a83287328532423140313150658782768765a853 box30328_31_gram345_run64_eq (box30328_31_gram345_run96_eq)))

def box30328_31_gram345 : Tree 12 := .close 109 0xa4324361315064a963b84263a253a482538243828672a372a8328732853264714271a6b0748064a963b8827674838073a853a2538253a482538243828672a372a07280526052a83287328532423140313150658782768765a853a2538253538286728732853265878276825353828672a3728732a43242718276876574838732653263b8658782768653a2538253a37287326532421063b882b68653637240316370321043b853b7605286b1a6b065b0b3703170b25061723172a072607274b1b071b3a0a37032707120b4107210a0b7b0a7a8b572b571a5ba75
private theorem box30328_31_gram345_checked : box30328_31_gram345.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram333_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram345_run (by decide +kernel)

def box30328_31_gram333 : Tree 12 := .split 17 0x6372a172b271a05172b571a5a172b052b2713270712072b571a5a172b27172a07120 5 7 (-199853574764677) box30328_31_gram334 box30328_31_gram345
theorem box30328_31_gram333_checked : box30328_31_gram333.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram332_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram333_run box30328_31_gram333_left_eq box30328_31_gram333_right_eq box30328_31_gram334_checked box30328_31_gram345_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
