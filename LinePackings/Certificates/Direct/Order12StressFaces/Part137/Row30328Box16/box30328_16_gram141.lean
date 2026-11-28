module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_16_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram140_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_16_gram141_run0 : Option (Grid 12) := box30328_16_gram141_run0Rows.map Grid.ofRows
private theorem box30328_16_gram141_run0_eq : (box30328_16_gram140_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_16_gram141_run0 := by decide +kernel

private theorem box30328_16_gram141_run : box30328_16_gram140_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_16_gram141_run0 :=
  box30328_16_gram141_run0_eq

private def box30328_16_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram141_run0 0 0 5 7 (-185323202973695) false).map Grid.toRows)
private def box30328_16_gram141_left : Option (Grid 12) := box30328_16_gram141_leftRows.map Grid.ofRows
private theorem box30328_16_gram141_left_eq : splitChild? row30328Orientation.signs box30328_16_gram141_run0 0 0 5 7 (-185323202973695) false = box30328_16_gram141_left := by decide +kernel

private def box30328_16_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram141_run0 0 0 5 7 (-185323202973695) true).map Grid.toRows)
private def box30328_16_gram141_right : Option (Grid 12) := box30328_16_gram141_rightRows.map Grid.ofRows
private theorem box30328_16_gram141_right_eq : splitChild? row30328Orientation.signs box30328_16_gram141_run0 0 0 5 7 (-185323202973695) true = box30328_16_gram141_right := by decide +kernel

private def box30328_16_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram141_left.bind (run row30328Orientation.signs 8 0xa0b5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram142_run0 : Option (Grid 12) := box30328_16_gram142_run0Rows.map Grid.ofRows
private theorem box30328_16_gram142_run0_eq : (box30328_16_gram141_left.bind (run row30328Orientation.signs 8 0xa0b5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_16_gram142_run0 := by decide +kernel

private theorem box30328_16_gram142_run : box30328_16_gram141_left.bind (run row30328Orientation.signs 8 0xa0b5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_16_gram142_run0 :=
  box30328_16_gram142_run0_eq

private def box30328_16_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram142_run0 0 0 0 7 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram142_left : Option (Grid 12) := box30328_16_gram142_leftRows.map Grid.ofRows
private theorem box30328_16_gram142_left_eq : splitChild? row30328Orientation.signs box30328_16_gram142_run0 0 0 0 7 (103035995500932) false = box30328_16_gram142_left := by decide +kernel

private def box30328_16_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram142_run0 0 0 0 7 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram142_right : Option (Grid 12) := box30328_16_gram142_rightRows.map Grid.ofRows
private theorem box30328_16_gram142_right_eq : splitChild? row30328Orientation.signs box30328_16_gram142_run0 0 0 0 7 (103035995500932) true = box30328_16_gram142_right := by decide +kernel

private def box30328_16_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram142_left.bind (run row30328Orientation.signs 17 0x43b8b073b37071a5b073a1b0b3a0b052a051a1b0b2a0a370b073a072b3a072a0a370))).map Grid.toRows)
private def box30328_16_gram143_run0 : Option (Grid 12) := box30328_16_gram143_run0Rows.map Grid.ofRows
private theorem box30328_16_gram143_run0_eq : (box30328_16_gram142_left.bind (run row30328Orientation.signs 17 0x43b8b073b37071a5b073a1b0b3a0b052a051a1b0b2a0a370b073a072b3a072a0a370)) = box30328_16_gram143_run0 := by decide +kernel

private theorem box30328_16_gram143_run : box30328_16_gram142_left.bind (run row30328Orientation.signs 17 0x43b8b073b37071a5b073a1b0b3a0b052a051a1b0b2a0a370b073a072b3a072a0a370) = box30328_16_gram143_run0 :=
  box30328_16_gram143_run0_eq

private def box30328_16_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram143_run0 0 0 0 5 (126123127244601) false).map Grid.toRows)
private def box30328_16_gram143_left : Option (Grid 12) := box30328_16_gram143_leftRows.map Grid.ofRows
private theorem box30328_16_gram143_left_eq : splitChild? row30328Orientation.signs box30328_16_gram143_run0 0 0 0 5 (126123127244601) false = box30328_16_gram143_left := by decide +kernel

private def box30328_16_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram143_run0 0 0 0 5 (126123127244601) true).map Grid.toRows)
private def box30328_16_gram143_right : Option (Grid 12) := box30328_16_gram143_rightRows.map Grid.ofRows
private theorem box30328_16_gram143_right_eq : splitChild? row30328Orientation.signs box30328_16_gram143_run0 0 0 0 5 (126123127244601) true = box30328_16_gram143_right := by decide +kernel

private def box30328_16_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram143_left.bind (run row30328Orientation.signs 24 0xa253a37272a0a253a372607242103210403172a0317053b731b787b3a07271b072a0b370b2503120b052a051b2502150))).map Grid.toRows)
private def box30328_16_gram144_run0 : Option (Grid 12) := box30328_16_gram144_run0Rows.map Grid.ofRows
private theorem box30328_16_gram144_run0_eq : (box30328_16_gram143_left.bind (run row30328Orientation.signs 24 0xa253a37272a0a253a372607242103210403172a0317053b731b787b3a07271b072a0b370b2503120b052a051b2502150)) = box30328_16_gram144_run0 := by decide +kernel

private theorem box30328_16_gram144_run : box30328_16_gram143_left.bind (run row30328Orientation.signs 24 0xa253a37272a0a253a372607242103210403172a0317053b731b787b3a07271b072a0b370b2503120b052a051b2502150) = box30328_16_gram144_run0 :=
  box30328_16_gram144_run0_eq

private def box30328_16_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram144_run0 0 0 5 7 (-196125645660569) false).map Grid.toRows)
private def box30328_16_gram144_left : Option (Grid 12) := box30328_16_gram144_leftRows.map Grid.ofRows
private theorem box30328_16_gram144_left_eq : splitChild? row30328Orientation.signs box30328_16_gram144_run0 0 0 5 7 (-196125645660569) false = box30328_16_gram144_left := by decide +kernel

private def box30328_16_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram144_run0 0 0 5 7 (-196125645660569) true).map Grid.toRows)
private def box30328_16_gram144_right : Option (Grid 12) := box30328_16_gram144_rightRows.map Grid.ofRows
private theorem box30328_16_gram144_right_eq : splitChild? row30328Orientation.signs box30328_16_gram144_run0 0 0 5 7 (-196125645660569) true = box30328_16_gram144_right := by decide +kernel

private def box30328_16_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram144_left.bind (run row30328Orientation.signs 32 0x914393a243a24382a372913292714271976174619361423174806370936031607630612064a961a963b8728682769184908474838073607392638653a253825397a293a253829872a3729372637291728762805260528732a6326532a432813293a063b882b692a672b565838653a253825397a290a2a3726372a6b065b0b2a07130321063b892a686738753a25365a263a2a672a3726372607274b1a6b0a1b03170823053b772b5a0b571a5ba7580738753))).map Grid.toRows)
private def box30328_16_gram145_run0 : Option (Grid 12) := box30328_16_gram145_run0Rows.map Grid.ofRows
private theorem box30328_16_gram145_run0_eq : (box30328_16_gram144_left.bind (run row30328Orientation.signs 32 0x914393a243a24382a372913292714271976174619361423174806370936031607630612064a961a963b8728682769184908474838073607392638653a253825397a293a253829872a3729372637291728762805260528732a6326532a432813293a063b882b692a672b565838653a253825397a290a2a3726372a6b065b0b2a07130321063b892a686738753a25365a263a2a672a3726372607274b1a6b0a1b03170823053b772b5a0b571a5ba7580738753)) = box30328_16_gram145_run0 := by decide +kernel

private def box30328_16_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram145_run0.bind (run row30328Orientation.signs 32 0x914393a243a24382a372913292714271976174619361423174806370936031607630612064a961a963b8728682769184908474838073607392638653a253825397a293a253829872a3729372637291728762805260528732a6326532a432813293a063b882b692a672b565838653a2538253))).map Grid.toRows)
private def box30328_16_gram145_run32 : Option (Grid 12) := box30328_16_gram145_run32Rows.map Grid.ofRows
private theorem box30328_16_gram145_run32_eq : (box30328_16_gram145_run0.bind (run row30328Orientation.signs 32 0x914393a243a24382a372913292714271976174619361423174806370936031607630612064a961a963b8728682769184908474838073607392638653a253825397a293a253829872a3729372637291728762805260528732a6326532a432813293a063b882b692a672b565838653a2538253)) = box30328_16_gram145_run32 := by decide +kernel

private def box30328_16_gram145_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram145_run32.bind (run row30328Orientation.signs 25 0x914393a243a24382a372913292714271976174619361423174806370936031607630612064a961a963b87286827691849084))).map Grid.toRows)
private def box30328_16_gram145_run64 : Option (Grid 12) := box30328_16_gram145_run64Rows.map Grid.ofRows
private theorem box30328_16_gram145_run64_eq : (box30328_16_gram145_run32.bind (run row30328Orientation.signs 25 0x914393a243a24382a372913292714271976174619361423174806370936031607630612064a961a963b87286827691849084)) = box30328_16_gram145_run64 := by decide +kernel

private theorem box30328_16_gram145_run : box30328_16_gram144_left.bind (run row30328Orientation.signs 89 0x914393a243a24382a372913292714271976174619361423174806370936031607630612064a961a963b8728682769184908474838073607392638653a253825397a293a253829872a3729372637291728762805260528732a6326532a432813293a063b882b692a672b565838653a253825397a290a2a3726372a6b065b0b2a07130321063b892a686738753a25365a263a2a672a3726372607274b1a6b0a1b03170823053b772b5a0b571a5ba7580738753) = box30328_16_gram145_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0x914393a243a24382a372913292714271976174619361423174806370936031607630612064a961a963b8728682769184908474838073607392638653a253825397a293a253829872a3729372637291728762805260528732a6326532a432813293a063b882b692a672b565838653a253825397a290a2a3726372a6b065b0b2a07130321063b892a686738753a25365a263a2a672a3726372607274b1a6b0a1b03170823053b772b5a0b571a5ba7580738753 box30328_16_gram145_run0_eq (run_from_eq row30328Orientation.signs 32 25 0x914393a243a24382a372913292714271976174619361423174806370936031607630612064a961a963b8728682769184908474838073607392638653a253825397a293a253829872a3729372637291728762805260528732a6326532a432813293a063b882b692a672b565838653a2538253 box30328_16_gram145_run32_eq (box30328_16_gram145_run64_eq))

def box30328_16_gram145 : Tree 12 := .close 89 0x914393a243a24382a372913292714271976174619361423174806370936031607630612064a961a963b8728682769184908474838073607392638653a253825397a293a253829872a3729372637291728762805260528732a6326532a432813293a063b882b692a672b565838653a253825397a290a2a3726372a6b065b0b2a07130321063b892a686738753a25365a263a2a672a3726372607274b1a6b0a1b03170823053b772b5a0b571a5ba7580738753
private theorem box30328_16_gram145_checked : box30328_16_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram144_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram145_run (by decide +kernel)

private def box30328_16_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram144_right.bind (run row30328Orientation.signs 16 0x653263b86583865363726532321063b88673875363723170721053b772b571a5))).map Grid.toRows)
private def box30328_16_gram146_run0 : Option (Grid 12) := box30328_16_gram146_run0Rows.map Grid.ofRows
private theorem box30328_16_gram146_run0_eq : (box30328_16_gram144_right.bind (run row30328Orientation.signs 16 0x653263b86583865363726532321063b88673875363723170721053b772b571a5)) = box30328_16_gram146_run0 := by decide +kernel

private theorem box30328_16_gram146_run : box30328_16_gram144_right.bind (run row30328Orientation.signs 16 0x653263b86583865363726532321063b88673875363723170721053b772b571a5) = box30328_16_gram146_run0 :=
  box30328_16_gram146_run0_eq

def box30328_16_gram146 : Tree 12 := .close 16 0x653263b86583865363726532321063b88673875363723170721053b772b571a5
private theorem box30328_16_gram146_checked : box30328_16_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram144_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram146_run (by decide +kernel)

def box30328_16_gram144 : Tree 12 := .split 24 0xa253a37272a0a253a372607242103210403172a0317053b731b787b3a07271b072a0b370b2503120b052a051b2502150 5 7 (-196125645660569) box30328_16_gram145 box30328_16_gram146
private theorem box30328_16_gram144_checked : box30328_16_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram143_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram144_run box30328_16_gram144_left_eq box30328_16_gram144_right_eq box30328_16_gram145_checked box30328_16_gram146_checked

private def box30328_16_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram143_right.bind (run row30328Orientation.signs 12 0x3210317031b787b3607271b0b3703120b052a051b2502150))).map Grid.toRows)
private def box30328_16_gram147_run0 : Option (Grid 12) := box30328_16_gram147_run0Rows.map Grid.ofRows
private theorem box30328_16_gram147_run0_eq : (box30328_16_gram143_right.bind (run row30328Orientation.signs 12 0x3210317031b787b3607271b0b3703120b052a051b2502150)) = box30328_16_gram147_run0 := by decide +kernel

private theorem box30328_16_gram147_run : box30328_16_gram143_right.bind (run row30328Orientation.signs 12 0x3210317031b787b3607271b0b3703120b052a051b2502150) = box30328_16_gram147_run0 :=
  box30328_16_gram147_run0_eq

private def box30328_16_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram147_run0 0 0 5 7 (-196125645660569) false).map Grid.toRows)
private def box30328_16_gram147_left : Option (Grid 12) := box30328_16_gram147_leftRows.map Grid.ofRows
private theorem box30328_16_gram147_left_eq : splitChild? row30328Orientation.signs box30328_16_gram147_run0 0 0 5 7 (-196125645660569) false = box30328_16_gram147_left := by decide +kernel

private def box30328_16_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram147_run0 0 0 5 7 (-196125645660569) true).map Grid.toRows)
private def box30328_16_gram147_right : Option (Grid 12) := box30328_16_gram147_rightRows.map Grid.ofRows
private theorem box30328_16_gram147_right_eq : splitChild? row30328Orientation.signs box30328_16_gram147_run0 0 0 5 7 (-196125645660569) true = box30328_16_gram147_right := by decide +kernel

private def box30328_16_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram147_left.bind (run row30328Orientation.signs 32 0x6051602121606520612061a9918460739872917281728732a6b0321063b882b692a68653825397a26052a6b065b0a1b0317063b853b792a6a0b571a5b0a5ba756583867382738753a253a6726572a372637260726570537072507150))).map Grid.toRows)
private def box30328_16_gram148_run0 : Option (Grid 12) := box30328_16_gram148_run0Rows.map Grid.ofRows
private theorem box30328_16_gram148_run0_eq : (box30328_16_gram147_left.bind (run row30328Orientation.signs 32 0x6051602121606520612061a9918460739872917281728732a6b0321063b882b692a68653825397a26052a6b065b0a1b0317063b853b792a6a0b571a5b0a5ba756583867382738753a253a6726572a372637260726570537072507150)) = box30328_16_gram148_run0 := by decide +kernel

private def box30328_16_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram148_run0.bind (run row30328Orientation.signs 14 0x6051602121606520612061a9918460739872917281728732a6b03210))).map Grid.toRows)
private def box30328_16_gram148_run32 : Option (Grid 12) := box30328_16_gram148_run32Rows.map Grid.ofRows
private theorem box30328_16_gram148_run32_eq : (box30328_16_gram148_run0.bind (run row30328Orientation.signs 14 0x6051602121606520612061a9918460739872917281728732a6b03210)) = box30328_16_gram148_run32 := by decide +kernel

private theorem box30328_16_gram148_run : box30328_16_gram147_left.bind (run row30328Orientation.signs 46 0x6051602121606520612061a9918460739872917281728732a6b0321063b882b692a68653825397a26052a6b065b0a1b0317063b853b792a6a0b571a5b0a5ba756583867382738753a253a6726572a372637260726570537072507150) = box30328_16_gram148_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x6051602121606520612061a9918460739872917281728732a6b0321063b882b692a68653825397a26052a6b065b0a1b0317063b853b792a6a0b571a5b0a5ba756583867382738753a253a6726572a372637260726570537072507150 box30328_16_gram148_run0_eq (box30328_16_gram148_run32_eq)

def box30328_16_gram148 : Tree 12 := .close 46 0x6051602121606520612061a9918460739872917281728732a6b0321063b882b692a68653825397a26052a6b065b0a1b0317063b853b792a6a0b571a5b0a5ba756583867382738753a253a6726572a372637260726570537072507150
private theorem box30328_16_gram148_checked : box30328_16_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram147_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram148_run (by decide +kernel)

private def box30328_16_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram147_right.bind (run row30328Orientation.signs 30 0x70636352605263b865838653637265b065a072a0321063b853b786738753a2536572a37263726072a6b072a0b370317053b772b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_16_gram149_run0 : Option (Grid 12) := box30328_16_gram149_run0Rows.map Grid.ofRows
private theorem box30328_16_gram149_run0_eq : (box30328_16_gram147_right.bind (run row30328Orientation.signs 30 0x70636352605263b865838653637265b065a072a0321063b853b786738753a2536572a37263726072a6b072a0b370317053b772b5a0b571a5b0a5ba75)) = box30328_16_gram149_run0 := by decide +kernel

private theorem box30328_16_gram149_run : box30328_16_gram147_right.bind (run row30328Orientation.signs 30 0x70636352605263b865838653637265b065a072a0321063b853b786738753a2536572a37263726072a6b072a0b370317053b772b5a0b571a5b0a5ba75) = box30328_16_gram149_run0 :=
  box30328_16_gram149_run0_eq

def box30328_16_gram149 : Tree 12 := .close 30 0x70636352605263b865838653637265b065a072a0321063b853b786738753a2536572a37263726072a6b072a0b370317053b772b5a0b571a5b0a5ba75
private theorem box30328_16_gram149_checked : box30328_16_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram147_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram149_run (by decide +kernel)

def box30328_16_gram147 : Tree 12 := .split 12 0x3210317031b787b3607271b0b3703120b052a051b2502150 5 7 (-196125645660569) box30328_16_gram148 box30328_16_gram149
private theorem box30328_16_gram147_checked : box30328_16_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram143_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram147_run box30328_16_gram147_left_eq box30328_16_gram147_right_eq box30328_16_gram148_checked box30328_16_gram149_checked

def box30328_16_gram143 : Tree 12 := .split 17 0x43b8b073b37071a5b073a1b0b3a0b052a051a1b0b2a0a370b073a072b3a072a0a370 0 5 (126123127244601) box30328_16_gram144 box30328_16_gram147
private theorem box30328_16_gram143_checked : box30328_16_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram142_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram143_run box30328_16_gram143_left_eq box30328_16_gram143_right_eq box30328_16_gram144_checked box30328_16_gram147_checked

private def box30328_16_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram142_right.bind (run row30328Orientation.signs 22 0x65a26072a6b072b56072b2a072a0b073b052a051a1b0b3a0b2a0b0738073b3a2a3726372a072327072507230))).map Grid.toRows)
private def box30328_16_gram150_run0 : Option (Grid 12) := box30328_16_gram150_run0Rows.map Grid.ofRows
private theorem box30328_16_gram150_run0_eq : (box30328_16_gram142_right.bind (run row30328Orientation.signs 22 0x65a26072a6b072b56072b2a072a0b073b052a051a1b0b3a0b2a0b0738073b3a2a3726372a072327072507230)) = box30328_16_gram150_run0 := by decide +kernel

private theorem box30328_16_gram150_run : box30328_16_gram142_right.bind (run row30328Orientation.signs 22 0x65a26072a6b072b56072b2a072a0b073b052a051a1b0b3a0b2a0b0738073b3a2a3726372a072327072507230) = box30328_16_gram150_run0 :=
  box30328_16_gram150_run0_eq

private def box30328_16_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram150_run0 0 0 0 5 (126123127244601) false).map Grid.toRows)
private def box30328_16_gram150_left : Option (Grid 12) := box30328_16_gram150_leftRows.map Grid.ofRows
private theorem box30328_16_gram150_left_eq : splitChild? row30328Orientation.signs box30328_16_gram150_run0 0 0 0 5 (126123127244601) false = box30328_16_gram150_left := by decide +kernel

private def box30328_16_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram150_run0 0 0 0 5 (126123127244601) true).map Grid.toRows)
private def box30328_16_gram150_right : Option (Grid 12) := box30328_16_gram150_rightRows.map Grid.ofRows
private theorem box30328_16_gram150_right_eq : splitChild? row30328Orientation.signs box30328_16_gram150_run0 0 0 0 5 (126123127244601) true = box30328_16_gram150_right := by decide +kernel

private def box30328_16_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram150_left.bind (run row30328Orientation.signs 32 0x5320321053763276317631a5768563856583856386535382873265b061b032a06370825076206520612063b880b68276807360738653a3728732653287b032a0873063b882b680b68653a372a072605265b0637063b853b76072605232a0b370865072b571a56572a372a072b052a05165b0b2502150))).map Grid.toRows)
private def box30328_16_gram151_run0 : Option (Grid 12) := box30328_16_gram151_run0Rows.map Grid.ofRows
private theorem box30328_16_gram151_run0_eq : (box30328_16_gram150_left.bind (run row30328Orientation.signs 32 0x5320321053763276317631a5768563856583856386535382873265b061b032a06370825076206520612063b880b68276807360738653a3728732653287b032a0873063b882b680b68653a372a072605265b0637063b853b76072605232a0b370865072b571a56572a372a072b052a05165b0b2502150)) = box30328_16_gram151_run0 := by decide +kernel

private def box30328_16_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram151_run0.bind (run row30328Orientation.signs 27 0x5320321053763276317631a5768563856583856386535382873265b061b032a06370825076206520612063b880b68276807360738653))).map Grid.toRows)
private def box30328_16_gram151_run32 : Option (Grid 12) := box30328_16_gram151_run32Rows.map Grid.ofRows
private theorem box30328_16_gram151_run32_eq : (box30328_16_gram151_run0.bind (run row30328Orientation.signs 27 0x5320321053763276317631a5768563856583856386535382873265b061b032a06370825076206520612063b880b68276807360738653)) = box30328_16_gram151_run32 := by decide +kernel

private theorem box30328_16_gram151_run : box30328_16_gram150_left.bind (run row30328Orientation.signs 59 0x5320321053763276317631a5768563856583856386535382873265b061b032a06370825076206520612063b880b68276807360738653a3728732653287b032a0873063b882b680b68653a372a072605265b0637063b853b76072605232a0b370865072b571a56572a372a072b052a05165b0b2502150) = box30328_16_gram151_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x5320321053763276317631a5768563856583856386535382873265b061b032a06370825076206520612063b880b68276807360738653a3728732653287b032a0873063b882b680b68653a372a072605265b0637063b853b76072605232a0b370865072b571a56572a372a072b052a05165b0b2502150 box30328_16_gram151_run0_eq (box30328_16_gram151_run32_eq)

def box30328_16_gram151 : Tree 12 := .close 59 0x5320321053763276317631a5768563856583856386535382873265b061b032a06370825076206520612063b880b68276807360738653a3728732653287b032a0873063b882b680b68653a372a072605265b0637063b853b76072605232a0b370865072b571a56572a372a072b052a05165b0b2502150
private theorem box30328_16_gram151_checked : box30328_16_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram150_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram151_run (by decide +kernel)

private def box30328_16_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram150_right.bind (run row30328Orientation.signs 21 0x63b886a065a0637053b787b3a853a3726052a6b032a0b370a6726572a372a072b052a05132a053707250))).map Grid.toRows)
private def box30328_16_gram152_run0 : Option (Grid 12) := box30328_16_gram152_run0Rows.map Grid.ofRows
private theorem box30328_16_gram152_run0_eq : (box30328_16_gram150_right.bind (run row30328Orientation.signs 21 0x63b886a065a0637053b787b3a853a3726052a6b032a0b370a6726572a372a072b052a05132a053707250)) = box30328_16_gram152_run0 := by decide +kernel

private theorem box30328_16_gram152_run : box30328_16_gram150_right.bind (run row30328Orientation.signs 21 0x63b886a065a0637053b787b3a853a3726052a6b032a0b370a6726572a372a072b052a05132a053707250) = box30328_16_gram152_run0 :=
  box30328_16_gram152_run0_eq

private def box30328_16_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram152_run0 0 0 5 7 (-196125645660569) false).map Grid.toRows)
private def box30328_16_gram152_left : Option (Grid 12) := box30328_16_gram152_leftRows.map Grid.ofRows
private theorem box30328_16_gram152_left_eq : splitChild? row30328Orientation.signs box30328_16_gram152_run0 0 0 5 7 (-196125645660569) false = box30328_16_gram152_left := by decide +kernel

private def box30328_16_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram152_run0 0 0 5 7 (-196125645660569) true).map Grid.toRows)
private def box30328_16_gram152_right : Option (Grid 12) := box30328_16_gram152_rightRows.map Grid.ofRows
private theorem box30328_16_gram152_right_eq : splitChild? row30328Orientation.signs box30328_16_gram152_run0 0 0 5 7 (-196125645660569) true = box30328_16_gram152_right := by decide +kernel

private def box30328_16_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram152_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_16_gram153_run0 : Option (Grid 12) := box30328_16_gram153_run0Rows.map Grid.ofRows
private theorem box30328_16_gram153_run0_eq : (box30328_16_gram152_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_16_gram153_run0 := by decide +kernel

private theorem box30328_16_gram153_run : box30328_16_gram152_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_16_gram153_run0 :=
  box30328_16_gram153_run0_eq

def box30328_16_gram153 : Tree 12 := .close 1 0x7150
private theorem box30328_16_gram153_checked : box30328_16_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram152_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram153_run (by decide +kernel)

private def box30328_16_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram152_right.bind (run row30328Orientation.signs 17 0x6073605263b865838653637265b032a086ba63b853b7a0b5b0a5ba75867387535370))).map Grid.toRows)
private def box30328_16_gram154_run0 : Option (Grid 12) := box30328_16_gram154_run0Rows.map Grid.ofRows
private theorem box30328_16_gram154_run0_eq : (box30328_16_gram152_right.bind (run row30328Orientation.signs 17 0x6073605263b865838653637265b032a086ba63b853b7a0b5b0a5ba75867387535370)) = box30328_16_gram154_run0 := by decide +kernel

private theorem box30328_16_gram154_run : box30328_16_gram152_right.bind (run row30328Orientation.signs 17 0x6073605263b865838653637265b032a086ba63b853b7a0b5b0a5ba75867387535370) = box30328_16_gram154_run0 :=
  box30328_16_gram154_run0_eq

def box30328_16_gram154 : Tree 12 := .close 17 0x6073605263b865838653637265b032a086ba63b853b7a0b5b0a5ba75867387535370
private theorem box30328_16_gram154_checked : box30328_16_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram152_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram154_run (by decide +kernel)

def box30328_16_gram152 : Tree 12 := .split 21 0x63b886a065a0637053b787b3a853a3726052a6b032a0b370a6726572a372a072b052a05132a053707250 5 7 (-196125645660569) box30328_16_gram153 box30328_16_gram154
private theorem box30328_16_gram152_checked : box30328_16_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram150_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram152_run box30328_16_gram152_left_eq box30328_16_gram152_right_eq box30328_16_gram153_checked box30328_16_gram154_checked

def box30328_16_gram150 : Tree 12 := .split 22 0x65a26072a6b072b56072b2a072a0b073b052a051a1b0b3a0b2a0b0738073b3a2a3726372a072327072507230 0 5 (126123127244601) box30328_16_gram151 box30328_16_gram152
private theorem box30328_16_gram150_checked : box30328_16_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram142_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram150_run box30328_16_gram150_left_eq box30328_16_gram150_right_eq box30328_16_gram151_checked box30328_16_gram152_checked

def box30328_16_gram142 : Tree 12 := .split 8 0xa0b5b0a5b052a051a8b5a1b5b2a5ba75 0 7 (103035995500932) box30328_16_gram143 box30328_16_gram150
private theorem box30328_16_gram142_checked : box30328_16_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram141_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram142_run box30328_16_gram142_left_eq box30328_16_gram142_right_eq box30328_16_gram143_checked box30328_16_gram150_checked

private def box30328_16_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram141_right.bind (run row30328Orientation.signs 8 0x72a0a0b571a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram155_run0 : Option (Grid 12) := box30328_16_gram155_run0Rows.map Grid.ofRows
private theorem box30328_16_gram155_run0_eq : (box30328_16_gram141_right.bind (run row30328Orientation.signs 8 0x72a0a0b571a5b052a051a1b5b2a5ba75)) = box30328_16_gram155_run0 := by decide +kernel

private theorem box30328_16_gram155_run : box30328_16_gram141_right.bind (run row30328Orientation.signs 8 0x72a0a0b571a5b052a051a1b5b2a5ba75) = box30328_16_gram155_run0 :=
  box30328_16_gram155_run0_eq

private def box30328_16_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram155_run0 0 0 0 7 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram155_left : Option (Grid 12) := box30328_16_gram155_leftRows.map Grid.ofRows
private theorem box30328_16_gram155_left_eq : splitChild? row30328Orientation.signs box30328_16_gram155_run0 0 0 0 7 (103035995500932) false = box30328_16_gram155_left := by decide +kernel

private def box30328_16_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram155_run0 0 0 0 7 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram155_right : Option (Grid 12) := box30328_16_gram155_rightRows.map Grid.ofRows
private theorem box30328_16_gram155_right_eq : splitChild? row30328Orientation.signs box30328_16_gram155_run0 0 0 0 7 (103035995500932) true = box30328_16_gram155_right := by decide +kernel

private def box30328_16_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram155_left.bind (run row30328Orientation.signs 32 0x806565838073856386536372876260527632653263b865838653825365b086a063b882a380a38673a853a672a37263726072b07171b065a072a08230a8b787b380738753a253a372a0726072b071a6b071b072a0b3705320321053b7a0726072b07171b072a0b370317031b772b571a5a072b052b271b071a051a1b071b0b3a072a0a370a072b052b271b071a051a1b071b072a0312072b571a5b073a172a072b052b27171b0b3a072a0a370b073b3a2a372a07272a0327071207210))).map Grid.toRows)
private def box30328_16_gram156_run0 : Option (Grid 12) := box30328_16_gram156_run0Rows.map Grid.ofRows
private theorem box30328_16_gram156_run0_eq : (box30328_16_gram155_left.bind (run row30328Orientation.signs 32 0x806565838073856386536372876260527632653263b865838653825365b086a063b882a380a38673a853a672a37263726072b07171b065a072a08230a8b787b380738753a253a372a0726072b071a6b071b072a0b3705320321053b7a0726072b07171b072a0b370317031b772b571a5a072b052b271b071a051a1b071b0b3a072a0a370a072b052b271b071a051a1b071b072a0312072b571a5b073a172a072b052b27171b0b3a072a0a370b073b3a2a372a07272a0327071207210)) = box30328_16_gram156_run0 := by decide +kernel

private def box30328_16_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram156_run0.bind (run row30328Orientation.signs 32 0x806565838073856386536372876260527632653263b865838653825365b086a063b882a380a38673a853a672a37263726072b07171b065a072a08230a8b787b380738753a253a372a0726072b071a6b071b072a0b3705320321053b7a0726072b07171b072a0b370317031b772b571a5a072b052b271b071a051a1b0))).map Grid.toRows)
private def box30328_16_gram156_run32 : Option (Grid 12) := box30328_16_gram156_run32Rows.map Grid.ofRows
private theorem box30328_16_gram156_run32_eq : (box30328_16_gram156_run0.bind (run row30328Orientation.signs 32 0x806565838073856386536372876260527632653263b865838653825365b086a063b882a380a38673a853a672a37263726072b07171b065a072a08230a8b787b380738753a253a372a0726072b071a6b071b072a0b3705320321053b7a0726072b07171b072a0b370317031b772b571a5a072b052b271b071a051a1b0)) = box30328_16_gram156_run32 := by decide +kernel

private def box30328_16_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram156_run32.bind (run row30328Orientation.signs 30 0x806565838073856386536372876260527632653263b865838653825365b086a063b882a380a38673a853a672a37263726072b07171b065a072a08230))).map Grid.toRows)
private def box30328_16_gram156_run64 : Option (Grid 12) := box30328_16_gram156_run64Rows.map Grid.ofRows
private theorem box30328_16_gram156_run64_eq : (box30328_16_gram156_run32.bind (run row30328Orientation.signs 30 0x806565838073856386536372876260527632653263b865838653825365b086a063b882a380a38673a853a672a37263726072b07171b065a072a08230)) = box30328_16_gram156_run64 := by decide +kernel

private theorem box30328_16_gram156_run : box30328_16_gram155_left.bind (run row30328Orientation.signs 94 0x806565838073856386536372876260527632653263b865838653825365b086a063b882a380a38673a853a672a37263726072b07171b065a072a08230a8b787b380738753a253a372a0726072b071a6b071b072a0b3705320321053b7a0726072b07171b072a0b370317031b772b571a5a072b052b271b071a051a1b071b0b3a072a0a370a072b052b271b071a051a1b071b072a0312072b571a5b073a172a072b052b27171b0b3a072a0a370b073b3a2a372a07272a0327071207210) = box30328_16_gram156_run64 :=
  run_from_eq row30328Orientation.signs 32 62 0x806565838073856386536372876260527632653263b865838653825365b086a063b882a380a38673a853a672a37263726072b07171b065a072a08230a8b787b380738753a253a372a0726072b071a6b071b072a0b3705320321053b7a0726072b07171b072a0b370317031b772b571a5a072b052b271b071a051a1b071b0b3a072a0a370a072b052b271b071a051a1b071b072a0312072b571a5b073a172a072b052b27171b0b3a072a0a370b073b3a2a372a07272a0327071207210 box30328_16_gram156_run0_eq (run_from_eq row30328Orientation.signs 32 30 0x806565838073856386536372876260527632653263b865838653825365b086a063b882a380a38673a853a672a37263726072b07171b065a072a08230a8b787b380738753a253a372a0726072b071a6b071b072a0b3705320321053b7a0726072b07171b072a0b370317031b772b571a5a072b052b271b071a051a1b0 box30328_16_gram156_run32_eq (box30328_16_gram156_run64_eq))

def box30328_16_gram156 : Tree 12 := .close 94 0x806565838073856386536372876260527632653263b865838653825365b086a063b882a380a38673a853a672a37263726072b07171b065a072a08230a8b787b380738753a253a372a0726072b071a6b071b072a0b3705320321053b7a0726072b07171b072a0b370317031b772b571a5a072b052b271b071a051a1b071b0b3a072a0a370a072b052b271b071a051a1b071b072a0312072b571a5b073a172a072b052b27171b0b3a072a0a370b073b3a2a372a07272a0327071207210
private theorem box30328_16_gram156_checked : box30328_16_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram155_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram156_run (by decide +kernel)

private def box30328_16_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram155_right.bind (run row30328Orientation.signs 32 0x65a2a253a37282305320321080738753317053b731b7b073a072607271b0b3a071a5b073a372b052a051a1b0b3a0b2a072a032a0b073b052a051a1b0b3a0b2a03120b073b3a2a372a07232707230))).map Grid.toRows)
private def box30328_16_gram157_run0 : Option (Grid 12) := box30328_16_gram157_run0Rows.map Grid.ofRows
private theorem box30328_16_gram157_run0_eq : (box30328_16_gram155_right.bind (run row30328Orientation.signs 32 0x65a2a253a37282305320321080738753317053b731b7b073a072607271b0b3a071a5b073a372b052a051a1b0b3a0b2a072a032a0b073b052a051a1b0b3a0b2a03120b073b3a2a372a07232707230)) = box30328_16_gram157_run0 := by decide +kernel

private def box30328_16_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram157_run0.bind (run row30328Orientation.signs 7 0x65a2a253a3728230532032108073))).map Grid.toRows)
private def box30328_16_gram157_run32 : Option (Grid 12) := box30328_16_gram157_run32Rows.map Grid.ofRows
private theorem box30328_16_gram157_run32_eq : (box30328_16_gram157_run0.bind (run row30328Orientation.signs 7 0x65a2a253a3728230532032108073)) = box30328_16_gram157_run32 := by decide +kernel

private theorem box30328_16_gram157_run : box30328_16_gram155_right.bind (run row30328Orientation.signs 39 0x65a2a253a37282305320321080738753317053b731b7b073a072607271b0b3a071a5b073a372b052a051a1b0b3a0b2a072a032a0b073b052a051a1b0b3a0b2a03120b073b3a2a372a07232707230) = box30328_16_gram157_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x65a2a253a37282305320321080738753317053b731b7b073a072607271b0b3a071a5b073a372b052a051a1b0b3a0b2a072a032a0b073b052a051a1b0b3a0b2a03120b073b3a2a372a07232707230 box30328_16_gram157_run0_eq (box30328_16_gram157_run32_eq)

private def box30328_16_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram157_run32 0 0 0 5 (126123127244601) false).map Grid.toRows)
private def box30328_16_gram157_left : Option (Grid 12) := box30328_16_gram157_leftRows.map Grid.ofRows
private theorem box30328_16_gram157_left_eq : splitChild? row30328Orientation.signs box30328_16_gram157_run32 0 0 0 5 (126123127244601) false = box30328_16_gram157_left := by decide +kernel

private def box30328_16_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram157_run32 0 0 0 5 (126123127244601) true).map Grid.toRows)
private def box30328_16_gram157_right : Option (Grid 12) := box30328_16_gram157_rightRows.map Grid.ofRows
private theorem box30328_16_gram157_right_eq : splitChild? row30328Orientation.signs box30328_16_gram157_run32 0 0 0 5 (126123127244601) true = box30328_16_gram157_right := by decide +kernel

private def box30328_16_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram157_left.bind (run row30328Orientation.signs 26 0x653263b865838653637265b072a0865063205320321080738753a2536572a0726072b0526052a05165b072a0b250a15021505320))).map Grid.toRows)
private def box30328_16_gram158_run0 : Option (Grid 12) := box30328_16_gram158_run0Rows.map Grid.ofRows
private theorem box30328_16_gram158_run0_eq : (box30328_16_gram157_left.bind (run row30328Orientation.signs 26 0x653263b865838653637265b072a0865063205320321080738753a2536572a0726072b0526052a05165b072a0b250a15021505320)) = box30328_16_gram158_run0 := by decide +kernel

private theorem box30328_16_gram158_run : box30328_16_gram157_left.bind (run row30328Orientation.signs 26 0x653263b865838653637265b072a0865063205320321080738753a2536572a0726072b0526052a05165b072a0b250a15021505320) = box30328_16_gram158_run0 :=
  box30328_16_gram158_run0_eq

def box30328_16_gram158 : Tree 12 := .close 26 0x653263b865838653637265b072a0865063205320321080738753a2536572a0726072b0526052a05165b072a0b250a15021505320
private theorem box30328_16_gram158_checked : box30328_16_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram157_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram158_run (by decide +kernel)

private def box30328_16_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram157_right.bind (run row30328Orientation.signs 32 0x827676838673827363728762873272a063b882b6a253a37286a0b2a0a8538253a0726072805272a053103210a8b787b38753a2538253a672b370532031203210a372a072b052a051a1b072a02150))).map Grid.toRows)
private def box30328_16_gram159_run0 : Option (Grid 12) := box30328_16_gram159_run0Rows.map Grid.ofRows
private theorem box30328_16_gram159_run0_eq : (box30328_16_gram157_right.bind (run row30328Orientation.signs 32 0x827676838673827363728762873272a063b882b6a253a37286a0b2a0a8538253a0726072805272a053103210a8b787b38753a2538253a672b370532031203210a372a072b052a051a1b072a02150)) = box30328_16_gram159_run0 := by decide +kernel

private def box30328_16_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram159_run0.bind (run row30328Orientation.signs 7 0x8276768386738273637287628732))).map Grid.toRows)
private def box30328_16_gram159_run32 : Option (Grid 12) := box30328_16_gram159_run32Rows.map Grid.ofRows
private theorem box30328_16_gram159_run32_eq : (box30328_16_gram159_run0.bind (run row30328Orientation.signs 7 0x8276768386738273637287628732)) = box30328_16_gram159_run32 := by decide +kernel

private theorem box30328_16_gram159_run : box30328_16_gram157_right.bind (run row30328Orientation.signs 39 0x827676838673827363728762873272a063b882b6a253a37286a0b2a0a8538253a0726072805272a053103210a8b787b38753a2538253a672b370532031203210a372a072b052a051a1b072a02150) = box30328_16_gram159_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x827676838673827363728762873272a063b882b6a253a37286a0b2a0a8538253a0726072805272a053103210a8b787b38753a2538253a672b370532031203210a372a072b052a051a1b072a02150 box30328_16_gram159_run0_eq (box30328_16_gram159_run32_eq)

def box30328_16_gram159 : Tree 12 := .close 39 0x827676838673827363728762873272a063b882b6a253a37286a0b2a0a8538253a0726072805272a053103210a8b787b38753a2538253a672b370532031203210a372a072b052a051a1b072a02150
private theorem box30328_16_gram159_checked : box30328_16_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram157_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram159_run (by decide +kernel)

def box30328_16_gram157 : Tree 12 := .split 39 0x65a2a253a37282305320321080738753317053b731b7b073a072607271b0b3a071a5b073a372b052a051a1b0b3a0b2a072a032a0b073b052a051a1b0b3a0b2a03120b073b3a2a372a07232707230 0 5 (126123127244601) box30328_16_gram158 box30328_16_gram159
private theorem box30328_16_gram157_checked : box30328_16_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram155_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram157_run box30328_16_gram157_left_eq box30328_16_gram157_right_eq box30328_16_gram158_checked box30328_16_gram159_checked

def box30328_16_gram155 : Tree 12 := .split 8 0x72a0a0b571a5b052a051a1b5b2a5ba75 0 7 (103035995500932) box30328_16_gram156 box30328_16_gram157
private theorem box30328_16_gram155_checked : box30328_16_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram141_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram155_run box30328_16_gram155_left_eq box30328_16_gram155_right_eq box30328_16_gram156_checked box30328_16_gram157_checked

def box30328_16_gram141 : Tree 12 := .split 1 0x2150 5 7 (-185323202973695) box30328_16_gram142 box30328_16_gram155
theorem box30328_16_gram141_checked : box30328_16_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram140_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram141_run box30328_16_gram141_left_eq box30328_16_gram141_right_eq box30328_16_gram142_checked box30328_16_gram155_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
