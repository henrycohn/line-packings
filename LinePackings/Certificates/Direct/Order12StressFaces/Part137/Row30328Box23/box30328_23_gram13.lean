module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_23_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram12_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_23_gram13_run0 : Option (Grid 12) := box30328_23_gram13_run0Rows.map Grid.ofRows
private theorem box30328_23_gram13_run0_eq : (box30328_23_gram12_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_23_gram13_run0 := by decide +kernel

private theorem box30328_23_gram13_run : box30328_23_gram12_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_23_gram13_run0 :=
  box30328_23_gram13_run0_eq

private def box30328_23_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram13_run0 0 0 0 7 (94359057447178) false).map Grid.toRows)
private def box30328_23_gram13_left : Option (Grid 12) := box30328_23_gram13_leftRows.map Grid.ofRows
private theorem box30328_23_gram13_left_eq : splitChild? row30328Orientation.signs box30328_23_gram13_run0 0 0 0 7 (94359057447178) false = box30328_23_gram13_left := by decide +kernel

private def box30328_23_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram13_run0 0 0 0 7 (94359057447178) true).map Grid.toRows)
private def box30328_23_gram13_right : Option (Grid 12) := box30328_23_gram13_rightRows.map Grid.ofRows
private theorem box30328_23_gram13_right_eq : splitChild? row30328Orientation.signs box30328_23_gram13_run0 0 0 0 7 (94359057447178) true = box30328_23_gram13_right := by decide +kernel

private def box30328_23_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram13_left.bind (run row30328Orientation.signs 2 0xa0727250))).map Grid.toRows)
private def box30328_23_gram14_run0 : Option (Grid 12) := box30328_23_gram14_run0Rows.map Grid.ofRows
private theorem box30328_23_gram14_run0_eq : (box30328_23_gram13_left.bind (run row30328Orientation.signs 2 0xa0727250)) = box30328_23_gram14_run0 := by decide +kernel

private theorem box30328_23_gram14_run : box30328_23_gram13_left.bind (run row30328Orientation.signs 2 0xa0727250) = box30328_23_gram14_run0 :=
  box30328_23_gram14_run0_eq

private def box30328_23_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram14_run0 0 0 5 7 (-187456383755066) false).map Grid.toRows)
private def box30328_23_gram14_left : Option (Grid 12) := box30328_23_gram14_leftRows.map Grid.ofRows
private theorem box30328_23_gram14_left_eq : splitChild? row30328Orientation.signs box30328_23_gram14_run0 0 0 5 7 (-187456383755066) false = box30328_23_gram14_left := by decide +kernel

private def box30328_23_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram14_run0 0 0 5 7 (-187456383755066) true).map Grid.toRows)
private def box30328_23_gram14_right : Option (Grid 12) := box30328_23_gram14_rightRows.map Grid.ofRows
private theorem box30328_23_gram14_right_eq : splitChild? row30328Orientation.signs box30328_23_gram14_run0 0 0 5 7 (-187456383755066) true = box30328_23_gram14_right := by decide +kernel

private def box30328_23_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram14_left.bind (run row30328Orientation.signs 32 0x53b731b7a372a0726072b071b3a0321031b7a372b3a0712031207210321031b7a372a072b3a02170321031b772b5a372a072b052b3a03270217071203120b210721072b5a372a072b052b271b07132707120721072b571a5b073b271a051b3a0a1207120721071a5b073a372a072a120712072b5b3a2a372a072b052b271a05132707120721071a5a1207120a072721071a5a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram15_run0 : Option (Grid 12) := box30328_23_gram15_run0Rows.map Grid.ofRows
private theorem box30328_23_gram15_run0_eq : (box30328_23_gram14_left.bind (run row30328Orientation.signs 32 0x53b731b7a372a0726072b071b3a0321031b7a372b3a0712031207210321031b7a372a072b3a02170321031b772b5a372a072b052b3a03270217071203120b210721072b5a372a072b052b271b07132707120721072b571a5b073b271a051b3a0a1207120721071a5b073a372a072a120712072b5b3a2a372a072b052b271a05132707120721071a5a1207120a072721071a5a051712072b5a1b5b2a5ba75)) = box30328_23_gram15_run0 := by decide +kernel

private def box30328_23_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram15_run0.bind (run row30328Orientation.signs 32 0x53b731b7a372a0726072b071b3a0321031b7a372b3a0712031207210321031b7a372a072b3a02170321031b772b5a372a072b052b3a03270217071203120b210721072b5a372a072b052b271b07132707120721072b571a5b073b271a051))).map Grid.toRows)
private def box30328_23_gram15_run32 : Option (Grid 12) := box30328_23_gram15_run32Rows.map Grid.ofRows
private theorem box30328_23_gram15_run32_eq : (box30328_23_gram15_run0.bind (run row30328Orientation.signs 32 0x53b731b7a372a0726072b071b3a0321031b7a372b3a0712031207210321031b7a372a072b3a02170321031b772b5a372a072b052b3a03270217071203120b210721072b5a372a072b052b271b07132707120721072b571a5b073b271a051)) = box30328_23_gram15_run32 := by decide +kernel

private def box30328_23_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram15_run32.bind (run row30328Orientation.signs 15 0x53b731b7a372a0726072b071b3a0321031b7a372b3a07120312072103210))).map Grid.toRows)
private def box30328_23_gram15_run64 : Option (Grid 12) := box30328_23_gram15_run64Rows.map Grid.ofRows
private theorem box30328_23_gram15_run64_eq : (box30328_23_gram15_run32.bind (run row30328Orientation.signs 15 0x53b731b7a372a0726072b071b3a0321031b7a372b3a07120312072103210)) = box30328_23_gram15_run64 := by decide +kernel

private theorem box30328_23_gram15_run : box30328_23_gram14_left.bind (run row30328Orientation.signs 79 0x53b731b7a372a0726072b071b3a0321031b7a372b3a0712031207210321031b7a372a072b3a02170321031b772b5a372a072b052b3a03270217071203120b210721072b5a372a072b052b271b07132707120721072b571a5b073b271a051b3a0a1207120721071a5b073a372a072a120712072b5b3a2a372a072b052b271a05132707120721071a5a1207120a072721071a5a051712072b5a1b5b2a5ba75) = box30328_23_gram15_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x53b731b7a372a0726072b071b3a0321031b7a372b3a0712031207210321031b7a372a072b3a02170321031b772b5a372a072b052b3a03270217071203120b210721072b5a372a072b052b271b07132707120721072b571a5b073b271a051b3a0a1207120721071a5b073a372a072a120712072b5b3a2a372a072b052b271a05132707120721071a5a1207120a072721071a5a051712072b5a1b5b2a5ba75 box30328_23_gram15_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x53b731b7a372a0726072b071b3a0321031b7a372b3a0712031207210321031b7a372a072b3a02170321031b772b5a372a072b052b3a03270217071203120b210721072b5a372a072b052b271b07132707120721072b571a5b073b271a051 box30328_23_gram15_run32_eq (box30328_23_gram15_run64_eq))

private def box30328_23_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram15_run64 0 0 0 5 (82972851789725) false).map Grid.toRows)
private def box30328_23_gram15_left : Option (Grid 12) := box30328_23_gram15_leftRows.map Grid.ofRows
private theorem box30328_23_gram15_left_eq : splitChild? row30328Orientation.signs box30328_23_gram15_run64 0 0 0 5 (82972851789725) false = box30328_23_gram15_left := by decide +kernel

private def box30328_23_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram15_run64 0 0 0 5 (82972851789725) true).map Grid.toRows)
private def box30328_23_gram15_right : Option (Grid 12) := box30328_23_gram15_rightRows.map Grid.ofRows
private theorem box30328_23_gram15_right_eq : splitChild? row30328Orientation.signs box30328_23_gram15_run64 0 0 0 5 (82972851789725) true = box30328_23_gram15_right := by decide +kernel

private def box30328_23_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram15_left.bind (run row30328Orientation.signs 1 0xa075))).map Grid.toRows)
private def box30328_23_gram16_run0 : Option (Grid 12) := box30328_23_gram16_run0Rows.map Grid.ofRows
private theorem box30328_23_gram16_run0_eq : (box30328_23_gram15_left.bind (run row30328Orientation.signs 1 0xa075)) = box30328_23_gram16_run0 := by decide +kernel

private theorem box30328_23_gram16_run : box30328_23_gram15_left.bind (run row30328Orientation.signs 1 0xa075) = box30328_23_gram16_run0 :=
  box30328_23_gram16_run0_eq

def box30328_23_gram16 : Tree 12 := .close 1 0xa075
private theorem box30328_23_gram16_checked : box30328_23_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram15_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram16_run (by decide +kernel)

private def box30328_23_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram15_right.bind (run row30328Orientation.signs 32 0x43616341643164a963b8865343a2a37263726172a6326532a43242717130532031207210321063b843b870b5b483748387538653a25343a2a372637287326532b071423131507130532031207210321063b843b853b782b6b3758653a253a372637265b0b2503150713065206320532031207210321053b7b0526052425165b0b3a031502150532031203210))).map Grid.toRows)
private def box30328_23_gram17_run0 : Option (Grid 12) := box30328_23_gram17_run0Rows.map Grid.ofRows
private theorem box30328_23_gram17_run0_eq : (box30328_23_gram15_right.bind (run row30328Orientation.signs 32 0x43616341643164a963b8865343a2a37263726172a6326532a43242717130532031207210321063b843b870b5b483748387538653a25343a2a372637287326532b071423131507130532031207210321063b843b853b782b6b3758653a253a372637265b0b2503150713065206320532031207210321053b7b0526052425165b0b3a031502150532031203210)) = box30328_23_gram17_run0 := by decide +kernel

private def box30328_23_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram17_run0.bind (run row30328Orientation.signs 32 0x43616341643164a963b8865343a2a37263726172a6326532a43242717130532031207210321063b843b870b5b483748387538653a25343a2a372637287326532b07142313150713053203120))).map Grid.toRows)
private def box30328_23_gram17_run32 : Option (Grid 12) := box30328_23_gram17_run32Rows.map Grid.ofRows
private theorem box30328_23_gram17_run32_eq : (box30328_23_gram17_run0.bind (run row30328Orientation.signs 32 0x43616341643164a963b8865343a2a37263726172a6326532a43242717130532031207210321063b843b870b5b483748387538653a25343a2a372637287326532b07142313150713053203120)) = box30328_23_gram17_run32 := by decide +kernel

private def box30328_23_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram17_run32.bind (run row30328Orientation.signs 6 0x43616341643164a963b88653))).map Grid.toRows)
private def box30328_23_gram17_run64 : Option (Grid 12) := box30328_23_gram17_run64Rows.map Grid.ofRows
private theorem box30328_23_gram17_run64_eq : (box30328_23_gram17_run32.bind (run row30328Orientation.signs 6 0x43616341643164a963b88653)) = box30328_23_gram17_run64 := by decide +kernel

private theorem box30328_23_gram17_run : box30328_23_gram15_right.bind (run row30328Orientation.signs 70 0x43616341643164a963b8865343a2a37263726172a6326532a43242717130532031207210321063b843b870b5b483748387538653a25343a2a372637287326532b071423131507130532031207210321063b843b853b782b6b3758653a253a372637265b0b2503150713065206320532031207210321053b7b0526052425165b0b3a031502150532031203210) = box30328_23_gram17_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x43616341643164a963b8865343a2a37263726172a6326532a43242717130532031207210321063b843b870b5b483748387538653a25343a2a372637287326532b071423131507130532031207210321063b843b853b782b6b3758653a253a372637265b0b2503150713065206320532031207210321053b7b0526052425165b0b3a031502150532031203210 box30328_23_gram17_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x43616341643164a963b8865343a2a37263726172a6326532a43242717130532031207210321063b843b870b5b483748387538653a25343a2a372637287326532b07142313150713053203120 box30328_23_gram17_run32_eq (box30328_23_gram17_run64_eq))

def box30328_23_gram17 : Tree 12 := .close 70 0x43616341643164a963b8865343a2a37263726172a6326532a43242717130532031207210321063b843b870b5b483748387538653a25343a2a372637287326532b071423131507130532031207210321063b843b853b782b6b3758653a253a372637265b0b2503150713065206320532031207210321053b7b0526052425165b0b3a031502150532031203210
private theorem box30328_23_gram17_checked : box30328_23_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram15_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram17_run (by decide +kernel)

def box30328_23_gram15 : Tree 12 := .split 79 0x53b731b7a372a0726072b071b3a0321031b7a372b3a0712031207210321031b7a372a072b3a02170321031b772b5a372a072b052b3a03270217071203120b210721072b5a372a072b052b271b07132707120721072b571a5b073b271a051b3a0a1207120721071a5b073a372a072a120712072b5b3a2a372a072b052b271a05132707120721071a5a1207120a072721071a5a051712072b5a1b5b2a5ba75 0 5 (82972851789725) box30328_23_gram16 box30328_23_gram17
private theorem box30328_23_gram15_checked : box30328_23_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram14_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram15_run box30328_23_gram15_left_eq box30328_23_gram15_right_eq box30328_23_gram16_checked box30328_23_gram17_checked

private def box30328_23_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram14_right.bind (run row30328Orientation.signs 10 0xa075a072a05172a0a0b7b0a772b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram18_run0 : Option (Grid 12) := box30328_23_gram18_run0Rows.map Grid.ofRows
private theorem box30328_23_gram18_run0_eq : (box30328_23_gram14_right.bind (run row30328Orientation.signs 10 0xa075a072a05172a0a0b7b0a772b5a1b5b2a5ba75)) = box30328_23_gram18_run0 := by decide +kernel

private theorem box30328_23_gram18_run : box30328_23_gram14_right.bind (run row30328Orientation.signs 10 0xa075a072a05172a0a0b7b0a772b5a1b5b2a5ba75) = box30328_23_gram18_run0 :=
  box30328_23_gram18_run0_eq

def box30328_23_gram18 : Tree 12 := .close 10 0xa075a072a05172a0a0b7b0a772b5a1b5b2a5ba75
private theorem box30328_23_gram18_checked : box30328_23_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram14_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram18_run (by decide +kernel)

def box30328_23_gram14 : Tree 12 := .split 2 0xa0727250 5 7 (-187456383755066) box30328_23_gram15 box30328_23_gram18
private theorem box30328_23_gram14_checked : box30328_23_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram13_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram14_run box30328_23_gram14_left_eq box30328_23_gram14_right_eq box30328_23_gram15_checked box30328_23_gram18_checked

private def box30328_23_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram13_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_23_gram19_run0 : Option (Grid 12) := box30328_23_gram19_run0Rows.map Grid.ofRows
private theorem box30328_23_gram19_run0_eq : (box30328_23_gram13_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_23_gram19_run0 := by decide +kernel

private theorem box30328_23_gram19_run : box30328_23_gram13_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_23_gram19_run0 :=
  box30328_23_gram19_run0_eq

private def box30328_23_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram19_run0 0 0 5 7 (-187456383755066) false).map Grid.toRows)
private def box30328_23_gram19_left : Option (Grid 12) := box30328_23_gram19_leftRows.map Grid.ofRows
private theorem box30328_23_gram19_left_eq : splitChild? row30328Orientation.signs box30328_23_gram19_run0 0 0 5 7 (-187456383755066) false = box30328_23_gram19_left := by decide +kernel

private def box30328_23_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram19_run0 0 0 5 7 (-187456383755066) true).map Grid.toRows)
private def box30328_23_gram19_right : Option (Grid 12) := box30328_23_gram19_rightRows.map Grid.ofRows
private theorem box30328_23_gram19_right_eq : splitChild? row30328Orientation.signs box30328_23_gram19_run0 0 0 5 7 (-187456383755066) true = box30328_23_gram19_right := by decide +kernel

private def box30328_23_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram19_left.bind (run row30328Orientation.signs 9 0x71a56372b052a051327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram20_run0 : Option (Grid 12) := box30328_23_gram20_run0Rows.map Grid.ofRows
private theorem box30328_23_gram20_run0_eq : (box30328_23_gram19_left.bind (run row30328Orientation.signs 9 0x71a56372b052a051327072b5a1b5b2a5ba75)) = box30328_23_gram20_run0 := by decide +kernel

private theorem box30328_23_gram20_run : box30328_23_gram19_left.bind (run row30328Orientation.signs 9 0x71a56372b052a051327072b5a1b5b2a5ba75) = box30328_23_gram20_run0 :=
  box30328_23_gram20_run0_eq

private def box30328_23_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram20_run0 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram20_left : Option (Grid 12) := box30328_23_gram20_leftRows.map Grid.ofRows
private theorem box30328_23_gram20_left_eq : splitChild? row30328Orientation.signs box30328_23_gram20_run0 0 0 0 7 (105745263104631) false = box30328_23_gram20_left := by decide +kernel

private def box30328_23_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram20_run0 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram20_right : Option (Grid 12) := box30328_23_gram20_rightRows.map Grid.ofRows
private theorem box30328_23_gram20_right_eq : splitChild? row30328Orientation.signs box30328_23_gram20_run0 0 0 0 7 (105745263104631) true = box30328_23_gram20_right := by decide +kernel

private def box30328_23_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram20_left.bind (run row30328Orientation.signs 32 0x80535320321031b78073873272108253713053203120321043b853b731b782b6b0738653b370b250312063b8b0738653b3a0637063205320a372605265b0b210321053b731b7b073b3a0b073a372a0726072b05274b1b3a0327071203120b210721071a5b073a051b3a03270a1207120721071a5b073a372a072a0513270a1207210b3a7a372a072327071207210))).map Grid.toRows)
private def box30328_23_gram21_run0 : Option (Grid 12) := box30328_23_gram21_run0Rows.map Grid.ofRows
private theorem box30328_23_gram21_run0_eq : (box30328_23_gram20_left.bind (run row30328Orientation.signs 32 0x80535320321031b78073873272108253713053203120321043b853b731b782b6b0738653b370b250312063b8b0738653b3a0637063205320a372605265b0b210321053b731b7b073b3a0b073a372a0726072b05274b1b3a0327071203120b210721071a5b073a051b3a03270a1207120721071a5b073a372a072a0513270a1207210b3a7a372a072327071207210)) = box30328_23_gram21_run0 := by decide +kernel

private def box30328_23_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram21_run0.bind (run row30328Orientation.signs 32 0x80535320321031b78073873272108253713053203120321043b853b731b782b6b0738653b370b250312063b8b0738653b3a0637063205320a372605265b0b210321053b731b7b073b3a0b073a372))).map Grid.toRows)
private def box30328_23_gram21_run32 : Option (Grid 12) := box30328_23_gram21_run32Rows.map Grid.ofRows
private theorem box30328_23_gram21_run32_eq : (box30328_23_gram21_run0.bind (run row30328Orientation.signs 32 0x80535320321031b78073873272108253713053203120321043b853b731b782b6b0738653b370b250312063b8b0738653b3a0637063205320a372605265b0b210321053b731b7b073b3a0b073a372)) = box30328_23_gram21_run32 := by decide +kernel

private def box30328_23_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram21_run32.bind (run row30328Orientation.signs 7 0x80535320321031b7807387327210))).map Grid.toRows)
private def box30328_23_gram21_run64 : Option (Grid 12) := box30328_23_gram21_run64Rows.map Grid.ofRows
private theorem box30328_23_gram21_run64_eq : (box30328_23_gram21_run32.bind (run row30328Orientation.signs 7 0x80535320321031b7807387327210)) = box30328_23_gram21_run64 := by decide +kernel

private theorem box30328_23_gram21_run : box30328_23_gram20_left.bind (run row30328Orientation.signs 71 0x80535320321031b78073873272108253713053203120321043b853b731b782b6b0738653b370b250312063b8b0738653b3a0637063205320a372605265b0b210321053b731b7b073b3a0b073a372a0726072b05274b1b3a0327071203120b210721071a5b073a051b3a03270a1207120721071a5b073a372a072a0513270a1207210b3a7a372a072327071207210) = box30328_23_gram21_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x80535320321031b78073873272108253713053203120321043b853b731b782b6b0738653b370b250312063b8b0738653b3a0637063205320a372605265b0b210321053b731b7b073b3a0b073a372a0726072b05274b1b3a0327071203120b210721071a5b073a051b3a03270a1207120721071a5b073a372a072a0513270a1207210b3a7a372a072327071207210 box30328_23_gram21_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x80535320321031b78073873272108253713053203120321043b853b731b782b6b0738653b370b250312063b8b0738653b3a0637063205320a372605265b0b210321053b731b7b073b3a0b073a372 box30328_23_gram21_run32_eq (box30328_23_gram21_run64_eq))

private def box30328_23_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram21_run64 0 0 0 5 (82972851789725) false).map Grid.toRows)
private def box30328_23_gram21_left : Option (Grid 12) := box30328_23_gram21_leftRows.map Grid.ofRows
private theorem box30328_23_gram21_left_eq : splitChild? row30328Orientation.signs box30328_23_gram21_run64 0 0 0 5 (82972851789725) false = box30328_23_gram21_left := by decide +kernel

private def box30328_23_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram21_run64 0 0 0 5 (82972851789725) true).map Grid.toRows)
private def box30328_23_gram21_right : Option (Grid 12) := box30328_23_gram21_rightRows.map Grid.ofRows
private theorem box30328_23_gram21_right_eq : splitChild? row30328Orientation.signs box30328_23_gram21_run64 0 0 0 5 (82972851789725) true = box30328_23_gram21_right := by decide +kernel

private def box30328_23_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram21_left.bind (run row30328Orientation.signs 4 0x70a5a075a053a372))).map Grid.toRows)
private def box30328_23_gram22_run0 : Option (Grid 12) := box30328_23_gram22_run0Rows.map Grid.ofRows
private theorem box30328_23_gram22_run0_eq : (box30328_23_gram21_left.bind (run row30328Orientation.signs 4 0x70a5a075a053a372)) = box30328_23_gram22_run0 := by decide +kernel

private theorem box30328_23_gram22_run : box30328_23_gram21_left.bind (run row30328Orientation.signs 4 0x70a5a075a053a372) = box30328_23_gram22_run0 :=
  box30328_23_gram22_run0_eq

def box30328_23_gram22 : Tree 12 := .close 4 0x70a5a075a053a372
private theorem box30328_23_gram22_checked : box30328_23_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram21_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram22_run (by decide +kernel)

private def box30328_23_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram21_right.bind (run row30328Orientation.signs 32 0x328442a34283a25343a24382a37242714231748071303120321043b88276b375b4837483807372638653a25343a2a3726372873276326532427142314031b3707130532031207210321063b882b67483b0528732425186b031502150))).map Grid.toRows)
private def box30328_23_gram23_run0 : Option (Grid 12) := box30328_23_gram23_run0Rows.map Grid.ofRows
private theorem box30328_23_gram23_run0_eq : (box30328_23_gram21_right.bind (run row30328Orientation.signs 32 0x328442a34283a25343a24382a37242714231748071303120321043b88276b375b4837483807372638653a25343a2a3726372873276326532427142314031b3707130532031207210321063b882b67483b0528732425186b031502150)) = box30328_23_gram23_run0 := by decide +kernel

private def box30328_23_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram23_run0.bind (run row30328Orientation.signs 14 0x328442a34283a25343a24382a37242714231748071303120321043b8))).map Grid.toRows)
private def box30328_23_gram23_run32 : Option (Grid 12) := box30328_23_gram23_run32Rows.map Grid.ofRows
private theorem box30328_23_gram23_run32_eq : (box30328_23_gram23_run0.bind (run row30328Orientation.signs 14 0x328442a34283a25343a24382a37242714231748071303120321043b8)) = box30328_23_gram23_run32 := by decide +kernel

private theorem box30328_23_gram23_run : box30328_23_gram21_right.bind (run row30328Orientation.signs 46 0x328442a34283a25343a24382a37242714231748071303120321043b88276b375b4837483807372638653a25343a2a3726372873276326532427142314031b3707130532031207210321063b882b67483b0528732425186b031502150) = box30328_23_gram23_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x328442a34283a25343a24382a37242714231748071303120321043b88276b375b4837483807372638653a25343a2a3726372873276326532427142314031b3707130532031207210321063b882b67483b0528732425186b031502150 box30328_23_gram23_run0_eq (box30328_23_gram23_run32_eq)

def box30328_23_gram23 : Tree 12 := .close 46 0x328442a34283a25343a24382a37242714231748071303120321043b88276b375b4837483807372638653a25343a2a3726372873276326532427142314031b3707130532031207210321063b882b67483b0528732425186b031502150
private theorem box30328_23_gram23_checked : box30328_23_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram21_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram23_run (by decide +kernel)

def box30328_23_gram21 : Tree 12 := .split 71 0x80535320321031b78073873272108253713053203120321043b853b731b782b6b0738653b370b250312063b8b0738653b3a0637063205320a372605265b0b210321053b731b7b073b3a0b073a372a0726072b05274b1b3a0327071203120b210721071a5b073a051b3a03270a1207120721071a5b073a372a072a0513270a1207210b3a7a372a072327071207210 0 5 (82972851789725) box30328_23_gram22 box30328_23_gram23
private theorem box30328_23_gram21_checked : box30328_23_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram20_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram21_run box30328_23_gram21_left_eq box30328_23_gram21_right_eq box30328_23_gram22_checked box30328_23_gram23_checked

private def box30328_23_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram20_right.bind (run row30328Orientation.signs 32 0x632032766073706263707260762063b860738653607265b06370726076205320321063b831a5658360738653a372607265b0b37063707260762053203120321063b831a5b07360738653a372607253203120321063b853b731b772b5865365b0b3a06370b250632053203120b210321053b731b7b0736572a372a0726072b052605265b0b3a0b210321031b772b571a5b073b052a051b3a0b2a0a12071203120b073b3a2a372a072607232707230))).map Grid.toRows)
private def box30328_23_gram24_run0 : Option (Grid 12) := box30328_23_gram24_run0Rows.map Grid.ofRows
private theorem box30328_23_gram24_run0_eq : (box30328_23_gram20_right.bind (run row30328Orientation.signs 32 0x632032766073706263707260762063b860738653607265b06370726076205320321063b831a5658360738653a372607265b0b37063707260762053203120321063b831a5b07360738653a372607253203120321063b853b731b772b5865365b0b3a06370b250632053203120b210321053b731b7b0736572a372a0726072b052605265b0b3a0b210321031b772b571a5b073b052a051b3a0b2a0a12071203120b073b3a2a372a072607232707230)) = box30328_23_gram24_run0 := by decide +kernel

private def box30328_23_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram24_run0.bind (run row30328Orientation.signs 32 0x632032766073706263707260762063b860738653607265b06370726076205320321063b831a5658360738653a372607265b0b37063707260762053203120321063b831a5b07360738653a372607253203120321063b853b731b772b5865365b0b3a06370b250632053203120b210))).map Grid.toRows)
private def box30328_23_gram24_run32 : Option (Grid 12) := box30328_23_gram24_run32Rows.map Grid.ofRows
private theorem box30328_23_gram24_run32_eq : (box30328_23_gram24_run0.bind (run row30328Orientation.signs 32 0x632032766073706263707260762063b860738653607265b06370726076205320321063b831a5658360738653a372607265b0b37063707260762053203120321063b831a5b07360738653a372607253203120321063b853b731b772b5865365b0b3a06370b250632053203120b210)) = box30328_23_gram24_run32 := by decide +kernel

private def box30328_23_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram24_run32.bind (run row30328Orientation.signs 23 0x632032766073706263707260762063b860738653607265b06370726076205320321063b831a5658360738653a372))).map Grid.toRows)
private def box30328_23_gram24_run64 : Option (Grid 12) := box30328_23_gram24_run64Rows.map Grid.ofRows
private theorem box30328_23_gram24_run64_eq : (box30328_23_gram24_run32.bind (run row30328Orientation.signs 23 0x632032766073706263707260762063b860738653607265b06370726076205320321063b831a5658360738653a372)) = box30328_23_gram24_run64 := by decide +kernel

private theorem box30328_23_gram24_run : box30328_23_gram20_right.bind (run row30328Orientation.signs 87 0x632032766073706263707260762063b860738653607265b06370726076205320321063b831a5658360738653a372607265b0b37063707260762053203120321063b831a5b07360738653a372607253203120321063b853b731b772b5865365b0b3a06370b250632053203120b210321053b731b7b0736572a372a0726072b052605265b0b3a0b210321031b772b571a5b073b052a051b3a0b2a0a12071203120b073b3a2a372a072607232707230) = box30328_23_gram24_run64 :=
  run_from_eq row30328Orientation.signs 32 55 0x632032766073706263707260762063b860738653607265b06370726076205320321063b831a5658360738653a372607265b0b37063707260762053203120321063b831a5b07360738653a372607253203120321063b853b731b772b5865365b0b3a06370b250632053203120b210321053b731b7b0736572a372a0726072b052605265b0b3a0b210321031b772b571a5b073b052a051b3a0b2a0a12071203120b073b3a2a372a072607232707230 box30328_23_gram24_run0_eq (run_from_eq row30328Orientation.signs 32 23 0x632032766073706263707260762063b860738653607265b06370726076205320321063b831a5658360738653a372607265b0b37063707260762053203120321063b831a5b07360738653a372607253203120321063b853b731b772b5865365b0b3a06370b250632053203120b210 box30328_23_gram24_run32_eq (box30328_23_gram24_run64_eq))

def box30328_23_gram24 : Tree 12 := .close 87 0x632032766073706263707260762063b860738653607265b06370726076205320321063b831a5658360738653a372607265b0b37063707260762053203120321063b831a5b07360738653a372607253203120321063b853b731b772b5865365b0b3a06370b250632053203120b210321053b731b7b0736572a372a0726072b052605265b0b3a0b210321031b772b571a5b073b052a051b3a0b2a0a12071203120b073b3a2a372a072607232707230
private theorem box30328_23_gram24_checked : box30328_23_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram20_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram24_run (by decide +kernel)

def box30328_23_gram20 : Tree 12 := .split 9 0x71a56372b052a051327072b5a1b5b2a5ba75 0 7 (105745263104631) box30328_23_gram21 box30328_23_gram24
private theorem box30328_23_gram20_checked : box30328_23_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram19_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram20_run box30328_23_gram20_left_eq box30328_23_gram20_right_eq box30328_23_gram21_checked box30328_23_gram24_checked

private def box30328_23_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram19_right.bind (run row30328Orientation.signs 6 0x71a5a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram25_run0 : Option (Grid 12) := box30328_23_gram25_run0Rows.map Grid.ofRows
private theorem box30328_23_gram25_run0_eq : (box30328_23_gram19_right.bind (run row30328Orientation.signs 6 0x71a5a05172b5a1b5b2a5ba75)) = box30328_23_gram25_run0 := by decide +kernel

private theorem box30328_23_gram25_run : box30328_23_gram19_right.bind (run row30328Orientation.signs 6 0x71a5a05172b5a1b5b2a5ba75) = box30328_23_gram25_run0 :=
  box30328_23_gram25_run0_eq

private def box30328_23_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram25_run0 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram25_left : Option (Grid 12) := box30328_23_gram25_leftRows.map Grid.ofRows
private theorem box30328_23_gram25_left_eq : splitChild? row30328Orientation.signs box30328_23_gram25_run0 0 0 0 7 (105745263104631) false = box30328_23_gram25_left := by decide +kernel

private def box30328_23_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram25_run0 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram25_right : Option (Grid 12) := box30328_23_gram25_rightRows.map Grid.ofRows
private theorem box30328_23_gram25_right_eq : splitChild? row30328Orientation.signs box30328_23_gram25_run0 0 0 0 7 (105745263104631) true = box30328_23_gram25_right := by decide +kernel

private def box30328_23_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram25_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727210))).map Grid.toRows)
private def box30328_23_gram26_run0 : Option (Grid 12) := box30328_23_gram26_run0Rows.map Grid.ofRows
private theorem box30328_23_gram26_run0_eq : (box30328_23_gram25_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727210)) = box30328_23_gram26_run0 := by decide +kernel

private theorem box30328_23_gram26_run : box30328_23_gram25_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727210) = box30328_23_gram26_run0 :=
  box30328_23_gram26_run0_eq

def box30328_23_gram26 : Tree 12 := .close 4 0x70a5a075a0727210
private theorem box30328_23_gram26_checked : box30328_23_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram25_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram26_run (by decide +kernel)

private def box30328_23_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram25_right.bind (run row30328Orientation.signs 23 0xb0a5b075a075b073a072b3a0721071a5b0a5b073b3a2a372a172a072a05132707120721071a5a120a07272307120))).map Grid.toRows)
private def box30328_23_gram27_run0 : Option (Grid 12) := box30328_23_gram27_run0Rows.map Grid.ofRows
private theorem box30328_23_gram27_run0_eq : (box30328_23_gram25_right.bind (run row30328Orientation.signs 23 0xb0a5b075a075b073a072b3a0721071a5b0a5b073b3a2a372a172a072a05132707120721071a5a120a07272307120)) = box30328_23_gram27_run0 := by decide +kernel

private theorem box30328_23_gram27_run : box30328_23_gram25_right.bind (run row30328Orientation.signs 23 0xb0a5b075a075b073a072b3a0721071a5b0a5b073b3a2a372a172a072a05132707120721071a5a120a07272307120) = box30328_23_gram27_run0 :=
  box30328_23_gram27_run0_eq

def box30328_23_gram27 : Tree 12 := .close 23 0xb0a5b075a075b073a072b3a0721071a5b0a5b073b3a2a372a172a072a05132707120721071a5a120a07272307120
private theorem box30328_23_gram27_checked : box30328_23_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram25_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram27_run (by decide +kernel)

def box30328_23_gram25 : Tree 12 := .split 6 0x71a5a05172b5a1b5b2a5ba75 0 7 (105745263104631) box30328_23_gram26 box30328_23_gram27
private theorem box30328_23_gram25_checked : box30328_23_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram19_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram25_run box30328_23_gram25_left_eq box30328_23_gram25_right_eq box30328_23_gram26_checked box30328_23_gram27_checked

def box30328_23_gram19 : Tree 12 := .split 1 0x7230 5 7 (-187456383755066) box30328_23_gram20 box30328_23_gram25
private theorem box30328_23_gram19_checked : box30328_23_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram13_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram19_run box30328_23_gram19_left_eq box30328_23_gram19_right_eq box30328_23_gram20_checked box30328_23_gram25_checked

def box30328_23_gram13 : Tree 12 := .split 3 0xb052a0512150 0 7 (94359057447178) box30328_23_gram14 box30328_23_gram19
theorem box30328_23_gram13_checked : box30328_23_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram12_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram13_run box30328_23_gram13_left_eq box30328_23_gram13_right_eq box30328_23_gram14_checked box30328_23_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
