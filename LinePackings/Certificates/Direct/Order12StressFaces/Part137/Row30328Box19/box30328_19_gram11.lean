module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_19_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram10_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_19_gram11_run0 : Option (Grid 12) := box30328_19_gram11_run0Rows.map Grid.ofRows
private theorem box30328_19_gram11_run0_eq : (box30328_19_gram10_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_19_gram11_run0 := by decide +kernel

private theorem box30328_19_gram11_run : box30328_19_gram10_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_19_gram11_run0 :=
  box30328_19_gram11_run0_eq

private def box30328_19_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram11_run0 0 0 0 7 (92719166090920) false).map Grid.toRows)
private def box30328_19_gram11_left : Option (Grid 12) := box30328_19_gram11_leftRows.map Grid.ofRows
private theorem box30328_19_gram11_left_eq : splitChild? row30328Orientation.signs box30328_19_gram11_run0 0 0 0 7 (92719166090920) false = box30328_19_gram11_left := by decide +kernel

private def box30328_19_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram11_run0 0 0 0 7 (92719166090920) true).map Grid.toRows)
private def box30328_19_gram11_right : Option (Grid 12) := box30328_19_gram11_rightRows.map Grid.ofRows
private theorem box30328_19_gram11_right_eq : splitChild? row30328Orientation.signs box30328_19_gram11_run0 0 0 0 7 (92719166090920) true = box30328_19_gram11_right := by decide +kernel

private theorem box30328_19_gram12_run : box30328_19_gram11_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram11_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram11_left

private def box30328_19_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram11_left 0 0 5 7 (-186226320703543) false).map Grid.toRows)
private def box30328_19_gram12_left : Option (Grid 12) := box30328_19_gram12_leftRows.map Grid.ofRows
private theorem box30328_19_gram12_left_eq : splitChild? row30328Orientation.signs box30328_19_gram11_left 0 0 5 7 (-186226320703543) false = box30328_19_gram12_left := by decide +kernel

private def box30328_19_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram11_left 0 0 5 7 (-186226320703543) true).map Grid.toRows)
private def box30328_19_gram12_right : Option (Grid 12) := box30328_19_gram12_rightRows.map Grid.ofRows
private theorem box30328_19_gram12_right_eq : splitChild? row30328Orientation.signs box30328_19_gram11_left 0 0 5 7 (-186226320703543) true = box30328_19_gram12_right := by decide +kernel

private def box30328_19_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram12_left.bind (run row30328Orientation.signs 32 0x70a5a075a053a37253207210321053b750b770b5b052b071b3a0217031b750b772b570b571a5a372a072b052b271b071a051b3a03270a12071203120721072b571a5b073b3a2a372a072b052b271a0513270a1207120721071a5a072a0517120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_19_gram13_run0 : Option (Grid 12) := box30328_19_gram13_run0Rows.map Grid.ofRows
private theorem box30328_19_gram13_run0_eq : (box30328_19_gram12_left.bind (run row30328Orientation.signs 32 0x70a5a075a053a37253207210321053b750b770b5b052b071b3a0217031b750b772b570b571a5a372a072b052b271b071a051b3a03270a12071203120721072b571a5b073b3a2a372a072b052b271a0513270a1207120721071a5a072a0517120721072b5a1b5b2a571a5ba75)) = box30328_19_gram13_run0 := by decide +kernel

private def box30328_19_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram13_run0.bind (run row30328Orientation.signs 22 0x70a5a075a053a37253207210321053b750b770b5b052b071b3a0217031b750b772b570b571a5a372a072b052))).map Grid.toRows)
private def box30328_19_gram13_run32 : Option (Grid 12) := box30328_19_gram13_run32Rows.map Grid.ofRows
private theorem box30328_19_gram13_run32_eq : (box30328_19_gram13_run0.bind (run row30328Orientation.signs 22 0x70a5a075a053a37253207210321053b750b770b5b052b071b3a0217031b750b772b570b571a5a372a072b052)) = box30328_19_gram13_run32 := by decide +kernel

private theorem box30328_19_gram13_run : box30328_19_gram12_left.bind (run row30328Orientation.signs 54 0x70a5a075a053a37253207210321053b750b770b5b052b071b3a0217031b750b772b570b571a5a372a072b052b271b071a051b3a03270a12071203120721072b571a5b073b3a2a372a072b052b271a0513270a1207120721071a5a072a0517120721072b5a1b5b2a571a5ba75) = box30328_19_gram13_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x70a5a075a053a37253207210321053b750b770b5b052b071b3a0217031b750b772b570b571a5a372a072b052b271b071a051b3a03270a12071203120721072b571a5b073b3a2a372a072b052b271a0513270a1207120721071a5a072a0517120721072b5a1b5b2a571a5ba75 box30328_19_gram13_run0_eq (box30328_19_gram13_run32_eq)

def box30328_19_gram13 : Tree 12 := .close 54 0x70a5a075a053a37253207210321053b750b770b5b052b071b3a0217031b750b772b570b571a5a372a072b052b271b071a051b3a03270a12071203120721072b571a5b073b3a2a372a072b052b271a0513270a1207120721071a5a072a0517120721072b5a1b5b2a571a5ba75
private theorem box30328_19_gram13_checked : box30328_19_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram12_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram13_run (by decide +kernel)

private def box30328_19_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram12_right.bind (run row30328Orientation.signs 7 0xa075a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram14_run0 : Option (Grid 12) := box30328_19_gram14_run0Rows.map Grid.ofRows
private theorem box30328_19_gram14_run0_eq : (box30328_19_gram12_right.bind (run row30328Orientation.signs 7 0xa075a072a05172b5a1b5b2a5ba75)) = box30328_19_gram14_run0 := by decide +kernel

private theorem box30328_19_gram14_run : box30328_19_gram12_right.bind (run row30328Orientation.signs 7 0xa075a072a05172b5a1b5b2a5ba75) = box30328_19_gram14_run0 :=
  box30328_19_gram14_run0_eq

def box30328_19_gram14 : Tree 12 := .close 7 0xa075a072a05172b5a1b5b2a5ba75
private theorem box30328_19_gram14_checked : box30328_19_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram12_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram14_run (by decide +kernel)

def box30328_19_gram12 : Tree 12 := .split 0 0x0 5 7 (-186226320703543) box30328_19_gram13 box30328_19_gram14
private theorem box30328_19_gram12_checked : box30328_19_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram11_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram12_run box30328_19_gram12_left_eq box30328_19_gram12_right_eq box30328_19_gram13_checked box30328_19_gram14_checked

private def box30328_19_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram11_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_19_gram15_run0 : Option (Grid 12) := box30328_19_gram15_run0Rows.map Grid.ofRows
private theorem box30328_19_gram15_run0_eq : (box30328_19_gram11_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_19_gram15_run0 := by decide +kernel

private theorem box30328_19_gram15_run : box30328_19_gram11_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_19_gram15_run0 :=
  box30328_19_gram15_run0_eq

private def box30328_19_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram15_run0 0 0 5 7 (-186226320703543) false).map Grid.toRows)
private def box30328_19_gram15_left : Option (Grid 12) := box30328_19_gram15_leftRows.map Grid.ofRows
private theorem box30328_19_gram15_left_eq : splitChild? row30328Orientation.signs box30328_19_gram15_run0 0 0 5 7 (-186226320703543) false = box30328_19_gram15_left := by decide +kernel

private def box30328_19_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram15_run0 0 0 5 7 (-186226320703543) true).map Grid.toRows)
private def box30328_19_gram15_right : Option (Grid 12) := box30328_19_gram15_rightRows.map Grid.ofRows
private theorem box30328_19_gram15_right_eq : splitChild? row30328Orientation.signs box30328_19_gram15_run0 0 0 5 7 (-186226320703543) true = box30328_19_gram15_right := by decide +kernel

private def box30328_19_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram15_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram16_run0 : Option (Grid 12) := box30328_19_gram16_run0Rows.map Grid.ofRows
private theorem box30328_19_gram16_run0_eq : (box30328_19_gram15_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_19_gram16_run0 := by decide +kernel

private theorem box30328_19_gram16_run : box30328_19_gram15_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_19_gram16_run0 :=
  box30328_19_gram16_run0_eq

private def box30328_19_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram16_run0 0 0 0 5 (81242858479228) false).map Grid.toRows)
private def box30328_19_gram16_left : Option (Grid 12) := box30328_19_gram16_leftRows.map Grid.ofRows
private theorem box30328_19_gram16_left_eq : splitChild? row30328Orientation.signs box30328_19_gram16_run0 0 0 0 5 (81242858479228) false = box30328_19_gram16_left := by decide +kernel

private def box30328_19_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram16_run0 0 0 0 5 (81242858479228) true).map Grid.toRows)
private def box30328_19_gram16_right : Option (Grid 12) := box30328_19_gram16_rightRows.map Grid.ofRows
private theorem box30328_19_gram16_right_eq : splitChild? row30328Orientation.signs box30328_19_gram16_run0 0 0 0 5 (81242858479228) true = box30328_19_gram16_right := by decide +kernel

private def box30328_19_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram16_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_19_gram17_run0 : Option (Grid 12) := box30328_19_gram17_run0Rows.map Grid.ofRows
private theorem box30328_19_gram17_run0_eq : (box30328_19_gram16_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_19_gram17_run0 := by decide +kernel

private theorem box30328_19_gram17_run : box30328_19_gram16_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_19_gram17_run0 :=
  box30328_19_gram17_run0_eq

private def box30328_19_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram17_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram17_left : Option (Grid 12) := box30328_19_gram17_leftRows.map Grid.ofRows
private theorem box30328_19_gram17_left_eq : splitChild? row30328Orientation.signs box30328_19_gram17_run0 0 0 0 7 (104195473702612) false = box30328_19_gram17_left := by decide +kernel

private def box30328_19_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram17_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram17_right : Option (Grid 12) := box30328_19_gram17_rightRows.map Grid.ofRows
private theorem box30328_19_gram17_right_eq : splitChild? row30328Orientation.signs box30328_19_gram17_run0 0 0 0 7 (104195473702612) true = box30328_19_gram17_right := by decide +kernel

private def box30328_19_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram17_left.bind (run row30328Orientation.signs 8 0x70a5a075a072721071a5a17271207210))).map Grid.toRows)
private def box30328_19_gram18_run0 : Option (Grid 12) := box30328_19_gram18_run0Rows.map Grid.ofRows
private theorem box30328_19_gram18_run0_eq : (box30328_19_gram17_left.bind (run row30328Orientation.signs 8 0x70a5a075a072721071a5a17271207210)) = box30328_19_gram18_run0 := by decide +kernel

private theorem box30328_19_gram18_run : box30328_19_gram17_left.bind (run row30328Orientation.signs 8 0x70a5a075a072721071a5a17271207210) = box30328_19_gram18_run0 :=
  box30328_19_gram18_run0_eq

def box30328_19_gram18 : Tree 12 := .close 8 0x70a5a075a072721071a5a17271207210
private theorem box30328_19_gram18_checked : box30328_19_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram17_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram18_run (by decide +kernel)

private def box30328_19_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram17_right.bind (run row30328Orientation.signs 32 0x65808560865080536072605276b165b061b071306520532031207210321053b731b780b671a5b0738653617260726352b052605265b0b3a072a06370865065205320a12071203120b21053b7b3a7b0738073b3a2a3726372a072607232707230))).map Grid.toRows)
private def box30328_19_gram19_run0 : Option (Grid 12) := box30328_19_gram19_run0Rows.map Grid.ofRows
private theorem box30328_19_gram19_run0_eq : (box30328_19_gram17_right.bind (run row30328Orientation.signs 32 0x65808560865080536072605276b165b061b071306520532031207210321053b731b780b671a5b0738653617260726352b052605265b0b3a072a06370865065205320a12071203120b21053b7b3a7b0738073b3a2a3726372a072607232707230)) = box30328_19_gram19_run0 := by decide +kernel

private def box30328_19_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram19_run0.bind (run row30328Orientation.signs 16 0x65808560865080536072605276b165b061b071306520532031207210321053b7))).map Grid.toRows)
private def box30328_19_gram19_run32 : Option (Grid 12) := box30328_19_gram19_run32Rows.map Grid.ofRows
private theorem box30328_19_gram19_run32_eq : (box30328_19_gram19_run0.bind (run row30328Orientation.signs 16 0x65808560865080536072605276b165b061b071306520532031207210321053b7)) = box30328_19_gram19_run32 := by decide +kernel

private theorem box30328_19_gram19_run : box30328_19_gram17_right.bind (run row30328Orientation.signs 48 0x65808560865080536072605276b165b061b071306520532031207210321053b731b780b671a5b0738653617260726352b052605265b0b3a072a06370865065205320a12071203120b21053b7b3a7b0738073b3a2a3726372a072607232707230) = box30328_19_gram19_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x65808560865080536072605276b165b061b071306520532031207210321053b731b780b671a5b0738653617260726352b052605265b0b3a072a06370865065205320a12071203120b21053b7b3a7b0738073b3a2a3726372a072607232707230 box30328_19_gram19_run0_eq (box30328_19_gram19_run32_eq)

def box30328_19_gram19 : Tree 12 := .close 48 0x65808560865080536072605276b165b061b071306520532031207210321053b731b780b671a5b0738653617260726352b052605265b0b3a072a06370865065205320a12071203120b21053b7b3a7b0738073b3a2a3726372a072607232707230
private theorem box30328_19_gram19_checked : box30328_19_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram17_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram19_run (by decide +kernel)

def box30328_19_gram17 : Tree 12 := .split 3 0xb052a0512150 0 7 (104195473702612) box30328_19_gram18 box30328_19_gram19
private theorem box30328_19_gram17_checked : box30328_19_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram16_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram17_run box30328_19_gram17_left_eq box30328_19_gram17_right_eq box30328_19_gram18_checked box30328_19_gram19_checked

private def box30328_19_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram16_right.bind (run row30328Orientation.signs 5 0x7120b0524251a0512150))).map Grid.toRows)
private def box30328_19_gram20_run0 : Option (Grid 12) := box30328_19_gram20_run0Rows.map Grid.ofRows
private theorem box30328_19_gram20_run0_eq : (box30328_19_gram16_right.bind (run row30328Orientation.signs 5 0x7120b0524251a0512150)) = box30328_19_gram20_run0 := by decide +kernel

private theorem box30328_19_gram20_run : box30328_19_gram16_right.bind (run row30328Orientation.signs 5 0x7120b0524251a0512150) = box30328_19_gram20_run0 :=
  box30328_19_gram20_run0_eq

private def box30328_19_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram20_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram20_left : Option (Grid 12) := box30328_19_gram20_leftRows.map Grid.ofRows
private theorem box30328_19_gram20_left_eq : splitChild? row30328Orientation.signs box30328_19_gram20_run0 0 0 0 7 (104195473702612) false = box30328_19_gram20_left := by decide +kernel

private def box30328_19_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram20_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram20_right : Option (Grid 12) := box30328_19_gram20_rightRows.map Grid.ofRows
private theorem box30328_19_gram20_right_eq : splitChild? row30328Orientation.signs box30328_19_gram20_run0 0 0 0 7 (104195473702612) true = box30328_19_gram20_right := by decide +kernel

private def box30328_19_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram20_left.bind (run row30328Orientation.signs 32 0x6432436163414231321064a963b843b8b375b4834283a6538653825343a2a37263726172b35276326532a432427142313150713021305320312074107210321063b843b853b782b68653a37263726352403165b0b3703150713053203120321053b731b7b0736072b052b3a03120b210721071a5b073b3a2a372a172a072327071207210))).map Grid.toRows)
private def box30328_19_gram21_run0 : Option (Grid 12) := box30328_19_gram21_run0Rows.map Grid.ofRows
private theorem box30328_19_gram21_run0_eq : (box30328_19_gram20_left.bind (run row30328Orientation.signs 32 0x6432436163414231321064a963b843b8b375b4834283a6538653825343a2a37263726172b35276326532a432427142313150713021305320312074107210321063b843b853b782b68653a37263726352403165b0b3703150713053203120321053b731b7b0736072b052b3a03120b210721071a5b073b3a2a372a172a072327071207210)) = box30328_19_gram21_run0 := by decide +kernel

private def box30328_19_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram21_run0.bind (run row30328Orientation.signs 32 0x6432436163414231321064a963b843b8b375b4834283a6538653825343a2a37263726172b35276326532a432427142313150713021305320312074107210321063b843b8))).map Grid.toRows)
private def box30328_19_gram21_run32 : Option (Grid 12) := box30328_19_gram21_run32Rows.map Grid.ofRows
private theorem box30328_19_gram21_run32_eq : (box30328_19_gram21_run0.bind (run row30328Orientation.signs 32 0x6432436163414231321064a963b843b8b375b4834283a6538653825343a2a37263726172b35276326532a432427142313150713021305320312074107210321063b843b8)) = box30328_19_gram21_run32 := by decide +kernel

private def box30328_19_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram21_run32.bind (run row30328Orientation.signs 2 0x64324361))).map Grid.toRows)
private def box30328_19_gram21_run64 : Option (Grid 12) := box30328_19_gram21_run64Rows.map Grid.ofRows
private theorem box30328_19_gram21_run64_eq : (box30328_19_gram21_run32.bind (run row30328Orientation.signs 2 0x64324361)) = box30328_19_gram21_run64 := by decide +kernel

private theorem box30328_19_gram21_run : box30328_19_gram20_left.bind (run row30328Orientation.signs 66 0x6432436163414231321064a963b843b8b375b4834283a6538653825343a2a37263726172b35276326532a432427142313150713021305320312074107210321063b843b853b782b68653a37263726352403165b0b3703150713053203120321053b731b7b0736072b052b3a03120b210721071a5b073b3a2a372a172a072327071207210) = box30328_19_gram21_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x6432436163414231321064a963b843b8b375b4834283a6538653825343a2a37263726172b35276326532a432427142313150713021305320312074107210321063b843b853b782b68653a37263726352403165b0b3703150713053203120321053b731b7b0736072b052b3a03120b210721071a5b073b3a2a372a172a072327071207210 box30328_19_gram21_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x6432436163414231321064a963b843b8b375b4834283a6538653825343a2a37263726172b35276326532a432427142313150713021305320312074107210321063b843b8 box30328_19_gram21_run32_eq (box30328_19_gram21_run64_eq))

def box30328_19_gram21 : Tree 12 := .close 66 0x6432436163414231321064a963b843b8b375b4834283a6538653825343a2a37263726172b35276326532a432427142313150713021305320312074107210321063b843b853b782b68653a37263726352403165b0b3703150713053203120321053b731b7b0736072b052b3a03120b210721071a5b073b3a2a372a172a072327071207210
private theorem box30328_19_gram21_checked : box30328_19_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram20_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram21_run (by decide +kernel)

private def box30328_19_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram20_right.bind (run row30328Orientation.signs 32 0x327672b56385b2656583856386536372763265325320321063b872b5865365b063708650b250315053203120b210321053b731b771a5b073b3a0a12071203120b0738073b3a2a3726372a072607232707230))).map Grid.toRows)
private def box30328_19_gram22_run0 : Option (Grid 12) := box30328_19_gram22_run0Rows.map Grid.ofRows
private theorem box30328_19_gram22_run0_eq : (box30328_19_gram20_right.bind (run row30328Orientation.signs 32 0x327672b56385b2656583856386536372763265325320321063b872b5865365b063708650b250315053203120b210321053b731b771a5b073b3a0a12071203120b0738073b3a2a3726372a072607232707230)) = box30328_19_gram22_run0 := by decide +kernel

private def box30328_19_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram22_run0.bind (run row30328Orientation.signs 9 0x327672b56385b26565838563865363727632))).map Grid.toRows)
private def box30328_19_gram22_run32 : Option (Grid 12) := box30328_19_gram22_run32Rows.map Grid.ofRows
private theorem box30328_19_gram22_run32_eq : (box30328_19_gram22_run0.bind (run row30328Orientation.signs 9 0x327672b56385b26565838563865363727632)) = box30328_19_gram22_run32 := by decide +kernel

private theorem box30328_19_gram22_run : box30328_19_gram20_right.bind (run row30328Orientation.signs 41 0x327672b56385b2656583856386536372763265325320321063b872b5865365b063708650b250315053203120b210321053b731b771a5b073b3a0a12071203120b0738073b3a2a3726372a072607232707230) = box30328_19_gram22_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x327672b56385b2656583856386536372763265325320321063b872b5865365b063708650b250315053203120b210321053b731b771a5b073b3a0a12071203120b0738073b3a2a3726372a072607232707230 box30328_19_gram22_run0_eq (box30328_19_gram22_run32_eq)

def box30328_19_gram22 : Tree 12 := .close 41 0x327672b56385b2656583856386536372763265325320321063b872b5865365b063708650b250315053203120b210321053b731b771a5b073b3a0a12071203120b0738073b3a2a3726372a072607232707230
private theorem box30328_19_gram22_checked : box30328_19_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram20_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram22_run (by decide +kernel)

def box30328_19_gram20 : Tree 12 := .split 5 0x7120b0524251a0512150 0 7 (104195473702612) box30328_19_gram21 box30328_19_gram22
private theorem box30328_19_gram20_checked : box30328_19_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram16_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram20_run box30328_19_gram20_left_eq box30328_19_gram20_right_eq box30328_19_gram21_checked box30328_19_gram22_checked

def box30328_19_gram16 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (81242858479228) box30328_19_gram17 box30328_19_gram20
private theorem box30328_19_gram16_checked : box30328_19_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram15_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram16_run box30328_19_gram16_left_eq box30328_19_gram16_right_eq box30328_19_gram17_checked box30328_19_gram20_checked

private def box30328_19_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram15_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_19_gram23_run0 : Option (Grid 12) := box30328_19_gram23_run0Rows.map Grid.ofRows
private theorem box30328_19_gram23_run0_eq : (box30328_19_gram15_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_19_gram23_run0 := by decide +kernel

private theorem box30328_19_gram23_run : box30328_19_gram15_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_19_gram23_run0 :=
  box30328_19_gram23_run0_eq

private def box30328_19_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram23_run0 0 0 0 5 (81242858479228) false).map Grid.toRows)
private def box30328_19_gram23_left : Option (Grid 12) := box30328_19_gram23_leftRows.map Grid.ofRows
private theorem box30328_19_gram23_left_eq : splitChild? row30328Orientation.signs box30328_19_gram23_run0 0 0 0 5 (81242858479228) false = box30328_19_gram23_left := by decide +kernel

private def box30328_19_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram23_run0 0 0 0 5 (81242858479228) true).map Grid.toRows)
private def box30328_19_gram23_right : Option (Grid 12) := box30328_19_gram23_rightRows.map Grid.ofRows
private theorem box30328_19_gram23_right_eq : splitChild? row30328Orientation.signs box30328_19_gram23_run0 0 0 0 5 (81242858479228) true = box30328_19_gram23_right := by decide +kernel

private def box30328_19_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram23_left.bind (run row30328Orientation.signs 2 0x71202150))).map Grid.toRows)
private def box30328_19_gram24_run0 : Option (Grid 12) := box30328_19_gram24_run0Rows.map Grid.ofRows
private theorem box30328_19_gram24_run0_eq : (box30328_19_gram23_left.bind (run row30328Orientation.signs 2 0x71202150)) = box30328_19_gram24_run0 := by decide +kernel

private theorem box30328_19_gram24_run : box30328_19_gram23_left.bind (run row30328Orientation.signs 2 0x71202150) = box30328_19_gram24_run0 :=
  box30328_19_gram24_run0_eq

private def box30328_19_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram24_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram24_left : Option (Grid 12) := box30328_19_gram24_leftRows.map Grid.ofRows
private theorem box30328_19_gram24_left_eq : splitChild? row30328Orientation.signs box30328_19_gram24_run0 0 0 0 7 (104195473702612) false = box30328_19_gram24_left := by decide +kernel

private def box30328_19_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram24_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram24_right : Option (Grid 12) := box30328_19_gram24_rightRows.map Grid.ofRows
private theorem box30328_19_gram24_right_eq : splitChild? row30328Orientation.signs box30328_19_gram24_run0 0 0 0 7 (104195473702612) true = box30328_19_gram24_right := by decide +kernel

private def box30328_19_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram24_left.bind (run row30328Orientation.signs 2 0x72507210))).map Grid.toRows)
private def box30328_19_gram25_run0 : Option (Grid 12) := box30328_19_gram25_run0Rows.map Grid.ofRows
private theorem box30328_19_gram25_run0_eq : (box30328_19_gram24_left.bind (run row30328Orientation.signs 2 0x72507210)) = box30328_19_gram25_run0 := by decide +kernel

private theorem box30328_19_gram25_run : box30328_19_gram24_left.bind (run row30328Orientation.signs 2 0x72507210) = box30328_19_gram25_run0 :=
  box30328_19_gram25_run0_eq

def box30328_19_gram25 : Tree 12 := .close 2 0x72507210
private theorem box30328_19_gram25_checked : box30328_19_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram24_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram25_run (by decide +kernel)

private def box30328_19_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram24_right.bind (run row30328Orientation.signs 5 0x21707250723071207210))).map Grid.toRows)
private def box30328_19_gram26_run0 : Option (Grid 12) := box30328_19_gram26_run0Rows.map Grid.ofRows
private theorem box30328_19_gram26_run0_eq : (box30328_19_gram24_right.bind (run row30328Orientation.signs 5 0x21707250723071207210)) = box30328_19_gram26_run0 := by decide +kernel

private theorem box30328_19_gram26_run : box30328_19_gram24_right.bind (run row30328Orientation.signs 5 0x21707250723071207210) = box30328_19_gram26_run0 :=
  box30328_19_gram26_run0_eq

def box30328_19_gram26 : Tree 12 := .close 5 0x21707250723071207210
private theorem box30328_19_gram26_checked : box30328_19_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram24_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram26_run (by decide +kernel)

def box30328_19_gram24 : Tree 12 := .split 2 0x71202150 0 7 (104195473702612) box30328_19_gram25 box30328_19_gram26
private theorem box30328_19_gram24_checked : box30328_19_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram23_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram24_run box30328_19_gram24_left_eq box30328_19_gram24_right_eq box30328_19_gram25_checked box30328_19_gram26_checked

private def box30328_19_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram23_right.bind (run row30328Orientation.signs 5 0x712072107120a0512150))).map Grid.toRows)
private def box30328_19_gram27_run0 : Option (Grid 12) := box30328_19_gram27_run0Rows.map Grid.ofRows
private theorem box30328_19_gram27_run0_eq : (box30328_19_gram23_right.bind (run row30328Orientation.signs 5 0x712072107120a0512150)) = box30328_19_gram27_run0 := by decide +kernel

private theorem box30328_19_gram27_run : box30328_19_gram23_right.bind (run row30328Orientation.signs 5 0x712072107120a0512150) = box30328_19_gram27_run0 :=
  box30328_19_gram27_run0_eq

private def box30328_19_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram27_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram27_left : Option (Grid 12) := box30328_19_gram27_leftRows.map Grid.ofRows
private theorem box30328_19_gram27_left_eq : splitChild? row30328Orientation.signs box30328_19_gram27_run0 0 0 0 7 (104195473702612) false = box30328_19_gram27_left := by decide +kernel

private def box30328_19_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram27_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram27_right : Option (Grid 12) := box30328_19_gram27_rightRows.map Grid.ofRows
private theorem box30328_19_gram27_right_eq : splitChild? row30328Orientation.signs box30328_19_gram27_run0 0 0 0 7 (104195473702612) true = box30328_19_gram27_right := by decide +kernel

private def box30328_19_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram27_left.bind (run row30328Orientation.signs 3 0x527072507210))).map Grid.toRows)
private def box30328_19_gram28_run0 : Option (Grid 12) := box30328_19_gram28_run0Rows.map Grid.ofRows
private theorem box30328_19_gram28_run0_eq : (box30328_19_gram27_left.bind (run row30328Orientation.signs 3 0x527072507210)) = box30328_19_gram28_run0 := by decide +kernel

private theorem box30328_19_gram28_run : box30328_19_gram27_left.bind (run row30328Orientation.signs 3 0x527072507210) = box30328_19_gram28_run0 :=
  box30328_19_gram28_run0_eq

def box30328_19_gram28 : Tree 12 := .close 3 0x527072507210
private theorem box30328_19_gram28_checked : box30328_19_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram27_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram28_run (by decide +kernel)

private def box30328_19_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram27_right.bind (run row30328Orientation.signs 4 0x70a5a075a0727230))).map Grid.toRows)
private def box30328_19_gram29_run0 : Option (Grid 12) := box30328_19_gram29_run0Rows.map Grid.ofRows
private theorem box30328_19_gram29_run0_eq : (box30328_19_gram27_right.bind (run row30328Orientation.signs 4 0x70a5a075a0727230)) = box30328_19_gram29_run0 := by decide +kernel

private theorem box30328_19_gram29_run : box30328_19_gram27_right.bind (run row30328Orientation.signs 4 0x70a5a075a0727230) = box30328_19_gram29_run0 :=
  box30328_19_gram29_run0_eq

def box30328_19_gram29 : Tree 12 := .close 4 0x70a5a075a0727230
private theorem box30328_19_gram29_checked : box30328_19_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram27_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram29_run (by decide +kernel)

def box30328_19_gram27 : Tree 12 := .split 5 0x712072107120a0512150 0 7 (104195473702612) box30328_19_gram28 box30328_19_gram29
private theorem box30328_19_gram27_checked : box30328_19_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram23_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram27_run box30328_19_gram27_left_eq box30328_19_gram27_right_eq box30328_19_gram28_checked box30328_19_gram29_checked

def box30328_19_gram23 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (81242858479228) box30328_19_gram24 box30328_19_gram27
private theorem box30328_19_gram23_checked : box30328_19_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram15_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram23_run box30328_19_gram23_left_eq box30328_19_gram23_right_eq box30328_19_gram24_checked box30328_19_gram27_checked

def box30328_19_gram15 : Tree 12 := .split 1 0x7230 5 7 (-186226320703543) box30328_19_gram16 box30328_19_gram23
private theorem box30328_19_gram15_checked : box30328_19_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram11_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram15_run box30328_19_gram15_left_eq box30328_19_gram15_right_eq box30328_19_gram16_checked box30328_19_gram23_checked

def box30328_19_gram11 : Tree 12 := .split 1 0x2150 0 7 (92719166090920) box30328_19_gram12 box30328_19_gram15
theorem box30328_19_gram11_checked : box30328_19_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram10_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram11_run box30328_19_gram11_left_eq box30328_19_gram11_right_eq box30328_19_gram12_checked box30328_19_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
