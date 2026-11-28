module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram469_left.bind (run row27686Orientation.signs 2 0x98308073))).map Grid.toRows)
private def box27686_4_gram470_run0 : Option (Grid 12) := box27686_4_gram470_run0Rows.map Grid.ofRows
private theorem box27686_4_gram470_run0_eq : (box27686_4_gram469_left.bind (run row27686Orientation.signs 2 0x98308073)) = box27686_4_gram470_run0 := by decide +kernel

private theorem box27686_4_gram470_run : box27686_4_gram469_left.bind (run row27686Orientation.signs 2 0x98308073) = box27686_4_gram470_run0 :=
  box27686_4_gram470_run0_eq

private def box27686_4_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram470_run0 0 0 1 7 (-39373272796631) false).map Grid.toRows)
private def box27686_4_gram470_left : Option (Grid 12) := box27686_4_gram470_leftRows.map Grid.ofRows
private theorem box27686_4_gram470_left_eq : splitChild? row27686Orientation.signs box27686_4_gram470_run0 0 0 1 7 (-39373272796631) false = box27686_4_gram470_left := by decide +kernel

private def box27686_4_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram470_run0 0 0 1 7 (-39373272796631) true).map Grid.toRows)
private def box27686_4_gram470_right : Option (Grid 12) := box27686_4_gram470_rightRows.map Grid.ofRows
private theorem box27686_4_gram470_right_eq : splitChild? row27686Orientation.signs box27686_4_gram470_run0 0 0 1 7 (-39373272796631) true = box27686_4_gram470_right := by decide +kernel

private def box27686_4_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram470_left.bind (run row27686Orientation.signs 19 0x874184908094718498748174978380734081847187418490983084a78493807387a1a4717031))).map Grid.toRows)
private def box27686_4_gram471_run0 : Option (Grid 12) := box27686_4_gram471_run0Rows.map Grid.ofRows
private theorem box27686_4_gram471_run0_eq : (box27686_4_gram470_left.bind (run row27686Orientation.signs 19 0x874184908094718498748174978380734081847187418490983084a78493807387a1a4717031)) = box27686_4_gram471_run0 := by decide +kernel

private theorem box27686_4_gram471_run : box27686_4_gram470_left.bind (run row27686Orientation.signs 19 0x874184908094718498748174978380734081847187418490983084a78493807387a1a4717031) = box27686_4_gram471_run0 :=
  box27686_4_gram471_run0_eq

def box27686_4_gram471 : Tree 12 := .close 19 0x874184908094718498748174978380734081847187418490983084a78493807387a1a4717031
private theorem box27686_4_gram471_checked : box27686_4_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram470_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram471_run (by decide +kernel)

private def box27686_4_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram470_right.bind (run row27686Orientation.signs 8 0x21303210213032102130217332102173))).map Grid.toRows)
private def box27686_4_gram472_run0 : Option (Grid 12) := box27686_4_gram472_run0Rows.map Grid.ofRows
private theorem box27686_4_gram472_run0_eq : (box27686_4_gram470_right.bind (run row27686Orientation.signs 8 0x21303210213032102130217332102173)) = box27686_4_gram472_run0 := by decide +kernel

private theorem box27686_4_gram472_run : box27686_4_gram470_right.bind (run row27686Orientation.signs 8 0x21303210213032102130217332102173) = box27686_4_gram472_run0 :=
  box27686_4_gram472_run0_eq

private def box27686_4_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram472_run0 0 0 1 10 (39373272796630) false).map Grid.toRows)
private def box27686_4_gram472_left : Option (Grid 12) := box27686_4_gram472_leftRows.map Grid.ofRows
private theorem box27686_4_gram472_left_eq : splitChild? row27686Orientation.signs box27686_4_gram472_run0 0 0 1 10 (39373272796630) false = box27686_4_gram472_left := by decide +kernel

private def box27686_4_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram472_run0 0 0 1 10 (39373272796630) true).map Grid.toRows)
private def box27686_4_gram472_right : Option (Grid 12) := box27686_4_gram472_rightRows.map Grid.ofRows
private theorem box27686_4_gram472_right_eq : splitChild? row27686Orientation.signs box27686_4_gram472_run0 0 0 1 10 (39373272796630) true = box27686_4_gram472_right := by decide +kernel

private def box27686_4_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram472_left.bind (run row27686Orientation.signs 9 0x63727653637284a7765387a175a1a4716320))).map Grid.toRows)
private def box27686_4_gram473_run0 : Option (Grid 12) := box27686_4_gram473_run0Rows.map Grid.ofRows
private theorem box27686_4_gram473_run0_eq : (box27686_4_gram472_left.bind (run row27686Orientation.signs 9 0x63727653637284a7765387a175a1a4716320)) = box27686_4_gram473_run0 := by decide +kernel

private theorem box27686_4_gram473_run : box27686_4_gram472_left.bind (run row27686Orientation.signs 9 0x63727653637284a7765387a175a1a4716320) = box27686_4_gram473_run0 :=
  box27686_4_gram473_run0_eq

private def box27686_4_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram473_run0 0 0 3 7 (71572960896630) false).map Grid.toRows)
private def box27686_4_gram473_left : Option (Grid 12) := box27686_4_gram473_leftRows.map Grid.ofRows
private theorem box27686_4_gram473_left_eq : splitChild? row27686Orientation.signs box27686_4_gram473_run0 0 0 3 7 (71572960896630) false = box27686_4_gram473_left := by decide +kernel

private def box27686_4_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram473_run0 0 0 3 7 (71572960896630) true).map Grid.toRows)
private def box27686_4_gram473_right : Option (Grid 12) := box27686_4_gram473_rightRows.map Grid.ofRows
private theorem box27686_4_gram473_right_eq : splitChild? row27686Orientation.signs box27686_4_gram473_run0 0 0 3 7 (71572960896630) true = box27686_4_gram473_right := by decide +kernel

private def box27686_4_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram473_left.bind (run row27686Orientation.signs 32 0x82b6b276b79486727632b48063879783b08386736372b0627632408163718490984061876087b283827380737632703284a16371321061877653637287a121303210b3a88173217376536072a3717031))).map Grid.toRows)
private def box27686_4_gram474_run0 : Option (Grid 12) := box27686_4_gram474_run0Rows.map Grid.ofRows
private theorem box27686_4_gram474_run0_eq : (box27686_4_gram473_left.bind (run row27686Orientation.signs 32 0x82b6b276b79486727632b48063879783b08386736372b0627632408163718490984061876087b283827380737632703284a16371321061877653637287a121303210b3a88173217376536072a3717031)) = box27686_4_gram474_run0 := by decide +kernel

private def box27686_4_gram474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram474_run0.bind (run row27686Orientation.signs 8 0x82b6b276b79486727632b48063879783))).map Grid.toRows)
private def box27686_4_gram474_run32 : Option (Grid 12) := box27686_4_gram474_run32Rows.map Grid.ofRows
private theorem box27686_4_gram474_run32_eq : (box27686_4_gram474_run0.bind (run row27686Orientation.signs 8 0x82b6b276b79486727632b48063879783)) = box27686_4_gram474_run32 := by decide +kernel

private theorem box27686_4_gram474_run : box27686_4_gram473_left.bind (run row27686Orientation.signs 40 0x82b6b276b79486727632b48063879783b08386736372b0627632408163718490984061876087b283827380737632703284a16371321061877653637287a121303210b3a88173217376536072a3717031) = box27686_4_gram474_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x82b6b276b79486727632b48063879783b08386736372b0627632408163718490984061876087b283827380737632703284a16371321061877653637287a121303210b3a88173217376536072a3717031 box27686_4_gram474_run0_eq (box27686_4_gram474_run32_eq)

def box27686_4_gram474 : Tree 12 := .close 40 0x82b6b276b79486727632b48063879783b08386736372b0627632408163718490984061876087b283827380737632703284a16371321061877653637287a121303210b3a88173217376536072a3717031
private theorem box27686_4_gram474_checked : box27686_4_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram473_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram474_run (by decide +kernel)

private def box27686_4_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram473_right.bind (run row27686Orientation.signs 10 0x6372849040818490983032108173217380737031))).map Grid.toRows)
private def box27686_4_gram475_run0 : Option (Grid 12) := box27686_4_gram475_run0Rows.map Grid.ofRows
private theorem box27686_4_gram475_run0_eq : (box27686_4_gram473_right.bind (run row27686Orientation.signs 10 0x6372849040818490983032108173217380737031)) = box27686_4_gram475_run0 := by decide +kernel

private theorem box27686_4_gram475_run : box27686_4_gram473_right.bind (run row27686Orientation.signs 10 0x6372849040818490983032108173217380737031) = box27686_4_gram475_run0 :=
  box27686_4_gram475_run0_eq

private def box27686_4_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram475_run0 0 0 1 7 (-27563401360259) false).map Grid.toRows)
private def box27686_4_gram475_left : Option (Grid 12) := box27686_4_gram475_leftRows.map Grid.ofRows
private theorem box27686_4_gram475_left_eq : splitChild? row27686Orientation.signs box27686_4_gram475_run0 0 0 1 7 (-27563401360259) false = box27686_4_gram475_left := by decide +kernel

private def box27686_4_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram475_run0 0 0 1 7 (-27563401360259) true).map Grid.toRows)
private def box27686_4_gram475_right : Option (Grid 12) := box27686_4_gram475_rightRows.map Grid.ofRows
private theorem box27686_4_gram475_right_eq : splitChild? row27686Orientation.signs box27686_4_gram475_run0 0 0 1 7 (-27563401360259) true = box27686_4_gram475_right := by decide +kernel

private def box27686_4_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram475_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471))).map Grid.toRows)
private def box27686_4_gram476_run0 : Option (Grid 12) := box27686_4_gram476_run0Rows.map Grid.ofRows
private theorem box27686_4_gram476_run0_eq : (box27686_4_gram475_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471)) = box27686_4_gram476_run0 := by decide +kernel

private theorem box27686_4_gram476_run : box27686_4_gram475_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471) = box27686_4_gram476_run0 :=
  box27686_4_gram476_run0_eq

def box27686_4_gram476 : Tree 12 := .close 5 0x8174817387a184a1a471
private theorem box27686_4_gram476_checked : box27686_4_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram475_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram476_run (by decide +kernel)

private def box27686_4_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram475_right.bind (run row27686Orientation.signs 32 0x82b68273b2535371754186403210b3a8b586528664a58573827352738073a6536372607287a184a1408186402130321064a58574817321738073a6537653607287a175a184a1a4715471a37140717031))).map Grid.toRows)
private def box27686_4_gram477_run0 : Option (Grid 12) := box27686_4_gram477_run0Rows.map Grid.ofRows
private theorem box27686_4_gram477_run0_eq : (box27686_4_gram475_right.bind (run row27686Orientation.signs 32 0x82b68273b2535371754186403210b3a8b586528664a58573827352738073a6536372607287a184a1408186402130321064a58574817321738073a6537653607287a175a184a1a4715471a37140717031)) = box27686_4_gram477_run0 := by decide +kernel

private def box27686_4_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram477_run0.bind (run row27686Orientation.signs 8 0x82b68273b2535371754186403210b3a8))).map Grid.toRows)
private def box27686_4_gram477_run32 : Option (Grid 12) := box27686_4_gram477_run32Rows.map Grid.ofRows
private theorem box27686_4_gram477_run32_eq : (box27686_4_gram477_run0.bind (run row27686Orientation.signs 8 0x82b68273b2535371754186403210b3a8)) = box27686_4_gram477_run32 := by decide +kernel

private theorem box27686_4_gram477_run : box27686_4_gram475_right.bind (run row27686Orientation.signs 40 0x82b68273b2535371754186403210b3a8b586528664a58573827352738073a6536372607287a184a1408186402130321064a58574817321738073a6537653607287a175a184a1a4715471a37140717031) = box27686_4_gram477_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x82b68273b2535371754186403210b3a8b586528664a58573827352738073a6536372607287a184a1408186402130321064a58574817321738073a6537653607287a175a184a1a4715471a37140717031 box27686_4_gram477_run0_eq (box27686_4_gram477_run32_eq)

def box27686_4_gram477 : Tree 12 := .close 40 0x82b68273b2535371754186403210b3a8b586528664a58573827352738073a6536372607287a184a1408186402130321064a58574817321738073a6537653607287a175a184a1a4715471a37140717031
private theorem box27686_4_gram477_checked : box27686_4_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram475_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram477_run (by decide +kernel)

def box27686_4_gram475 : Tree 12 := .split 10 0x6372849040818490983032108173217380737031 1 7 (-27563401360259) box27686_4_gram476 box27686_4_gram477
private theorem box27686_4_gram475_checked : box27686_4_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram473_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram475_run box27686_4_gram475_left_eq box27686_4_gram475_right_eq box27686_4_gram476_checked box27686_4_gram477_checked

def box27686_4_gram473 : Tree 12 := .split 9 0x63727653637284a7765387a175a1a4716320 3 7 (71572960896630) box27686_4_gram474 box27686_4_gram475
private theorem box27686_4_gram473_checked : box27686_4_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram472_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram473_run box27686_4_gram473_left_eq box27686_4_gram473_right_eq box27686_4_gram474_checked box27686_4_gram475_checked

private def box27686_4_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram472_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_4_gram478_run0 : Option (Grid 12) := box27686_4_gram478_run0Rows.map Grid.ofRows
private theorem box27686_4_gram478_run0_eq : (box27686_4_gram472_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_4_gram478_run0 := by decide +kernel

private theorem box27686_4_gram478_run : box27686_4_gram472_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_4_gram478_run0 :=
  box27686_4_gram478_run0_eq

private def box27686_4_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram478_run0 0 0 3 7 (71572960896630) false).map Grid.toRows)
private def box27686_4_gram478_left : Option (Grid 12) := box27686_4_gram478_leftRows.map Grid.ofRows
private theorem box27686_4_gram478_left_eq : splitChild? row27686Orientation.signs box27686_4_gram478_run0 0 0 3 7 (71572960896630) false = box27686_4_gram478_left := by decide +kernel

private def box27686_4_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram478_run0 0 0 3 7 (71572960896630) true).map Grid.toRows)
private def box27686_4_gram478_right : Option (Grid 12) := box27686_4_gram478_rightRows.map Grid.ofRows
private theorem box27686_4_gram478_right_eq : splitChild? row27686Orientation.signs box27686_4_gram478_run0 0 0 3 7 (71572960896630) true = box27686_4_gram478_right := by decide +kernel

private def box27686_4_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram478_left.bind (run row27686Orientation.signs 13 0x7653983032102130321080736372703287a12130321081732173))).map Grid.toRows)
private def box27686_4_gram479_run0 : Option (Grid 12) := box27686_4_gram479_run0Rows.map Grid.ofRows
private theorem box27686_4_gram479_run0_eq : (box27686_4_gram478_left.bind (run row27686Orientation.signs 13 0x7653983032102130321080736372703287a12130321081732173)) = box27686_4_gram479_run0 := by decide +kernel

private theorem box27686_4_gram479_run : box27686_4_gram478_left.bind (run row27686Orientation.signs 13 0x7653983032102130321080736372703287a12130321081732173) = box27686_4_gram479_run0 :=
  box27686_4_gram479_run0_eq

private def box27686_4_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram479_run0 0 0 1 7 (-27563401360259) false).map Grid.toRows)
private def box27686_4_gram479_left : Option (Grid 12) := box27686_4_gram479_leftRows.map Grid.ofRows
private theorem box27686_4_gram479_left_eq : splitChild? row27686Orientation.signs box27686_4_gram479_run0 0 0 1 7 (-27563401360259) false = box27686_4_gram479_left := by decide +kernel

private def box27686_4_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram479_run0 0 0 1 7 (-27563401360259) true).map Grid.toRows)
private def box27686_4_gram479_right : Option (Grid 12) := box27686_4_gram479_rightRows.map Grid.ofRows
private theorem box27686_4_gram479_right_eq : splitChild? row27686Orientation.signs box27686_4_gram479_run0 0 0 1 7 (-27563401360259) true = box27686_4_gram479_right := by decide +kernel

private def box27686_4_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram479_left.bind (run row27686Orientation.signs 32 0x8640641086b961a960a996b8a19896a586a564a5a685a974917484938193978391839573857381738073a6536072635287a184a19781a481a0814081987185715471537143719541973190318490918086706320981084a743a79174a983978352738173a07380737653607287a175a1a4715471a37153717031))).map Grid.toRows)
private def box27686_4_gram480_run0 : Option (Grid 12) := box27686_4_gram480_run0Rows.map Grid.ofRows
private theorem box27686_4_gram480_run0_eq : (box27686_4_gram479_left.bind (run row27686Orientation.signs 32 0x8640641086b961a960a996b8a19896a586a564a5a685a974917484938193978391839573857381738073a6536072635287a184a19781a481a0814081987185715471537143719541973190318490918086706320981084a743a79174a983978352738173a07380737653607287a175a1a4715471a37153717031)) = box27686_4_gram480_run0 := by decide +kernel

private def box27686_4_gram480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram480_run0.bind (run row27686Orientation.signs 29 0x8640641086b961a960a996b8a19896a586a564a5a685a974917484938193978391839573857381738073a6536072635287a184a19781a481a081))).map Grid.toRows)
private def box27686_4_gram480_run32 : Option (Grid 12) := box27686_4_gram480_run32Rows.map Grid.ofRows
private theorem box27686_4_gram480_run32_eq : (box27686_4_gram480_run0.bind (run row27686Orientation.signs 29 0x8640641086b961a960a996b8a19896a586a564a5a685a974917484938193978391839573857381738073a6536072635287a184a19781a481a081)) = box27686_4_gram480_run32 := by decide +kernel

private theorem box27686_4_gram480_run : box27686_4_gram479_left.bind (run row27686Orientation.signs 61 0x8640641086b961a960a996b8a19896a586a564a5a685a974917484938193978391839573857381738073a6536072635287a184a19781a481a0814081987185715471537143719541973190318490918086706320981084a743a79174a983978352738173a07380737653607287a175a1a4715471a37153717031) = box27686_4_gram480_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x8640641086b961a960a996b8a19896a586a564a5a685a974917484938193978391839573857381738073a6536072635287a184a19781a481a0814081987185715471537143719541973190318490918086706320981084a743a79174a983978352738173a07380737653607287a175a1a4715471a37153717031 box27686_4_gram480_run0_eq (box27686_4_gram480_run32_eq)

def box27686_4_gram480 : Tree 12 := .close 61 0x8640641086b961a960a996b8a19896a586a564a5a685a974917484938193978391839573857381738073a6536072635287a184a19781a481a0814081987185715471537143719541973190318490918086706320981084a743a79174a983978352738173a07380737653607287a175a1a4715471a37153717031
private theorem box27686_4_gram480_checked : box27686_4_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram479_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram480_run (by decide +kernel)

private def box27686_4_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram479_right.bind (run row27686Orientation.signs 25 0x826586735263762163a886a561a5a68585738273a6537653635287a1857163203210527381732173607275a1a37153717031))).map Grid.toRows)
private def box27686_4_gram481_run0 : Option (Grid 12) := box27686_4_gram481_run0Rows.map Grid.ofRows
private theorem box27686_4_gram481_run0_eq : (box27686_4_gram479_right.bind (run row27686Orientation.signs 25 0x826586735263762163a886a561a5a68585738273a6537653635287a1857163203210527381732173607275a1a37153717031)) = box27686_4_gram481_run0 := by decide +kernel

private theorem box27686_4_gram481_run : box27686_4_gram479_right.bind (run row27686Orientation.signs 25 0x826586735263762163a886a561a5a68585738273a6537653635287a1857163203210527381732173607275a1a37153717031) = box27686_4_gram481_run0 :=
  box27686_4_gram481_run0_eq

def box27686_4_gram481 : Tree 12 := .close 25 0x826586735263762163a886a561a5a68585738273a6537653635287a1857163203210527381732173607275a1a37153717031
private theorem box27686_4_gram481_checked : box27686_4_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram479_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram481_run (by decide +kernel)

def box27686_4_gram479 : Tree 12 := .split 13 0x7653983032102130321080736372703287a12130321081732173 1 7 (-27563401360259) box27686_4_gram480 box27686_4_gram481
private theorem box27686_4_gram479_checked : box27686_4_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram478_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram479_run box27686_4_gram479_left_eq box27686_4_gram479_right_eq box27686_4_gram480_checked box27686_4_gram481_checked

private def box27686_4_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram478_right.bind (run row27686Orientation.signs 4 0x9783983081738073))).map Grid.toRows)
private def box27686_4_gram482_run0 : Option (Grid 12) := box27686_4_gram482_run0Rows.map Grid.ofRows
private theorem box27686_4_gram482_run0_eq : (box27686_4_gram478_right.bind (run row27686Orientation.signs 4 0x9783983081738073)) = box27686_4_gram482_run0 := by decide +kernel

private theorem box27686_4_gram482_run : box27686_4_gram478_right.bind (run row27686Orientation.signs 4 0x9783983081738073) = box27686_4_gram482_run0 :=
  box27686_4_gram482_run0_eq

private def box27686_4_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram482_run0 0 0 1 7 (-27563401360259) false).map Grid.toRows)
private def box27686_4_gram482_left : Option (Grid 12) := box27686_4_gram482_leftRows.map Grid.ofRows
private theorem box27686_4_gram482_left_eq : splitChild? row27686Orientation.signs box27686_4_gram482_run0 0 0 1 7 (-27563401360259) false = box27686_4_gram482_left := by decide +kernel

private def box27686_4_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram482_run0 0 0 1 7 (-27563401360259) true).map Grid.toRows)
private def box27686_4_gram482_right : Option (Grid 12) := box27686_4_gram482_rightRows.map Grid.ofRows
private theorem box27686_4_gram482_right_eq : splitChild? row27686Orientation.signs box27686_4_gram482_run0 0 0 1 7 (-27563401360259) true = box27686_4_gram482_right := by decide +kernel

private def box27686_4_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram482_left.bind (run row27686Orientation.signs 15 0x987197417194917481939783918398719731918091748173807387a17031))).map Grid.toRows)
private def box27686_4_gram483_run0 : Option (Grid 12) := box27686_4_gram483_run0Rows.map Grid.ofRows
private theorem box27686_4_gram483_run0_eq : (box27686_4_gram482_left.bind (run row27686Orientation.signs 15 0x987197417194917481939783918398719731918091748173807387a17031)) = box27686_4_gram483_run0 := by decide +kernel

private theorem box27686_4_gram483_run : box27686_4_gram482_left.bind (run row27686Orientation.signs 15 0x987197417194917481939783918398719731918091748173807387a17031) = box27686_4_gram483_run0 :=
  box27686_4_gram483_run0_eq

def box27686_4_gram483 : Tree 12 := .close 15 0x987197417194917481939783918398719731918091748173807387a17031
private theorem box27686_4_gram483_checked : box27686_4_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram482_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram483_run (by decide +kernel)

private def box27686_4_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram482_right.bind (run row27686Orientation.signs 20 0x60727653632052736072213032107653213063203210537121303210857381732173607275a17031))).map Grid.toRows)
private def box27686_4_gram484_run0 : Option (Grid 12) := box27686_4_gram484_run0Rows.map Grid.ofRows
private theorem box27686_4_gram484_run0_eq : (box27686_4_gram482_right.bind (run row27686Orientation.signs 20 0x60727653632052736072213032107653213063203210537121303210857381732173607275a17031)) = box27686_4_gram484_run0 := by decide +kernel

private theorem box27686_4_gram484_run : box27686_4_gram482_right.bind (run row27686Orientation.signs 20 0x60727653632052736072213032107653213063203210537121303210857381732173607275a17031) = box27686_4_gram484_run0 :=
  box27686_4_gram484_run0_eq

private def box27686_4_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram484_run0 0 0 1 10 (51183144233002) false).map Grid.toRows)
private def box27686_4_gram484_left : Option (Grid 12) := box27686_4_gram484_leftRows.map Grid.ofRows
private theorem box27686_4_gram484_left_eq : splitChild? row27686Orientation.signs box27686_4_gram484_run0 0 0 1 10 (51183144233002) false = box27686_4_gram484_left := by decide +kernel

private def box27686_4_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram484_run0 0 0 1 10 (51183144233002) true).map Grid.toRows)
private def box27686_4_gram484_right : Option (Grid 12) := box27686_4_gram484_rightRows.map Grid.ofRows
private theorem box27686_4_gram484_right_eq : splitChild? row27686Orientation.signs box27686_4_gram484_run0 0 0 1 10 (51183144233002) true = box27686_4_gram484_right := by decide +kernel

private def box27686_4_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram484_left.bind (run row27686Orientation.signs 22 0x826586738273527352636352763287a185a1537163a886a5a685857352738173a65387a185a175a1a3716320))).map Grid.toRows)
private def box27686_4_gram485_run0 : Option (Grid 12) := box27686_4_gram485_run0Rows.map Grid.ofRows
private theorem box27686_4_gram485_run0_eq : (box27686_4_gram484_left.bind (run row27686Orientation.signs 22 0x826586738273527352636352763287a185a1537163a886a5a685857352738173a65387a185a175a1a3716320)) = box27686_4_gram485_run0 := by decide +kernel

private theorem box27686_4_gram485_run : box27686_4_gram484_left.bind (run row27686Orientation.signs 22 0x826586738273527352636352763287a185a1537163a886a5a685857352738173a65387a185a175a1a3716320) = box27686_4_gram485_run0 :=
  box27686_4_gram485_run0_eq

def box27686_4_gram485 : Tree 12 := .close 22 0x826586738273527352636352763287a185a1537163a886a5a685857352738173a65387a185a175a1a3716320
private theorem box27686_4_gram485_checked : box27686_4_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram484_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram485_run (by decide +kernel)

private def box27686_4_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram484_right.bind (run row27686Orientation.signs 20 0x8265867352636352763263a886a5a685857382735273a653635287a185a175a152a1a371a2716320))).map Grid.toRows)
private def box27686_4_gram486_run0 : Option (Grid 12) := box27686_4_gram486_run0Rows.map Grid.ofRows
private theorem box27686_4_gram486_run0_eq : (box27686_4_gram484_right.bind (run row27686Orientation.signs 20 0x8265867352636352763263a886a5a685857382735273a653635287a185a175a152a1a371a2716320)) = box27686_4_gram486_run0 := by decide +kernel

private theorem box27686_4_gram486_run : box27686_4_gram484_right.bind (run row27686Orientation.signs 20 0x8265867352636352763263a886a5a685857382735273a653635287a185a175a152a1a371a2716320) = box27686_4_gram486_run0 :=
  box27686_4_gram486_run0_eq

def box27686_4_gram486 : Tree 12 := .close 20 0x8265867352636352763263a886a5a685857382735273a653635287a185a175a152a1a371a2716320
private theorem box27686_4_gram486_checked : box27686_4_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram484_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram486_run (by decide +kernel)

def box27686_4_gram484 : Tree 12 := .split 20 0x60727653632052736072213032107653213063203210537121303210857381732173607275a17031 1 10 (51183144233002) box27686_4_gram485 box27686_4_gram486
private theorem box27686_4_gram484_checked : box27686_4_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram482_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram484_run box27686_4_gram484_left_eq box27686_4_gram484_right_eq box27686_4_gram485_checked box27686_4_gram486_checked

def box27686_4_gram482 : Tree 12 := .split 4 0x9783983081738073 1 7 (-27563401360259) box27686_4_gram483 box27686_4_gram484
private theorem box27686_4_gram482_checked : box27686_4_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram478_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram482_run box27686_4_gram482_left_eq box27686_4_gram482_right_eq box27686_4_gram483_checked box27686_4_gram484_checked

def box27686_4_gram478 : Tree 12 := .split 1 0x75a1 3 7 (71572960896630) box27686_4_gram479 box27686_4_gram482
private theorem box27686_4_gram478_checked : box27686_4_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram472_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram478_run box27686_4_gram478_left_eq box27686_4_gram478_right_eq box27686_4_gram479_checked box27686_4_gram482_checked

def box27686_4_gram472 : Tree 12 := .split 8 0x21303210213032102130217332102173 1 10 (39373272796630) box27686_4_gram473 box27686_4_gram478
private theorem box27686_4_gram472_checked : box27686_4_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram470_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram472_run box27686_4_gram472_left_eq box27686_4_gram472_right_eq box27686_4_gram473_checked box27686_4_gram478_checked

def box27686_4_gram470 : Tree 12 := .split 2 0x98308073 1 7 (-39373272796631) box27686_4_gram471 box27686_4_gram472
theorem box27686_4_gram470_checked : box27686_4_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram469_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram470_run box27686_4_gram470_left_eq box27686_4_gram470_right_eq box27686_4_gram471_checked box27686_4_gram472_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
