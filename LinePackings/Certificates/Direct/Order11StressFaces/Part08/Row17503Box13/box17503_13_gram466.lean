module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram454_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_13_gram466_run0 : Option (Grid 11) := box17503_13_gram466_run0Rows.map Grid.ofRows
private theorem box17503_13_gram466_run0_eq : (box17503_13_gram454_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_13_gram466_run0 := by decide +kernel

private theorem box17503_13_gram466_run : box17503_13_gram454_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_13_gram466_run0 :=
  box17503_13_gram466_run0_eq

private def box17503_13_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram466_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram466_left : Option (Grid 11) := box17503_13_gram466_leftRows.map Grid.ofRows
private theorem box17503_13_gram466_left_eq : splitChild? row17503Orientation.signs box17503_13_gram466_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram466_left := by decide +kernel

private def box17503_13_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram466_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram466_right : Option (Grid 11) := box17503_13_gram466_rightRows.map Grid.ofRows
private theorem box17503_13_gram466_right_eq : splitChild? row17503Orientation.signs box17503_13_gram466_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram466_right := by decide +kernel

private def box17503_13_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram466_left.bind (run row17503Orientation.signs 8 0x90a1a941904191a8a28584a140a1a081))).map Grid.toRows)
private def box17503_13_gram467_run0 : Option (Grid 11) := box17503_13_gram467_run0Rows.map Grid.ofRows
private theorem box17503_13_gram467_run0_eq : (box17503_13_gram466_left.bind (run row17503Orientation.signs 8 0x90a1a941904191a8a28584a140a1a081)) = box17503_13_gram467_run0 := by decide +kernel

private theorem box17503_13_gram467_run : box17503_13_gram466_left.bind (run row17503Orientation.signs 8 0x90a1a941904191a8a28584a140a1a081) = box17503_13_gram467_run0 :=
  box17503_13_gram467_run0_eq

private def box17503_13_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram467_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram467_left : Option (Grid 11) := box17503_13_gram467_leftRows.map Grid.ofRows
private theorem box17503_13_gram467_left_eq : splitChild? row17503Orientation.signs box17503_13_gram467_run0 0 0 1 8 (188213684013902) false = box17503_13_gram467_left := by decide +kernel

private def box17503_13_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram467_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram467_right : Option (Grid 11) := box17503_13_gram467_rightRows.map Grid.ofRows
private theorem box17503_13_gram467_right_eq : splitChild? row17503Orientation.signs box17503_13_gram467_run0 0 0 1 8 (188213684013902) true = box17503_13_gram467_right := by decide +kernel

private def box17503_13_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram467_left.bind (run row17503Orientation.signs 8 0x51987453954375a154a15198954354a15198954354a1438153a851a884a1a38193818031))).map Grid.toRows)
private def box17503_13_gram468_run0 : Option (Grid 11) := box17503_13_gram468_run0Rows.map Grid.ofRows
private theorem box17503_13_gram468_run0_eq : (box17503_13_gram467_left.bind (run row17503Orientation.signs 8 0x51987453954375a154a15198954354a15198954354a1438153a851a884a1a38193818031)) = box17503_13_gram468_run0 := by decide +kernel

private def box17503_13_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram468_run0.bind (run row17503Orientation.signs 8 0x51987453954375a154a15198954354a151989543))).map Grid.toRows)
private def box17503_13_gram468_run8 : Option (Grid 11) := box17503_13_gram468_run8Rows.map Grid.ofRows
private theorem box17503_13_gram468_run8_eq : (box17503_13_gram468_run0.bind (run row17503Orientation.signs 8 0x51987453954375a154a15198954354a151989543)) = box17503_13_gram468_run8 := by decide +kernel

private def box17503_13_gram468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram468_run8.bind (run row17503Orientation.signs 2 0x51987453))).map Grid.toRows)
private def box17503_13_gram468_run16 : Option (Grid 11) := box17503_13_gram468_run16Rows.map Grid.ofRows
private theorem box17503_13_gram468_run16_eq : (box17503_13_gram468_run8.bind (run row17503Orientation.signs 2 0x51987453)) = box17503_13_gram468_run16 := by decide +kernel

private theorem box17503_13_gram468_run : box17503_13_gram467_left.bind (run row17503Orientation.signs 18 0x51987453954375a154a15198954354a15198954354a1438153a851a884a1a38193818031) = box17503_13_gram468_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x51987453954375a154a15198954354a15198954354a1438153a851a884a1a38193818031 box17503_13_gram468_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x51987453954375a154a15198954354a151989543 box17503_13_gram468_run8_eq (box17503_13_gram468_run16_eq))

private def box17503_13_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram468_run16 0 0 1 10 (95024492582794) false).map Grid.toRows)
private def box17503_13_gram468_left : Option (Grid 11) := box17503_13_gram468_leftRows.map Grid.ofRows
private theorem box17503_13_gram468_left_eq : splitChild? row17503Orientation.signs box17503_13_gram468_run16 0 0 1 10 (95024492582794) false = box17503_13_gram468_left := by decide +kernel

private def box17503_13_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram468_run16 0 0 1 10 (95024492582794) true).map Grid.toRows)
private def box17503_13_gram468_right : Option (Grid 11) := box17503_13_gram468_rightRows.map Grid.ofRows
private theorem box17503_13_gram468_right_eq : splitChild? row17503Orientation.signs box17503_13_gram468_run16 0 0 1 10 (95024492582794) true = box17503_13_gram468_right := by decide +kernel

private def box17503_13_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram468_left.bind (run row17503Orientation.signs 8 0xa25121a0a041403175a14381a25151a85198954384a154a1))).map Grid.toRows)
private def box17503_13_gram469_run0 : Option (Grid 11) := box17503_13_gram469_run0Rows.map Grid.ofRows
private theorem box17503_13_gram469_run0_eq : (box17503_13_gram468_left.bind (run row17503Orientation.signs 8 0xa25121a0a041403175a14381a25151a85198954384a154a1)) = box17503_13_gram469_run0 := by decide +kernel

private def box17503_13_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram469_run0.bind (run row17503Orientation.signs 4 0xa25121a0a0414031))).map Grid.toRows)
private def box17503_13_gram469_run8 : Option (Grid 11) := box17503_13_gram469_run8Rows.map Grid.ofRows
private theorem box17503_13_gram469_run8_eq : (box17503_13_gram469_run0.bind (run row17503Orientation.signs 4 0xa25121a0a0414031)) = box17503_13_gram469_run8 := by decide +kernel

private theorem box17503_13_gram469_run : box17503_13_gram468_left.bind (run row17503Orientation.signs 12 0xa25121a0a041403175a14381a25151a85198954384a154a1) = box17503_13_gram469_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa25121a0a041403175a14381a25151a85198954384a154a1 box17503_13_gram469_run0_eq (box17503_13_gram469_run8_eq)

private def box17503_13_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram469_run8 0 0 8 10 (-119780104881971) false).map Grid.toRows)
private def box17503_13_gram469_left : Option (Grid 11) := box17503_13_gram469_leftRows.map Grid.ofRows
private theorem box17503_13_gram469_left_eq : splitChild? row17503Orientation.signs box17503_13_gram469_run8 0 0 8 10 (-119780104881971) false = box17503_13_gram469_left := by decide +kernel

private def box17503_13_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram469_run8 0 0 8 10 (-119780104881971) true).map Grid.toRows)
private def box17503_13_gram469_right : Option (Grid 11) := box17503_13_gram469_rightRows.map Grid.ofRows
private theorem box17503_13_gram469_right_eq : splitChild? row17503Orientation.signs box17503_13_gram469_run8 0 0 8 10 (-119780104881971) true = box17503_13_gram469_right := by decide +kernel

private def box17503_13_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram469_left.bind (run row17503Orientation.signs 8 0x2176619464536592637292a14351a251725132512130321072969276715397a175a154a192a1a25172513251a94121a053a891a851a8a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram470_run0 : Option (Grid 11) := box17503_13_gram470_run0Rows.map Grid.ofRows
private theorem box17503_13_gram470_run0_eq : (box17503_13_gram469_left.bind (run row17503Orientation.signs 8 0x2176619464536592637292a14351a251725132512130321072969276715397a175a154a192a1a25172513251a94121a053a891a851a8a381a081a25121a0)) = box17503_13_gram470_run0 := by decide +kernel

private def box17503_13_gram470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram470_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637292a14351a251725132512130321072969276715397a175a154a192a1a25172513251a941))).map Grid.toRows)
private def box17503_13_gram470_run8 : Option (Grid 11) := box17503_13_gram470_run8Rows.map Grid.ofRows
private theorem box17503_13_gram470_run8_eq : (box17503_13_gram470_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637292a14351a251725132512130321072969276715397a175a154a192a1a25172513251a941)) = box17503_13_gram470_run8 := by decide +kernel

private def box17503_13_gram470_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram470_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637292a14351a2517251325121303210729692767153))).map Grid.toRows)
private def box17503_13_gram470_run16 : Option (Grid 11) := box17503_13_gram470_run16Rows.map Grid.ofRows
private theorem box17503_13_gram470_run16_eq : (box17503_13_gram470_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637292a14351a2517251325121303210729692767153)) = box17503_13_gram470_run16 := by decide +kernel

private def box17503_13_gram470_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram470_run16.bind (run row17503Orientation.signs 7 0x2176619464536592637292a14351))).map Grid.toRows)
private def box17503_13_gram470_run24 : Option (Grid 11) := box17503_13_gram470_run24Rows.map Grid.ofRows
private theorem box17503_13_gram470_run24_eq : (box17503_13_gram470_run16.bind (run row17503Orientation.signs 7 0x2176619464536592637292a14351)) = box17503_13_gram470_run24 := by decide +kernel

private theorem box17503_13_gram470_run : box17503_13_gram469_left.bind (run row17503Orientation.signs 31 0x2176619464536592637292a14351a251725132512130321072969276715397a175a154a192a1a25172513251a94121a053a891a851a8a381a081a25121a0) = box17503_13_gram470_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x2176619464536592637292a14351a251725132512130321072969276715397a175a154a192a1a25172513251a94121a053a891a851a8a381a081a25121a0 box17503_13_gram470_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x2176619464536592637292a14351a251725132512130321072969276715397a175a154a192a1a25172513251a941 box17503_13_gram470_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x2176619464536592637292a14351a2517251325121303210729692767153 box17503_13_gram470_run16_eq (box17503_13_gram470_run24_eq)))

def box17503_13_gram470 : Tree 11 := .close 31 0x2176619464536592637292a14351a251725132512130321072969276715397a175a154a192a1a25172513251a94121a053a891a851a8a381a081a25121a0
private theorem box17503_13_gram470_checked : box17503_13_gram470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram469_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram470_run (by decide +kernel)

private def box17503_13_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram469_right.bind (run row17503Orientation.signs 8 0x60944093645390a26592a0926092637290726072976292a1a271a2517251213032107296927693847183708397a187a175a154a192a1a25172513251a94121a053a891a851a89184908487a384a170a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram471_run0 : Option (Grid 11) := box17503_13_gram471_run0Rows.map Grid.ofRows
private theorem box17503_13_gram471_run0_eq : (box17503_13_gram469_right.bind (run row17503Orientation.signs 8 0x60944093645390a26592a0926092637290726072976292a1a271a2517251213032107296927693847183708397a187a175a154a192a1a25172513251a94121a053a891a851a89184908487a384a170a140a1a381a081a25121a0)) = box17503_13_gram471_run0 := by decide +kernel

private def box17503_13_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram471_run0.bind (run row17503Orientation.signs 8 0x60944093645390a26592a0926092637290726072976292a1a271a2517251213032107296927693847183708397a187a175a154a192a1a25172513251a94121a053a891a851a891849084))).map Grid.toRows)
private def box17503_13_gram471_run8 : Option (Grid 11) := box17503_13_gram471_run8Rows.map Grid.ofRows
private theorem box17503_13_gram471_run8_eq : (box17503_13_gram471_run0.bind (run row17503Orientation.signs 8 0x60944093645390a26592a0926092637290726072976292a1a271a2517251213032107296927693847183708397a187a175a154a192a1a25172513251a94121a053a891a851a891849084)) = box17503_13_gram471_run8 := by decide +kernel

private def box17503_13_gram471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram471_run8.bind (run row17503Orientation.signs 8 0x60944093645390a26592a0926092637290726072976292a1a271a2517251213032107296927693847183708397a187a175a154a192a1a2517251))).map Grid.toRows)
private def box17503_13_gram471_run16 : Option (Grid 11) := box17503_13_gram471_run16Rows.map Grid.ofRows
private theorem box17503_13_gram471_run16_eq : (box17503_13_gram471_run8.bind (run row17503Orientation.signs 8 0x60944093645390a26592a0926092637290726072976292a1a271a2517251213032107296927693847183708397a187a175a154a192a1a2517251)) = box17503_13_gram471_run16 := by decide +kernel

private def box17503_13_gram471_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram471_run16.bind (run row17503Orientation.signs 8 0x60944093645390a26592a0926092637290726072976292a1a271a2517251213032107296927693847183))).map Grid.toRows)
private def box17503_13_gram471_run24 : Option (Grid 11) := box17503_13_gram471_run24Rows.map Grid.ofRows
private theorem box17503_13_gram471_run24_eq : (box17503_13_gram471_run16.bind (run row17503Orientation.signs 8 0x60944093645390a26592a0926092637290726072976292a1a271a2517251213032107296927693847183)) = box17503_13_gram471_run24 := by decide +kernel

private def box17503_13_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram471_run24.bind (run row17503Orientation.signs 8 0x60944093645390a26592a0926092637290726072976292a1a271))).map Grid.toRows)
private def box17503_13_gram471_run32 : Option (Grid 11) := box17503_13_gram471_run32Rows.map Grid.ofRows
private theorem box17503_13_gram471_run32_eq : (box17503_13_gram471_run24.bind (run row17503Orientation.signs 8 0x60944093645390a26592a0926092637290726072976292a1a271)) = box17503_13_gram471_run32 := by decide +kernel

private def box17503_13_gram471_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram471_run32.bind (run row17503Orientation.signs 5 0x60944093645390a26592))).map Grid.toRows)
private def box17503_13_gram471_run40 : Option (Grid 11) := box17503_13_gram471_run40Rows.map Grid.ofRows
private theorem box17503_13_gram471_run40_eq : (box17503_13_gram471_run32.bind (run row17503Orientation.signs 5 0x60944093645390a26592)) = box17503_13_gram471_run40 := by decide +kernel

private theorem box17503_13_gram471_run : box17503_13_gram469_right.bind (run row17503Orientation.signs 45 0x60944093645390a26592a0926092637290726072976292a1a271a2517251213032107296927693847183708397a187a175a154a192a1a25172513251a94121a053a891a851a89184908487a384a170a140a1a381a081a25121a0) = box17503_13_gram471_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x60944093645390a26592a0926092637290726072976292a1a271a2517251213032107296927693847183708397a187a175a154a192a1a25172513251a94121a053a891a851a89184908487a384a170a140a1a381a081a25121a0 box17503_13_gram471_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x60944093645390a26592a0926092637290726072976292a1a271a2517251213032107296927693847183708397a187a175a154a192a1a25172513251a94121a053a891a851a891849084 box17503_13_gram471_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x60944093645390a26592a0926092637290726072976292a1a271a2517251213032107296927693847183708397a187a175a154a192a1a2517251 box17503_13_gram471_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x60944093645390a26592a0926092637290726072976292a1a271a2517251213032107296927693847183 box17503_13_gram471_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x60944093645390a26592a0926092637290726072976292a1a271 box17503_13_gram471_run32_eq (box17503_13_gram471_run40_eq)))))

def box17503_13_gram471 : Tree 11 := .close 45 0x60944093645390a26592a0926092637290726072976292a1a271a2517251213032107296927693847183708397a187a175a154a192a1a25172513251a94121a053a891a851a89184908487a384a170a140a1a381a081a25121a0
private theorem box17503_13_gram471_checked : box17503_13_gram471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram469_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram471_run (by decide +kernel)

def box17503_13_gram469 : Tree 11 := .split 12 0xa25121a0a041403175a14381a25151a85198954384a154a1 8 10 (-119780104881971) box17503_13_gram470 box17503_13_gram471
private theorem box17503_13_gram469_checked : box17503_13_gram469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram468_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram469_run box17503_13_gram469_left_eq box17503_13_gram469_right_eq box17503_13_gram470_checked box17503_13_gram471_checked

private def box17503_13_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram468_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a04251a341a04140315198954397a154a19381438153a891a851a8519891a4954384a154a1a381a081))).map Grid.toRows)
private def box17503_13_gram472_run0 : Option (Grid 11) := box17503_13_gram472_run0Rows.map Grid.ofRows
private theorem box17503_13_gram472_run0_eq : (box17503_13_gram468_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a04251a341a04140315198954397a154a19381438153a891a851a8519891a4954384a154a1a381a081)) = box17503_13_gram472_run0 := by decide +kernel

private def box17503_13_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram472_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a04251a341a04140315198954397a154a19381438153a891a8))).map Grid.toRows)
private def box17503_13_gram472_run8 : Option (Grid 11) := box17503_13_gram472_run8Rows.map Grid.ofRows
private theorem box17503_13_gram472_run8_eq : (box17503_13_gram472_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a04251a341a04140315198954397a154a19381438153a891a8)) = box17503_13_gram472_run8 := by decide +kernel

private def box17503_13_gram472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram472_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a04251a341a0414031))).map Grid.toRows)
private def box17503_13_gram472_run16 : Option (Grid 11) := box17503_13_gram472_run16Rows.map Grid.ofRows
private theorem box17503_13_gram472_run16_eq : (box17503_13_gram472_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a04251a341a0414031)) = box17503_13_gram472_run16 := by decide +kernel

private def box17503_13_gram472_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram472_run16.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_13_gram472_run24 : Option (Grid 11) := box17503_13_gram472_run24Rows.map Grid.ofRows
private theorem box17503_13_gram472_run24_eq : (box17503_13_gram472_run16.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_13_gram472_run24 := by decide +kernel

private theorem box17503_13_gram472_run : box17503_13_gram468_right.bind (run row17503Orientation.signs 26 0xa25121a0a25121a0a25121a04251a341a04140315198954397a154a19381438153a891a851a8519891a4954384a154a1a381a081) = box17503_13_gram472_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa25121a0a25121a0a25121a04251a341a04140315198954397a154a19381438153a891a851a8519891a4954384a154a1a381a081 box17503_13_gram472_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa25121a0a25121a0a25121a04251a341a04140315198954397a154a19381438153a891a8 box17503_13_gram472_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a0a25121a0a25121a04251a341a0414031 box17503_13_gram472_run16_eq (box17503_13_gram472_run24_eq)))

private def box17503_13_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram472_run24 0 0 8 10 (-119780104881971) false).map Grid.toRows)
private def box17503_13_gram472_left : Option (Grid 11) := box17503_13_gram472_leftRows.map Grid.ofRows
private theorem box17503_13_gram472_left_eq : splitChild? row17503Orientation.signs box17503_13_gram472_run24 0 0 8 10 (-119780104881971) false = box17503_13_gram472_left := by decide +kernel

private def box17503_13_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram472_run24 0 0 8 10 (-119780104881971) true).map Grid.toRows)
private def box17503_13_gram472_right : Option (Grid 11) := box17503_13_gram472_rightRows.map Grid.ofRows
private theorem box17503_13_gram472_right_eq : splitChild? row17503Orientation.signs box17503_13_gram472_run24 0 0 8 10 (-119780104881971) true = box17503_13_gram472_right := by decide +kernel

private def box17503_13_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram472_left.bind (run row17503Orientation.signs 8 0x654354a2439263726542643292a172a142a1a271325165212130321021a953a821a7729692764276a28561946592637292a1a25172513251a34182312130321064a9729697a175a174a154a192a193814381a2513251a94121a053a891a851a8718387a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram473_run0 : Option (Grid 11) := box17503_13_gram473_run0Rows.map Grid.ofRows
private theorem box17503_13_gram473_run0_eq : (box17503_13_gram472_left.bind (run row17503Orientation.signs 8 0x654354a2439263726542643292a172a142a1a271325165212130321021a953a821a7729692764276a28561946592637292a1a25172513251a34182312130321064a9729697a175a174a154a192a193814381a2513251a94121a053a891a851a8718387a184a1a381a081a25121a0)) = box17503_13_gram473_run0 := by decide +kernel

private def box17503_13_gram473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram473_run0.bind (run row17503Orientation.signs 8 0x654354a2439263726542643292a172a142a1a271325165212130321021a953a821a7729692764276a28561946592637292a1a25172513251a34182312130321064a9729697a175a174a154a192a193814381a2513251a94121a053a891a8))).map Grid.toRows)
private def box17503_13_gram473_run8 : Option (Grid 11) := box17503_13_gram473_run8Rows.map Grid.ofRows
private theorem box17503_13_gram473_run8_eq : (box17503_13_gram473_run0.bind (run row17503Orientation.signs 8 0x654354a2439263726542643292a172a142a1a271325165212130321021a953a821a7729692764276a28561946592637292a1a25172513251a34182312130321064a9729697a175a174a154a192a193814381a2513251a94121a053a891a8)) = box17503_13_gram473_run8 := by decide +kernel

private def box17503_13_gram473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram473_run8.bind (run row17503Orientation.signs 8 0x654354a2439263726542643292a172a142a1a271325165212130321021a953a821a7729692764276a28561946592637292a1a25172513251a34182312130321064a9729697a175a174a154a192a1))).map Grid.toRows)
private def box17503_13_gram473_run16 : Option (Grid 11) := box17503_13_gram473_run16Rows.map Grid.ofRows
private theorem box17503_13_gram473_run16_eq : (box17503_13_gram473_run8.bind (run row17503Orientation.signs 8 0x654354a2439263726542643292a172a142a1a271325165212130321021a953a821a7729692764276a28561946592637292a1a25172513251a34182312130321064a9729697a175a174a154a192a1)) = box17503_13_gram473_run16 := by decide +kernel

private def box17503_13_gram473_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram473_run16.bind (run row17503Orientation.signs 8 0x654354a2439263726542643292a172a142a1a271325165212130321021a953a821a7729692764276a28561946592637292a1a25172513251a34182312130))).map Grid.toRows)
private def box17503_13_gram473_run24 : Option (Grid 11) := box17503_13_gram473_run24Rows.map Grid.ofRows
private theorem box17503_13_gram473_run24_eq : (box17503_13_gram473_run16.bind (run row17503Orientation.signs 8 0x654354a2439263726542643292a172a142a1a271325165212130321021a953a821a7729692764276a28561946592637292a1a25172513251a34182312130)) = box17503_13_gram473_run24 := by decide +kernel

private def box17503_13_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram473_run24.bind (run row17503Orientation.signs 8 0x654354a2439263726542643292a172a142a1a271325165212130321021a953a821a7729692764276a28561946592))).map Grid.toRows)
private def box17503_13_gram473_run32 : Option (Grid 11) := box17503_13_gram473_run32Rows.map Grid.ofRows
private theorem box17503_13_gram473_run32_eq : (box17503_13_gram473_run24.bind (run row17503Orientation.signs 8 0x654354a2439263726542643292a172a142a1a271325165212130321021a953a821a7729692764276a28561946592)) = box17503_13_gram473_run32 := by decide +kernel

private def box17503_13_gram473_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram473_run32.bind (run row17503Orientation.signs 8 0x654354a2439263726542643292a172a142a1a271325165212130321021a9))).map Grid.toRows)
private def box17503_13_gram473_run40 : Option (Grid 11) := box17503_13_gram473_run40Rows.map Grid.ofRows
private theorem box17503_13_gram473_run40_eq : (box17503_13_gram473_run32.bind (run row17503Orientation.signs 8 0x654354a2439263726542643292a172a142a1a271325165212130321021a9)) = box17503_13_gram473_run40 := by decide +kernel

private def box17503_13_gram473_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram473_run40.bind (run row17503Orientation.signs 7 0x654354a2439263726542643292a1))).map Grid.toRows)
private def box17503_13_gram473_run48 : Option (Grid 11) := box17503_13_gram473_run48Rows.map Grid.ofRows
private theorem box17503_13_gram473_run48_eq : (box17503_13_gram473_run40.bind (run row17503Orientation.signs 7 0x654354a2439263726542643292a1)) = box17503_13_gram473_run48 := by decide +kernel

private theorem box17503_13_gram473_run : box17503_13_gram472_left.bind (run row17503Orientation.signs 55 0x654354a2439263726542643292a172a142a1a271325165212130321021a953a821a7729692764276a28561946592637292a1a25172513251a34182312130321064a9729697a175a174a154a192a193814381a2513251a94121a053a891a851a8718387a184a1a381a081a25121a0) = box17503_13_gram473_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x654354a2439263726542643292a172a142a1a271325165212130321021a953a821a7729692764276a28561946592637292a1a25172513251a34182312130321064a9729697a175a174a154a192a193814381a2513251a94121a053a891a851a8718387a184a1a381a081a25121a0 box17503_13_gram473_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x654354a2439263726542643292a172a142a1a271325165212130321021a953a821a7729692764276a28561946592637292a1a25172513251a34182312130321064a9729697a175a174a154a192a193814381a2513251a94121a053a891a8 box17503_13_gram473_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x654354a2439263726542643292a172a142a1a271325165212130321021a953a821a7729692764276a28561946592637292a1a25172513251a34182312130321064a9729697a175a174a154a192a1 box17503_13_gram473_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x654354a2439263726542643292a172a142a1a271325165212130321021a953a821a7729692764276a28561946592637292a1a25172513251a34182312130 box17503_13_gram473_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x654354a2439263726542643292a172a142a1a271325165212130321021a953a821a7729692764276a28561946592 box17503_13_gram473_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x654354a2439263726542643292a172a142a1a271325165212130321021a9 box17503_13_gram473_run40_eq (box17503_13_gram473_run48_eq))))))

def box17503_13_gram473 : Tree 11 := .close 55 0x654354a2439263726542643292a172a142a1a271325165212130321021a953a821a7729692764276a28561946592637292a1a25172513251a34182312130321064a9729697a175a174a154a192a193814381a2513251a94121a053a891a851a8718387a184a1a381a081a25121a0
private theorem box17503_13_gram473_checked : box17503_13_gram473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram472_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram473_run (by decide +kernel)

private def box17503_13_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram472_right.bind (run row17503Orientation.signs 8 0x326463546493426364536592639293726372976292a142a1a271a2517251213032107296927692a14351a2517251425132512130321075a154a13251a94121a053a851a8a381a081))).map Grid.toRows)
private def box17503_13_gram474_run0 : Option (Grid 11) := box17503_13_gram474_run0Rows.map Grid.ofRows
private theorem box17503_13_gram474_run0_eq : (box17503_13_gram472_right.bind (run row17503Orientation.signs 8 0x326463546493426364536592639293726372976292a142a1a271a2517251213032107296927692a14351a2517251425132512130321075a154a13251a94121a053a851a8a381a081)) = box17503_13_gram474_run0 := by decide +kernel

private def box17503_13_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram474_run0.bind (run row17503Orientation.signs 8 0x326463546493426364536592639293726372976292a142a1a271a2517251213032107296927692a14351a2517251425132512130321075a1))).map Grid.toRows)
private def box17503_13_gram474_run8 : Option (Grid 11) := box17503_13_gram474_run8Rows.map Grid.ofRows
private theorem box17503_13_gram474_run8_eq : (box17503_13_gram474_run0.bind (run row17503Orientation.signs 8 0x326463546493426364536592639293726372976292a142a1a271a2517251213032107296927692a14351a2517251425132512130321075a1)) = box17503_13_gram474_run8 := by decide +kernel

private def box17503_13_gram474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram474_run8.bind (run row17503Orientation.signs 8 0x326463546493426364536592639293726372976292a142a1a271a2517251213032107296927692a1))).map Grid.toRows)
private def box17503_13_gram474_run16 : Option (Grid 11) := box17503_13_gram474_run16Rows.map Grid.ofRows
private theorem box17503_13_gram474_run16_eq : (box17503_13_gram474_run8.bind (run row17503Orientation.signs 8 0x326463546493426364536592639293726372976292a142a1a271a2517251213032107296927692a1)) = box17503_13_gram474_run16 := by decide +kernel

private def box17503_13_gram474_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram474_run16.bind (run row17503Orientation.signs 8 0x326463546493426364536592639293726372976292a142a1))).map Grid.toRows)
private def box17503_13_gram474_run24 : Option (Grid 11) := box17503_13_gram474_run24Rows.map Grid.ofRows
private theorem box17503_13_gram474_run24_eq : (box17503_13_gram474_run16.bind (run row17503Orientation.signs 8 0x326463546493426364536592639293726372976292a142a1)) = box17503_13_gram474_run24 := by decide +kernel

private def box17503_13_gram474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram474_run24.bind (run row17503Orientation.signs 4 0x3264635464934263))).map Grid.toRows)
private def box17503_13_gram474_run32 : Option (Grid 11) := box17503_13_gram474_run32Rows.map Grid.ofRows
private theorem box17503_13_gram474_run32_eq : (box17503_13_gram474_run24.bind (run row17503Orientation.signs 4 0x3264635464934263)) = box17503_13_gram474_run32 := by decide +kernel

private theorem box17503_13_gram474_run : box17503_13_gram472_right.bind (run row17503Orientation.signs 36 0x326463546493426364536592639293726372976292a142a1a271a2517251213032107296927692a14351a2517251425132512130321075a154a13251a94121a053a851a8a381a081) = box17503_13_gram474_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x326463546493426364536592639293726372976292a142a1a271a2517251213032107296927692a14351a2517251425132512130321075a154a13251a94121a053a851a8a381a081 box17503_13_gram474_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x326463546493426364536592639293726372976292a142a1a271a2517251213032107296927692a14351a2517251425132512130321075a1 box17503_13_gram474_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x326463546493426364536592639293726372976292a142a1a271a2517251213032107296927692a1 box17503_13_gram474_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x326463546493426364536592639293726372976292a142a1 box17503_13_gram474_run24_eq (box17503_13_gram474_run32_eq))))

def box17503_13_gram474 : Tree 11 := .close 36 0x326463546493426364536592639293726372976292a142a1a271a2517251213032107296927692a14351a2517251425132512130321075a154a13251a94121a053a851a8a381a081
private theorem box17503_13_gram474_checked : box17503_13_gram474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram472_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram474_run (by decide +kernel)

def box17503_13_gram472 : Tree 11 := .split 26 0xa25121a0a25121a0a25121a04251a341a04140315198954397a154a19381438153a891a851a8519891a4954384a154a1a381a081 8 10 (-119780104881971) box17503_13_gram473 box17503_13_gram474
private theorem box17503_13_gram472_checked : box17503_13_gram472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram468_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram472_run box17503_13_gram472_left_eq box17503_13_gram472_right_eq box17503_13_gram473_checked box17503_13_gram474_checked

def box17503_13_gram468 : Tree 11 := .split 18 0x51987453954375a154a15198954354a15198954354a1438153a851a884a1a38193818031 1 10 (95024492582794) box17503_13_gram469 box17503_13_gram472
private theorem box17503_13_gram468_checked : box17503_13_gram468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram467_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram468_run box17503_13_gram468_left_eq box17503_13_gram468_right_eq box17503_13_gram469_checked box17503_13_gram472_checked

private def box17503_13_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram467_right.bind (run row17503Orientation.signs 8 0x2176619464536592637292a172a12130321053a832a87296a285976292a172a18231a3212130321032a8a28582312130321032a8a285823121a0321054a1a251a341a041403121a0519882a5954354a14381a941a0414031a21053a891a851a8938484a1a3814381a0818431))).map Grid.toRows)
private def box17503_13_gram475_run0 : Option (Grid 11) := box17503_13_gram475_run0Rows.map Grid.ofRows
private theorem box17503_13_gram475_run0_eq : (box17503_13_gram467_right.bind (run row17503Orientation.signs 8 0x2176619464536592637292a172a12130321053a832a87296a285976292a172a18231a3212130321032a8a28582312130321032a8a285823121a0321054a1a251a341a041403121a0519882a5954354a14381a941a0414031a21053a891a851a8938484a1a3814381a0818431)) = box17503_13_gram475_run0 := by decide +kernel

private def box17503_13_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram475_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637292a172a12130321053a832a87296a285976292a172a18231a3212130321032a8a28582312130321032a8a285823121a0321054a1a251a341a041403121a0519882a5954354a14381a941a0414031a21053a8))).map Grid.toRows)
private def box17503_13_gram475_run8 : Option (Grid 11) := box17503_13_gram475_run8Rows.map Grid.ofRows
private theorem box17503_13_gram475_run8_eq : (box17503_13_gram475_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637292a172a12130321053a832a87296a285976292a172a18231a3212130321032a8a28582312130321032a8a285823121a0321054a1a251a341a041403121a0519882a5954354a14381a941a0414031a21053a8)) = box17503_13_gram475_run8 := by decide +kernel

private def box17503_13_gram475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram475_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637292a172a12130321053a832a87296a285976292a172a18231a3212130321032a8a28582312130321032a8a285823121a0321054a1a251a341a041403121a0519882a5))).map Grid.toRows)
private def box17503_13_gram475_run16 : Option (Grid 11) := box17503_13_gram475_run16Rows.map Grid.ofRows
private theorem box17503_13_gram475_run16_eq : (box17503_13_gram475_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637292a172a12130321053a832a87296a285976292a172a18231a3212130321032a8a28582312130321032a8a285823121a0321054a1a251a341a041403121a0519882a5)) = box17503_13_gram475_run16 := by decide +kernel

private def box17503_13_gram475_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram475_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637292a172a12130321053a832a87296a285976292a172a18231a3212130321032a8a28582312130321032a8a285823121a03210))).map Grid.toRows)
private def box17503_13_gram475_run24 : Option (Grid 11) := box17503_13_gram475_run24Rows.map Grid.ofRows
private theorem box17503_13_gram475_run24_eq : (box17503_13_gram475_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637292a172a12130321053a832a87296a285976292a172a18231a3212130321032a8a28582312130321032a8a285823121a03210)) = box17503_13_gram475_run24 := by decide +kernel

private def box17503_13_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram475_run24.bind (run row17503Orientation.signs 8 0x2176619464536592637292a172a12130321053a832a87296a285976292a172a18231a3212130321032a8a285))).map Grid.toRows)
private def box17503_13_gram475_run32 : Option (Grid 11) := box17503_13_gram475_run32Rows.map Grid.ofRows
private theorem box17503_13_gram475_run32_eq : (box17503_13_gram475_run24.bind (run row17503Orientation.signs 8 0x2176619464536592637292a172a12130321053a832a87296a285976292a172a18231a3212130321032a8a285)) = box17503_13_gram475_run32 := by decide +kernel

private def box17503_13_gram475_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram475_run32.bind (run row17503Orientation.signs 8 0x2176619464536592637292a172a12130321053a832a87296a2859762))).map Grid.toRows)
private def box17503_13_gram475_run40 : Option (Grid 11) := box17503_13_gram475_run40Rows.map Grid.ofRows
private theorem box17503_13_gram475_run40_eq : (box17503_13_gram475_run32.bind (run row17503Orientation.signs 8 0x2176619464536592637292a172a12130321053a832a87296a2859762)) = box17503_13_gram475_run40 := by decide +kernel

private def box17503_13_gram475_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram475_run40.bind (run row17503Orientation.signs 6 0x2176619464536592637292a1))).map Grid.toRows)
private def box17503_13_gram475_run48 : Option (Grid 11) := box17503_13_gram475_run48Rows.map Grid.ofRows
private theorem box17503_13_gram475_run48_eq : (box17503_13_gram475_run40.bind (run row17503Orientation.signs 6 0x2176619464536592637292a1)) = box17503_13_gram475_run48 := by decide +kernel

private theorem box17503_13_gram475_run : box17503_13_gram467_right.bind (run row17503Orientation.signs 54 0x2176619464536592637292a172a12130321053a832a87296a285976292a172a18231a3212130321032a8a28582312130321032a8a285823121a0321054a1a251a341a041403121a0519882a5954354a14381a941a0414031a21053a891a851a8938484a1a3814381a0818431) = box17503_13_gram475_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x2176619464536592637292a172a12130321053a832a87296a285976292a172a18231a3212130321032a8a28582312130321032a8a285823121a0321054a1a251a341a041403121a0519882a5954354a14381a941a0414031a21053a891a851a8938484a1a3814381a0818431 box17503_13_gram475_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x2176619464536592637292a172a12130321053a832a87296a285976292a172a18231a3212130321032a8a28582312130321032a8a285823121a0321054a1a251a341a041403121a0519882a5954354a14381a941a0414031a21053a8 box17503_13_gram475_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x2176619464536592637292a172a12130321053a832a87296a285976292a172a18231a3212130321032a8a28582312130321032a8a285823121a0321054a1a251a341a041403121a0519882a5 box17503_13_gram475_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x2176619464536592637292a172a12130321053a832a87296a285976292a172a18231a3212130321032a8a28582312130321032a8a285823121a03210 box17503_13_gram475_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x2176619464536592637292a172a12130321053a832a87296a285976292a172a18231a3212130321032a8a285 box17503_13_gram475_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x2176619464536592637292a172a12130321053a832a87296a2859762 box17503_13_gram475_run40_eq (box17503_13_gram475_run48_eq))))))

def box17503_13_gram475 : Tree 11 := .close 54 0x2176619464536592637292a172a12130321053a832a87296a285976292a172a18231a3212130321032a8a28582312130321032a8a285823121a0321054a1a251a341a041403121a0519882a5954354a14381a941a0414031a21053a891a851a8938484a1a3814381a0818431
private theorem box17503_13_gram475_checked : box17503_13_gram475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram467_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram475_run (by decide +kernel)

def box17503_13_gram467 : Tree 11 := .split 8 0x90a1a941904191a8a28584a140a1a081 1 8 (188213684013902) box17503_13_gram468 box17503_13_gram475
private theorem box17503_13_gram467_checked : box17503_13_gram467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram466_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram467_run box17503_13_gram467_left_eq box17503_13_gram467_right_eq box17503_13_gram468_checked box17503_13_gram475_checked

private def box17503_13_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram466_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_13_gram476_run0 : Option (Grid 11) := box17503_13_gram476_run0Rows.map Grid.ofRows
private theorem box17503_13_gram476_run0_eq : (box17503_13_gram466_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_13_gram476_run0 := by decide +kernel

private theorem box17503_13_gram476_run : box17503_13_gram466_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_13_gram476_run0 :=
  box17503_13_gram476_run0_eq

private def box17503_13_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram476_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram476_left : Option (Grid 11) := box17503_13_gram476_leftRows.map Grid.ofRows
private theorem box17503_13_gram476_left_eq : splitChild? row17503Orientation.signs box17503_13_gram476_run0 0 0 1 8 (188213684013902) false = box17503_13_gram476_left := by decide +kernel

private def box17503_13_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram476_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram476_right : Option (Grid 11) := box17503_13_gram476_rightRows.map Grid.ofRows
private theorem box17503_13_gram476_right_eq : splitChild? row17503Orientation.signs box17503_13_gram476_run0 0 0 1 8 (188213684013902) true = box17503_13_gram476_right := by decide +kernel

private def box17503_13_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram476_left.bind (run row17503Orientation.signs 7 0x90a19041a03140a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram477_run0 : Option (Grid 11) := box17503_13_gram477_run0Rows.map Grid.ofRows
private theorem box17503_13_gram477_run0_eq : (box17503_13_gram476_left.bind (run row17503Orientation.signs 7 0x90a19041a03140a1a381a0818031)) = box17503_13_gram477_run0 := by decide +kernel

private theorem box17503_13_gram477_run : box17503_13_gram476_left.bind (run row17503Orientation.signs 7 0x90a19041a03140a1a381a0818031) = box17503_13_gram477_run0 :=
  box17503_13_gram477_run0_eq

private def box17503_13_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram477_run0 0 0 1 10 (95024492582794) false).map Grid.toRows)
private def box17503_13_gram477_left : Option (Grid 11) := box17503_13_gram477_leftRows.map Grid.ofRows
private theorem box17503_13_gram477_left_eq : splitChild? row17503Orientation.signs box17503_13_gram477_run0 0 0 1 10 (95024492582794) false = box17503_13_gram477_left := by decide +kernel

private def box17503_13_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram477_run0 0 0 1 10 (95024492582794) true).map Grid.toRows)
private def box17503_13_gram477_right : Option (Grid 11) := box17503_13_gram477_rightRows.map Grid.ofRows
private theorem box17503_13_gram477_right_eq : splitChild? row17503Orientation.signs box17503_13_gram477_run0 0 0 1 10 (95024492582794) true = box17503_13_gram477_right := by decide +kernel

private def box17503_13_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram477_left.bind (run row17503Orientation.signs 8 0x439292a142a1a25121a0321021a99276a2517251425121a0938497a175a154a14381a251a941215051a850a8918484a1a081))).map Grid.toRows)
private def box17503_13_gram478_run0 : Option (Grid 11) := box17503_13_gram478_run0Rows.map Grid.ofRows
private theorem box17503_13_gram478_run0_eq : (box17503_13_gram477_left.bind (run row17503Orientation.signs 8 0x439292a142a1a25121a0321021a99276a2517251425121a0938497a175a154a14381a251a941215051a850a8918484a1a081)) = box17503_13_gram478_run0 := by decide +kernel

private def box17503_13_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram478_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a25121a0321021a99276a2517251425121a0938497a175a154a14381))).map Grid.toRows)
private def box17503_13_gram478_run8 : Option (Grid 11) := box17503_13_gram478_run8Rows.map Grid.ofRows
private theorem box17503_13_gram478_run8_eq : (box17503_13_gram478_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a25121a0321021a99276a2517251425121a0938497a175a154a14381)) = box17503_13_gram478_run8 := by decide +kernel

private def box17503_13_gram478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram478_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a25121a0321021a99276a251))).map Grid.toRows)
private def box17503_13_gram478_run16 : Option (Grid 11) := box17503_13_gram478_run16Rows.map Grid.ofRows
private theorem box17503_13_gram478_run16_eq : (box17503_13_gram478_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a25121a0321021a99276a251)) = box17503_13_gram478_run16 := by decide +kernel

private def box17503_13_gram478_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram478_run16.bind (run row17503Orientation.signs 1 0x4392))).map Grid.toRows)
private def box17503_13_gram478_run24 : Option (Grid 11) := box17503_13_gram478_run24Rows.map Grid.ofRows
private theorem box17503_13_gram478_run24_eq : (box17503_13_gram478_run16.bind (run row17503Orientation.signs 1 0x4392)) = box17503_13_gram478_run24 := by decide +kernel

private theorem box17503_13_gram478_run : box17503_13_gram477_left.bind (run row17503Orientation.signs 25 0x439292a142a1a25121a0321021a99276a2517251425121a0938497a175a154a14381a251a941215051a850a8918484a1a081) = box17503_13_gram478_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x439292a142a1a25121a0321021a99276a2517251425121a0938497a175a154a14381a251a941215051a850a8918484a1a081 box17503_13_gram478_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x439292a142a1a25121a0321021a99276a2517251425121a0938497a175a154a14381 box17503_13_gram478_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x439292a142a1a25121a0321021a99276a251 box17503_13_gram478_run16_eq (box17503_13_gram478_run24_eq)))

def box17503_13_gram478 : Tree 11 := .close 25 0x439292a142a1a25121a0321021a99276a2517251425121a0938497a175a154a14381a251a941215051a850a8918484a1a081
private theorem box17503_13_gram478_checked : box17503_13_gram478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram477_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram478_run (by decide +kernel)

private def box17503_13_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram477_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a087a597a175a1a251a94151a891a451a4a081))).map Grid.toRows)
private def box17503_13_gram479_run0 : Option (Grid 11) := box17503_13_gram479_run0Rows.map Grid.ofRows
private theorem box17503_13_gram479_run0_eq : (box17503_13_gram477_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a087a597a175a1a251a94151a891a451a4a081)) = box17503_13_gram479_run0 := by decide +kernel

private def box17503_13_gram479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram479_run0.bind (run row17503Orientation.signs 5 0xa25121a0a25121a087a5))).map Grid.toRows)
private def box17503_13_gram479_run8 : Option (Grid 11) := box17503_13_gram479_run8Rows.map Grid.ofRows
private theorem box17503_13_gram479_run8_eq : (box17503_13_gram479_run0.bind (run row17503Orientation.signs 5 0xa25121a0a25121a087a5)) = box17503_13_gram479_run8 := by decide +kernel

private theorem box17503_13_gram479_run : box17503_13_gram477_right.bind (run row17503Orientation.signs 13 0xa25121a0a25121a087a597a175a1a251a94151a891a451a4a081) = box17503_13_gram479_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa25121a0a25121a087a597a175a1a251a94151a891a451a4a081 box17503_13_gram479_run0_eq (box17503_13_gram479_run8_eq)

private def box17503_13_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram479_run8 0 0 8 10 (-107402298732383) false).map Grid.toRows)
private def box17503_13_gram479_left : Option (Grid 11) := box17503_13_gram479_leftRows.map Grid.ofRows
private theorem box17503_13_gram479_left_eq : splitChild? row17503Orientation.signs box17503_13_gram479_run8 0 0 8 10 (-107402298732383) false = box17503_13_gram479_left := by decide +kernel

private def box17503_13_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram479_run8 0 0 8 10 (-107402298732383) true).map Grid.toRows)
private def box17503_13_gram479_right : Option (Grid 11) := box17503_13_gram479_rightRows.map Grid.ofRows
private theorem box17503_13_gram479_right_eq : splitChild? row17503Orientation.signs box17503_13_gram479_run8 0 0 8 10 (-107402298732383) true = box17503_13_gram479_right := by decide +kernel

private def box17503_13_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram479_left.bind (run row17503Orientation.signs 8 0x7092907297629732703292a1725132512130321021a9729692769384708397a175a192a14381a25172513251a94121a053a891a851a870a89084718387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram480_run0 : Option (Grid 11) := box17503_13_gram480_run0Rows.map Grid.ofRows
private theorem box17503_13_gram480_run0_eq : (box17503_13_gram479_left.bind (run row17503Orientation.signs 8 0x7092907297629732703292a1725132512130321021a9729692769384708397a175a192a14381a25172513251a94121a053a891a851a870a89084718387a184a140a1a381a081a25121a0)) = box17503_13_gram480_run0 := by decide +kernel

private def box17503_13_gram480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram480_run0.bind (run row17503Orientation.signs 8 0x7092907297629732703292a1725132512130321021a9729692769384708397a175a192a14381a25172513251a94121a053a891a851a870a89084))).map Grid.toRows)
private def box17503_13_gram480_run8 : Option (Grid 11) := box17503_13_gram480_run8Rows.map Grid.ofRows
private theorem box17503_13_gram480_run8_eq : (box17503_13_gram480_run0.bind (run row17503Orientation.signs 8 0x7092907297629732703292a1725132512130321021a9729692769384708397a175a192a14381a25172513251a94121a053a891a851a870a89084)) = box17503_13_gram480_run8 := by decide +kernel

private def box17503_13_gram480_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram480_run8.bind (run row17503Orientation.signs 8 0x7092907297629732703292a1725132512130321021a9729692769384708397a175a192a14381a2517251))).map Grid.toRows)
private def box17503_13_gram480_run16 : Option (Grid 11) := box17503_13_gram480_run16Rows.map Grid.ofRows
private theorem box17503_13_gram480_run16_eq : (box17503_13_gram480_run8.bind (run row17503Orientation.signs 8 0x7092907297629732703292a1725132512130321021a9729692769384708397a175a192a14381a2517251)) = box17503_13_gram480_run16 := by decide +kernel

private def box17503_13_gram480_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram480_run16.bind (run row17503Orientation.signs 8 0x7092907297629732703292a1725132512130321021a972969276))).map Grid.toRows)
private def box17503_13_gram480_run24 : Option (Grid 11) := box17503_13_gram480_run24Rows.map Grid.ofRows
private theorem box17503_13_gram480_run24_eq : (box17503_13_gram480_run16.bind (run row17503Orientation.signs 8 0x7092907297629732703292a1725132512130321021a972969276)) = box17503_13_gram480_run24 := by decide +kernel

private def box17503_13_gram480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram480_run24.bind (run row17503Orientation.signs 5 0x70929072976297327032))).map Grid.toRows)
private def box17503_13_gram480_run32 : Option (Grid 11) := box17503_13_gram480_run32Rows.map Grid.ofRows
private theorem box17503_13_gram480_run32_eq : (box17503_13_gram480_run24.bind (run row17503Orientation.signs 5 0x70929072976297327032)) = box17503_13_gram480_run32 := by decide +kernel

private theorem box17503_13_gram480_run : box17503_13_gram479_left.bind (run row17503Orientation.signs 37 0x7092907297629732703292a1725132512130321021a9729692769384708397a175a192a14381a25172513251a94121a053a891a851a870a89084718387a184a140a1a381a081a25121a0) = box17503_13_gram480_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x7092907297629732703292a1725132512130321021a9729692769384708397a175a192a14381a25172513251a94121a053a891a851a870a89084718387a184a140a1a381a081a25121a0 box17503_13_gram480_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x7092907297629732703292a1725132512130321021a9729692769384708397a175a192a14381a25172513251a94121a053a891a851a870a89084 box17503_13_gram480_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x7092907297629732703292a1725132512130321021a9729692769384708397a175a192a14381a2517251 box17503_13_gram480_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x7092907297629732703292a1725132512130321021a972969276 box17503_13_gram480_run24_eq (box17503_13_gram480_run32_eq))))

def box17503_13_gram480 : Tree 11 := .close 37 0x7092907297629732703292a1725132512130321021a9729692769384708397a175a192a14381a25172513251a94121a053a891a851a870a89084718387a184a140a1a381a081a25121a0
private theorem box17503_13_gram480_checked : box17503_13_gram480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram479_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram480_run (by decide +kernel)

private def box17503_13_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram479_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a851a872969276918484a192a1a081a251725121a0))).map Grid.toRows)
private def box17503_13_gram481_run0 : Option (Grid 11) := box17503_13_gram481_run0Rows.map Grid.ofRows
private theorem box17503_13_gram481_run0_eq : (box17503_13_gram479_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a851a872969276918484a192a1a081a251725121a0)) = box17503_13_gram481_run0 := by decide +kernel

private def box17503_13_gram481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram481_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a851a87296))).map Grid.toRows)
private def box17503_13_gram481_run8 : Option (Grid 11) := box17503_13_gram481_run8Rows.map Grid.ofRows
private theorem box17503_13_gram481_run8_eq : (box17503_13_gram481_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a851a87296)) = box17503_13_gram481_run8 := by decide +kernel

private def box17503_13_gram481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram481_run8.bind (run row17503Orientation.signs 6 0x21a7219772969276976297a1))).map Grid.toRows)
private def box17503_13_gram481_run16 : Option (Grid 11) := box17503_13_gram481_run16Rows.map Grid.ofRows
private theorem box17503_13_gram481_run16_eq : (box17503_13_gram481_run8.bind (run row17503Orientation.signs 6 0x21a7219772969276976297a1)) = box17503_13_gram481_run16 := by decide +kernel

private theorem box17503_13_gram481_run : box17503_13_gram479_right.bind (run row17503Orientation.signs 22 0x21a7219772969276976297a192a1a2517251a94121a091a851a872969276918484a192a1a081a251725121a0) = box17503_13_gram481_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a7219772969276976297a192a1a2517251a94121a091a851a872969276918484a192a1a081a251725121a0 box17503_13_gram481_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a7219772969276976297a192a1a2517251a94121a091a851a87296 box17503_13_gram481_run8_eq (box17503_13_gram481_run16_eq))

def box17503_13_gram481 : Tree 11 := .close 22 0x21a7219772969276976297a192a1a2517251a94121a091a851a872969276918484a192a1a081a251725121a0
private theorem box17503_13_gram481_checked : box17503_13_gram481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram479_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram481_run (by decide +kernel)

def box17503_13_gram479 : Tree 11 := .split 13 0xa25121a0a25121a087a597a175a1a251a94151a891a451a4a081 8 10 (-107402298732383) box17503_13_gram480 box17503_13_gram481
private theorem box17503_13_gram479_checked : box17503_13_gram479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram477_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram479_run box17503_13_gram479_left_eq box17503_13_gram479_right_eq box17503_13_gram480_checked box17503_13_gram481_checked

def box17503_13_gram477 : Tree 11 := .split 7 0x90a19041a03140a1a381a0818031 1 10 (95024492582794) box17503_13_gram478 box17503_13_gram479
private theorem box17503_13_gram477_checked : box17503_13_gram477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram476_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram477_run box17503_13_gram477_left_eq box17503_13_gram477_right_eq box17503_13_gram478_checked box17503_13_gram479_checked

private def box17503_13_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram476_right.bind (run row17503Orientation.signs 8 0x519895a8954354a174515198954375a154a193814381a941a0419041403153a891a851a887a184a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_13_gram482_run0 : Option (Grid 11) := box17503_13_gram482_run0Rows.map Grid.ofRows
private theorem box17503_13_gram482_run0_eq : (box17503_13_gram476_right.bind (run row17503Orientation.signs 8 0x519895a8954354a174515198954375a154a193814381a941a0419041403153a891a851a887a184a140a1a3814381a08184318031)) = box17503_13_gram482_run0 := by decide +kernel

private def box17503_13_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram482_run0.bind (run row17503Orientation.signs 8 0x519895a8954354a174515198954375a154a193814381a941a0419041403153a891a851a8))).map Grid.toRows)
private def box17503_13_gram482_run8 : Option (Grid 11) := box17503_13_gram482_run8Rows.map Grid.ofRows
private theorem box17503_13_gram482_run8_eq : (box17503_13_gram482_run0.bind (run row17503Orientation.signs 8 0x519895a8954354a174515198954375a154a193814381a941a0419041403153a891a851a8)) = box17503_13_gram482_run8 := by decide +kernel

private def box17503_13_gram482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram482_run8.bind (run row17503Orientation.signs 8 0x519895a8954354a174515198954375a154a19381))).map Grid.toRows)
private def box17503_13_gram482_run16 : Option (Grid 11) := box17503_13_gram482_run16Rows.map Grid.ofRows
private theorem box17503_13_gram482_run16_eq : (box17503_13_gram482_run8.bind (run row17503Orientation.signs 8 0x519895a8954354a174515198954375a154a19381)) = box17503_13_gram482_run16 := by decide +kernel

private def box17503_13_gram482_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram482_run16.bind (run row17503Orientation.signs 2 0x519895a8))).map Grid.toRows)
private def box17503_13_gram482_run24 : Option (Grid 11) := box17503_13_gram482_run24Rows.map Grid.ofRows
private theorem box17503_13_gram482_run24_eq : (box17503_13_gram482_run16.bind (run row17503Orientation.signs 2 0x519895a8)) = box17503_13_gram482_run24 := by decide +kernel

private theorem box17503_13_gram482_run : box17503_13_gram476_right.bind (run row17503Orientation.signs 26 0x519895a8954354a174515198954375a154a193814381a941a0419041403153a891a851a887a184a140a1a3814381a08184318031) = box17503_13_gram482_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x519895a8954354a174515198954375a154a193814381a941a0419041403153a891a851a887a184a140a1a3814381a08184318031 box17503_13_gram482_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x519895a8954354a174515198954375a154a193814381a941a0419041403153a891a851a8 box17503_13_gram482_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x519895a8954354a174515198954375a154a19381 box17503_13_gram482_run16_eq (box17503_13_gram482_run24_eq)))

private def box17503_13_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram482_run24 0 0 1 10 (95024492582794) false).map Grid.toRows)
private def box17503_13_gram482_left : Option (Grid 11) := box17503_13_gram482_leftRows.map Grid.ofRows
private theorem box17503_13_gram482_left_eq : splitChild? row17503Orientation.signs box17503_13_gram482_run24 0 0 1 10 (95024492582794) false = box17503_13_gram482_left := by decide +kernel

private def box17503_13_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram482_run24 0 0 1 10 (95024492582794) true).map Grid.toRows)
private def box17503_13_gram482_right : Option (Grid 11) := box17503_13_gram482_rightRows.map Grid.ofRows
private theorem box17503_13_gram482_right_eq : splitChild? row17503Orientation.signs box17503_13_gram482_run24 0 0 1 10 (95024492582794) true = box17503_13_gram482_right := by decide +kernel

private def box17503_13_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram482_left.bind (run row17503Orientation.signs 8 0xa25121a0a251a041403121a087a575a154a14381a251215051a850a897a184a140a1))).map Grid.toRows)
private def box17503_13_gram483_run0 : Option (Grid 11) := box17503_13_gram483_run0Rows.map Grid.ofRows
private theorem box17503_13_gram483_run0_eq : (box17503_13_gram482_left.bind (run row17503Orientation.signs 8 0xa25121a0a251a041403121a087a575a154a14381a251215051a850a897a184a140a1)) = box17503_13_gram483_run0 := by decide +kernel

private def box17503_13_gram483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram483_run0.bind (run row17503Orientation.signs 8 0xa25121a0a251a041403121a087a575a154a1))).map Grid.toRows)
private def box17503_13_gram483_run8 : Option (Grid 11) := box17503_13_gram483_run8Rows.map Grid.ofRows
private theorem box17503_13_gram483_run8_eq : (box17503_13_gram483_run0.bind (run row17503Orientation.signs 8 0xa25121a0a251a041403121a087a575a154a1)) = box17503_13_gram483_run8 := by decide +kernel

private def box17503_13_gram483_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram483_run8.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_13_gram483_run16 : Option (Grid 11) := box17503_13_gram483_run16Rows.map Grid.ofRows
private theorem box17503_13_gram483_run16_eq : (box17503_13_gram483_run8.bind (run row17503Orientation.signs 1 0xa251)) = box17503_13_gram483_run16 := by decide +kernel

private theorem box17503_13_gram483_run : box17503_13_gram482_left.bind (run row17503Orientation.signs 17 0xa25121a0a251a041403121a087a575a154a14381a251215051a850a897a184a140a1) = box17503_13_gram483_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa25121a0a251a041403121a087a575a154a14381a251215051a850a897a184a140a1 box17503_13_gram483_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121a0a251a041403121a087a575a154a1 box17503_13_gram483_run8_eq (box17503_13_gram483_run16_eq))

private def box17503_13_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram483_run16 0 0 8 10 (-107402298732383) false).map Grid.toRows)
private def box17503_13_gram483_left : Option (Grid 11) := box17503_13_gram483_leftRows.map Grid.ofRows
private theorem box17503_13_gram483_left_eq : splitChild? row17503Orientation.signs box17503_13_gram483_run16 0 0 8 10 (-107402298732383) false = box17503_13_gram483_left := by decide +kernel

private def box17503_13_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram483_run16 0 0 8 10 (-107402298732383) true).map Grid.toRows)
private def box17503_13_gram483_right : Option (Grid 11) := box17503_13_gram483_rightRows.map Grid.ofRows
private theorem box17503_13_gram483_right_eq : splitChild? row17503Orientation.signs box17503_13_gram483_run16 0 0 8 10 (-107402298732383) true = box17503_13_gram483_right := by decide +kernel

private def box17503_13_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram483_left.bind (run row17503Orientation.signs 8 0x60434392609263729072607297626342643292a172a142a12130321042987296927682a5a28593849084637292a14351a25172514251325182312130321064a9729675a154a192a13251a94121a053a891a851a8708384a170a1a381a081))).map Grid.toRows)
private def box17503_13_gram484_run0 : Option (Grid 11) := box17503_13_gram484_run0Rows.map Grid.ofRows
private theorem box17503_13_gram484_run0_eq : (box17503_13_gram483_left.bind (run row17503Orientation.signs 8 0x60434392609263729072607297626342643292a172a142a12130321042987296927682a5a28593849084637292a14351a25172514251325182312130321064a9729675a154a192a13251a94121a053a891a851a8708384a170a1a381a081)) = box17503_13_gram484_run0 := by decide +kernel

private def box17503_13_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram484_run0.bind (run row17503Orientation.signs 8 0x60434392609263729072607297626342643292a172a142a12130321042987296927682a5a28593849084637292a14351a25172514251325182312130321064a9729675a154a192a13251a94121a0))).map Grid.toRows)
private def box17503_13_gram484_run8 : Option (Grid 11) := box17503_13_gram484_run8Rows.map Grid.ofRows
private theorem box17503_13_gram484_run8_eq : (box17503_13_gram484_run0.bind (run row17503Orientation.signs 8 0x60434392609263729072607297626342643292a172a142a12130321042987296927682a5a28593849084637292a14351a25172514251325182312130321064a9729675a154a192a13251a94121a0)) = box17503_13_gram484_run8 := by decide +kernel

private def box17503_13_gram484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram484_run8.bind (run row17503Orientation.signs 8 0x60434392609263729072607297626342643292a172a142a12130321042987296927682a5a28593849084637292a14351a251725142513251823121303210))).map Grid.toRows)
private def box17503_13_gram484_run16 : Option (Grid 11) := box17503_13_gram484_run16Rows.map Grid.ofRows
private theorem box17503_13_gram484_run16_eq : (box17503_13_gram484_run8.bind (run row17503Orientation.signs 8 0x60434392609263729072607297626342643292a172a142a12130321042987296927682a5a28593849084637292a14351a251725142513251823121303210)) = box17503_13_gram484_run16 := by decide +kernel

private def box17503_13_gram484_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram484_run16.bind (run row17503Orientation.signs 8 0x60434392609263729072607297626342643292a172a142a12130321042987296927682a5a28593849084637292a1))).map Grid.toRows)
private def box17503_13_gram484_run24 : Option (Grid 11) := box17503_13_gram484_run24Rows.map Grid.ofRows
private theorem box17503_13_gram484_run24_eq : (box17503_13_gram484_run16.bind (run row17503Orientation.signs 8 0x60434392609263729072607297626342643292a172a142a12130321042987296927682a5a28593849084637292a1)) = box17503_13_gram484_run24 := by decide +kernel

private def box17503_13_gram484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram484_run24.bind (run row17503Orientation.signs 8 0x60434392609263729072607297626342643292a172a142a1213032104298))).map Grid.toRows)
private def box17503_13_gram484_run32 : Option (Grid 11) := box17503_13_gram484_run32Rows.map Grid.ofRows
private theorem box17503_13_gram484_run32_eq : (box17503_13_gram484_run24.bind (run row17503Orientation.signs 8 0x60434392609263729072607297626342643292a172a142a1213032104298)) = box17503_13_gram484_run32 := by decide +kernel

private def box17503_13_gram484_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram484_run32.bind (run row17503Orientation.signs 7 0x6043439260926372907260729762))).map Grid.toRows)
private def box17503_13_gram484_run40 : Option (Grid 11) := box17503_13_gram484_run40Rows.map Grid.ofRows
private theorem box17503_13_gram484_run40_eq : (box17503_13_gram484_run32.bind (run row17503Orientation.signs 7 0x6043439260926372907260729762)) = box17503_13_gram484_run40 := by decide +kernel

private theorem box17503_13_gram484_run : box17503_13_gram483_left.bind (run row17503Orientation.signs 47 0x60434392609263729072607297626342643292a172a142a12130321042987296927682a5a28593849084637292a14351a25172514251325182312130321064a9729675a154a192a13251a94121a053a891a851a8708384a170a1a381a081) = box17503_13_gram484_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x60434392609263729072607297626342643292a172a142a12130321042987296927682a5a28593849084637292a14351a25172514251325182312130321064a9729675a154a192a13251a94121a053a891a851a8708384a170a1a381a081 box17503_13_gram484_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x60434392609263729072607297626342643292a172a142a12130321042987296927682a5a28593849084637292a14351a25172514251325182312130321064a9729675a154a192a13251a94121a0 box17503_13_gram484_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x60434392609263729072607297626342643292a172a142a12130321042987296927682a5a28593849084637292a14351a251725142513251823121303210 box17503_13_gram484_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x60434392609263729072607297626342643292a172a142a12130321042987296927682a5a28593849084637292a1 box17503_13_gram484_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x60434392609263729072607297626342643292a172a142a1213032104298 box17503_13_gram484_run32_eq (box17503_13_gram484_run40_eq)))))

def box17503_13_gram484 : Tree 11 := .close 47 0x60434392609263729072607297626342643292a172a142a12130321042987296927682a5a28593849084637292a14351a25172514251325182312130321064a9729675a154a192a13251a94121a053a891a851a8708384a170a1a381a081
private theorem box17503_13_gram484_checked : box17503_13_gram484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram483_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram484_run (by decide +kernel)

private def box17503_13_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram483_right.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976292a1a271a251725121303210729692769084708392a170a1a2517251325140312130321087a575a143513251a94121a053a851a884a1a381))).map Grid.toRows)
private def box17503_13_gram485_run0 : Option (Grid 11) := box17503_13_gram485_run0Rows.map Grid.ofRows
private theorem box17503_13_gram485_run0_eq : (box17503_13_gram483_right.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976292a1a271a251725121303210729692769084708392a170a1a2517251325140312130321087a575a143513251a94121a053a851a884a1a381)) = box17503_13_gram485_run0 := by decide +kernel

private def box17503_13_gram485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram485_run0.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976292a1a271a251725121303210729692769084708392a170a1a2517251325140312130321087a575a1))).map Grid.toRows)
private def box17503_13_gram485_run8 : Option (Grid 11) := box17503_13_gram485_run8Rows.map Grid.ofRows
private theorem box17503_13_gram485_run8_eq : (box17503_13_gram485_run0.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976292a1a271a251725121303210729692769084708392a170a1a2517251325140312130321087a575a1)) = box17503_13_gram485_run8 := by decide +kernel

private def box17503_13_gram485_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram485_run8.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976292a1a271a251725121303210729692769084708392a170a1))).map Grid.toRows)
private def box17503_13_gram485_run16 : Option (Grid 11) := box17503_13_gram485_run16Rows.map Grid.ofRows
private theorem box17503_13_gram485_run16_eq : (box17503_13_gram485_run8.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976292a1a271a251725121303210729692769084708392a170a1)) = box17503_13_gram485_run16 := by decide +kernel

private def box17503_13_gram485_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram485_run16.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976292a1a271a2517251))).map Grid.toRows)
private def box17503_13_gram485_run24 : Option (Grid 11) := box17503_13_gram485_run24Rows.map Grid.ofRows
private theorem box17503_13_gram485_run24_eq : (box17503_13_gram485_run16.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976292a1a271a2517251)) = box17503_13_gram485_run24 := by decide +kernel

private def box17503_13_gram485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram485_run24.bind (run row17503Orientation.signs 4 0x6094645365926092))).map Grid.toRows)
private def box17503_13_gram485_run32 : Option (Grid 11) := box17503_13_gram485_run32Rows.map Grid.ofRows
private theorem box17503_13_gram485_run32_eq : (box17503_13_gram485_run24.bind (run row17503Orientation.signs 4 0x6094645365926092)) = box17503_13_gram485_run32 := by decide +kernel

private theorem box17503_13_gram485_run : box17503_13_gram483_right.bind (run row17503Orientation.signs 36 0x6094645365926092637290726072976292a1a271a251725121303210729692769084708392a170a1a2517251325140312130321087a575a143513251a94121a053a851a884a1a381) = box17503_13_gram485_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x6094645365926092637290726072976292a1a271a251725121303210729692769084708392a170a1a2517251325140312130321087a575a143513251a94121a053a851a884a1a381 box17503_13_gram485_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x6094645365926092637290726072976292a1a271a251725121303210729692769084708392a170a1a2517251325140312130321087a575a1 box17503_13_gram485_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x6094645365926092637290726072976292a1a271a251725121303210729692769084708392a170a1 box17503_13_gram485_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x6094645365926092637290726072976292a1a271a2517251 box17503_13_gram485_run24_eq (box17503_13_gram485_run32_eq))))

def box17503_13_gram485 : Tree 11 := .close 36 0x6094645365926092637290726072976292a1a271a251725121303210729692769084708392a170a1a2517251325140312130321087a575a143513251a94121a053a851a884a1a381
private theorem box17503_13_gram485_checked : box17503_13_gram485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram483_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram485_run (by decide +kernel)

def box17503_13_gram483 : Tree 11 := .split 17 0xa25121a0a251a041403121a087a575a154a14381a251215051a850a897a184a140a1 8 10 (-107402298732383) box17503_13_gram484 box17503_13_gram485
private theorem box17503_13_gram483_checked : box17503_13_gram483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram482_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram483_run box17503_13_gram483_left_eq box17503_13_gram483_right_eq box17503_13_gram484_checked box17503_13_gram485_checked

private def box17503_13_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram482_right.bind (run row17503Orientation.signs 8 0x21a0a25121a0a25121a0a25121a04251a341a041403197a14381a251215050a8519891a484a174a154a1a081))).map Grid.toRows)
private def box17503_13_gram486_run0 : Option (Grid 11) := box17503_13_gram486_run0Rows.map Grid.ofRows
private theorem box17503_13_gram486_run0_eq : (box17503_13_gram482_right.bind (run row17503Orientation.signs 8 0x21a0a25121a0a25121a0a25121a04251a341a041403197a14381a251215050a8519891a484a174a154a1a081)) = box17503_13_gram486_run0 := by decide +kernel

private def box17503_13_gram486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram486_run0.bind (run row17503Orientation.signs 8 0x21a0a25121a0a25121a0a25121a04251a341a041403197a14381a251))).map Grid.toRows)
private def box17503_13_gram486_run8 : Option (Grid 11) := box17503_13_gram486_run8Rows.map Grid.ofRows
private theorem box17503_13_gram486_run8_eq : (box17503_13_gram486_run0.bind (run row17503Orientation.signs 8 0x21a0a25121a0a25121a0a25121a04251a341a041403197a14381a251)) = box17503_13_gram486_run8 := by decide +kernel

private def box17503_13_gram486_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram486_run8.bind (run row17503Orientation.signs 6 0x21a0a25121a0a25121a0a251))).map Grid.toRows)
private def box17503_13_gram486_run16 : Option (Grid 11) := box17503_13_gram486_run16Rows.map Grid.ofRows
private theorem box17503_13_gram486_run16_eq : (box17503_13_gram486_run8.bind (run row17503Orientation.signs 6 0x21a0a25121a0a25121a0a251)) = box17503_13_gram486_run16 := by decide +kernel

private theorem box17503_13_gram486_run : box17503_13_gram482_right.bind (run row17503Orientation.signs 22 0x21a0a25121a0a25121a0a25121a04251a341a041403197a14381a251215050a8519891a484a174a154a1a081) = box17503_13_gram486_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a0a25121a0a25121a0a25121a04251a341a041403197a14381a251215050a8519891a484a174a154a1a081 box17503_13_gram486_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a0a25121a0a25121a0a25121a04251a341a041403197a14381a251 box17503_13_gram486_run8_eq (box17503_13_gram486_run16_eq))

private def box17503_13_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram486_run16 0 0 8 10 (-107402298732383) false).map Grid.toRows)
private def box17503_13_gram486_left : Option (Grid 11) := box17503_13_gram486_leftRows.map Grid.ofRows
private theorem box17503_13_gram486_left_eq : splitChild? row17503Orientation.signs box17503_13_gram486_run16 0 0 8 10 (-107402298732383) false = box17503_13_gram486_left := by decide +kernel

private def box17503_13_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram486_run16 0 0 8 10 (-107402298732383) true).map Grid.toRows)
private def box17503_13_gram486_right : Option (Grid 11) := box17503_13_gram486_rightRows.map Grid.ofRows
private theorem box17503_13_gram486_right_eq : splitChild? row17503Orientation.signs box17503_13_gram486_run16 0 0 8 10 (-107402298732383) true = box17503_13_gram486_right := by decide +kernel

private def box17503_13_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram486_left.bind (run row17503Orientation.signs 8 0x6372634272a142a1a2412130321032a872964276a28592a1725182312130321064a932a8729682a5a28597a175a192a1a251a941823121a0a21091a851a8a381a0813210))).map Grid.toRows)
private def box17503_13_gram487_run0 : Option (Grid 11) := box17503_13_gram487_run0Rows.map Grid.ofRows
private theorem box17503_13_gram487_run0_eq : (box17503_13_gram486_left.bind (run row17503Orientation.signs 8 0x6372634272a142a1a2412130321032a872964276a28592a1725182312130321064a932a8729682a5a28597a175a192a1a251a941823121a0a21091a851a8a381a0813210)) = box17503_13_gram487_run0 := by decide +kernel

private def box17503_13_gram487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram487_run0.bind (run row17503Orientation.signs 8 0x6372634272a142a1a2412130321032a872964276a28592a1725182312130321064a932a8729682a5a28597a175a192a1a251a941))).map Grid.toRows)
private def box17503_13_gram487_run8 : Option (Grid 11) := box17503_13_gram487_run8Rows.map Grid.ofRows
private theorem box17503_13_gram487_run8_eq : (box17503_13_gram487_run0.bind (run row17503Orientation.signs 8 0x6372634272a142a1a2412130321032a872964276a28592a1725182312130321064a932a8729682a5a28597a175a192a1a251a941)) = box17503_13_gram487_run8 := by decide +kernel

private def box17503_13_gram487_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram487_run8.bind (run row17503Orientation.signs 8 0x6372634272a142a1a2412130321032a872964276a28592a1725182312130321064a932a8))).map Grid.toRows)
private def box17503_13_gram487_run16 : Option (Grid 11) := box17503_13_gram487_run16Rows.map Grid.ofRows
private theorem box17503_13_gram487_run16_eq : (box17503_13_gram487_run8.bind (run row17503Orientation.signs 8 0x6372634272a142a1a2412130321032a872964276a28592a1725182312130321064a932a8)) = box17503_13_gram487_run16 := by decide +kernel

private def box17503_13_gram487_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram487_run16.bind (run row17503Orientation.signs 8 0x6372634272a142a1a2412130321032a872964276))).map Grid.toRows)
private def box17503_13_gram487_run24 : Option (Grid 11) := box17503_13_gram487_run24Rows.map Grid.ofRows
private theorem box17503_13_gram487_run24_eq : (box17503_13_gram487_run16.bind (run row17503Orientation.signs 8 0x6372634272a142a1a2412130321032a872964276)) = box17503_13_gram487_run24 := by decide +kernel

private def box17503_13_gram487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram487_run24.bind (run row17503Orientation.signs 2 0x63726342))).map Grid.toRows)
private def box17503_13_gram487_run32 : Option (Grid 11) := box17503_13_gram487_run32Rows.map Grid.ofRows
private theorem box17503_13_gram487_run32_eq : (box17503_13_gram487_run24.bind (run row17503Orientation.signs 2 0x63726342)) = box17503_13_gram487_run32 := by decide +kernel

private theorem box17503_13_gram487_run : box17503_13_gram486_left.bind (run row17503Orientation.signs 34 0x6372634272a142a1a2412130321032a872964276a28592a1725182312130321064a932a8729682a5a28597a175a192a1a251a941823121a0a21091a851a8a381a0813210) = box17503_13_gram487_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x6372634272a142a1a2412130321032a872964276a28592a1725182312130321064a932a8729682a5a28597a175a192a1a251a941823121a0a21091a851a8a381a0813210 box17503_13_gram487_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x6372634272a142a1a2412130321032a872964276a28592a1725182312130321064a932a8729682a5a28597a175a192a1a251a941 box17503_13_gram487_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x6372634272a142a1a2412130321032a872964276a28592a1725182312130321064a932a8 box17503_13_gram487_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x6372634272a142a1a2412130321032a872964276 box17503_13_gram487_run24_eq (box17503_13_gram487_run32_eq))))

def box17503_13_gram487 : Tree 11 := .close 34 0x6372634272a142a1a2412130321032a872964276a28592a1725182312130321064a932a8729682a5a28597a175a192a1a251a941823121a0a21091a851a8a381a0813210
private theorem box17503_13_gram487_checked : box17503_13_gram487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram486_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram487_run (by decide +kernel)

private def box17503_13_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram486_right.bind (run row17503Orientation.signs 8 0x321032a8217682a5a285619464536592637292a1a271a2517251325182312130612032107296927692a14351a25172513251213075a154a13251a94153a891a851a8a3813210))).map Grid.toRows)
private def box17503_13_gram488_run0 : Option (Grid 11) := box17503_13_gram488_run0Rows.map Grid.ofRows
private theorem box17503_13_gram488_run0_eq : (box17503_13_gram486_right.bind (run row17503Orientation.signs 8 0x321032a8217682a5a285619464536592637292a1a271a2517251325182312130612032107296927692a14351a25172513251213075a154a13251a94153a891a851a8a3813210)) = box17503_13_gram488_run0 := by decide +kernel

private def box17503_13_gram488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram488_run0.bind (run row17503Orientation.signs 8 0x321032a8217682a5a285619464536592637292a1a271a2517251325182312130612032107296927692a14351a25172513251213075a1))).map Grid.toRows)
private def box17503_13_gram488_run8 : Option (Grid 11) := box17503_13_gram488_run8Rows.map Grid.ofRows
private theorem box17503_13_gram488_run8_eq : (box17503_13_gram488_run0.bind (run row17503Orientation.signs 8 0x321032a8217682a5a285619464536592637292a1a271a2517251325182312130612032107296927692a14351a25172513251213075a1)) = box17503_13_gram488_run8 := by decide +kernel

private def box17503_13_gram488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram488_run8.bind (run row17503Orientation.signs 8 0x321032a8217682a5a285619464536592637292a1a271a2517251325182312130612032107296))).map Grid.toRows)
private def box17503_13_gram488_run16 : Option (Grid 11) := box17503_13_gram488_run16Rows.map Grid.ofRows
private theorem box17503_13_gram488_run16_eq : (box17503_13_gram488_run8.bind (run row17503Orientation.signs 8 0x321032a8217682a5a285619464536592637292a1a271a2517251325182312130612032107296)) = box17503_13_gram488_run16 := by decide +kernel

private def box17503_13_gram488_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram488_run16.bind (run row17503Orientation.signs 8 0x321032a8217682a5a285619464536592637292a1a271))).map Grid.toRows)
private def box17503_13_gram488_run24 : Option (Grid 11) := box17503_13_gram488_run24Rows.map Grid.ofRows
private theorem box17503_13_gram488_run24_eq : (box17503_13_gram488_run16.bind (run row17503Orientation.signs 8 0x321032a8217682a5a285619464536592637292a1a271)) = box17503_13_gram488_run24 := by decide +kernel

private def box17503_13_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram488_run24.bind (run row17503Orientation.signs 3 0x321032a82176))).map Grid.toRows)
private def box17503_13_gram488_run32 : Option (Grid 11) := box17503_13_gram488_run32Rows.map Grid.ofRows
private theorem box17503_13_gram488_run32_eq : (box17503_13_gram488_run24.bind (run row17503Orientation.signs 3 0x321032a82176)) = box17503_13_gram488_run32 := by decide +kernel

private theorem box17503_13_gram488_run : box17503_13_gram486_right.bind (run row17503Orientation.signs 35 0x321032a8217682a5a285619464536592637292a1a271a2517251325182312130612032107296927692a14351a25172513251213075a154a13251a94153a891a851a8a3813210) = box17503_13_gram488_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x321032a8217682a5a285619464536592637292a1a271a2517251325182312130612032107296927692a14351a25172513251213075a154a13251a94153a891a851a8a3813210 box17503_13_gram488_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a8217682a5a285619464536592637292a1a271a2517251325182312130612032107296927692a14351a25172513251213075a1 box17503_13_gram488_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a8217682a5a285619464536592637292a1a271a2517251325182312130612032107296 box17503_13_gram488_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a8217682a5a285619464536592637292a1a271 box17503_13_gram488_run24_eq (box17503_13_gram488_run32_eq))))

def box17503_13_gram488 : Tree 11 := .close 35 0x321032a8217682a5a285619464536592637292a1a271a2517251325182312130612032107296927692a14351a25172513251213075a154a13251a94153a891a851a8a3813210
private theorem box17503_13_gram488_checked : box17503_13_gram488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram486_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram488_run (by decide +kernel)

def box17503_13_gram486 : Tree 11 := .split 22 0x21a0a25121a0a25121a0a25121a04251a341a041403197a14381a251215050a8519891a484a174a154a1a081 8 10 (-107402298732383) box17503_13_gram487 box17503_13_gram488
private theorem box17503_13_gram486_checked : box17503_13_gram486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram482_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram486_run box17503_13_gram486_left_eq box17503_13_gram486_right_eq box17503_13_gram487_checked box17503_13_gram488_checked

def box17503_13_gram482 : Tree 11 := .split 26 0x519895a8954354a174515198954375a154a193814381a941a0419041403153a891a851a887a184a140a1a3814381a08184318031 1 10 (95024492582794) box17503_13_gram483 box17503_13_gram486
private theorem box17503_13_gram482_checked : box17503_13_gram482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram476_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram482_run box17503_13_gram482_left_eq box17503_13_gram482_right_eq box17503_13_gram483_checked box17503_13_gram486_checked

def box17503_13_gram476 : Tree 11 := .split 2 0xa94191a8 1 8 (188213684013902) box17503_13_gram477 box17503_13_gram482
private theorem box17503_13_gram476_checked : box17503_13_gram476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram466_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram476_run box17503_13_gram476_left_eq box17503_13_gram476_right_eq box17503_13_gram477_checked box17503_13_gram482_checked

def box17503_13_gram466 : Tree 11 := .split 2 0x91a451a4 8 10 (-113591201807177) box17503_13_gram467 box17503_13_gram476
theorem box17503_13_gram466_checked : box17503_13_gram466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram454_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram466_run box17503_13_gram466_left_eq box17503_13_gram466_right_eq box17503_13_gram467_checked box17503_13_gram476_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
