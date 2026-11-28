module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram62_left.bind (run row36647Orientation.signs 2 0x21656152))).map Grid.toRows)
private def box36647_13_gram63_run0 : Option (Grid 11) := box36647_13_gram63_run0Rows.map Grid.ofRows
private theorem box36647_13_gram63_run0_eq : (box36647_13_gram62_left.bind (run row36647Orientation.signs 2 0x21656152)) = box36647_13_gram63_run0 := by decide +kernel

private theorem box36647_13_gram63_run : box36647_13_gram62_left.bind (run row36647Orientation.signs 2 0x21656152) = box36647_13_gram63_run0 :=
  box36647_13_gram63_run0_eq

private def box36647_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram63_run0 0 0 4 5 (39324364909651) false).map Grid.toRows)
private def box36647_13_gram63_left : Option (Grid 11) := box36647_13_gram63_leftRows.map Grid.ofRows
private theorem box36647_13_gram63_left_eq : splitChild? row36647Orientation.signs box36647_13_gram63_run0 0 0 4 5 (39324364909651) false = box36647_13_gram63_left := by decide +kernel

private def box36647_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram63_run0 0 0 4 5 (39324364909651) true).map Grid.toRows)
private def box36647_13_gram63_right : Option (Grid 11) := box36647_13_gram63_rightRows.map Grid.ofRows
private theorem box36647_13_gram63_right_eq : splitChild? row36647Orientation.signs box36647_13_gram63_run0 0 0 4 5 (39324364909651) true = box36647_13_gram63_right := by decide +kernel

private def box36647_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram63_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_13_gram64_run0 : Option (Grid 11) := box36647_13_gram64_run0Rows.map Grid.ofRows
private theorem box36647_13_gram64_run0_eq : (box36647_13_gram63_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_13_gram64_run0 := by decide +kernel

private theorem box36647_13_gram64_run : box36647_13_gram63_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_13_gram64_run0 :=
  box36647_13_gram64_run0_eq

private def box36647_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram64_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram64_left : Option (Grid 11) := box36647_13_gram64_leftRows.map Grid.ofRows
private theorem box36647_13_gram64_left_eq : splitChild? row36647Orientation.signs box36647_13_gram64_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram64_left := by decide +kernel

private def box36647_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram64_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram64_right : Option (Grid 11) := box36647_13_gram64_rightRows.map Grid.ofRows
private theorem box36647_13_gram64_right_eq : splitChild? row36647Orientation.signs box36647_13_gram64_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram64_right := by decide +kernel

private def box36647_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram64_left.bind (run row36647Orientation.signs 8 0x85a6865485a686548564925485a67495426586949564))).map Grid.toRows)
private def box36647_13_gram65_run0 : Option (Grid 11) := box36647_13_gram65_run0Rows.map Grid.ofRows
private theorem box36647_13_gram65_run0_eq : (box36647_13_gram64_left.bind (run row36647Orientation.signs 8 0x85a6865485a686548564925485a67495426586949564)) = box36647_13_gram65_run0 := by decide +kernel

private def box36647_13_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram65_run0.bind (run row36647Orientation.signs 3 0x85a6865485a6))).map Grid.toRows)
private def box36647_13_gram65_run8 : Option (Grid 11) := box36647_13_gram65_run8Rows.map Grid.ofRows
private theorem box36647_13_gram65_run8_eq : (box36647_13_gram65_run0.bind (run row36647Orientation.signs 3 0x85a6865485a6)) = box36647_13_gram65_run8 := by decide +kernel

private theorem box36647_13_gram65_run : box36647_13_gram64_left.bind (run row36647Orientation.signs 11 0x85a6865485a686548564925485a67495426586949564) = box36647_13_gram65_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x85a6865485a686548564925485a67495426586949564 box36647_13_gram65_run0_eq (box36647_13_gram65_run8_eq)

private def box36647_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram65_run8 0 0 5 6 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram65_left : Option (Grid 11) := box36647_13_gram65_leftRows.map Grid.ofRows
private theorem box36647_13_gram65_left_eq : splitChild? row36647Orientation.signs box36647_13_gram65_run8 0 0 5 6 (64079977208826) false = box36647_13_gram65_left := by decide +kernel

private def box36647_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram65_run8 0 0 5 6 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram65_right : Option (Grid 11) := box36647_13_gram65_rightRows.map Grid.ofRows
private theorem box36647_13_gram65_right_eq : splitChild? row36647Orientation.signs box36647_13_gram65_run8 0 0 5 6 (64079977208826) true = box36647_13_gram65_right := by decide +kernel

private def box36647_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram65_left.bind (run row36647Orientation.signs 8 0x32103274315474924372539743859574725474929382539785a682a68654925472547492938243a885a682a6a465a26542659864956485648654))).map Grid.toRows)
private def box36647_13_gram66_run0 : Option (Grid 11) := box36647_13_gram66_run0Rows.map Grid.ofRows
private theorem box36647_13_gram66_run0_eq : (box36647_13_gram65_left.bind (run row36647Orientation.signs 8 0x32103274315474924372539743859574725474929382539785a682a68654925472547492938243a885a682a6a465a26542659864956485648654)) = box36647_13_gram66_run0 := by decide +kernel

private def box36647_13_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram66_run0.bind (run row36647Orientation.signs 8 0x32103274315474924372539743859574725474929382539785a682a68654925472547492938243a885a6))).map Grid.toRows)
private def box36647_13_gram66_run8 : Option (Grid 11) := box36647_13_gram66_run8Rows.map Grid.ofRows
private theorem box36647_13_gram66_run8_eq : (box36647_13_gram66_run0.bind (run row36647Orientation.signs 8 0x32103274315474924372539743859574725474929382539785a682a68654925472547492938243a885a6)) = box36647_13_gram66_run8 := by decide +kernel

private def box36647_13_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram66_run8.bind (run row36647Orientation.signs 8 0x32103274315474924372539743859574725474929382539785a6))).map Grid.toRows)
private def box36647_13_gram66_run16 : Option (Grid 11) := box36647_13_gram66_run16Rows.map Grid.ofRows
private theorem box36647_13_gram66_run16_eq : (box36647_13_gram66_run8.bind (run row36647Orientation.signs 8 0x32103274315474924372539743859574725474929382539785a6)) = box36647_13_gram66_run16 := by decide +kernel

private def box36647_13_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram66_run16.bind (run row36647Orientation.signs 5 0x32103274315474924372))).map Grid.toRows)
private def box36647_13_gram66_run24 : Option (Grid 11) := box36647_13_gram66_run24Rows.map Grid.ofRows
private theorem box36647_13_gram66_run24_eq : (box36647_13_gram66_run16.bind (run row36647Orientation.signs 5 0x32103274315474924372)) = box36647_13_gram66_run24 := by decide +kernel

private theorem box36647_13_gram66_run : box36647_13_gram65_left.bind (run row36647Orientation.signs 29 0x32103274315474924372539743859574725474929382539785a682a68654925472547492938243a885a682a6a465a26542659864956485648654) = box36647_13_gram66_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x32103274315474924372539743859574725474929382539785a682a68654925472547492938243a885a682a6a465a26542659864956485648654 box36647_13_gram66_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x32103274315474924372539743859574725474929382539785a682a68654925472547492938243a885a6 box36647_13_gram66_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x32103274315474924372539743859574725474929382539785a6 box36647_13_gram66_run16_eq (box36647_13_gram66_run24_eq)))

def box36647_13_gram66 : Tree 11 := .close 29 0x32103274315474924372539743859574725474929382539785a682a68654925472547492938243a885a682a6a465a26542659864956485648654
private theorem box36647_13_gram66_checked : box36647_13_gram66.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram65_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram66_run (by decide +kernel)

private def box36647_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram65_right.bind (run row36647Orientation.signs 8 0x3210325431544372539743859574725474929382539785a682a698648654925472547492938243a885a682a6a465a2654265216598648654))).map Grid.toRows)
private def box36647_13_gram67_run0 : Option (Grid 11) := box36647_13_gram67_run0Rows.map Grid.ofRows
private theorem box36647_13_gram67_run0_eq : (box36647_13_gram65_right.bind (run row36647Orientation.signs 8 0x3210325431544372539743859574725474929382539785a682a698648654925472547492938243a885a682a6a465a2654265216598648654)) = box36647_13_gram67_run0 := by decide +kernel

private def box36647_13_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram67_run0.bind (run row36647Orientation.signs 8 0x3210325431544372539743859574725474929382539785a682a698648654925472547492938243a8))).map Grid.toRows)
private def box36647_13_gram67_run8 : Option (Grid 11) := box36647_13_gram67_run8Rows.map Grid.ofRows
private theorem box36647_13_gram67_run8_eq : (box36647_13_gram67_run0.bind (run row36647Orientation.signs 8 0x3210325431544372539743859574725474929382539785a682a698648654925472547492938243a8)) = box36647_13_gram67_run8 := by decide +kernel

private def box36647_13_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram67_run8.bind (run row36647Orientation.signs 8 0x3210325431544372539743859574725474929382539785a6))).map Grid.toRows)
private def box36647_13_gram67_run16 : Option (Grid 11) := box36647_13_gram67_run16Rows.map Grid.ofRows
private theorem box36647_13_gram67_run16_eq : (box36647_13_gram67_run8.bind (run row36647Orientation.signs 8 0x3210325431544372539743859574725474929382539785a6)) = box36647_13_gram67_run16 := by decide +kernel

private def box36647_13_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram67_run16.bind (run row36647Orientation.signs 4 0x3210325431544372))).map Grid.toRows)
private def box36647_13_gram67_run24 : Option (Grid 11) := box36647_13_gram67_run24Rows.map Grid.ofRows
private theorem box36647_13_gram67_run24_eq : (box36647_13_gram67_run16.bind (run row36647Orientation.signs 4 0x3210325431544372)) = box36647_13_gram67_run24 := by decide +kernel

private theorem box36647_13_gram67_run : box36647_13_gram65_right.bind (run row36647Orientation.signs 28 0x3210325431544372539743859574725474929382539785a682a698648654925472547492938243a885a682a6a465a2654265216598648654) = box36647_13_gram67_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x3210325431544372539743859574725474929382539785a682a698648654925472547492938243a885a682a6a465a2654265216598648654 box36647_13_gram67_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x3210325431544372539743859574725474929382539785a682a698648654925472547492938243a8 box36647_13_gram67_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x3210325431544372539743859574725474929382539785a6 box36647_13_gram67_run16_eq (box36647_13_gram67_run24_eq)))

def box36647_13_gram67 : Tree 11 := .close 28 0x3210325431544372539743859574725474929382539785a682a698648654925472547492938243a885a682a6a465a2654265216598648654
private theorem box36647_13_gram67_checked : box36647_13_gram67.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram65_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram67_run (by decide +kernel)

def box36647_13_gram65 : Tree 11 := .split 11 0x85a6865485a686548564925485a67495426586949564 5 6 (64079977208826) box36647_13_gram66 box36647_13_gram67
private theorem box36647_13_gram65_checked : box36647_13_gram65.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram64_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram65_run box36647_13_gram65_left_eq box36647_13_gram65_right_eq box36647_13_gram66_checked box36647_13_gram67_checked

private def box36647_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram64_right.bind (run row36647Orientation.signs 4 0x9254915442659564))).map Grid.toRows)
private def box36647_13_gram68_run0 : Option (Grid 11) := box36647_13_gram68_run0Rows.map Grid.ofRows
private theorem box36647_13_gram68_run0_eq : (box36647_13_gram64_right.bind (run row36647Orientation.signs 4 0x9254915442659564)) = box36647_13_gram68_run0 := by decide +kernel

private theorem box36647_13_gram68_run : box36647_13_gram64_right.bind (run row36647Orientation.signs 4 0x9254915442659564) = box36647_13_gram68_run0 :=
  box36647_13_gram68_run0_eq

private def box36647_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram68_run0 0 0 5 6 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram68_left : Option (Grid 11) := box36647_13_gram68_leftRows.map Grid.ofRows
private theorem box36647_13_gram68_left_eq : splitChild? row36647Orientation.signs box36647_13_gram68_run0 0 0 5 6 (64079977208826) false = box36647_13_gram68_left := by decide +kernel

private def box36647_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram68_run0 0 0 5 6 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram68_right : Option (Grid 11) := box36647_13_gram68_rightRows.map Grid.ofRows
private theorem box36647_13_gram68_right_eq : splitChild? row36647Orientation.signs box36647_13_gram68_run0 0 0 5 6 (64079977208826) true = box36647_13_gram68_right := by decide +kernel

private def box36647_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram68_left.bind (run row36647Orientation.signs 8 0x72107154708380737492874272548273749280928742904182a9a9649864865492547254915474924051502185a686a5a465a2654265216595648564725461547492))).map Grid.toRows)
private def box36647_13_gram69_run0 : Option (Grid 11) := box36647_13_gram69_run0Rows.map Grid.ofRows
private theorem box36647_13_gram69_run0_eq : (box36647_13_gram68_left.bind (run row36647Orientation.signs 8 0x72107154708380737492874272548273749280928742904182a9a9649864865492547254915474924051502185a686a5a465a2654265216595648564725461547492)) = box36647_13_gram69_run0 := by decide +kernel

private def box36647_13_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram69_run0.bind (run row36647Orientation.signs 8 0x72107154708380737492874272548273749280928742904182a9a9649864865492547254915474924051502185a686a5a465))).map Grid.toRows)
private def box36647_13_gram69_run8 : Option (Grid 11) := box36647_13_gram69_run8Rows.map Grid.ofRows
private theorem box36647_13_gram69_run8_eq : (box36647_13_gram69_run0.bind (run row36647Orientation.signs 8 0x72107154708380737492874272548273749280928742904182a9a9649864865492547254915474924051502185a686a5a465)) = box36647_13_gram69_run8 := by decide +kernel

private def box36647_13_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram69_run8.bind (run row36647Orientation.signs 8 0x72107154708380737492874272548273749280928742904182a9a964986486549254))).map Grid.toRows)
private def box36647_13_gram69_run16 : Option (Grid 11) := box36647_13_gram69_run16Rows.map Grid.ofRows
private theorem box36647_13_gram69_run16_eq : (box36647_13_gram69_run8.bind (run row36647Orientation.signs 8 0x72107154708380737492874272548273749280928742904182a9a964986486549254)) = box36647_13_gram69_run16 := by decide +kernel

private def box36647_13_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram69_run16.bind (run row36647Orientation.signs 8 0x721071547083807374928742725482737492))).map Grid.toRows)
private def box36647_13_gram69_run24 : Option (Grid 11) := box36647_13_gram69_run24Rows.map Grid.ofRows
private theorem box36647_13_gram69_run24_eq : (box36647_13_gram69_run16.bind (run row36647Orientation.signs 8 0x721071547083807374928742725482737492)) = box36647_13_gram69_run24 := by decide +kernel

private def box36647_13_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram69_run24.bind (run row36647Orientation.signs 1 0x7210))).map Grid.toRows)
private def box36647_13_gram69_run32 : Option (Grid 11) := box36647_13_gram69_run32Rows.map Grid.ofRows
private theorem box36647_13_gram69_run32_eq : (box36647_13_gram69_run24.bind (run row36647Orientation.signs 1 0x7210)) = box36647_13_gram69_run32 := by decide +kernel

private theorem box36647_13_gram69_run : box36647_13_gram68_left.bind (run row36647Orientation.signs 33 0x72107154708380737492874272548273749280928742904182a9a9649864865492547254915474924051502185a686a5a465a2654265216595648564725461547492) = box36647_13_gram69_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x72107154708380737492874272548273749280928742904182a9a9649864865492547254915474924051502185a686a5a465a2654265216595648564725461547492 box36647_13_gram69_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x72107154708380737492874272548273749280928742904182a9a9649864865492547254915474924051502185a686a5a465 box36647_13_gram69_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x72107154708380737492874272548273749280928742904182a9a964986486549254 box36647_13_gram69_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x721071547083807374928742725482737492 box36647_13_gram69_run24_eq (box36647_13_gram69_run32_eq))))

def box36647_13_gram69 : Tree 11 := .close 33 0x72107154708380737492874272548273749280928742904182a9a9649864865492547254915474924051502185a686a5a465a2654265216595648564725461547492
private theorem box36647_13_gram69_checked : box36647_13_gram69.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram68_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram69_run (by decide +kernel)

private def box36647_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram68_right.bind (run row36647Orientation.signs 8 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a38498648654725471547083827374928092937243728742327082a943a885a69864865472548273749287427042904185a682a686a4a984a96492547254749240515021a465a26542652165725461547492))).map Grid.toRows)
private def box36647_13_gram70_run0 : Option (Grid 11) := box36647_13_gram70_run0Rows.map Grid.ofRows
private theorem box36647_13_gram70_run0_eq : (box36647_13_gram68_right.bind (run row36647Orientation.signs 8 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a38498648654725471547083827374928092937243728742327082a943a885a69864865472548273749287427042904185a682a686a4a984a96492547254749240515021a465a26542652165725461547492)) = box36647_13_gram70_run0 := by decide +kernel

private def box36647_13_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram70_run0.bind (run row36647Orientation.signs 8 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a38498648654725471547083827374928092937243728742327082a943a885a69864865472548273749287427042904185a682a686a4a984a9649254725474924051))).map Grid.toRows)
private def box36647_13_gram70_run8 : Option (Grid 11) := box36647_13_gram70_run8Rows.map Grid.ofRows
private theorem box36647_13_gram70_run8_eq : (box36647_13_gram70_run0.bind (run row36647Orientation.signs 8 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a38498648654725471547083827374928092937243728742327082a943a885a69864865472548273749287427042904185a682a686a4a984a9649254725474924051)) = box36647_13_gram70_run8 := by decide +kernel

private def box36647_13_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram70_run8.bind (run row36647Orientation.signs 8 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a38498648654725471547083827374928092937243728742327082a943a885a69864865472548273749287427042904185a6))).map Grid.toRows)
private def box36647_13_gram70_run16 : Option (Grid 11) := box36647_13_gram70_run16Rows.map Grid.ofRows
private theorem box36647_13_gram70_run16_eq : (box36647_13_gram70_run8.bind (run row36647Orientation.signs 8 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a38498648654725471547083827374928092937243728742327082a943a885a69864865472548273749287427042904185a6)) = box36647_13_gram70_run16 := by decide +kernel

private def box36647_13_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram70_run16.bind (run row36647Orientation.signs 8 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a38498648654725471547083827374928092937243728742327082a943a885a69864))).map Grid.toRows)
private def box36647_13_gram70_run24 : Option (Grid 11) := box36647_13_gram70_run24Rows.map Grid.ofRows
private theorem box36647_13_gram70_run24_eq : (box36647_13_gram70_run16.bind (run row36647Orientation.signs 8 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a38498648654725471547083827374928092937243728742327082a943a885a69864)) = box36647_13_gram70_run24 := by decide +kernel

private def box36647_13_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram70_run24.bind (run row36647Orientation.signs 8 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a38498648654725471547083827374928092))).map Grid.toRows)
private def box36647_13_gram70_run32 : Option (Grid 11) := box36647_13_gram70_run32Rows.map Grid.ofRows
private theorem box36647_13_gram70_run32_eq : (box36647_13_gram70_run24.bind (run row36647Orientation.signs 8 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a38498648654725471547083827374928092)) = box36647_13_gram70_run32 := by decide +kernel

private def box36647_13_gram70_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram70_run32.bind (run row36647Orientation.signs 8 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a384))).map Grid.toRows)
private def box36647_13_gram70_run40 : Option (Grid 11) := box36647_13_gram70_run40Rows.map Grid.ofRows
private theorem box36647_13_gram70_run40_eq : (box36647_13_gram70_run32.bind (run row36647Orientation.signs 8 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a384)) = box36647_13_gram70_run40 := by decide +kernel

private def box36647_13_gram70_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram70_run40.bind (run row36647Orientation.signs 8 0x81738753814343823172874253424371327174515341))).map Grid.toRows)
private def box36647_13_gram70_run48 : Option (Grid 11) := box36647_13_gram70_run48Rows.map Grid.ofRows
private theorem box36647_13_gram70_run48_eq : (box36647_13_gram70_run40.bind (run row36647Orientation.signs 8 0x81738753814343823172874253424371327174515341)) = box36647_13_gram70_run48 := by decide +kernel

private def box36647_13_gram70_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram70_run48.bind (run row36647Orientation.signs 3 0x817387538143))).map Grid.toRows)
private def box36647_13_gram70_run56 : Option (Grid 11) := box36647_13_gram70_run56Rows.map Grid.ofRows
private theorem box36647_13_gram70_run56_eq : (box36647_13_gram70_run48.bind (run row36647Orientation.signs 3 0x817387538143)) = box36647_13_gram70_run56 := by decide +kernel

private theorem box36647_13_gram70_run : box36647_13_gram68_right.bind (run row36647Orientation.signs 59 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a38498648654725471547083827374928092937243728742327082a943a885a69864865472548273749287427042904185a682a686a4a984a96492547254749240515021a465a26542652165725461547492) = box36647_13_gram70_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a38498648654725471547083827374928092937243728742327082a943a885a69864865472548273749287427042904185a682a686a4a984a96492547254749240515021a465a26542652165725461547492 box36647_13_gram70_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a38498648654725471547083827374928092937243728742327082a943a885a69864865472548273749287427042904185a682a686a4a984a9649254725474924051 box36647_13_gram70_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a38498648654725471547083827374928092937243728742327082a943a885a69864865472548273749287427042904185a6 box36647_13_gram70_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a38498648654725471547083827374928092937243728742327082a943a885a69864 box36647_13_gram70_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a38498648654725471547083827374928092 box36647_13_gram70_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a384 box36647_13_gram70_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x81738753814343823172874253424371327174515341 box36647_13_gram70_run48_eq (box36647_13_gram70_run56_eq)))))))

def box36647_13_gram70 : Tree 11 := .close 59 0x8173875381434382317287425342437132717451534132707120312082a943a8329885a6a38498648654725471547083827374928092937243728742327082a943a885a69864865472548273749287427042904185a682a686a4a984a96492547254749240515021a465a26542652165725461547492
private theorem box36647_13_gram70_checked : box36647_13_gram70.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram70_run (by decide +kernel)

def box36647_13_gram68 : Tree 11 := .split 4 0x9254915442659564 5 6 (64079977208826) box36647_13_gram69 box36647_13_gram70
private theorem box36647_13_gram68_checked : box36647_13_gram68.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram64_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram68_run box36647_13_gram68_left_eq box36647_13_gram68_right_eq box36647_13_gram69_checked box36647_13_gram70_checked

def box36647_13_gram64 : Tree 11 := .split 1 0x4251 4 6 (-187858038704700) box36647_13_gram65 box36647_13_gram68
private theorem box36647_13_gram64_checked : box36647_13_gram64.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram63_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram64_run box36647_13_gram64_left_eq box36647_13_gram64_right_eq box36647_13_gram65_checked box36647_13_gram68_checked

private def box36647_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram63_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_13_gram71_run0 : Option (Grid 11) := box36647_13_gram71_run0Rows.map Grid.ofRows
private theorem box36647_13_gram71_run0_eq : (box36647_13_gram63_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_13_gram71_run0 := by decide +kernel

private theorem box36647_13_gram71_run : box36647_13_gram63_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_13_gram71_run0 :=
  box36647_13_gram71_run0_eq

private def box36647_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram71_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram71_left : Option (Grid 11) := box36647_13_gram71_leftRows.map Grid.ofRows
private theorem box36647_13_gram71_left_eq : splitChild? row36647Orientation.signs box36647_13_gram71_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram71_left := by decide +kernel

private def box36647_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram71_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram71_right : Option (Grid 11) := box36647_13_gram71_rightRows.map Grid.ofRows
private theorem box36647_13_gram71_right_eq : splitChild? row36647Orientation.signs box36647_13_gram71_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram71_right := by decide +kernel

private def box36647_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram71_left.bind (run row36647Orientation.signs 7 0x85a6865485a686a48564a4658694))).map Grid.toRows)
private def box36647_13_gram72_run0 : Option (Grid 11) := box36647_13_gram72_run0Rows.map Grid.ofRows
private theorem box36647_13_gram72_run0_eq : (box36647_13_gram71_left.bind (run row36647Orientation.signs 7 0x85a6865485a686a48564a4658694)) = box36647_13_gram72_run0 := by decide +kernel

private theorem box36647_13_gram72_run : box36647_13_gram71_left.bind (run row36647Orientation.signs 7 0x85a6865485a686a48564a4658694) = box36647_13_gram72_run0 :=
  box36647_13_gram72_run0_eq

private def box36647_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram72_run0 0 0 5 6 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram72_left : Option (Grid 11) := box36647_13_gram72_leftRows.map Grid.ofRows
private theorem box36647_13_gram72_left_eq : splitChild? row36647Orientation.signs box36647_13_gram72_run0 0 0 5 6 (64079977208826) false = box36647_13_gram72_left := by decide +kernel

private def box36647_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram72_run0 0 0 5 6 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram72_right : Option (Grid 11) := box36647_13_gram72_rightRows.map Grid.ofRows
private theorem box36647_13_gram72_right_eq : splitChild? row36647Orientation.signs box36647_13_gram72_run0 0 0 5 6 (64079977208826) true = box36647_13_gram72_right := by decide +kernel

private def box36647_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram72_left.bind (run row36647Orientation.signs 8 0x7210715470838072708382738742327080a982737492907287427254708382737492874282a980a9986486547254749290a1904185a6a9648654925472549154a062605260514051502185a67495a465a2654265216595646154))).map Grid.toRows)
private def box36647_13_gram73_run0 : Option (Grid 11) := box36647_13_gram73_run0Rows.map Grid.ofRows
private theorem box36647_13_gram73_run0_eq : (box36647_13_gram72_left.bind (run row36647Orientation.signs 8 0x7210715470838072708382738742327080a982737492907287427254708382737492874282a980a9986486547254749290a1904185a6a9648654925472549154a062605260514051502185a67495a465a2654265216595646154)) = box36647_13_gram73_run0 := by decide +kernel

private def box36647_13_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram73_run0.bind (run row36647Orientation.signs 8 0x7210715470838072708382738742327080a982737492907287427254708382737492874282a980a9986486547254749290a1904185a6a9648654925472549154a0626052605140515021))).map Grid.toRows)
private def box36647_13_gram73_run8 : Option (Grid 11) := box36647_13_gram73_run8Rows.map Grid.ofRows
private theorem box36647_13_gram73_run8_eq : (box36647_13_gram73_run0.bind (run row36647Orientation.signs 8 0x7210715470838072708382738742327080a982737492907287427254708382737492874282a980a9986486547254749290a1904185a6a9648654925472549154a0626052605140515021)) = box36647_13_gram73_run8 := by decide +kernel

private def box36647_13_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram73_run8.bind (run row36647Orientation.signs 8 0x7210715470838072708382738742327080a982737492907287427254708382737492874282a980a9986486547254749290a1904185a6a9648654))).map Grid.toRows)
private def box36647_13_gram73_run16 : Option (Grid 11) := box36647_13_gram73_run16Rows.map Grid.ofRows
private theorem box36647_13_gram73_run16_eq : (box36647_13_gram73_run8.bind (run row36647Orientation.signs 8 0x7210715470838072708382738742327080a982737492907287427254708382737492874282a980a9986486547254749290a1904185a6a9648654)) = box36647_13_gram73_run16 := by decide +kernel

private def box36647_13_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram73_run16.bind (run row36647Orientation.signs 8 0x7210715470838072708382738742327080a982737492907287427254708382737492874282a980a99864))).map Grid.toRows)
private def box36647_13_gram73_run24 : Option (Grid 11) := box36647_13_gram73_run24Rows.map Grid.ofRows
private theorem box36647_13_gram73_run24_eq : (box36647_13_gram73_run16.bind (run row36647Orientation.signs 8 0x7210715470838072708382738742327080a982737492907287427254708382737492874282a980a99864)) = box36647_13_gram73_run24 := by decide +kernel

private def box36647_13_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram73_run24.bind (run row36647Orientation.signs 8 0x7210715470838072708382738742327080a98273749290728742))).map Grid.toRows)
private def box36647_13_gram73_run32 : Option (Grid 11) := box36647_13_gram73_run32Rows.map Grid.ofRows
private theorem box36647_13_gram73_run32_eq : (box36647_13_gram73_run24.bind (run row36647Orientation.signs 8 0x7210715470838072708382738742327080a98273749290728742)) = box36647_13_gram73_run32 := by decide +kernel

private def box36647_13_gram73_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram73_run32.bind (run row36647Orientation.signs 5 0x72107154708380727083))).map Grid.toRows)
private def box36647_13_gram73_run40 : Option (Grid 11) := box36647_13_gram73_run40Rows.map Grid.ofRows
private theorem box36647_13_gram73_run40_eq : (box36647_13_gram73_run32.bind (run row36647Orientation.signs 5 0x72107154708380727083)) = box36647_13_gram73_run40 := by decide +kernel

private theorem box36647_13_gram73_run : box36647_13_gram72_left.bind (run row36647Orientation.signs 45 0x7210715470838072708382738742327080a982737492907287427254708382737492874282a980a9986486547254749290a1904185a6a9648654925472549154a062605260514051502185a67495a465a2654265216595646154) = box36647_13_gram73_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x7210715470838072708382738742327080a982737492907287427254708382737492874282a980a9986486547254749290a1904185a6a9648654925472549154a062605260514051502185a67495a465a2654265216595646154 box36647_13_gram73_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x7210715470838072708382738742327080a982737492907287427254708382737492874282a980a9986486547254749290a1904185a6a9648654925472549154a0626052605140515021 box36647_13_gram73_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x7210715470838072708382738742327080a982737492907287427254708382737492874282a980a9986486547254749290a1904185a6a9648654 box36647_13_gram73_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x7210715470838072708382738742327080a982737492907287427254708382737492874282a980a99864 box36647_13_gram73_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x7210715470838072708382738742327080a98273749290728742 box36647_13_gram73_run32_eq (box36647_13_gram73_run40_eq)))))

def box36647_13_gram73 : Tree 11 := .close 45 0x7210715470838072708382738742327080a982737492907287427254708382737492874282a980a9986486547254749290a1904185a6a9648654925472549154a062605260514051502185a67495a465a2654265216595646154
private theorem box36647_13_gram73_checked : box36647_13_gram73.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram72_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram73_run (by decide +kernel)

private def box36647_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram72_right.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a6816598648654725470838273749287428041327085a682a6816586547254708374928742804185a682a6816586547254749285a68654925472544051502143a885a642a67495a465a26542652165956486546154))).map Grid.toRows)
private def box36647_13_gram74_run0 : Option (Grid 11) := box36647_13_gram74_run0Rows.map Grid.ofRows
private theorem box36647_13_gram74_run0_eq : (box36647_13_gram72_right.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a6816598648654725470838273749287428041327085a682a6816586547254708374928742804185a682a6816586547254749285a68654925472544051502143a885a642a67495a465a26542652165956486546154)) = box36647_13_gram74_run0 := by decide +kernel

private def box36647_13_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram74_run0.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a6816598648654725470838273749287428041327085a682a6816586547254708374928742804185a682a6816586547254749285a68654925472544051502143a885a642a6))).map Grid.toRows)
private def box36647_13_gram74_run8 : Option (Grid 11) := box36647_13_gram74_run8Rows.map Grid.ofRows
private theorem box36647_13_gram74_run8_eq : (box36647_13_gram74_run0.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a6816598648654725470838273749287428041327085a682a6816586547254708374928742804185a682a6816586547254749285a68654925472544051502143a885a642a6)) = box36647_13_gram74_run8 := by decide +kernel

private def box36647_13_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram74_run8.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a6816598648654725470838273749287428041327085a682a6816586547254708374928742804185a682a6816586547254749285a6))).map Grid.toRows)
private def box36647_13_gram74_run16 : Option (Grid 11) := box36647_13_gram74_run16Rows.map Grid.ofRows
private theorem box36647_13_gram74_run16_eq : (box36647_13_gram74_run8.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a6816598648654725470838273749287428041327085a682a6816586547254708374928742804185a682a6816586547254749285a6)) = box36647_13_gram74_run16 := by decide +kernel

private def box36647_13_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram74_run16.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a6816598648654725470838273749287428041327085a682a6816586547254708374928742))).map Grid.toRows)
private def box36647_13_gram74_run24 : Option (Grid 11) := box36647_13_gram74_run24Rows.map Grid.ofRows
private theorem box36647_13_gram74_run24_eq : (box36647_13_gram74_run16.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a6816598648654725470838273749287428041327085a682a6816586547254708374928742)) = box36647_13_gram74_run24 := by decide +kernel

private def box36647_13_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram74_run24.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a68165986486547254708382737492874280413270))).map Grid.toRows)
private def box36647_13_gram74_run32 : Option (Grid 11) := box36647_13_gram74_run32Rows.map Grid.ofRows
private theorem box36647_13_gram74_run32_eq : (box36647_13_gram74_run24.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a68165986486547254708382737492874280413270)) = box36647_13_gram74_run32 := by decide +kernel

private def box36647_13_gram74_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram74_run32.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a681659864))).map Grid.toRows)
private def box36647_13_gram74_run40 : Option (Grid 11) := box36647_13_gram74_run40Rows.map Grid.ofRows
private theorem box36647_13_gram74_run40_eq : (box36647_13_gram74_run32.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a681659864)) = box36647_13_gram74_run40 := by decide +kernel

private def box36647_13_gram74_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram74_run40.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492))).map Grid.toRows)
private def box36647_13_gram74_run48 : Option (Grid 11) := box36647_13_gram74_run48Rows.map Grid.ofRows
private theorem box36647_13_gram74_run48_eq : (box36647_13_gram74_run40.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492)) = box36647_13_gram74_run48 := by decide +kernel

private def box36647_13_gram74_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram74_run48.bind (run row36647Orientation.signs 8 0x659495747453749243515341312053974385325493824382437232705397))).map Grid.toRows)
private def box36647_13_gram74_run56 : Option (Grid 11) := box36647_13_gram74_run56Rows.map Grid.ofRows
private theorem box36647_13_gram74_run56_eq : (box36647_13_gram74_run48.bind (run row36647Orientation.signs 8 0x659495747453749243515341312053974385325493824382437232705397)) = box36647_13_gram74_run56 := by decide +kernel

private def box36647_13_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram74_run56.bind (run row36647Orientation.signs 7 0x6594957474537492435153413120))).map Grid.toRows)
private def box36647_13_gram74_run64 : Option (Grid 11) := box36647_13_gram74_run64Rows.map Grid.ofRows
private theorem box36647_13_gram74_run64_eq : (box36647_13_gram74_run56.bind (run row36647Orientation.signs 7 0x6594957474537492435153413120)) = box36647_13_gram74_run64 := by decide +kernel

private theorem box36647_13_gram74_run : box36647_13_gram72_right.bind (run row36647Orientation.signs 71 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a6816598648654725470838273749287428041327085a682a6816586547254708374928742804185a682a6816586547254749285a68654925472544051502143a885a642a67495a465a26542652165956486546154) = box36647_13_gram74_run64 :=
  run_from_eq row36647Orientation.signs 8 63 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a6816598648654725470838273749287428041327085a682a6816586547254708374928742804185a682a6816586547254749285a68654925472544051502143a885a642a67495a465a26542652165956486546154 box36647_13_gram74_run0_eq (run_from_eq row36647Orientation.signs 8 55 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a6816598648654725470838273749287428041327085a682a6816586547254708374928742804185a682a6816586547254749285a68654925472544051502143a885a642a6 box36647_13_gram74_run8_eq (run_from_eq row36647Orientation.signs 8 47 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a6816598648654725470838273749287428041327085a682a6816586547254708374928742804185a682a6816586547254749285a6 box36647_13_gram74_run16_eq (run_from_eq row36647Orientation.signs 8 39 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a6816598648654725470838273749287428041327085a682a6816586547254708374928742 box36647_13_gram74_run24_eq (run_from_eq row36647Orientation.signs 8 31 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a68165986486547254708382737492874280413270 box36647_13_gram74_run32_eq (run_from_eq row36647Orientation.signs 8 23 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a681659864 box36647_13_gram74_run40_eq (run_from_eq row36647Orientation.signs 8 15 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492 box36647_13_gram74_run48_eq (run_from_eq row36647Orientation.signs 8 7 0x659495747453749243515341312053974385325493824382437232705397 box36647_13_gram74_run56_eq (box36647_13_gram74_run64_eq))))))))

def box36647_13_gram74 : Tree 11 := .close 71 0x65949574745374924351534131205397438532549382438243723270539785a682a6986486547254708382737492938287428041327085a682a6816598648654725470838273749287428041327085a682a6816586547254708374928742804185a682a6816586547254749285a68654925472544051502143a885a642a67495a465a26542652165956486546154
private theorem box36647_13_gram74_checked : box36647_13_gram74.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram74_run (by decide +kernel)

def box36647_13_gram72 : Tree 11 := .split 7 0x85a6865485a686a48564a4658694 5 6 (64079977208826) box36647_13_gram73 box36647_13_gram74
private theorem box36647_13_gram72_checked : box36647_13_gram72.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram71_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram72_run box36647_13_gram72_left_eq box36647_13_gram72_right_eq box36647_13_gram73_checked box36647_13_gram74_checked

private def box36647_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram71_right.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749286a492547495a46542659564))).map Grid.toRows)
private def box36647_13_gram75_run0 : Option (Grid 11) := box36647_13_gram75_run0Rows.map Grid.ofRows
private theorem box36647_13_gram75_run0_eq : (box36647_13_gram71_right.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749286a492547495a46542659564)) = box36647_13_gram75_run0 := by decide +kernel

private def box36647_13_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram75_run0.bind (run row36647Orientation.signs 6 0x725474927254749272547492))).map Grid.toRows)
private def box36647_13_gram75_run8 : Option (Grid 11) := box36647_13_gram75_run8Rows.map Grid.ofRows
private theorem box36647_13_gram75_run8_eq : (box36647_13_gram75_run0.bind (run row36647Orientation.signs 6 0x725474927254749272547492)) = box36647_13_gram75_run8 := by decide +kernel

private theorem box36647_13_gram75_run : box36647_13_gram71_right.bind (run row36647Orientation.signs 14 0x7254749272547492725474927254749286a492547495a46542659564) = box36647_13_gram75_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x7254749272547492725474927254749286a492547495a46542659564 box36647_13_gram75_run0_eq (box36647_13_gram75_run8_eq)

private def box36647_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram75_run8 0 0 5 6 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram75_left : Option (Grid 11) := box36647_13_gram75_leftRows.map Grid.ofRows
private theorem box36647_13_gram75_left_eq : splitChild? row36647Orientation.signs box36647_13_gram75_run8 0 0 5 6 (64079977208826) false = box36647_13_gram75_left := by decide +kernel

private def box36647_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram75_run8 0 0 5 6 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram75_right : Option (Grid 11) := box36647_13_gram75_rightRows.map Grid.ofRows
private theorem box36647_13_gram75_right_eq : splitChild? row36647Orientation.signs box36647_13_gram75_run8 0 0 5 6 (64079977208826) true = box36647_13_gram75_right := by decide +kernel

private def box36647_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram75_left.bind (run row36647Orientation.signs 8 0x7082807287427451702182707120715470838273807374928742702182a980a9986472547154827374928742904182a982a686a4a9649864925472549154a0626052605140515021a465a26542652165956461546152))).map Grid.toRows)
private def box36647_13_gram76_run0 : Option (Grid 11) := box36647_13_gram76_run0Rows.map Grid.ofRows
private theorem box36647_13_gram76_run0_eq : (box36647_13_gram75_left.bind (run row36647Orientation.signs 8 0x7082807287427451702182707120715470838273807374928742702182a980a9986472547154827374928742904182a982a686a4a9649864925472549154a0626052605140515021a465a26542652165956461546152)) = box36647_13_gram76_run0 := by decide +kernel

private def box36647_13_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram76_run0.bind (run row36647Orientation.signs 8 0x7082807287427451702182707120715470838273807374928742702182a980a9986472547154827374928742904182a982a686a4a9649864925472549154a062605260514051))).map Grid.toRows)
private def box36647_13_gram76_run8 : Option (Grid 11) := box36647_13_gram76_run8Rows.map Grid.ofRows
private theorem box36647_13_gram76_run8_eq : (box36647_13_gram76_run0.bind (run row36647Orientation.signs 8 0x7082807287427451702182707120715470838273807374928742702182a980a9986472547154827374928742904182a982a686a4a9649864925472549154a062605260514051)) = box36647_13_gram76_run8 := by decide +kernel

private def box36647_13_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram76_run8.bind (run row36647Orientation.signs 8 0x7082807287427451702182707120715470838273807374928742702182a980a9986472547154827374928742904182a982a686a4a964))).map Grid.toRows)
private def box36647_13_gram76_run16 : Option (Grid 11) := box36647_13_gram76_run16Rows.map Grid.ofRows
private theorem box36647_13_gram76_run16_eq : (box36647_13_gram76_run8.bind (run row36647Orientation.signs 8 0x7082807287427451702182707120715470838273807374928742702182a980a9986472547154827374928742904182a982a686a4a964)) = box36647_13_gram76_run16 := by decide +kernel

private def box36647_13_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram76_run16.bind (run row36647Orientation.signs 8 0x7082807287427451702182707120715470838273807374928742702182a980a9986472547154))).map Grid.toRows)
private def box36647_13_gram76_run24 : Option (Grid 11) := box36647_13_gram76_run24Rows.map Grid.ofRows
private theorem box36647_13_gram76_run24_eq : (box36647_13_gram76_run16.bind (run row36647Orientation.signs 8 0x7082807287427451702182707120715470838273807374928742702182a980a9986472547154)) = box36647_13_gram76_run24 := by decide +kernel

private def box36647_13_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram76_run24.bind (run row36647Orientation.signs 8 0x70828072874274517021827071207154708382738073))).map Grid.toRows)
private def box36647_13_gram76_run32 : Option (Grid 11) := box36647_13_gram76_run32Rows.map Grid.ofRows
private theorem box36647_13_gram76_run32_eq : (box36647_13_gram76_run24.bind (run row36647Orientation.signs 8 0x70828072874274517021827071207154708382738073)) = box36647_13_gram76_run32 := by decide +kernel

private def box36647_13_gram76_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram76_run32.bind (run row36647Orientation.signs 3 0x708280728742))).map Grid.toRows)
private def box36647_13_gram76_run40 : Option (Grid 11) := box36647_13_gram76_run40Rows.map Grid.ofRows
private theorem box36647_13_gram76_run40_eq : (box36647_13_gram76_run32.bind (run row36647Orientation.signs 3 0x708280728742)) = box36647_13_gram76_run40 := by decide +kernel

private theorem box36647_13_gram76_run : box36647_13_gram75_left.bind (run row36647Orientation.signs 43 0x7082807287427451702182707120715470838273807374928742702182a980a9986472547154827374928742904182a982a686a4a9649864925472549154a0626052605140515021a465a26542652165956461546152) = box36647_13_gram76_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x7082807287427451702182707120715470838273807374928742702182a980a9986472547154827374928742904182a982a686a4a9649864925472549154a0626052605140515021a465a26542652165956461546152 box36647_13_gram76_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x7082807287427451702182707120715470838273807374928742702182a980a9986472547154827374928742904182a982a686a4a9649864925472549154a062605260514051 box36647_13_gram76_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x7082807287427451702182707120715470838273807374928742702182a980a9986472547154827374928742904182a982a686a4a964 box36647_13_gram76_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x7082807287427451702182707120715470838273807374928742702182a980a9986472547154 box36647_13_gram76_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x70828072874274517021827071207154708382738073 box36647_13_gram76_run32_eq (box36647_13_gram76_run40_eq)))))

def box36647_13_gram76 : Tree 11 := .close 43 0x7082807287427451702182707120715470838273807374928742702182a980a9986472547154827374928742904182a982a686a4a9649864925472549154a0626052605140515021a465a26542652165956461546152
private theorem box36647_13_gram76_checked : box36647_13_gram76.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram75_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram76_run (by decide +kernel)

private def box36647_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram75_right.bind (run row36647Orientation.signs 8 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8a3849864725471547083827374924372a06260528742506190418041327082a681a686a4a964925472549154827374926052874270424051502143a882a6a465a2654265216595647254615474926152))).map Grid.toRows)
private def box36647_13_gram77_run0 : Option (Grid 11) := box36647_13_gram77_run0Rows.map Grid.ofRows
private theorem box36647_13_gram77_run0_eq : (box36647_13_gram75_right.bind (run row36647Orientation.signs 8 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8a3849864725471547083827374924372a06260528742506190418041327082a681a686a4a964925472549154827374926052874270424051502143a882a6a465a2654265216595647254615474926152)) = box36647_13_gram77_run0 := by decide +kernel

private def box36647_13_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram77_run0.bind (run row36647Orientation.signs 8 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8a3849864725471547083827374924372a06260528742506190418041327082a681a686a4a964925472549154827374926052874270424051502143a882a6a465))).map Grid.toRows)
private def box36647_13_gram77_run8 : Option (Grid 11) := box36647_13_gram77_run8Rows.map Grid.ofRows
private theorem box36647_13_gram77_run8_eq : (box36647_13_gram77_run0.bind (run row36647Orientation.signs 8 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8a3849864725471547083827374924372a06260528742506190418041327082a681a686a4a964925472549154827374926052874270424051502143a882a6a465)) = box36647_13_gram77_run8 := by decide +kernel

private def box36647_13_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram77_run8.bind (run row36647Orientation.signs 8 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8a3849864725471547083827374924372a06260528742506190418041327082a681a686a4a96492547254915482737492))).map Grid.toRows)
private def box36647_13_gram77_run16 : Option (Grid 11) := box36647_13_gram77_run16Rows.map Grid.ofRows
private theorem box36647_13_gram77_run16_eq : (box36647_13_gram77_run8.bind (run row36647Orientation.signs 8 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8a3849864725471547083827374924372a06260528742506190418041327082a681a686a4a96492547254915482737492)) = box36647_13_gram77_run16 := by decide +kernel

private def box36647_13_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram77_run16.bind (run row36647Orientation.signs 8 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8a3849864725471547083827374924372a06260528742506190418041327082a6))).map Grid.toRows)
private def box36647_13_gram77_run24 : Option (Grid 11) := box36647_13_gram77_run24Rows.map Grid.ofRows
private theorem box36647_13_gram77_run24_eq : (box36647_13_gram77_run16.bind (run row36647Orientation.signs 8 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8a3849864725471547083827374924372a06260528742506190418041327082a6)) = box36647_13_gram77_run24 := by decide +kernel

private def box36647_13_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram77_run24.bind (run row36647Orientation.signs 8 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8a3849864725471547083827374924372))).map Grid.toRows)
private def box36647_13_gram77_run32 : Option (Grid 11) := box36647_13_gram77_run32Rows.map Grid.ofRows
private theorem box36647_13_gram77_run32_eq : (box36647_13_gram77_run24.bind (run row36647Orientation.signs 8 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8a3849864725471547083827374924372)) = box36647_13_gram77_run32 := by decide +kernel

private def box36647_13_gram77_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram77_run32.bind (run row36647Orientation.signs 8 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8))).map Grid.toRows)
private def box36647_13_gram77_run40 : Option (Grid 11) := box36647_13_gram77_run40Rows.map Grid.ofRows
private theorem box36647_13_gram77_run40_eq : (box36647_13_gram77_run32.bind (run row36647Orientation.signs 8 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8)) = box36647_13_gram77_run40 := by decide +kernel

private def box36647_13_gram77_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram77_run40.bind (run row36647Orientation.signs 8 0x4371435153417431318081207120312080a9a0985397328472547154708382738073749293824382))).map Grid.toRows)
private def box36647_13_gram77_run48 : Option (Grid 11) := box36647_13_gram77_run48Rows.map Grid.ofRows
private theorem box36647_13_gram77_run48_eq : (box36647_13_gram77_run40.bind (run row36647Orientation.signs 8 0x4371435153417431318081207120312080a9a0985397328472547154708382738073749293824382)) = box36647_13_gram77_run48 := by decide +kernel

private def box36647_13_gram77_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram77_run48.bind (run row36647Orientation.signs 8 0x4371435153417431318081207120312080a9a09853973284))).map Grid.toRows)
private def box36647_13_gram77_run56 : Option (Grid 11) := box36647_13_gram77_run56Rows.map Grid.ofRows
private theorem box36647_13_gram77_run56_eq : (box36647_13_gram77_run48.bind (run row36647Orientation.signs 8 0x4371435153417431318081207120312080a9a09853973284)) = box36647_13_gram77_run56 := by decide +kernel

private def box36647_13_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram77_run56.bind (run row36647Orientation.signs 4 0x4371435153417431))).map Grid.toRows)
private def box36647_13_gram77_run64 : Option (Grid 11) := box36647_13_gram77_run64Rows.map Grid.ofRows
private theorem box36647_13_gram77_run64_eq : (box36647_13_gram77_run56.bind (run row36647Orientation.signs 4 0x4371435153417431)) = box36647_13_gram77_run64 := by decide +kernel

private theorem box36647_13_gram77_run : box36647_13_gram75_right.bind (run row36647Orientation.signs 68 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8a3849864725471547083827374924372a06260528742506190418041327082a681a686a4a964925472549154827374926052874270424051502143a882a6a465a2654265216595647254615474926152) = box36647_13_gram77_run64 :=
  run_from_eq row36647Orientation.signs 8 60 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8a3849864725471547083827374924372a06260528742506190418041327082a681a686a4a964925472549154827374926052874270424051502143a882a6a465a2654265216595647254615474926152 box36647_13_gram77_run0_eq (run_from_eq row36647Orientation.signs 8 52 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8a3849864725471547083827374924372a06260528742506190418041327082a681a686a4a964925472549154827374926052874270424051502143a882a6a465 box36647_13_gram77_run8_eq (run_from_eq row36647Orientation.signs 8 44 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8a3849864725471547083827374924372a06260528742506190418041327082a681a686a4a96492547254915482737492 box36647_13_gram77_run16_eq (run_from_eq row36647Orientation.signs 8 36 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8a3849864725471547083827374924372a06260528742506190418041327082a6 box36647_13_gram77_run24_eq (run_from_eq row36647Orientation.signs 8 28 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8a3849864725471547083827374924372 box36647_13_gram77_run32_eq (run_from_eq row36647Orientation.signs 8 20 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8 box36647_13_gram77_run40_eq (run_from_eq row36647Orientation.signs 8 12 0x4371435153417431318081207120312080a9a0985397328472547154708382738073749293824382 box36647_13_gram77_run48_eq (run_from_eq row36647Orientation.signs 8 4 0x4371435153417431318081207120312080a9a09853973284 box36647_13_gram77_run56_eq (box36647_13_gram77_run64_eq))))))))

def box36647_13_gram77 : Tree 11 := .close 68 0x4371435153417431318081207120312080a9a09853973284725471547083827380737492938243824372907287427021327082a980a943a8a3849864725471547083827374924372a06260528742506190418041327082a681a686a4a964925472549154827374926052874270424051502143a882a6a465a2654265216595647254615474926152
private theorem box36647_13_gram77_checked : box36647_13_gram77.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram75_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram77_run (by decide +kernel)

def box36647_13_gram75 : Tree 11 := .split 14 0x7254749272547492725474927254749286a492547495a46542659564 5 6 (64079977208826) box36647_13_gram76 box36647_13_gram77
private theorem box36647_13_gram75_checked : box36647_13_gram75.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram71_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram75_run box36647_13_gram75_left_eq box36647_13_gram75_right_eq box36647_13_gram76_checked box36647_13_gram77_checked

def box36647_13_gram71 : Tree 11 := .split 1 0x4251 4 6 (-187858038704700) box36647_13_gram72 box36647_13_gram75
private theorem box36647_13_gram71_checked : box36647_13_gram71.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram63_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram71_run box36647_13_gram71_left_eq box36647_13_gram71_right_eq box36647_13_gram72_checked box36647_13_gram75_checked

def box36647_13_gram63 : Tree 11 := .split 2 0x21656152 4 5 (39324364909651) box36647_13_gram64 box36647_13_gram71
theorem box36647_13_gram63_checked : box36647_13_gram63.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram63_run box36647_13_gram63_left_eq box36647_13_gram63_right_eq box36647_13_gram64_checked box36647_13_gram71_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
