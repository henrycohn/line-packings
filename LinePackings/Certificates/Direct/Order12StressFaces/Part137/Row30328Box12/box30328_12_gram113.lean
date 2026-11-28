module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_12_gram113_run : box30328_12_gram112_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram112_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram112_left

private def box30328_12_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram112_left 0 0 0 5 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram113_left : Option (Grid 12) := box30328_12_gram113_leftRows.map Grid.ofRows
private theorem box30328_12_gram113_left_eq : splitChild? row30328Orientation.signs box30328_12_gram112_left 0 0 0 5 (136392300865726) false = box30328_12_gram113_left := by decide +kernel

private def box30328_12_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram112_left 0 0 0 5 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram113_right : Option (Grid 12) := box30328_12_gram113_rightRows.map Grid.ofRows
private theorem box30328_12_gram113_right_eq : splitChild? row30328Orientation.signs box30328_12_gram112_left 0 0 0 5 (136392300865726) true = box30328_12_gram113_right := by decide +kernel

private def box30328_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram113_left.bind (run row30328Orientation.signs 4 0x4210b052a0512150))).map Grid.toRows)
private def box30328_12_gram114_run0 : Option (Grid 12) := box30328_12_gram114_run0Rows.map Grid.ofRows
private theorem box30328_12_gram114_run0_eq : (box30328_12_gram113_left.bind (run row30328Orientation.signs 4 0x4210b052a0512150)) = box30328_12_gram114_run0 := by decide +kernel

private theorem box30328_12_gram114_run : box30328_12_gram113_left.bind (run row30328Orientation.signs 4 0x4210b052a0512150) = box30328_12_gram114_run0 :=
  box30328_12_gram114_run0_eq

private def box30328_12_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram114_run0 0 0 5 7 (-184144349647361) false).map Grid.toRows)
private def box30328_12_gram114_left : Option (Grid 12) := box30328_12_gram114_leftRows.map Grid.ofRows
private theorem box30328_12_gram114_left_eq : splitChild? row30328Orientation.signs box30328_12_gram114_run0 0 0 5 7 (-184144349647361) false = box30328_12_gram114_left := by decide +kernel

private def box30328_12_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram114_run0 0 0 5 7 (-184144349647361) true).map Grid.toRows)
private def box30328_12_gram114_right : Option (Grid 12) := box30328_12_gram114_rightRows.map Grid.ofRows
private theorem box30328_12_gram114_right_eq : splitChild? row30328Orientation.signs box30328_12_gram114_run0 0 0 5 7 (-184144349647361) true = box30328_12_gram114_right := by decide +kernel

private def box30328_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram114_left.bind (run row30328Orientation.signs 32 0x64a94296a43254a1425164a9a43254a1425163b8429697a2a43254a186ba64a992a64296a432a6b065b0a1b071b092a64296a85364a9a0726072a432b0714296a672a372321043b853b731b792a6a6b071b065a0b2a072a0ba70a670b370317031b7a672a072607274b1b07171b0b3a072a072b571a5b073a372b052b271a05171b0b3a072a032a0a370a12071a5b0a5a072b052a05172a0a8b572b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram115_run0 : Option (Grid 12) := box30328_12_gram115_run0Rows.map Grid.ofRows
private theorem box30328_12_gram115_run0_eq : (box30328_12_gram114_left.bind (run row30328Orientation.signs 32 0x64a94296a43254a1425164a9a43254a1425163b8429697a2a43254a186ba64a992a64296a432a6b065b0a1b071b092a64296a85364a9a0726072a432b0714296a672a372321043b853b731b792a6a6b071b065a0b2a072a0ba70a670b370317031b7a672a072607274b1b07171b0b3a072a072b571a5b073a372b052b271a05171b0b3a072a032a0a370a12071a5b0a5a072b052a05172a0a8b572b5a1b5a0b5b2a5ba75)) = box30328_12_gram115_run0 := by decide +kernel

private def box30328_12_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram115_run0.bind (run row30328Orientation.signs 32 0x64a94296a43254a1425164a9a43254a1425163b8429697a2a43254a186ba64a992a64296a432a6b065b0a1b071b092a64296a85364a9a0726072a432b0714296a672a372321043b853b731b792a6a6b071b065a0b2a072a0ba70a670b370317031b7a672))).map Grid.toRows)
private def box30328_12_gram115_run32 : Option (Grid 12) := box30328_12_gram115_run32Rows.map Grid.ofRows
private theorem box30328_12_gram115_run32_eq : (box30328_12_gram115_run0.bind (run row30328Orientation.signs 32 0x64a94296a43254a1425164a9a43254a1425163b8429697a2a43254a186ba64a992a64296a432a6b065b0a1b071b092a64296a85364a9a0726072a432b0714296a672a372321043b853b731b792a6a6b071b065a0b2a072a0ba70a670b370317031b7a672)) = box30328_12_gram115_run32 := by decide +kernel

private def box30328_12_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram115_run32.bind (run row30328Orientation.signs 18 0x64a94296a43254a1425164a9a43254a1425163b8429697a2a43254a186ba64a992a64296))).map Grid.toRows)
private def box30328_12_gram115_run64 : Option (Grid 12) := box30328_12_gram115_run64Rows.map Grid.ofRows
private theorem box30328_12_gram115_run64_eq : (box30328_12_gram115_run32.bind (run row30328Orientation.signs 18 0x64a94296a43254a1425164a9a43254a1425163b8429697a2a43254a186ba64a992a64296)) = box30328_12_gram115_run64 := by decide +kernel

private theorem box30328_12_gram115_run : box30328_12_gram114_left.bind (run row30328Orientation.signs 82 0x64a94296a43254a1425164a9a43254a1425163b8429697a2a43254a186ba64a992a64296a432a6b065b0a1b071b092a64296a85364a9a0726072a432b0714296a672a372321043b853b731b792a6a6b071b065a0b2a072a0ba70a670b370317031b7a672a072607274b1b07171b0b3a072a072b571a5b073a372b052b271a05171b0b3a072a032a0a370a12071a5b0a5a072b052a05172a0a8b572b5a1b5a0b5b2a5ba75) = box30328_12_gram115_run64 :=
  run_from_eq row30328Orientation.signs 32 50 0x64a94296a43254a1425164a9a43254a1425163b8429697a2a43254a186ba64a992a64296a432a6b065b0a1b071b092a64296a85364a9a0726072a432b0714296a672a372321043b853b731b792a6a6b071b065a0b2a072a0ba70a670b370317031b7a672a072607274b1b07171b0b3a072a072b571a5b073a372b052b271a05171b0b3a072a032a0a370a12071a5b0a5a072b052a05172a0a8b572b5a1b5a0b5b2a5ba75 box30328_12_gram115_run0_eq (run_from_eq row30328Orientation.signs 32 18 0x64a94296a43254a1425164a9a43254a1425163b8429697a2a43254a186ba64a992a64296a432a6b065b0a1b071b092a64296a85364a9a0726072a432b0714296a672a372321043b853b731b792a6a6b071b065a0b2a072a0ba70a670b370317031b7a672 box30328_12_gram115_run32_eq (box30328_12_gram115_run64_eq))

private def box30328_12_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram115_run64 0 0 0 7 (78228204475852) false).map Grid.toRows)
private def box30328_12_gram115_left : Option (Grid 12) := box30328_12_gram115_leftRows.map Grid.ofRows
private theorem box30328_12_gram115_left_eq : splitChild? row30328Orientation.signs box30328_12_gram115_run64 0 0 0 7 (78228204475852) false = box30328_12_gram115_left := by decide +kernel

private def box30328_12_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram115_run64 0 0 0 7 (78228204475852) true).map Grid.toRows)
private def box30328_12_gram115_right : Option (Grid 12) := box30328_12_gram115_rightRows.map Grid.ofRows
private theorem box30328_12_gram115_right_eq : splitChild? row30328Orientation.signs box30328_12_gram115_run64 0 0 0 7 (78228204475852) true = box30328_12_gram115_right := by decide +kernel

private def box30328_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram115_left.bind (run row30328Orientation.signs 28 0x64b0b470b46074607430431064a940a990a7907697a290a2a0726072a432b07142514031a6b071b072a032a0ba70a270b170317021707120))).map Grid.toRows)
private def box30328_12_gram116_run0 : Option (Grid 12) := box30328_12_gram116_run0Rows.map Grid.ofRows
private theorem box30328_12_gram116_run0_eq : (box30328_12_gram115_left.bind (run row30328Orientation.signs 28 0x64b0b470b46074607430431064a940a990a7907697a290a2a0726072a432b07142514031a6b071b072a032a0ba70a270b170317021707120)) = box30328_12_gram116_run0 := by decide +kernel

private theorem box30328_12_gram116_run : box30328_12_gram115_left.bind (run row30328Orientation.signs 28 0x64b0b470b46074607430431064a940a990a7907697a290a2a0726072a432b07142514031a6b071b072a032a0ba70a270b170317021707120) = box30328_12_gram116_run0 :=
  box30328_12_gram116_run0_eq

def box30328_12_gram116 : Tree 12 := .close 28 0x64b0b470b46074607430431064a940a990a7907697a290a2a0726072a432b07142514031a6b071b072a032a0ba70a270b170317021707120
private theorem box30328_12_gram116_checked : box30328_12_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram115_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram116_run (by decide +kernel)

private def box30328_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram115_right.bind (run row30328Orientation.signs 32 0x6431316064a963b843b8619491849864b483865343a26472a3726372917281726172607287326532a432423187b072a0421064a963b843b882b680b640a64296b48374838653a25343a2a3726372a4324210321064a953b7429687b343a2a43242514031b3703170))).map Grid.toRows)
private def box30328_12_gram117_run0 : Option (Grid 12) := box30328_12_gram117_run0Rows.map Grid.ofRows
private theorem box30328_12_gram117_run0_eq : (box30328_12_gram115_right.bind (run row30328Orientation.signs 32 0x6431316064a963b843b8619491849864b483865343a26472a3726372917281726172607287326532a432423187b072a0421064a963b843b882b680b640a64296b48374838653a25343a2a3726372a4324210321064a953b7429687b343a2a43242514031b3703170)) = box30328_12_gram117_run0 := by decide +kernel

private def box30328_12_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram117_run0.bind (run row30328Orientation.signs 20 0x6431316064a963b843b8619491849864b483865343a26472a3726372917281726172607287326532))).map Grid.toRows)
private def box30328_12_gram117_run32 : Option (Grid 12) := box30328_12_gram117_run32Rows.map Grid.ofRows
private theorem box30328_12_gram117_run32_eq : (box30328_12_gram117_run0.bind (run row30328Orientation.signs 20 0x6431316064a963b843b8619491849864b483865343a26472a3726372917281726172607287326532)) = box30328_12_gram117_run32 := by decide +kernel

private theorem box30328_12_gram117_run : box30328_12_gram115_right.bind (run row30328Orientation.signs 52 0x6431316064a963b843b8619491849864b483865343a26472a3726372917281726172607287326532a432423187b072a0421064a963b843b882b680b640a64296b48374838653a25343a2a3726372a4324210321064a953b7429687b343a2a43242514031b3703170) = box30328_12_gram117_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x6431316064a963b843b8619491849864b483865343a26472a3726372917281726172607287326532a432423187b072a0421064a963b843b882b680b640a64296b48374838653a25343a2a3726372a4324210321064a953b7429687b343a2a43242514031b3703170 box30328_12_gram117_run0_eq (box30328_12_gram117_run32_eq)

def box30328_12_gram117 : Tree 12 := .close 52 0x6431316064a963b843b8619491849864b483865343a26472a3726372917281726172607287326532a432423187b072a0421064a963b843b882b680b640a64296b48374838653a25343a2a3726372a4324210321064a953b7429687b343a2a43242514031b3703170
private theorem box30328_12_gram117_checked : box30328_12_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram115_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram117_run (by decide +kernel)

def box30328_12_gram115 : Tree 12 := .split 82 0x64a94296a43254a1425164a9a43254a1425163b8429697a2a43254a186ba64a992a64296a432a6b065b0a1b071b092a64296a85364a9a0726072a432b0714296a672a372321043b853b731b792a6a6b071b065a0b2a072a0ba70a670b370317031b7a672a072607274b1b07171b0b3a072a072b571a5b073a372b052b271a05171b0b3a072a032a0a370a12071a5b0a5a072b052a05172a0a8b572b5a1b5a0b5b2a5ba75 0 7 (78228204475852) box30328_12_gram116 box30328_12_gram117
private theorem box30328_12_gram115_checked : box30328_12_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram114_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram115_run box30328_12_gram115_left_eq box30328_12_gram115_right_eq box30328_12_gram116_checked box30328_12_gram117_checked

private def box30328_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram114_right.bind (run row30328Orientation.signs 32 0xa07570656583865363725372a0726072605275b065b053a072a032a0a27050b753a772b570b5a372a0726072b052b271b071a05171b03270b1707210b0a772b571a5a172b052b271a0517120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_12_gram118_run0 : Option (Grid 12) := box30328_12_gram118_run0Rows.map Grid.ofRows
private theorem box30328_12_gram118_run0_eq : (box30328_12_gram114_right.bind (run row30328Orientation.signs 32 0xa07570656583865363725372a0726072605275b065b053a072a032a0a27050b753a772b570b5a372a0726072b052b271b071a05171b03270b1707210b0a772b571a5a172b052b271a0517120721072b5a1b5b2a571a5ba75)) = box30328_12_gram118_run0 := by decide +kernel

private def box30328_12_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram118_run0.bind (run row30328Orientation.signs 12 0xa07570656583865363725372a0726072605275b065b053a0))).map Grid.toRows)
private def box30328_12_gram118_run32 : Option (Grid 12) := box30328_12_gram118_run32Rows.map Grid.ofRows
private theorem box30328_12_gram118_run32_eq : (box30328_12_gram118_run0.bind (run row30328Orientation.signs 12 0xa07570656583865363725372a0726072605275b065b053a0)) = box30328_12_gram118_run32 := by decide +kernel

private theorem box30328_12_gram118_run : box30328_12_gram114_right.bind (run row30328Orientation.signs 44 0xa07570656583865363725372a0726072605275b065b053a072a032a0a27050b753a772b570b5a372a0726072b052b271b071a05171b03270b1707210b0a772b571a5a172b052b271a0517120721072b5a1b5b2a571a5ba75) = box30328_12_gram118_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0xa07570656583865363725372a0726072605275b065b053a072a032a0a27050b753a772b570b5a372a0726072b052b271b071a05171b03270b1707210b0a772b571a5a172b052b271a0517120721072b5a1b5b2a571a5ba75 box30328_12_gram118_run0_eq (box30328_12_gram118_run32_eq)

def box30328_12_gram118 : Tree 12 := .close 44 0xa07570656583865363725372a0726072605275b065b053a072a032a0a27050b753a772b570b5a372a0726072b052b271b071a05171b03270b1707210b0a772b571a5a172b052b271a0517120721072b5a1b5b2a571a5ba75
private theorem box30328_12_gram118_checked : box30328_12_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram114_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram118_run (by decide +kernel)

def box30328_12_gram114 : Tree 12 := .split 4 0x4210b052a0512150 5 7 (-184144349647361) box30328_12_gram115 box30328_12_gram118
private theorem box30328_12_gram114_checked : box30328_12_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram113_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram114_run box30328_12_gram114_left_eq box30328_12_gram114_right_eq box30328_12_gram115_checked box30328_12_gram118_checked

private def box30328_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram113_right.bind (run row30328Orientation.signs 5 0x4210b052a05140512150))).map Grid.toRows)
private def box30328_12_gram119_run0 : Option (Grid 12) := box30328_12_gram119_run0Rows.map Grid.ofRows
private theorem box30328_12_gram119_run0_eq : (box30328_12_gram113_right.bind (run row30328Orientation.signs 5 0x4210b052a05140512150)) = box30328_12_gram119_run0 := by decide +kernel

private theorem box30328_12_gram119_run : box30328_12_gram113_right.bind (run row30328Orientation.signs 5 0x4210b052a05140512150) = box30328_12_gram119_run0 :=
  box30328_12_gram119_run0_eq

private def box30328_12_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram119_run0 0 0 5 7 (-184144349647361) false).map Grid.toRows)
private def box30328_12_gram119_left : Option (Grid 12) := box30328_12_gram119_leftRows.map Grid.ofRows
private theorem box30328_12_gram119_left_eq : splitChild? row30328Orientation.signs box30328_12_gram119_run0 0 0 5 7 (-184144349647361) false = box30328_12_gram119_left := by decide +kernel

private def box30328_12_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram119_run0 0 0 5 7 (-184144349647361) true).map Grid.toRows)
private def box30328_12_gram119_right : Option (Grid 12) := box30328_12_gram119_rightRows.map Grid.ofRows
private theorem box30328_12_gram119_right_eq : splitChild? row30328Orientation.signs box30328_12_gram119_run0 0 0 5 7 (-184144349647361) true = box30328_12_gram119_right := by decide +kernel

private def box30328_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram119_left.bind (run row30328Orientation.signs 32 0x53b731b772a0b370b3a0317031b7a372a0726072b052a05171b0b3a0b2a032a0a372a172b07171b072a032a0a37072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram120_run0 : Option (Grid 12) := box30328_12_gram120_run0Rows.map Grid.ofRows
private theorem box30328_12_gram120_run0_eq : (box30328_12_gram119_left.bind (run row30328Orientation.signs 32 0x53b731b772a0b370b3a0317031b7a372a0726072b052a05171b0b3a0b2a032a0a372a172b07171b072a032a0a37072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_12_gram120_run0 := by decide +kernel

private def box30328_12_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram120_run0.bind (run row30328Orientation.signs 6 0x53b731b772a0b370b3a03170))).map Grid.toRows)
private def box30328_12_gram120_run32 : Option (Grid 12) := box30328_12_gram120_run32Rows.map Grid.ofRows
private theorem box30328_12_gram120_run32_eq : (box30328_12_gram120_run0.bind (run row30328Orientation.signs 6 0x53b731b772a0b370b3a03170)) = box30328_12_gram120_run32 := by decide +kernel

private theorem box30328_12_gram120_run : box30328_12_gram119_left.bind (run row30328Orientation.signs 38 0x53b731b772a0b370b3a0317031b7a372a0726072b052a05171b0b3a0b2a032a0a372a172b07171b072a032a0a37072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_12_gram120_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x53b731b772a0b370b3a0317031b7a372a0726072b052a05171b0b3a0b2a032a0a372a172b07171b072a032a0a37072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75 box30328_12_gram120_run0_eq (box30328_12_gram120_run32_eq)

private def box30328_12_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram120_run32 0 0 0 5 (148025120143701) false).map Grid.toRows)
private def box30328_12_gram120_left : Option (Grid 12) := box30328_12_gram120_leftRows.map Grid.ofRows
private theorem box30328_12_gram120_left_eq : splitChild? row30328Orientation.signs box30328_12_gram120_run32 0 0 0 5 (148025120143701) false = box30328_12_gram120_left := by decide +kernel

private def box30328_12_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram120_run32 0 0 0 5 (148025120143701) true).map Grid.toRows)
private def box30328_12_gram120_right : Option (Grid 12) := box30328_12_gram120_rightRows.map Grid.ofRows
private theorem box30328_12_gram120_right_eq : splitChild? row30328Orientation.signs box30328_12_gram120_run32 0 0 0 5 (148025120143701) true = box30328_12_gram120_right := by decide +kernel

private def box30328_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram120_left.bind (run row30328Orientation.signs 32 0x762172a061a991849872917281726172873287b097a032a082b680b68653a25390a2a372637232a063b853b792a6a253a672a372a6b065b071b0b2a072a032a0b37086ba53b7a0b5b0a5a853a3726072a6b065a072a0ba70b370ba503210b052a05121505310))).map Grid.toRows)
private def box30328_12_gram121_run0 : Option (Grid 12) := box30328_12_gram121_run0Rows.map Grid.ofRows
private theorem box30328_12_gram121_run0_eq : (box30328_12_gram120_left.bind (run row30328Orientation.signs 32 0x762172a061a991849872917281726172873287b097a032a082b680b68653a25390a2a372637232a063b853b792a6a253a672a372a6b065b071b0b2a072a032a0b37086ba53b7a0b5b0a5a853a3726072a6b065a072a0ba70b370ba503210b052a05121505310)) = box30328_12_gram121_run0 := by decide +kernel

private def box30328_12_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram121_run0.bind (run row30328Orientation.signs 19 0x762172a061a991849872917281726172873287b097a032a082b680b68653a25390a2a3726372))).map Grid.toRows)
private def box30328_12_gram121_run32 : Option (Grid 12) := box30328_12_gram121_run32Rows.map Grid.ofRows
private theorem box30328_12_gram121_run32_eq : (box30328_12_gram121_run0.bind (run row30328Orientation.signs 19 0x762172a061a991849872917281726172873287b097a032a082b680b68653a25390a2a3726372)) = box30328_12_gram121_run32 := by decide +kernel

private theorem box30328_12_gram121_run : box30328_12_gram120_left.bind (run row30328Orientation.signs 51 0x762172a061a991849872917281726172873287b097a032a082b680b68653a25390a2a372637232a063b853b792a6a253a672a372a6b065b071b0b2a072a032a0b37086ba53b7a0b5b0a5a853a3726072a6b065a072a0ba70b370ba503210b052a05121505310) = box30328_12_gram121_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x762172a061a991849872917281726172873287b097a032a082b680b68653a25390a2a372637232a063b853b792a6a253a672a372a6b065b071b0b2a072a032a0b37086ba53b7a0b5b0a5a853a3726072a6b065a072a0ba70b370ba503210b052a05121505310 box30328_12_gram121_run0_eq (box30328_12_gram121_run32_eq)

def box30328_12_gram121 : Tree 12 := .close 51 0x762172a061a991849872917281726172873287b097a032a082b680b68653a25390a2a372637232a063b853b792a6a253a672a372a6b065b071b0b2a072a032a0b37086ba53b7a0b5b0a5a853a3726072a6b065a072a0ba70b370ba503210b052a05121505310
private theorem box30328_12_gram121_checked : box30328_12_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram120_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram121_run (by decide +kernel)

private def box30328_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram120_right.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728762873232a082b692a68653a253825397a2a672a3726372a6b065b086a072a032a063b853b792a6a0b5b0a5a853a253a672a3726072b052a051a6b0a1b071b086a0b2a072a032a0b37053b7a0b5b0a5a853a253a672a3726072b052a051a1b0b2a082a072a032a0b370a0b5b0a582738073a853875365b2a372b052b271a05132a021505310))).map Grid.toRows)
private def box30328_12_gram122_run0 : Option (Grid 12) := box30328_12_gram122_run0Rows.map Grid.ofRows
private theorem box30328_12_gram122_run0_eq : (box30328_12_gram120_right.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728762873232a082b692a68653a253825397a2a672a3726372a6b065b086a072a032a063b853b792a6a0b5b0a5a853a253a672a3726072b052a051a6b0a1b071b086a0b2a072a032a0b37053b7a0b5b0a5a853a253a672a3726072b052a051a1b0b2a082a072a032a0b370a0b5b0a582738073a853875365b2a372b052b271a05132a021505310)) = box30328_12_gram122_run0 := by decide +kernel

private def box30328_12_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram122_run0.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728762873232a082b692a68653a253825397a2a672a3726372a6b065b086a072a032a063b853b792a6a0b5b0a5a853a253a672a3726072b052a051a6b0a1b071b086a0b2a072a0))).map Grid.toRows)
private def box30328_12_gram122_run32 : Option (Grid 12) := box30328_12_gram122_run32Rows.map Grid.ofRows
private theorem box30328_12_gram122_run32_eq : (box30328_12_gram122_run0.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728762873232a082b692a68653a253825397a2a672a3726372a6b065b086a072a032a063b853b792a6a0b5b0a5a853a253a672a3726072b052a051a6b0a1b071b086a0b2a072a0)) = box30328_12_gram122_run32 := by decide +kernel

private def box30328_12_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram122_run32.bind (run row30328Orientation.signs 9 0x61a9918498729172817261728762873232a0))).map Grid.toRows)
private def box30328_12_gram122_run64 : Option (Grid 12) := box30328_12_gram122_run64Rows.map Grid.ofRows
private theorem box30328_12_gram122_run64_eq : (box30328_12_gram122_run32.bind (run row30328Orientation.signs 9 0x61a9918498729172817261728762873232a0)) = box30328_12_gram122_run64 := by decide +kernel

private theorem box30328_12_gram122_run : box30328_12_gram120_right.bind (run row30328Orientation.signs 73 0x61a9918498729172817261728762873232a082b692a68653a253825397a2a672a3726372a6b065b086a072a032a063b853b792a6a0b5b0a5a853a253a672a3726072b052a051a6b0a1b071b086a0b2a072a032a0b37053b7a0b5b0a5a853a253a672a3726072b052a051a1b0b2a082a072a032a0b370a0b5b0a582738073a853875365b2a372b052b271a05132a021505310) = box30328_12_gram122_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x61a9918498729172817261728762873232a082b692a68653a253825397a2a672a3726372a6b065b086a072a032a063b853b792a6a0b5b0a5a853a253a672a3726072b052a051a6b0a1b071b086a0b2a072a032a0b37053b7a0b5b0a5a853a253a672a3726072b052a051a1b0b2a082a072a032a0b370a0b5b0a582738073a853875365b2a372b052b271a05132a021505310 box30328_12_gram122_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x61a9918498729172817261728762873232a082b692a68653a253825397a2a672a3726372a6b065b086a072a032a063b853b792a6a0b5b0a5a853a253a672a3726072b052a051a6b0a1b071b086a0b2a072a0 box30328_12_gram122_run32_eq (box30328_12_gram122_run64_eq))

def box30328_12_gram122 : Tree 12 := .close 73 0x61a9918498729172817261728762873232a082b692a68653a253825397a2a672a3726372a6b065b086a072a032a063b853b792a6a0b5b0a5a853a253a672a3726072b052a051a6b0a1b071b086a0b2a072a032a0b37053b7a0b5b0a5a853a253a672a3726072b052a051a1b0b2a082a072a032a0b370a0b5b0a582738073a853875365b2a372b052b271a05132a021505310
private theorem box30328_12_gram122_checked : box30328_12_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram120_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram122_run (by decide +kernel)

def box30328_12_gram120 : Tree 12 := .split 38 0x53b731b772a0b370b3a0317031b7a372a0726072b052a05171b0b3a0b2a032a0a372a172b07171b072a032a0a37072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75 0 5 (148025120143701) box30328_12_gram121 box30328_12_gram122
private theorem box30328_12_gram120_checked : box30328_12_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram119_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram120_run box30328_12_gram120_left_eq box30328_12_gram120_right_eq box30328_12_gram121_checked box30328_12_gram122_checked

private def box30328_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram119_right.bind (run row30328Orientation.signs 32 0x743274b1b46143616431423174a032a0a480b1703160a83064a942a961a963b880b692768073a8538653a25397a2a6726572a3726372917261726072b052a432a6b076b0a1b0b2a072a032a0ba70a270b310531063b843b831b792a642968765867397a2a3726372a0726072b052b071a05187b0a6b076b065b0a1b071b0b2a072a032a0ba70b370a270b1703170b31092a665b2a672a3723172a0726072b052b271b071a051a6b0a1b071b072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05172a0712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_12_gram123_run0 : Option (Grid 12) := box30328_12_gram123_run0Rows.map Grid.ofRows
private theorem box30328_12_gram123_run0_eq : (box30328_12_gram119_right.bind (run row30328Orientation.signs 32 0x743274b1b46143616431423174a032a0a480b1703160a83064a942a961a963b880b692768073a8538653a25397a2a6726572a3726372917261726072b052a432a6b076b0a1b0b2a072a032a0ba70a270b310531063b843b831b792a642968765867397a2a3726372a0726072b052b071a05187b0a6b076b065b0a1b071b0b2a072a032a0ba70b370a270b1703170b31092a665b2a672a3723172a0726072b052b271b071a051a6b0a1b071b072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05172a0712072b5a1b5a0b5b2a571a5ba75)) = box30328_12_gram123_run0 := by decide +kernel

private def box30328_12_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram123_run0.bind (run row30328Orientation.signs 32 0x743274b1b46143616431423174a032a0a480b1703160a83064a942a961a963b880b692768073a8538653a25397a2a6726572a3726372917261726072b052a432a6b076b0a1b0b2a072a032a0ba70a270b310531063b843b831b792a642968765867397a2a3726372a0726072b052b071a05187b0a6b076b065b0a1b071b0b2a072a032a0ba70b370a270b1703170b31092a665b2a672a3723172a0726072b052b271b071a051a6b0a1b0))).map Grid.toRows)
private def box30328_12_gram123_run32 : Option (Grid 12) := box30328_12_gram123_run32Rows.map Grid.ofRows
private theorem box30328_12_gram123_run32_eq : (box30328_12_gram123_run0.bind (run row30328Orientation.signs 32 0x743274b1b46143616431423174a032a0a480b1703160a83064a942a961a963b880b692768073a8538653a25397a2a6726572a3726372917261726072b052a432a6b076b0a1b0b2a072a032a0ba70a270b310531063b843b831b792a642968765867397a2a3726372a0726072b052b071a05187b0a6b076b065b0a1b071b0b2a072a032a0ba70b370a270b1703170b31092a665b2a672a3723172a0726072b052b271b071a051a6b0a1b0)) = box30328_12_gram123_run32 := by decide +kernel

private def box30328_12_gram123_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram123_run32.bind (run row30328Orientation.signs 32 0x743274b1b46143616431423174a032a0a480b1703160a83064a942a961a963b880b692768073a8538653a25397a2a6726572a3726372917261726072b052a432a6b076b0a1b0b2a072a032a0ba70a270b310531063b843b831b792a642968765867397a2a3726372a072))).map Grid.toRows)
private def box30328_12_gram123_run64 : Option (Grid 12) := box30328_12_gram123_run64Rows.map Grid.ofRows
private theorem box30328_12_gram123_run64_eq : (box30328_12_gram123_run32.bind (run row30328Orientation.signs 32 0x743274b1b46143616431423174a032a0a480b1703160a83064a942a961a963b880b692768073a8538653a25397a2a6726572a3726372917261726072b052a432a6b076b0a1b0b2a072a032a0ba70a270b310531063b843b831b792a642968765867397a2a3726372a072)) = box30328_12_gram123_run64 := by decide +kernel

private def box30328_12_gram123_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram123_run64.bind (run row30328Orientation.signs 21 0x743274b1b46143616431423174a032a0a480b1703160a83064a942a961a963b880b692768073a8538653))).map Grid.toRows)
private def box30328_12_gram123_run96 : Option (Grid 12) := box30328_12_gram123_run96Rows.map Grid.ofRows
private theorem box30328_12_gram123_run96_eq : (box30328_12_gram123_run64.bind (run row30328Orientation.signs 21 0x743274b1b46143616431423174a032a0a480b1703160a83064a942a961a963b880b692768073a8538653)) = box30328_12_gram123_run96 := by decide +kernel

private theorem box30328_12_gram123_run : box30328_12_gram119_right.bind (run row30328Orientation.signs 117 0x743274b1b46143616431423174a032a0a480b1703160a83064a942a961a963b880b692768073a8538653a25397a2a6726572a3726372917261726072b052a432a6b076b0a1b0b2a072a032a0ba70a270b310531063b843b831b792a642968765867397a2a3726372a0726072b052b071a05187b0a6b076b065b0a1b071b0b2a072a032a0ba70b370a270b1703170b31092a665b2a672a3723172a0726072b052b271b071a051a6b0a1b071b072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05172a0712072b5a1b5a0b5b2a571a5ba75) = box30328_12_gram123_run96 :=
  run_from_eq row30328Orientation.signs 32 85 0x743274b1b46143616431423174a032a0a480b1703160a83064a942a961a963b880b692768073a8538653a25397a2a6726572a3726372917261726072b052a432a6b076b0a1b0b2a072a032a0ba70a270b310531063b843b831b792a642968765867397a2a3726372a0726072b052b071a05187b0a6b076b065b0a1b071b0b2a072a032a0ba70b370a270b1703170b31092a665b2a672a3723172a0726072b052b271b071a051a6b0a1b071b072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05172a0712072b5a1b5a0b5b2a571a5ba75 box30328_12_gram123_run0_eq (run_from_eq row30328Orientation.signs 32 53 0x743274b1b46143616431423174a032a0a480b1703160a83064a942a961a963b880b692768073a8538653a25397a2a6726572a3726372917261726072b052a432a6b076b0a1b0b2a072a032a0ba70a270b310531063b843b831b792a642968765867397a2a3726372a0726072b052b071a05187b0a6b076b065b0a1b071b0b2a072a032a0ba70b370a270b1703170b31092a665b2a672a3723172a0726072b052b271b071a051a6b0a1b0 box30328_12_gram123_run32_eq (run_from_eq row30328Orientation.signs 32 21 0x743274b1b46143616431423174a032a0a480b1703160a83064a942a961a963b880b692768073a8538653a25397a2a6726572a3726372917261726072b052a432a6b076b0a1b0b2a072a032a0ba70a270b310531063b843b831b792a642968765867397a2a3726372a072 box30328_12_gram123_run64_eq (box30328_12_gram123_run96_eq)))

def box30328_12_gram123 : Tree 12 := .close 117 0x743274b1b46143616431423174a032a0a480b1703160a83064a942a961a963b880b692768073a8538653a25397a2a6726572a3726372917261726072b052a432a6b076b0a1b0b2a072a032a0ba70a270b310531063b843b831b792a642968765867397a2a3726372a0726072b052b071a05187b0a6b076b065b0a1b071b0b2a072a032a0ba70b370a270b1703170b31092a665b2a672a3723172a0726072b052b271b071a051a6b0a1b071b072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05172a0712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_12_gram123_checked : box30328_12_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram119_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram123_run (by decide +kernel)

def box30328_12_gram119 : Tree 12 := .split 5 0x4210b052a05140512150 5 7 (-184144349647361) box30328_12_gram120 box30328_12_gram123
private theorem box30328_12_gram119_checked : box30328_12_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram113_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram119_run box30328_12_gram119_left_eq box30328_12_gram119_right_eq box30328_12_gram120_checked box30328_12_gram123_checked

def box30328_12_gram113 : Tree 12 := .split 0 0x0 0 5 (136392300865726) box30328_12_gram114 box30328_12_gram119
theorem box30328_12_gram113_checked : box30328_12_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram112_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram113_run box30328_12_gram113_left_eq box30328_12_gram113_right_eq box30328_12_gram114_checked box30328_12_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
