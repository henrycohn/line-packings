module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_1_gram271_run : box17503_1_gram270_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram270_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram270_left

private def box17503_1_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram270_left 0 0 8 10 (-143241407212878) false).map Grid.toRows)
private def box17503_1_gram271_left : Option (Grid 11) := box17503_1_gram271_leftRows.map Grid.ofRows
private theorem box17503_1_gram271_left_eq : splitChild? row17503Orientation.signs box17503_1_gram270_left 0 0 8 10 (-143241407212878) false = box17503_1_gram271_left := by decide +kernel

private def box17503_1_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram270_left 0 0 8 10 (-143241407212878) true).map Grid.toRows)
private def box17503_1_gram271_right : Option (Grid 11) := box17503_1_gram271_rightRows.map Grid.ofRows
private theorem box17503_1_gram271_right_eq : splitChild? row17503Orientation.signs box17503_1_gram270_left 0 0 8 10 (-143241407212878) true = box17503_1_gram271_right := by decide +kernel

private def box17503_1_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram271_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28584a582a5a285))).map Grid.toRows)
private def box17503_1_gram272_run0 : Option (Grid 11) := box17503_1_gram272_run0Rows.map Grid.ofRows
private theorem box17503_1_gram272_run0_eq : (box17503_1_gram271_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28584a582a5a285)) = box17503_1_gram272_run0 := by decide +kernel

private theorem box17503_1_gram272_run : box17503_1_gram271_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28584a582a5a285) = box17503_1_gram272_run0 :=
  box17503_1_gram272_run0_eq

private def box17503_1_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram272_run0 0 0 1 8 (44730220579950) false).map Grid.toRows)
private def box17503_1_gram272_left : Option (Grid 11) := box17503_1_gram272_leftRows.map Grid.ofRows
private theorem box17503_1_gram272_left_eq : splitChild? row17503Orientation.signs box17503_1_gram272_run0 0 0 1 8 (44730220579950) false = box17503_1_gram272_left := by decide +kernel

private def box17503_1_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram272_run0 0 0 1 8 (44730220579950) true).map Grid.toRows)
private def box17503_1_gram272_right : Option (Grid 11) := box17503_1_gram272_rightRows.map Grid.ofRows
private theorem box17503_1_gram272_right_eq : splitChild? row17503Orientation.signs box17503_1_gram272_run0 0 0 1 8 (44730220579950) true = box17503_1_gram272_right := by decide +kernel

private def box17503_1_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram272_left.bind (run row17503Orientation.signs 8 0x40818431431040818431431040818431431040818431431040818431431040818431431040818431431040316120431043814081867187312180))).map Grid.toRows)
private def box17503_1_gram273_run0 : Option (Grid 11) := box17503_1_gram273_run0Rows.map Grid.ofRows
private theorem box17503_1_gram273_run0_eq : (box17503_1_gram272_left.bind (run row17503Orientation.signs 8 0x40818431431040818431431040818431431040818431431040818431431040818431431040818431431040316120431043814081867187312180)) = box17503_1_gram273_run0 := by decide +kernel

private def box17503_1_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram273_run0.bind (run row17503Orientation.signs 8 0x408184314310408184314310408184314310408184314310408184314310408184314310408184314310))).map Grid.toRows)
private def box17503_1_gram273_run8 : Option (Grid 11) := box17503_1_gram273_run8Rows.map Grid.ofRows
private theorem box17503_1_gram273_run8_eq : (box17503_1_gram273_run0.bind (run row17503Orientation.signs 8 0x408184314310408184314310408184314310408184314310408184314310408184314310408184314310)) = box17503_1_gram273_run8 := by decide +kernel

private def box17503_1_gram273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram273_run8.bind (run row17503Orientation.signs 8 0x4081843143104081843143104081843143104081843143104081))).map Grid.toRows)
private def box17503_1_gram273_run16 : Option (Grid 11) := box17503_1_gram273_run16Rows.map Grid.ofRows
private theorem box17503_1_gram273_run16_eq : (box17503_1_gram273_run8.bind (run row17503Orientation.signs 8 0x4081843143104081843143104081843143104081843143104081)) = box17503_1_gram273_run16 := by decide +kernel

private def box17503_1_gram273_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram273_run16.bind (run row17503Orientation.signs 5 0x40818431431040818431))).map Grid.toRows)
private def box17503_1_gram273_run24 : Option (Grid 11) := box17503_1_gram273_run24Rows.map Grid.ofRows
private theorem box17503_1_gram273_run24_eq : (box17503_1_gram273_run16.bind (run row17503Orientation.signs 5 0x40818431431040818431)) = box17503_1_gram273_run24 := by decide +kernel

private theorem box17503_1_gram273_run : box17503_1_gram272_left.bind (run row17503Orientation.signs 29 0x40818431431040818431431040818431431040818431431040818431431040818431431040818431431040316120431043814081867187312180) = box17503_1_gram273_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x40818431431040818431431040818431431040818431431040818431431040818431431040818431431040316120431043814081867187312180 box17503_1_gram273_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x408184314310408184314310408184314310408184314310408184314310408184314310408184314310 box17503_1_gram273_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x4081843143104081843143104081843143104081843143104081 box17503_1_gram273_run16_eq (box17503_1_gram273_run24_eq)))

private def box17503_1_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram273_run24 0 0 1 10 (117323378788146) false).map Grid.toRows)
private def box17503_1_gram273_left : Option (Grid 11) := box17503_1_gram273_leftRows.map Grid.ofRows
private theorem box17503_1_gram273_left_eq : splitChild? row17503Orientation.signs box17503_1_gram273_run24 0 0 1 10 (117323378788146) false = box17503_1_gram273_left := by decide +kernel

private def box17503_1_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram273_run24 0 0 1 10 (117323378788146) true).map Grid.toRows)
private def box17503_1_gram273_right : Option (Grid 11) := box17503_1_gram273_rightRows.map Grid.ofRows
private theorem box17503_1_gram273_right_eq : splitChild? row17503Orientation.signs box17503_1_gram273_run24 0 0 1 10 (117323378788146) true = box17503_1_gram273_right := by decide +kernel

private def box17503_1_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram273_left.bind (run row17503Orientation.signs 8 0x806480738692648260826072706287a192a182a172a18671a8212180a9406420612021a8429682a5a2859182906282a1a240642092a46084408184a0a98042804281a081a04190414210408184a1))).map Grid.toRows)
private def box17503_1_gram274_run0 : Option (Grid 11) := box17503_1_gram274_run0Rows.map Grid.ofRows
private theorem box17503_1_gram274_run0_eq : (box17503_1_gram273_left.bind (run row17503Orientation.signs 8 0x806480738692648260826072706287a192a182a172a18671a8212180a9406420612021a8429682a5a2859182906282a1a240642092a46084408184a0a98042804281a081a04190414210408184a1)) = box17503_1_gram274_run0 := by decide +kernel

private def box17503_1_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram274_run0.bind (run row17503Orientation.signs 8 0x806480738692648260826072706287a192a182a172a18671a8212180a9406420612021a8429682a5a2859182906282a1a240642092a46084408184a0a980))).map Grid.toRows)
private def box17503_1_gram274_run8 : Option (Grid 11) := box17503_1_gram274_run8Rows.map Grid.ofRows
private theorem box17503_1_gram274_run8_eq : (box17503_1_gram274_run0.bind (run row17503Orientation.signs 8 0x806480738692648260826072706287a192a182a172a18671a8212180a9406420612021a8429682a5a2859182906282a1a240642092a46084408184a0a980)) = box17503_1_gram274_run8 := by decide +kernel

private def box17503_1_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram274_run8.bind (run row17503Orientation.signs 8 0x806480738692648260826072706287a192a182a172a18671a8212180a9406420612021a8429682a5a28591829062))).map Grid.toRows)
private def box17503_1_gram274_run16 : Option (Grid 11) := box17503_1_gram274_run16Rows.map Grid.ofRows
private theorem box17503_1_gram274_run16_eq : (box17503_1_gram274_run8.bind (run row17503Orientation.signs 8 0x806480738692648260826072706287a192a182a172a18671a8212180a9406420612021a8429682a5a28591829062)) = box17503_1_gram274_run16 := by decide +kernel

private def box17503_1_gram274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram274_run16.bind (run row17503Orientation.signs 8 0x806480738692648260826072706287a192a182a172a18671a8212180a940))).map Grid.toRows)
private def box17503_1_gram274_run24 : Option (Grid 11) := box17503_1_gram274_run24Rows.map Grid.ofRows
private theorem box17503_1_gram274_run24_eq : (box17503_1_gram274_run16.bind (run row17503Orientation.signs 8 0x806480738692648260826072706287a192a182a172a18671a8212180a940)) = box17503_1_gram274_run24 := by decide +kernel

private def box17503_1_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram274_run24.bind (run row17503Orientation.signs 7 0x8064807386926482608260727062))).map Grid.toRows)
private def box17503_1_gram274_run32 : Option (Grid 11) := box17503_1_gram274_run32Rows.map Grid.ofRows
private theorem box17503_1_gram274_run32_eq : (box17503_1_gram274_run24.bind (run row17503Orientation.signs 7 0x8064807386926482608260727062)) = box17503_1_gram274_run32 := by decide +kernel

private theorem box17503_1_gram274_run : box17503_1_gram273_left.bind (run row17503Orientation.signs 39 0x806480738692648260826072706287a192a182a172a18671a8212180a9406420612021a8429682a5a2859182906282a1a240642092a46084408184a0a98042804281a081a04190414210408184a1) = box17503_1_gram274_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x806480738692648260826072706287a192a182a172a18671a8212180a9406420612021a8429682a5a2859182906282a1a240642092a46084408184a0a98042804281a081a04190414210408184a1 box17503_1_gram274_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x806480738692648260826072706287a192a182a172a18671a8212180a9406420612021a8429682a5a2859182906282a1a240642092a46084408184a0a980 box17503_1_gram274_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x806480738692648260826072706287a192a182a172a18671a8212180a9406420612021a8429682a5a28591829062 box17503_1_gram274_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x806480738692648260826072706287a192a182a172a18671a8212180a940 box17503_1_gram274_run24_eq (box17503_1_gram274_run32_eq))))

def box17503_1_gram274 : Tree 11 := .close 39 0x806480738692648260826072706287a192a182a172a18671a8212180a9406420612021a8429682a5a2859182906282a1a240642092a46084408184a0a98042804281a081a04190414210408184a1
private theorem box17503_1_gram274_checked : box17503_1_gram274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram273_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram274_run (by decide +kernel)

private def box17503_1_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram273_right.bind (run row17503Orientation.signs 8 0xa0414081867161a484a142a1a3714210))).map Grid.toRows)
private def box17503_1_gram275_run0 : Option (Grid 11) := box17503_1_gram275_run0Rows.map Grid.ofRows
private theorem box17503_1_gram275_run0_eq : (box17503_1_gram273_right.bind (run row17503Orientation.signs 8 0xa0414081867161a484a142a1a3714210)) = box17503_1_gram275_run0 := by decide +kernel

private theorem box17503_1_gram275_run : box17503_1_gram273_right.bind (run row17503Orientation.signs 8 0xa0414081867161a484a142a1a3714210) = box17503_1_gram275_run0 :=
  box17503_1_gram275_run0_eq

private def box17503_1_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram275_run0 0 0 8 10 (-169159435637610) false).map Grid.toRows)
private def box17503_1_gram275_left : Option (Grid 11) := box17503_1_gram275_leftRows.map Grid.ofRows
private theorem box17503_1_gram275_left_eq : splitChild? row17503Orientation.signs box17503_1_gram275_run0 0 0 8 10 (-169159435637610) false = box17503_1_gram275_left := by decide +kernel

private def box17503_1_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram275_run0 0 0 8 10 (-169159435637610) true).map Grid.toRows)
private def box17503_1_gram275_right : Option (Grid 11) := box17503_1_gram275_rightRows.map Grid.ofRows
private theorem box17503_1_gram275_right_eq : splitChild? row17503Orientation.signs box17503_1_gram275_run0 0 0 8 10 (-169159435637610) true = box17503_1_gram275_right := by decide +kernel

private def box17503_1_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram275_left.bind (run row17503Orientation.signs 8 0x86424280824084206420429692a4408184a0a980648064204081a041904184a04280608484a1408184a0))).map Grid.toRows)
private def box17503_1_gram276_run0 : Option (Grid 11) := box17503_1_gram276_run0Rows.map Grid.ofRows
private theorem box17503_1_gram276_run0_eq : (box17503_1_gram275_left.bind (run row17503Orientation.signs 8 0x86424280824084206420429692a4408184a0a980648064204081a041904184a04280608484a1408184a0)) = box17503_1_gram276_run0 := by decide +kernel

private def box17503_1_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram276_run0.bind (run row17503Orientation.signs 8 0x86424280824084206420429692a4408184a0a980648064204081))).map Grid.toRows)
private def box17503_1_gram276_run8 : Option (Grid 11) := box17503_1_gram276_run8Rows.map Grid.ofRows
private theorem box17503_1_gram276_run8_eq : (box17503_1_gram276_run0.bind (run row17503Orientation.signs 8 0x86424280824084206420429692a4408184a0a980648064204081)) = box17503_1_gram276_run8 := by decide +kernel

private def box17503_1_gram276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram276_run8.bind (run row17503Orientation.signs 5 0x86424280824084206420))).map Grid.toRows)
private def box17503_1_gram276_run16 : Option (Grid 11) := box17503_1_gram276_run16Rows.map Grid.ofRows
private theorem box17503_1_gram276_run16_eq : (box17503_1_gram276_run8.bind (run row17503Orientation.signs 5 0x86424280824084206420)) = box17503_1_gram276_run16 := by decide +kernel

private theorem box17503_1_gram276_run : box17503_1_gram275_left.bind (run row17503Orientation.signs 21 0x86424280824084206420429692a4408184a0a980648064204081a041904184a04280608484a1408184a0) = box17503_1_gram276_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x86424280824084206420429692a4408184a0a980648064204081a041904184a04280608484a1408184a0 box17503_1_gram276_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x86424280824084206420429692a4408184a0a980648064204081 box17503_1_gram276_run8_eq (box17503_1_gram276_run16_eq))

def box17503_1_gram276 : Tree 11 := .close 21 0x86424280824084206420429692a4408184a0a980648064204081a041904184a04280608484a1408184a0
private theorem box17503_1_gram276_checked : box17503_1_gram276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram275_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram276_run (by decide +kernel)

private def box17503_1_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram275_right.bind (run row17503Orientation.signs 5 0x321021a551a8518353a8))).map Grid.toRows)
private def box17503_1_gram277_run0 : Option (Grid 11) := box17503_1_gram277_run0Rows.map Grid.ofRows
private theorem box17503_1_gram277_run0_eq : (box17503_1_gram275_right.bind (run row17503Orientation.signs 5 0x321021a551a8518353a8)) = box17503_1_gram277_run0 := by decide +kernel

private theorem box17503_1_gram277_run : box17503_1_gram275_right.bind (run row17503Orientation.signs 5 0x321021a551a8518353a8) = box17503_1_gram277_run0 :=
  box17503_1_gram277_run0_eq

private def box17503_1_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram277_run0 0 0 1 8 (19672346666218) false).map Grid.toRows)
private def box17503_1_gram277_left : Option (Grid 11) := box17503_1_gram277_leftRows.map Grid.ofRows
private theorem box17503_1_gram277_left_eq : splitChild? row17503Orientation.signs box17503_1_gram277_run0 0 0 1 8 (19672346666218) false = box17503_1_gram277_left := by decide +kernel

private def box17503_1_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram277_run0 0 0 1 8 (19672346666218) true).map Grid.toRows)
private def box17503_1_gram277_right : Option (Grid 11) := box17503_1_gram277_rightRows.map Grid.ofRows
private theorem box17503_1_gram277_right_eq : splitChild? row17503Orientation.signs box17503_1_gram277_run0 0 0 1 8 (19672346666218) true = box17503_1_gram277_right := by decide +kernel

private def box17503_1_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram277_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_1_gram278_run0 : Option (Grid 11) := box17503_1_gram278_run0Rows.map Grid.ofRows
private theorem box17503_1_gram278_run0_eq : (box17503_1_gram277_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_1_gram278_run0 := by decide +kernel

private theorem box17503_1_gram278_run : box17503_1_gram277_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_1_gram278_run0 :=
  box17503_1_gram278_run0_eq

def box17503_1_gram278 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_1_gram278_checked : box17503_1_gram278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram277_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram278_run (by decide +kernel)

private def box17503_1_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram277_right.bind (run row17503Orientation.signs 8 0x5280821021a882a5a28550a2508282a1a0818231803150212180))).map Grid.toRows)
private def box17503_1_gram279_run0 : Option (Grid 11) := box17503_1_gram279_run0Rows.map Grid.ofRows
private theorem box17503_1_gram279_run0_eq : (box17503_1_gram277_right.bind (run row17503Orientation.signs 8 0x5280821021a882a5a28550a2508282a1a0818231803150212180)) = box17503_1_gram279_run0 := by decide +kernel

private def box17503_1_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram279_run0.bind (run row17503Orientation.signs 5 0x5280821021a882a5a285))).map Grid.toRows)
private def box17503_1_gram279_run8 : Option (Grid 11) := box17503_1_gram279_run8Rows.map Grid.ofRows
private theorem box17503_1_gram279_run8_eq : (box17503_1_gram279_run0.bind (run row17503Orientation.signs 5 0x5280821021a882a5a285)) = box17503_1_gram279_run8 := by decide +kernel

private theorem box17503_1_gram279_run : box17503_1_gram277_right.bind (run row17503Orientation.signs 13 0x5280821021a882a5a28550a2508282a1a0818231803150212180) = box17503_1_gram279_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x5280821021a882a5a28550a2508282a1a0818231803150212180 box17503_1_gram279_run0_eq (box17503_1_gram279_run8_eq)

def box17503_1_gram279 : Tree 11 := .close 13 0x5280821021a882a5a28550a2508282a1a0818231803150212180
private theorem box17503_1_gram279_checked : box17503_1_gram279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram277_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram279_run (by decide +kernel)

def box17503_1_gram277 : Tree 11 := .split 5 0x321021a551a8518353a8 1 8 (19672346666218) box17503_1_gram278 box17503_1_gram279
private theorem box17503_1_gram277_checked : box17503_1_gram277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram275_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram277_run box17503_1_gram277_left_eq box17503_1_gram277_right_eq box17503_1_gram278_checked box17503_1_gram279_checked

def box17503_1_gram275 : Tree 11 := .split 8 0xa0414081867161a484a142a1a3714210 8 10 (-169159435637610) box17503_1_gram276 box17503_1_gram277
private theorem box17503_1_gram275_checked : box17503_1_gram275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram273_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram275_run box17503_1_gram275_left_eq box17503_1_gram275_right_eq box17503_1_gram276_checked box17503_1_gram277_checked

def box17503_1_gram273 : Tree 11 := .split 29 0x40818431431040818431431040818431431040818431431040818431431040818431431040818431431040316120431043814081867187312180 1 10 (117323378788146) box17503_1_gram274 box17503_1_gram275
private theorem box17503_1_gram273_checked : box17503_1_gram273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram272_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram273_run box17503_1_gram273_left_eq box17503_1_gram273_right_eq box17503_1_gram274_checked box17503_1_gram275_checked

private def box17503_1_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram272_right.bind (run row17503Orientation.signs 5 0x21803210408180312180))).map Grid.toRows)
private def box17503_1_gram280_run0 : Option (Grid 11) := box17503_1_gram280_run0Rows.map Grid.ofRows
private theorem box17503_1_gram280_run0_eq : (box17503_1_gram272_right.bind (run row17503Orientation.signs 5 0x21803210408180312180)) = box17503_1_gram280_run0 := by decide +kernel

private theorem box17503_1_gram280_run : box17503_1_gram272_right.bind (run row17503Orientation.signs 5 0x21803210408180312180) = box17503_1_gram280_run0 :=
  box17503_1_gram280_run0_eq

private def box17503_1_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram280_run0 0 0 1 10 (117323378788146) false).map Grid.toRows)
private def box17503_1_gram280_left : Option (Grid 11) := box17503_1_gram280_leftRows.map Grid.ofRows
private theorem box17503_1_gram280_left_eq : splitChild? row17503Orientation.signs box17503_1_gram280_run0 0 0 1 10 (117323378788146) false = box17503_1_gram280_left := by decide +kernel

private def box17503_1_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram280_run0 0 0 1 10 (117323378788146) true).map Grid.toRows)
private def box17503_1_gram280_right : Option (Grid 11) := box17503_1_gram280_rightRows.map Grid.ofRows
private theorem box17503_1_gram280_right_eq : splitChild? row17503Orientation.signs box17503_1_gram280_run0 0 0 1 10 (117323378788146) true = box17503_1_gram280_right := by decide +kernel

private def box17503_1_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram280_left.bind (run row17503Orientation.signs 5 0x42a1a0414210408184a1))).map Grid.toRows)
private def box17503_1_gram281_run0 : Option (Grid 11) := box17503_1_gram281_run0Rows.map Grid.ofRows
private theorem box17503_1_gram281_run0_eq : (box17503_1_gram280_left.bind (run row17503Orientation.signs 5 0x42a1a0414210408184a1)) = box17503_1_gram281_run0 := by decide +kernel

private theorem box17503_1_gram281_run : box17503_1_gram280_left.bind (run row17503Orientation.signs 5 0x42a1a0414210408184a1) = box17503_1_gram281_run0 :=
  box17503_1_gram281_run0_eq

private def box17503_1_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram281_run0 0 0 8 10 (-169159435637610) false).map Grid.toRows)
private def box17503_1_gram281_left : Option (Grid 11) := box17503_1_gram281_leftRows.map Grid.ofRows
private theorem box17503_1_gram281_left_eq : splitChild? row17503Orientation.signs box17503_1_gram281_run0 0 0 8 10 (-169159435637610) false = box17503_1_gram281_left := by decide +kernel

private def box17503_1_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram281_run0 0 0 8 10 (-169159435637610) true).map Grid.toRows)
private def box17503_1_gram281_right : Option (Grid 11) := box17503_1_gram281_rightRows.map Grid.ofRows
private theorem box17503_1_gram281_right_eq : splitChild? row17503Orientation.signs box17503_1_gram281_run0 0 0 8 10 (-169159435637610) true = box17503_1_gram281_right := by decide +kernel

private def box17503_1_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram281_left.bind (run row17503Orientation.signs 3 0x9041428084a0))).map Grid.toRows)
private def box17503_1_gram282_run0 : Option (Grid 11) := box17503_1_gram282_run0Rows.map Grid.ofRows
private theorem box17503_1_gram282_run0_eq : (box17503_1_gram281_left.bind (run row17503Orientation.signs 3 0x9041428084a0)) = box17503_1_gram282_run0 := by decide +kernel

private theorem box17503_1_gram282_run : box17503_1_gram281_left.bind (run row17503Orientation.signs 3 0x9041428084a0) = box17503_1_gram282_run0 :=
  box17503_1_gram282_run0_eq

private def box17503_1_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram282_run0 0 0 1 8 (69788094493682) false).map Grid.toRows)
private def box17503_1_gram282_left : Option (Grid 11) := box17503_1_gram282_leftRows.map Grid.ofRows
private theorem box17503_1_gram282_left_eq : splitChild? row17503Orientation.signs box17503_1_gram282_run0 0 0 1 8 (69788094493682) false = box17503_1_gram282_left := by decide +kernel

private def box17503_1_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram282_run0 0 0 1 8 (69788094493682) true).map Grid.toRows)
private def box17503_1_gram282_right : Option (Grid 11) := box17503_1_gram282_rightRows.map Grid.ofRows
private theorem box17503_1_gram282_right_eq : splitChild? row17503Orientation.signs box17503_1_gram282_run0 0 0 1 8 (69788094493682) true = box17503_1_gram282_right := by decide +kernel

private def box17503_1_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram282_left.bind (run row17503Orientation.signs 8 0x4296927692a497a172818731a9804280642071a4918484a174a17481a08140818031))).map Grid.toRows)
private def box17503_1_gram283_run0 : Option (Grid 11) := box17503_1_gram283_run0Rows.map Grid.ofRows
private theorem box17503_1_gram283_run0_eq : (box17503_1_gram282_left.bind (run row17503Orientation.signs 8 0x4296927692a497a172818731a9804280642071a4918484a174a17481a08140818031)) = box17503_1_gram283_run0 := by decide +kernel

private def box17503_1_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram283_run0.bind (run row17503Orientation.signs 8 0x4296927692a497a172818731a98042806420))).map Grid.toRows)
private def box17503_1_gram283_run8 : Option (Grid 11) := box17503_1_gram283_run8Rows.map Grid.ofRows
private theorem box17503_1_gram283_run8_eq : (box17503_1_gram283_run0.bind (run row17503Orientation.signs 8 0x4296927692a497a172818731a98042806420)) = box17503_1_gram283_run8 := by decide +kernel

private def box17503_1_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram283_run8.bind (run row17503Orientation.signs 1 0x4296))).map Grid.toRows)
private def box17503_1_gram283_run16 : Option (Grid 11) := box17503_1_gram283_run16Rows.map Grid.ofRows
private theorem box17503_1_gram283_run16_eq : (box17503_1_gram283_run8.bind (run row17503Orientation.signs 1 0x4296)) = box17503_1_gram283_run16 := by decide +kernel

private theorem box17503_1_gram283_run : box17503_1_gram282_left.bind (run row17503Orientation.signs 17 0x4296927692a497a172818731a9804280642071a4918484a174a17481a08140818031) = box17503_1_gram283_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x4296927692a497a172818731a9804280642071a4918484a174a17481a08140818031 box17503_1_gram283_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x4296927692a497a172818731a98042806420 box17503_1_gram283_run8_eq (box17503_1_gram283_run16_eq))

def box17503_1_gram283 : Tree 11 := .close 17 0x4296927692a497a172818731a9804280642071a4918484a174a17481a08140818031
private theorem box17503_1_gram283_checked : box17503_1_gram283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram282_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram283_run (by decide +kernel)

private def box17503_1_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram282_right.bind (run row17503Orientation.signs 8 0x4296927697a192a172a1a98042802180642082a5a28571a4918474a17481a081408182318031))).map Grid.toRows)
private def box17503_1_gram284_run0 : Option (Grid 11) := box17503_1_gram284_run0Rows.map Grid.ofRows
private theorem box17503_1_gram284_run0_eq : (box17503_1_gram282_right.bind (run row17503Orientation.signs 8 0x4296927697a192a172a1a98042802180642082a5a28571a4918474a17481a081408182318031)) = box17503_1_gram284_run0 := by decide +kernel

private def box17503_1_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram284_run0.bind (run row17503Orientation.signs 8 0x4296927697a192a172a1a98042802180642082a5a285))).map Grid.toRows)
private def box17503_1_gram284_run8 : Option (Grid 11) := box17503_1_gram284_run8Rows.map Grid.ofRows
private theorem box17503_1_gram284_run8_eq : (box17503_1_gram284_run0.bind (run row17503Orientation.signs 8 0x4296927697a192a172a1a98042802180642082a5a285)) = box17503_1_gram284_run8 := by decide +kernel

private def box17503_1_gram284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram284_run8.bind (run row17503Orientation.signs 3 0x4296927697a1))).map Grid.toRows)
private def box17503_1_gram284_run16 : Option (Grid 11) := box17503_1_gram284_run16Rows.map Grid.ofRows
private theorem box17503_1_gram284_run16_eq : (box17503_1_gram284_run8.bind (run row17503Orientation.signs 3 0x4296927697a1)) = box17503_1_gram284_run16 := by decide +kernel

private theorem box17503_1_gram284_run : box17503_1_gram282_right.bind (run row17503Orientation.signs 19 0x4296927697a192a172a1a98042802180642082a5a28571a4918474a17481a081408182318031) = box17503_1_gram284_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x4296927697a192a172a1a98042802180642082a5a28571a4918474a17481a081408182318031 box17503_1_gram284_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x4296927697a192a172a1a98042802180642082a5a285 box17503_1_gram284_run8_eq (box17503_1_gram284_run16_eq))

def box17503_1_gram284 : Tree 11 := .close 19 0x4296927697a192a172a1a98042802180642082a5a28571a4918474a17481a081408182318031
private theorem box17503_1_gram284_checked : box17503_1_gram284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram282_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram284_run (by decide +kernel)

def box17503_1_gram282 : Tree 11 := .split 3 0x9041428084a0 1 8 (69788094493682) box17503_1_gram283 box17503_1_gram284
private theorem box17503_1_gram282_checked : box17503_1_gram282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram281_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram282_run box17503_1_gram282_left_eq box17503_1_gram282_right_eq box17503_1_gram283_checked box17503_1_gram284_checked

private def box17503_1_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram281_right.bind (run row17503Orientation.signs 6 0x82a5a28550a882a5a285a081))).map Grid.toRows)
private def box17503_1_gram285_run0 : Option (Grid 11) := box17503_1_gram285_run0Rows.map Grid.ofRows
private theorem box17503_1_gram285_run0_eq : (box17503_1_gram281_right.bind (run row17503Orientation.signs 6 0x82a5a28550a882a5a285a081)) = box17503_1_gram285_run0 := by decide +kernel

private theorem box17503_1_gram285_run : box17503_1_gram281_right.bind (run row17503Orientation.signs 6 0x82a5a28550a882a5a285a081) = box17503_1_gram285_run0 :=
  box17503_1_gram285_run0_eq

private def box17503_1_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram285_run0 0 0 1 8 (69788094493682) false).map Grid.toRows)
private def box17503_1_gram285_left : Option (Grid 11) := box17503_1_gram285_leftRows.map Grid.ofRows
private theorem box17503_1_gram285_left_eq : splitChild? row17503Orientation.signs box17503_1_gram285_run0 0 0 1 8 (69788094493682) false = box17503_1_gram285_left := by decide +kernel

private def box17503_1_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram285_run0 0 0 1 8 (69788094493682) true).map Grid.toRows)
private def box17503_1_gram285_right : Option (Grid 11) := box17503_1_gram285_rightRows.map Grid.ofRows
private theorem box17503_1_gram285_right_eq : splitChild? row17503Orientation.signs box17503_1_gram285_run0 0 0 1 8 (69788094493682) true = box17503_1_gram285_right := by decide +kernel

private def box17503_1_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram285_left.bind (run row17503Orientation.signs 7 0x208550a2508282a1a08180312180))).map Grid.toRows)
private def box17503_1_gram286_run0 : Option (Grid 11) := box17503_1_gram286_run0Rows.map Grid.ofRows
private theorem box17503_1_gram286_run0_eq : (box17503_1_gram285_left.bind (run row17503Orientation.signs 7 0x208550a2508282a1a08180312180)) = box17503_1_gram286_run0 := by decide +kernel

private theorem box17503_1_gram286_run : box17503_1_gram285_left.bind (run row17503Orientation.signs 7 0x208550a2508282a1a08180312180) = box17503_1_gram286_run0 :=
  box17503_1_gram286_run0_eq

def box17503_1_gram286 : Tree 11 := .close 7 0x208550a2508282a1a08180312180
private theorem box17503_1_gram286_checked : box17503_1_gram286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram285_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram286_run (by decide +kernel)

private def box17503_1_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram285_right.bind (run row17503Orientation.signs 8 0x806486926082607272a19281924182a0a2804280218082a5a28570a47481a0818231803184a0))).map Grid.toRows)
private def box17503_1_gram287_run0 : Option (Grid 11) := box17503_1_gram287_run0Rows.map Grid.ofRows
private theorem box17503_1_gram287_run0_eq : (box17503_1_gram285_right.bind (run row17503Orientation.signs 8 0x806486926082607272a19281924182a0a2804280218082a5a28570a47481a0818231803184a0)) = box17503_1_gram287_run0 := by decide +kernel

private def box17503_1_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram287_run0.bind (run row17503Orientation.signs 8 0x806486926082607272a19281924182a0a28042802180))).map Grid.toRows)
private def box17503_1_gram287_run8 : Option (Grid 11) := box17503_1_gram287_run8Rows.map Grid.ofRows
private theorem box17503_1_gram287_run8_eq : (box17503_1_gram287_run0.bind (run row17503Orientation.signs 8 0x806486926082607272a19281924182a0a28042802180)) = box17503_1_gram287_run8 := by decide +kernel

private def box17503_1_gram287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram287_run8.bind (run row17503Orientation.signs 3 0x806486926082))).map Grid.toRows)
private def box17503_1_gram287_run16 : Option (Grid 11) := box17503_1_gram287_run16Rows.map Grid.ofRows
private theorem box17503_1_gram287_run16_eq : (box17503_1_gram287_run8.bind (run row17503Orientation.signs 3 0x806486926082)) = box17503_1_gram287_run16 := by decide +kernel

private theorem box17503_1_gram287_run : box17503_1_gram285_right.bind (run row17503Orientation.signs 19 0x806486926082607272a19281924182a0a2804280218082a5a28570a47481a0818231803184a0) = box17503_1_gram287_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x806486926082607272a19281924182a0a2804280218082a5a28570a47481a0818231803184a0 box17503_1_gram287_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x806486926082607272a19281924182a0a28042802180 box17503_1_gram287_run8_eq (box17503_1_gram287_run16_eq))

def box17503_1_gram287 : Tree 11 := .close 19 0x806486926082607272a19281924182a0a2804280218082a5a28570a47481a0818231803184a0
private theorem box17503_1_gram287_checked : box17503_1_gram287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram285_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram287_run (by decide +kernel)

def box17503_1_gram285 : Tree 11 := .split 6 0x82a5a28550a882a5a285a081 1 8 (69788094493682) box17503_1_gram286 box17503_1_gram287
private theorem box17503_1_gram285_checked : box17503_1_gram285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram281_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram285_run box17503_1_gram285_left_eq box17503_1_gram285_right_eq box17503_1_gram286_checked box17503_1_gram287_checked

def box17503_1_gram281 : Tree 11 := .split 5 0x42a1a0414210408184a1 8 10 (-169159435637610) box17503_1_gram282 box17503_1_gram285
private theorem box17503_1_gram281_checked : box17503_1_gram281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram280_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram281_run box17503_1_gram281_left_eq box17503_1_gram281_right_eq box17503_1_gram282_checked box17503_1_gram285_checked

private def box17503_1_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram280_right.bind (run row17503Orientation.signs 8 0x92a142a1a98042104081904191a484a1))).map Grid.toRows)
private def box17503_1_gram288_run0 : Option (Grid 11) := box17503_1_gram288_run0Rows.map Grid.ofRows
private theorem box17503_1_gram288_run0_eq : (box17503_1_gram280_right.bind (run row17503Orientation.signs 8 0x92a142a1a98042104081904191a484a1)) = box17503_1_gram288_run0 := by decide +kernel

private theorem box17503_1_gram288_run : box17503_1_gram280_right.bind (run row17503Orientation.signs 8 0x92a142a1a98042104081904191a484a1) = box17503_1_gram288_run0 :=
  box17503_1_gram288_run0_eq

private def box17503_1_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram288_run0 0 0 8 10 (-169159435637610) false).map Grid.toRows)
private def box17503_1_gram288_left : Option (Grid 11) := box17503_1_gram288_leftRows.map Grid.ofRows
private theorem box17503_1_gram288_left_eq : splitChild? row17503Orientation.signs box17503_1_gram288_run0 0 0 8 10 (-169159435637610) false = box17503_1_gram288_left := by decide +kernel

private def box17503_1_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram288_run0 0 0 8 10 (-169159435637610) true).map Grid.toRows)
private def box17503_1_gram288_right : Option (Grid 11) := box17503_1_gram288_rightRows.map Grid.ofRows
private theorem box17503_1_gram288_right_eq : splitChild? row17503Orientation.signs box17503_1_gram288_run0 0 0 8 10 (-169159435637610) true = box17503_1_gram288_right := by decide +kernel

private def box17503_1_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram288_left.bind (run row17503Orientation.signs 5 0xa0419041408191a884a1))).map Grid.toRows)
private def box17503_1_gram289_run0 : Option (Grid 11) := box17503_1_gram289_run0Rows.map Grid.ofRows
private theorem box17503_1_gram289_run0_eq : (box17503_1_gram288_left.bind (run row17503Orientation.signs 5 0xa0419041408191a884a1)) = box17503_1_gram289_run0 := by decide +kernel

private theorem box17503_1_gram289_run : box17503_1_gram288_left.bind (run row17503Orientation.signs 5 0xa0419041408191a884a1) = box17503_1_gram289_run0 :=
  box17503_1_gram289_run0_eq

private def box17503_1_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram289_run0 0 0 1 8 (69788094493682) false).map Grid.toRows)
private def box17503_1_gram289_left : Option (Grid 11) := box17503_1_gram289_leftRows.map Grid.ofRows
private theorem box17503_1_gram289_left_eq : splitChild? row17503Orientation.signs box17503_1_gram289_run0 0 0 1 8 (69788094493682) false = box17503_1_gram289_left := by decide +kernel

private def box17503_1_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram289_run0 0 0 1 8 (69788094493682) true).map Grid.toRows)
private def box17503_1_gram289_right : Option (Grid 11) := box17503_1_gram289_rightRows.map Grid.ofRows
private theorem box17503_1_gram289_right_eq : splitChild? row17503Orientation.signs box17503_1_gram289_run0 0 0 1 8 (69788094493682) true = box17503_1_gram289_right := by decide +kernel

private def box17503_1_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram289_left.bind (run row17503Orientation.signs 8 0x86428291928186718721428021808240842061207296429682a5a28592a4619491844081823184a0a980428021806420321084a14281a0819081408180312180))).map Grid.toRows)
private def box17503_1_gram290_run0 : Option (Grid 11) := box17503_1_gram290_run0Rows.map Grid.ofRows
private theorem box17503_1_gram290_run0_eq : (box17503_1_gram289_left.bind (run row17503Orientation.signs 8 0x86428291928186718721428021808240842061207296429682a5a28592a4619491844081823184a0a980428021806420321084a14281a0819081408180312180)) = box17503_1_gram290_run0 := by decide +kernel

private def box17503_1_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram290_run0.bind (run row17503Orientation.signs 8 0x86428291928186718721428021808240842061207296429682a5a28592a4619491844081823184a0a980428021806420))).map Grid.toRows)
private def box17503_1_gram290_run8 : Option (Grid 11) := box17503_1_gram290_run8Rows.map Grid.ofRows
private theorem box17503_1_gram290_run8_eq : (box17503_1_gram290_run0.bind (run row17503Orientation.signs 8 0x86428291928186718721428021808240842061207296429682a5a28592a4619491844081823184a0a980428021806420)) = box17503_1_gram290_run8 := by decide +kernel

private def box17503_1_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram290_run8.bind (run row17503Orientation.signs 8 0x86428291928186718721428021808240842061207296429682a5a28592a46194))).map Grid.toRows)
private def box17503_1_gram290_run16 : Option (Grid 11) := box17503_1_gram290_run16Rows.map Grid.ofRows
private theorem box17503_1_gram290_run16_eq : (box17503_1_gram290_run8.bind (run row17503Orientation.signs 8 0x86428291928186718721428021808240842061207296429682a5a28592a46194)) = box17503_1_gram290_run16 := by decide +kernel

private def box17503_1_gram290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram290_run16.bind (run row17503Orientation.signs 8 0x86428291928186718721428021808240))).map Grid.toRows)
private def box17503_1_gram290_run24 : Option (Grid 11) := box17503_1_gram290_run24Rows.map Grid.ofRows
private theorem box17503_1_gram290_run24_eq : (box17503_1_gram290_run16.bind (run row17503Orientation.signs 8 0x86428291928186718721428021808240)) = box17503_1_gram290_run24 := by decide +kernel

private theorem box17503_1_gram290_run : box17503_1_gram289_left.bind (run row17503Orientation.signs 32 0x86428291928186718721428021808240842061207296429682a5a28592a4619491844081823184a0a980428021806420321084a14281a0819081408180312180) = box17503_1_gram290_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x86428291928186718721428021808240842061207296429682a5a28592a4619491844081823184a0a980428021806420321084a14281a0819081408180312180 box17503_1_gram290_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x86428291928186718721428021808240842061207296429682a5a28592a4619491844081823184a0a980428021806420 box17503_1_gram290_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x86428291928186718721428021808240842061207296429682a5a28592a46194 box17503_1_gram290_run16_eq (box17503_1_gram290_run24_eq)))

def box17503_1_gram290 : Tree 11 := .close 32 0x86428291928186718721428021808240842061207296429682a5a28592a4619491844081823184a0a980428021806420321084a14281a0819081408180312180
private theorem box17503_1_gram290_checked : box17503_1_gram290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram289_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram290_run (by decide +kernel)

private def box17503_1_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram289_right.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292a18231a980218091a882a5a28584a190a1a981a081408182318031))).map Grid.toRows)
private def box17503_1_gram291_run0 : Option (Grid 11) := box17503_1_gram291_run0Rows.map Grid.ofRows
private theorem box17503_1_gram291_run0_eq : (box17503_1_gram289_right.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292a18231a980218091a882a5a28584a190a1a981a081408182318031)) = box17503_1_gram291_run0 := by decide +kernel

private def box17503_1_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram291_run0.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292a18231a980218091a882a5))).map Grid.toRows)
private def box17503_1_gram291_run8 : Option (Grid 11) := box17503_1_gram291_run8Rows.map Grid.ofRows
private theorem box17503_1_gram291_run8_eq : (box17503_1_gram291_run0.bind (run row17503Orientation.signs 8 0x862082a5a2856084869292a18231a980218091a882a5)) = box17503_1_gram291_run8 := by decide +kernel

private def box17503_1_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram291_run8.bind (run row17503Orientation.signs 3 0x862082a5a285))).map Grid.toRows)
private def box17503_1_gram291_run16 : Option (Grid 11) := box17503_1_gram291_run16Rows.map Grid.ofRows
private theorem box17503_1_gram291_run16_eq : (box17503_1_gram291_run8.bind (run row17503Orientation.signs 3 0x862082a5a285)) = box17503_1_gram291_run16 := by decide +kernel

private theorem box17503_1_gram291_run : box17503_1_gram289_right.bind (run row17503Orientation.signs 19 0x862082a5a2856084869292a18231a980218091a882a5a28584a190a1a981a081408182318031) = box17503_1_gram291_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x862082a5a2856084869292a18231a980218091a882a5a28584a190a1a981a081408182318031 box17503_1_gram291_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x862082a5a2856084869292a18231a980218091a882a5 box17503_1_gram291_run8_eq (box17503_1_gram291_run16_eq))

def box17503_1_gram291 : Tree 11 := .close 19 0x862082a5a2856084869292a18231a980218091a882a5a28584a190a1a981a081408182318031
private theorem box17503_1_gram291_checked : box17503_1_gram291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram289_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram291_run (by decide +kernel)

def box17503_1_gram289 : Tree 11 := .split 5 0xa0419041408191a884a1 1 8 (69788094493682) box17503_1_gram290 box17503_1_gram291
private theorem box17503_1_gram289_checked : box17503_1_gram289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram288_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram289_run box17503_1_gram289_left_eq box17503_1_gram289_right_eq box17503_1_gram290_checked box17503_1_gram291_checked

private def box17503_1_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram288_right.bind (run row17503Orientation.signs 2 0x321082a5))).map Grid.toRows)
private def box17503_1_gram292_run0 : Option (Grid 11) := box17503_1_gram292_run0Rows.map Grid.ofRows
private theorem box17503_1_gram292_run0_eq : (box17503_1_gram288_right.bind (run row17503Orientation.signs 2 0x321082a5)) = box17503_1_gram292_run0 := by decide +kernel

private theorem box17503_1_gram292_run : box17503_1_gram288_right.bind (run row17503Orientation.signs 2 0x321082a5) = box17503_1_gram292_run0 :=
  box17503_1_gram292_run0_eq

private def box17503_1_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram292_run0 0 0 1 8 (69788094493682) false).map Grid.toRows)
private def box17503_1_gram292_left : Option (Grid 11) := box17503_1_gram292_leftRows.map Grid.ofRows
private theorem box17503_1_gram292_left_eq : splitChild? row17503Orientation.signs box17503_1_gram292_run0 0 0 1 8 (69788094493682) false = box17503_1_gram292_left := by decide +kernel

private def box17503_1_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram292_run0 0 0 1 8 (69788094493682) true).map Grid.toRows)
private def box17503_1_gram292_right : Option (Grid 11) := box17503_1_gram292_rightRows.map Grid.ofRows
private theorem box17503_1_gram292_right_eq : splitChild? row17503Orientation.signs box17503_1_gram292_run0 0 0 1 8 (69788094493682) true = box17503_1_gram292_right := by decide +kernel

private def box17503_1_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram292_left.bind (run row17503Orientation.signs 8 0x908490a2a0829052a2819281408184a082a0a9809580218050a882a5a285a0819081a04190418231218040818031))).map Grid.toRows)
private def box17503_1_gram293_run0 : Option (Grid 11) := box17503_1_gram293_run0Rows.map Grid.ofRows
private theorem box17503_1_gram293_run0_eq : (box17503_1_gram292_left.bind (run row17503Orientation.signs 8 0x908490a2a0829052a2819281408184a082a0a9809580218050a882a5a285a0819081a04190418231218040818031)) = box17503_1_gram293_run0 := by decide +kernel

private def box17503_1_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram293_run0.bind (run row17503Orientation.signs 8 0x908490a2a0829052a2819281408184a082a0a9809580218050a882a5a285))).map Grid.toRows)
private def box17503_1_gram293_run8 : Option (Grid 11) := box17503_1_gram293_run8Rows.map Grid.ofRows
private theorem box17503_1_gram293_run8_eq : (box17503_1_gram293_run0.bind (run row17503Orientation.signs 8 0x908490a2a0829052a2819281408184a082a0a9809580218050a882a5a285)) = box17503_1_gram293_run8 := by decide +kernel

private def box17503_1_gram293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram293_run8.bind (run row17503Orientation.signs 7 0x908490a2a0829052a28192814081))).map Grid.toRows)
private def box17503_1_gram293_run16 : Option (Grid 11) := box17503_1_gram293_run16Rows.map Grid.ofRows
private theorem box17503_1_gram293_run16_eq : (box17503_1_gram293_run8.bind (run row17503Orientation.signs 7 0x908490a2a0829052a28192814081)) = box17503_1_gram293_run16 := by decide +kernel

private theorem box17503_1_gram293_run : box17503_1_gram292_left.bind (run row17503Orientation.signs 23 0x908490a2a0829052a2819281408184a082a0a9809580218050a882a5a285a0819081a04190418231218040818031) = box17503_1_gram293_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x908490a2a0829052a2819281408184a082a0a9809580218050a882a5a285a0819081a04190418231218040818031 box17503_1_gram293_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x908490a2a0829052a2819281408184a082a0a9809580218050a882a5a285 box17503_1_gram293_run8_eq (box17503_1_gram293_run16_eq))

def box17503_1_gram293 : Tree 11 := .close 23 0x908490a2a0829052a2819281408184a082a0a9809580218050a882a5a285a0819081a04190418231218040818031
private theorem box17503_1_gram293_checked : box17503_1_gram293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram292_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram293_run (by decide +kernel)

private def box17503_1_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram292_right.bind (run row17503Orientation.signs 8 0x321021766194718391a272a13281a9418721218064206120729682a5a28591a29172976282a172a19281408142802180729682a5a28584a1a9819281408182318031))).map Grid.toRows)
private def box17503_1_gram294_run0 : Option (Grid 11) := box17503_1_gram294_run0Rows.map Grid.ofRows
private theorem box17503_1_gram294_run0_eq : (box17503_1_gram292_right.bind (run row17503Orientation.signs 8 0x321021766194718391a272a13281a9418721218064206120729682a5a28591a29172976282a172a19281408142802180729682a5a28584a1a9819281408182318031)) = box17503_1_gram294_run0 := by decide +kernel

private def box17503_1_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram294_run0.bind (run row17503Orientation.signs 8 0x321021766194718391a272a13281a9418721218064206120729682a5a28591a29172976282a172a192814081428021807296))).map Grid.toRows)
private def box17503_1_gram294_run8 : Option (Grid 11) := box17503_1_gram294_run8Rows.map Grid.ofRows
private theorem box17503_1_gram294_run8_eq : (box17503_1_gram294_run0.bind (run row17503Orientation.signs 8 0x321021766194718391a272a13281a9418721218064206120729682a5a28591a29172976282a172a192814081428021807296)) = box17503_1_gram294_run8 := by decide +kernel

private def box17503_1_gram294_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram294_run8.bind (run row17503Orientation.signs 8 0x321021766194718391a272a13281a9418721218064206120729682a5a28591a29172))).map Grid.toRows)
private def box17503_1_gram294_run16 : Option (Grid 11) := box17503_1_gram294_run16Rows.map Grid.ofRows
private theorem box17503_1_gram294_run16_eq : (box17503_1_gram294_run8.bind (run row17503Orientation.signs 8 0x321021766194718391a272a13281a9418721218064206120729682a5a28591a29172)) = box17503_1_gram294_run16 := by decide +kernel

private def box17503_1_gram294_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram294_run16.bind (run row17503Orientation.signs 8 0x321021766194718391a272a13281a9418721))).map Grid.toRows)
private def box17503_1_gram294_run24 : Option (Grid 11) := box17503_1_gram294_run24Rows.map Grid.ofRows
private theorem box17503_1_gram294_run24_eq : (box17503_1_gram294_run16.bind (run row17503Orientation.signs 8 0x321021766194718391a272a13281a9418721)) = box17503_1_gram294_run24 := by decide +kernel

private def box17503_1_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram294_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_1_gram294_run32 : Option (Grid 11) := box17503_1_gram294_run32Rows.map Grid.ofRows
private theorem box17503_1_gram294_run32_eq : (box17503_1_gram294_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_1_gram294_run32 := by decide +kernel

private theorem box17503_1_gram294_run : box17503_1_gram292_right.bind (run row17503Orientation.signs 33 0x321021766194718391a272a13281a9418721218064206120729682a5a28591a29172976282a172a19281408142802180729682a5a28584a1a9819281408182318031) = box17503_1_gram294_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321021766194718391a272a13281a9418721218064206120729682a5a28591a29172976282a172a19281408142802180729682a5a28584a1a9819281408182318031 box17503_1_gram294_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321021766194718391a272a13281a9418721218064206120729682a5a28591a29172976282a172a192814081428021807296 box17503_1_gram294_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321021766194718391a272a13281a9418721218064206120729682a5a28591a29172 box17503_1_gram294_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321021766194718391a272a13281a9418721 box17503_1_gram294_run24_eq (box17503_1_gram294_run32_eq))))

def box17503_1_gram294 : Tree 11 := .close 33 0x321021766194718391a272a13281a9418721218064206120729682a5a28591a29172976282a172a19281408142802180729682a5a28584a1a9819281408182318031
private theorem box17503_1_gram294_checked : box17503_1_gram294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram292_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram294_run (by decide +kernel)

def box17503_1_gram292 : Tree 11 := .split 2 0x321082a5 1 8 (69788094493682) box17503_1_gram293 box17503_1_gram294
private theorem box17503_1_gram292_checked : box17503_1_gram292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram288_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram292_run box17503_1_gram292_left_eq box17503_1_gram292_right_eq box17503_1_gram293_checked box17503_1_gram294_checked

def box17503_1_gram288 : Tree 11 := .split 8 0x92a142a1a98042104081904191a484a1 8 10 (-169159435637610) box17503_1_gram289 box17503_1_gram292
private theorem box17503_1_gram288_checked : box17503_1_gram288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram280_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram288_run box17503_1_gram288_left_eq box17503_1_gram288_right_eq box17503_1_gram289_checked box17503_1_gram292_checked

def box17503_1_gram280 : Tree 11 := .split 5 0x21803210408180312180 1 10 (117323378788146) box17503_1_gram281 box17503_1_gram288
private theorem box17503_1_gram280_checked : box17503_1_gram280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram272_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram280_run box17503_1_gram280_left_eq box17503_1_gram280_right_eq box17503_1_gram281_checked box17503_1_gram288_checked

def box17503_1_gram272 : Tree 11 := .split 7 0x82a5a28582a5a28584a582a5a285 1 8 (44730220579950) box17503_1_gram273 box17503_1_gram280
private theorem box17503_1_gram272_checked : box17503_1_gram272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram271_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram272_run box17503_1_gram272_left_eq box17503_1_gram272_right_eq box17503_1_gram273_checked box17503_1_gram280_checked

private theorem box17503_1_gram295_run : box17503_1_gram271_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram271_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram271_right

private def box17503_1_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram271_right 0 0 1 8 (44730220579950) false).map Grid.toRows)
private def box17503_1_gram295_left : Option (Grid 11) := box17503_1_gram295_leftRows.map Grid.ofRows
private theorem box17503_1_gram295_left_eq : splitChild? row17503Orientation.signs box17503_1_gram271_right 0 0 1 8 (44730220579950) false = box17503_1_gram295_left := by decide +kernel

private def box17503_1_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram271_right 0 0 1 8 (44730220579950) true).map Grid.toRows)
private def box17503_1_gram295_right : Option (Grid 11) := box17503_1_gram295_rightRows.map Grid.ofRows
private theorem box17503_1_gram295_right_eq : splitChild? row17503Orientation.signs box17503_1_gram271_right 0 0 1 8 (44730220579950) true = box17503_1_gram295_right := by decide +kernel

private def box17503_1_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram295_left.bind (run row17503Orientation.signs 4 0x81a787a1a8718731))).map Grid.toRows)
private def box17503_1_gram296_run0 : Option (Grid 11) := box17503_1_gram296_run0Rows.map Grid.ofRows
private theorem box17503_1_gram296_run0_eq : (box17503_1_gram295_left.bind (run row17503Orientation.signs 4 0x81a787a1a8718731)) = box17503_1_gram296_run0 := by decide +kernel

private theorem box17503_1_gram296_run : box17503_1_gram295_left.bind (run row17503Orientation.signs 4 0x81a787a1a8718731) = box17503_1_gram296_run0 :=
  box17503_1_gram296_run0_eq

def box17503_1_gram296 : Tree 11 := .close 4 0x81a787a1a8718731
private theorem box17503_1_gram296_checked : box17503_1_gram296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram295_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram296_run (by decide +kernel)

private def box17503_1_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram295_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram297_run0 : Option (Grid 11) := box17503_1_gram297_run0Rows.map Grid.ofRows
private theorem box17503_1_gram297_run0_eq : (box17503_1_gram295_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram297_run0 := by decide +kernel

private theorem box17503_1_gram297_run : box17503_1_gram295_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram297_run0 :=
  box17503_1_gram297_run0_eq

private def box17503_1_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram297_run0 0 0 1 10 (117323378788146) false).map Grid.toRows)
private def box17503_1_gram297_left : Option (Grid 11) := box17503_1_gram297_leftRows.map Grid.ofRows
private theorem box17503_1_gram297_left_eq : splitChild? row17503Orientation.signs box17503_1_gram297_run0 0 0 1 10 (117323378788146) false = box17503_1_gram297_left := by decide +kernel

private def box17503_1_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram297_run0 0 0 1 10 (117323378788146) true).map Grid.toRows)
private def box17503_1_gram297_right : Option (Grid 11) := box17503_1_gram297_rightRows.map Grid.ofRows
private theorem box17503_1_gram297_right_eq : splitChild? row17503Orientation.signs box17503_1_gram297_run0 0 0 1 10 (117323378788146) true = box17503_1_gram297_right := by decide +kernel

private def box17503_1_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram297_left.bind (run row17503Orientation.signs 5 0xa081a041408184a1a371))).map Grid.toRows)
private def box17503_1_gram298_run0 : Option (Grid 11) := box17503_1_gram298_run0Rows.map Grid.ofRows
private theorem box17503_1_gram298_run0_eq : (box17503_1_gram297_left.bind (run row17503Orientation.signs 5 0xa081a041408184a1a371)) = box17503_1_gram298_run0 := by decide +kernel

private theorem box17503_1_gram298_run : box17503_1_gram297_left.bind (run row17503Orientation.signs 5 0xa081a041408184a1a371) = box17503_1_gram298_run0 :=
  box17503_1_gram298_run0_eq

private def box17503_1_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram298_run0 0 0 8 10 (-117323378788146) false).map Grid.toRows)
private def box17503_1_gram298_left : Option (Grid 11) := box17503_1_gram298_leftRows.map Grid.ofRows
private theorem box17503_1_gram298_left_eq : splitChild? row17503Orientation.signs box17503_1_gram298_run0 0 0 8 10 (-117323378788146) false = box17503_1_gram298_left := by decide +kernel

private def box17503_1_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram298_run0 0 0 8 10 (-117323378788146) true).map Grid.toRows)
private def box17503_1_gram298_right : Option (Grid 11) := box17503_1_gram298_rightRows.map Grid.ofRows
private theorem box17503_1_gram298_right_eq : splitChild? row17503Orientation.signs box17503_1_gram298_run0 0 0 8 10 (-117323378788146) true = box17503_1_gram298_right := by decide +kernel

private def box17503_1_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram298_left.bind (run row17503Orientation.signs 2 0x82a584a0))).map Grid.toRows)
private def box17503_1_gram299_run0 : Option (Grid 11) := box17503_1_gram299_run0Rows.map Grid.ofRows
private theorem box17503_1_gram299_run0_eq : (box17503_1_gram298_left.bind (run row17503Orientation.signs 2 0x82a584a0)) = box17503_1_gram299_run0 := by decide +kernel

private theorem box17503_1_gram299_run : box17503_1_gram298_left.bind (run row17503Orientation.signs 2 0x82a584a0) = box17503_1_gram299_run0 :=
  box17503_1_gram299_run0_eq

private def box17503_1_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram299_run0 0 0 1 8 (69788094493682) false).map Grid.toRows)
private def box17503_1_gram299_left : Option (Grid 11) := box17503_1_gram299_leftRows.map Grid.ofRows
private theorem box17503_1_gram299_left_eq : splitChild? row17503Orientation.signs box17503_1_gram299_run0 0 0 1 8 (69788094493682) false = box17503_1_gram299_left := by decide +kernel

private def box17503_1_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram299_run0 0 0 1 8 (69788094493682) true).map Grid.toRows)
private def box17503_1_gram299_right : Option (Grid 11) := box17503_1_gram299_rightRows.map Grid.ofRows
private theorem box17503_1_gram299_right_eq : splitChild? row17503Orientation.signs box17503_1_gram299_run0 0 0 1 8 (69788094493682) true = box17503_1_gram299_right := by decide +kernel

private def box17503_1_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram299_left.bind (run row17503Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box17503_1_gram300_run0 : Option (Grid 11) := box17503_1_gram300_run0Rows.map Grid.ofRows
private theorem box17503_1_gram300_run0_eq : (box17503_1_gram299_left.bind (run row17503Orientation.signs 2 0x87a18731)) = box17503_1_gram300_run0 := by decide +kernel

private theorem box17503_1_gram300_run : box17503_1_gram299_left.bind (run row17503Orientation.signs 2 0x87a18731) = box17503_1_gram300_run0 :=
  box17503_1_gram300_run0_eq

def box17503_1_gram300 : Tree 11 := .close 2 0x87a18731
private theorem box17503_1_gram300_checked : box17503_1_gram300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram299_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram300_run (by decide +kernel)

private def box17503_1_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram299_right.bind (run row17503Orientation.signs 8 0x976297819281728182719241428042109184718387a184a0218087a3a38140818031))).map Grid.toRows)
private def box17503_1_gram301_run0 : Option (Grid 11) := box17503_1_gram301_run0Rows.map Grid.ofRows
private theorem box17503_1_gram301_run0_eq : (box17503_1_gram299_right.bind (run row17503Orientation.signs 8 0x976297819281728182719241428042109184718387a184a0218087a3a38140818031)) = box17503_1_gram301_run0 := by decide +kernel

private def box17503_1_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram301_run0.bind (run row17503Orientation.signs 8 0x976297819281728182719241428042109184))).map Grid.toRows)
private def box17503_1_gram301_run8 : Option (Grid 11) := box17503_1_gram301_run8Rows.map Grid.ofRows
private theorem box17503_1_gram301_run8_eq : (box17503_1_gram301_run0.bind (run row17503Orientation.signs 8 0x976297819281728182719241428042109184)) = box17503_1_gram301_run8 := by decide +kernel

private def box17503_1_gram301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram301_run8.bind (run row17503Orientation.signs 1 0x9762))).map Grid.toRows)
private def box17503_1_gram301_run16 : Option (Grid 11) := box17503_1_gram301_run16Rows.map Grid.ofRows
private theorem box17503_1_gram301_run16_eq : (box17503_1_gram301_run8.bind (run row17503Orientation.signs 1 0x9762)) = box17503_1_gram301_run16 := by decide +kernel

private theorem box17503_1_gram301_run : box17503_1_gram299_right.bind (run row17503Orientation.signs 17 0x976297819281728182719241428042109184718387a184a0218087a3a38140818031) = box17503_1_gram301_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x976297819281728182719241428042109184718387a184a0218087a3a38140818031 box17503_1_gram301_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x976297819281728182719241428042109184 box17503_1_gram301_run8_eq (box17503_1_gram301_run16_eq))

def box17503_1_gram301 : Tree 11 := .close 17 0x976297819281728182719241428042109184718387a184a0218087a3a38140818031
private theorem box17503_1_gram301_checked : box17503_1_gram301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram299_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram301_run (by decide +kernel)

def box17503_1_gram299 : Tree 11 := .split 2 0x82a584a0 1 8 (69788094493682) box17503_1_gram300 box17503_1_gram301
private theorem box17503_1_gram299_checked : box17503_1_gram299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram298_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram299_run box17503_1_gram299_left_eq box17503_1_gram299_right_eq box17503_1_gram300_checked box17503_1_gram301_checked

private theorem box17503_1_gram302_run : box17503_1_gram298_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram298_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram298_right

private def box17503_1_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram298_right 0 0 1 8 (69788094493682) false).map Grid.toRows)
private def box17503_1_gram302_left : Option (Grid 11) := box17503_1_gram302_leftRows.map Grid.ofRows
private theorem box17503_1_gram302_left_eq : splitChild? row17503Orientation.signs box17503_1_gram298_right 0 0 1 8 (69788094493682) false = box17503_1_gram302_left := by decide +kernel

private def box17503_1_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram298_right 0 0 1 8 (69788094493682) true).map Grid.toRows)
private def box17503_1_gram302_right : Option (Grid 11) := box17503_1_gram302_rightRows.map Grid.ofRows
private theorem box17503_1_gram302_right_eq : splitChild? row17503Orientation.signs box17503_1_gram298_right 0 0 1 8 (69788094493682) true = box17503_1_gram302_right := by decide +kernel

private def box17503_1_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram302_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_1_gram303_run0 : Option (Grid 11) := box17503_1_gram303_run0Rows.map Grid.ofRows
private theorem box17503_1_gram303_run0_eq : (box17503_1_gram302_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_1_gram303_run0 := by decide +kernel

private theorem box17503_1_gram303_run : box17503_1_gram302_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_1_gram303_run0 :=
  box17503_1_gram303_run0_eq

def box17503_1_gram303 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_1_gram303_checked : box17503_1_gram303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram302_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram303_run (by decide +kernel)

private def box17503_1_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram302_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_1_gram304_run0 : Option (Grid 11) := box17503_1_gram304_run0Rows.map Grid.ofRows
private theorem box17503_1_gram304_run0_eq : (box17503_1_gram302_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_1_gram304_run0 := by decide +kernel

private theorem box17503_1_gram304_run : box17503_1_gram302_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_1_gram304_run0 :=
  box17503_1_gram304_run0_eq

def box17503_1_gram304 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_1_gram304_checked : box17503_1_gram304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram302_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram304_run (by decide +kernel)

def box17503_1_gram302 : Tree 11 := .split 0 0x0 1 8 (69788094493682) box17503_1_gram303 box17503_1_gram304
private theorem box17503_1_gram302_checked : box17503_1_gram302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram298_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram302_run box17503_1_gram302_left_eq box17503_1_gram302_right_eq box17503_1_gram303_checked box17503_1_gram304_checked

def box17503_1_gram298 : Tree 11 := .split 5 0xa081a041408184a1a371 8 10 (-117323378788146) box17503_1_gram299 box17503_1_gram302
private theorem box17503_1_gram298_checked : box17503_1_gram298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram297_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram298_run box17503_1_gram298_left_eq box17503_1_gram298_right_eq box17503_1_gram299_checked box17503_1_gram302_checked

private def box17503_1_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram297_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_1_gram305_run0 : Option (Grid 11) := box17503_1_gram305_run0Rows.map Grid.ofRows
private theorem box17503_1_gram305_run0_eq : (box17503_1_gram297_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_1_gram305_run0 := by decide +kernel

private theorem box17503_1_gram305_run : box17503_1_gram297_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_1_gram305_run0 :=
  box17503_1_gram305_run0_eq

private def box17503_1_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram305_run0 0 0 8 10 (-117323378788146) false).map Grid.toRows)
private def box17503_1_gram305_left : Option (Grid 11) := box17503_1_gram305_leftRows.map Grid.ofRows
private theorem box17503_1_gram305_left_eq : splitChild? row17503Orientation.signs box17503_1_gram305_run0 0 0 8 10 (-117323378788146) false = box17503_1_gram305_left := by decide +kernel

private def box17503_1_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram305_run0 0 0 8 10 (-117323378788146) true).map Grid.toRows)
private def box17503_1_gram305_right : Option (Grid 11) := box17503_1_gram305_rightRows.map Grid.ofRows
private theorem box17503_1_gram305_right_eq : splitChild? row17503Orientation.signs box17503_1_gram305_run0 0 0 8 10 (-117323378788146) true = box17503_1_gram305_right := by decide +kernel

private def box17503_1_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram305_left.bind (run row17503Orientation.signs 4 0xa041408182a584a1))).map Grid.toRows)
private def box17503_1_gram306_run0 : Option (Grid 11) := box17503_1_gram306_run0Rows.map Grid.ofRows
private theorem box17503_1_gram306_run0_eq : (box17503_1_gram305_left.bind (run row17503Orientation.signs 4 0xa041408182a584a1)) = box17503_1_gram306_run0 := by decide +kernel

private theorem box17503_1_gram306_run : box17503_1_gram305_left.bind (run row17503Orientation.signs 4 0xa041408182a584a1) = box17503_1_gram306_run0 :=
  box17503_1_gram306_run0_eq

private def box17503_1_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram306_run0 0 0 1 8 (69788094493682) false).map Grid.toRows)
private def box17503_1_gram306_left : Option (Grid 11) := box17503_1_gram306_leftRows.map Grid.ofRows
private theorem box17503_1_gram306_left_eq : splitChild? row17503Orientation.signs box17503_1_gram306_run0 0 0 1 8 (69788094493682) false = box17503_1_gram306_left := by decide +kernel

private def box17503_1_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram306_run0 0 0 1 8 (69788094493682) true).map Grid.toRows)
private def box17503_1_gram306_right : Option (Grid 11) := box17503_1_gram306_rightRows.map Grid.ofRows
private theorem box17503_1_gram306_right_eq : splitChild? row17503Orientation.signs box17503_1_gram306_run0 0 0 1 8 (69788094493682) true = box17503_1_gram306_right := by decide +kernel

private def box17503_1_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram306_left.bind (run row17503Orientation.signs 8 0x982192a082a0a2802180821021a8a28592a49184908482549062605242814081904184a0a980421050a8a081408180312180))).map Grid.toRows)
private def box17503_1_gram307_run0 : Option (Grid 11) := box17503_1_gram307_run0Rows.map Grid.ofRows
private theorem box17503_1_gram307_run0_eq : (box17503_1_gram306_left.bind (run row17503Orientation.signs 8 0x982192a082a0a2802180821021a8a28592a49184908482549062605242814081904184a0a980421050a8a081408180312180)) = box17503_1_gram307_run0 := by decide +kernel

private def box17503_1_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram307_run0.bind (run row17503Orientation.signs 8 0x982192a082a0a2802180821021a8a28592a491849084825490626052428140819041))).map Grid.toRows)
private def box17503_1_gram307_run8 : Option (Grid 11) := box17503_1_gram307_run8Rows.map Grid.ofRows
private theorem box17503_1_gram307_run8_eq : (box17503_1_gram307_run0.bind (run row17503Orientation.signs 8 0x982192a082a0a2802180821021a8a28592a491849084825490626052428140819041)) = box17503_1_gram307_run8 := by decide +kernel

private def box17503_1_gram307_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram307_run8.bind (run row17503Orientation.signs 8 0x982192a082a0a2802180821021a8a28592a4))).map Grid.toRows)
private def box17503_1_gram307_run16 : Option (Grid 11) := box17503_1_gram307_run16Rows.map Grid.ofRows
private theorem box17503_1_gram307_run16_eq : (box17503_1_gram307_run8.bind (run row17503Orientation.signs 8 0x982192a082a0a2802180821021a8a28592a4)) = box17503_1_gram307_run16 := by decide +kernel

private def box17503_1_gram307_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram307_run16.bind (run row17503Orientation.signs 1 0x9821))).map Grid.toRows)
private def box17503_1_gram307_run24 : Option (Grid 11) := box17503_1_gram307_run24Rows.map Grid.ofRows
private theorem box17503_1_gram307_run24_eq : (box17503_1_gram307_run16.bind (run row17503Orientation.signs 1 0x9821)) = box17503_1_gram307_run24 := by decide +kernel

private theorem box17503_1_gram307_run : box17503_1_gram306_left.bind (run row17503Orientation.signs 25 0x982192a082a0a2802180821021a8a28592a49184908482549062605242814081904184a0a980421050a8a081408180312180) = box17503_1_gram307_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x982192a082a0a2802180821021a8a28592a49184908482549062605242814081904184a0a980421050a8a081408180312180 box17503_1_gram307_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x982192a082a0a2802180821021a8a28592a491849084825490626052428140819041 box17503_1_gram307_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x982192a082a0a2802180821021a8a28592a4 box17503_1_gram307_run16_eq (box17503_1_gram307_run24_eq)))

def box17503_1_gram307 : Tree 11 := .close 25 0x982192a082a0a2802180821021a8a28592a49184908482549062605242814081904184a0a980421050a8a081408180312180
private theorem box17503_1_gram307_checked : box17503_1_gram307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram306_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram307_run (by decide +kernel)

private def box17503_1_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram306_right.bind (run row17503Orientation.signs 8 0xa852a29182919281a92182a0a28091802180a940a28591849084906292819241823184a0a980428042103210918460524081904184a0218050a8a08140818031))).map Grid.toRows)
private def box17503_1_gram308_run0 : Option (Grid 11) := box17503_1_gram308_run0Rows.map Grid.ofRows
private theorem box17503_1_gram308_run0_eq : (box17503_1_gram306_right.bind (run row17503Orientation.signs 8 0xa852a29182919281a92182a0a28091802180a940a28591849084906292819241823184a0a980428042103210918460524081904184a0218050a8a08140818031)) = box17503_1_gram308_run0 := by decide +kernel

private def box17503_1_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram308_run0.bind (run row17503Orientation.signs 8 0xa852a29182919281a92182a0a28091802180a940a28591849084906292819241823184a0a98042804210321091846052))).map Grid.toRows)
private def box17503_1_gram308_run8 : Option (Grid 11) := box17503_1_gram308_run8Rows.map Grid.ofRows
private theorem box17503_1_gram308_run8_eq : (box17503_1_gram308_run0.bind (run row17503Orientation.signs 8 0xa852a29182919281a92182a0a28091802180a940a28591849084906292819241823184a0a98042804210321091846052)) = box17503_1_gram308_run8 := by decide +kernel

private def box17503_1_gram308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram308_run8.bind (run row17503Orientation.signs 8 0xa852a29182919281a92182a0a28091802180a940a28591849084906292819241))).map Grid.toRows)
private def box17503_1_gram308_run16 : Option (Grid 11) := box17503_1_gram308_run16Rows.map Grid.ofRows
private theorem box17503_1_gram308_run16_eq : (box17503_1_gram308_run8.bind (run row17503Orientation.signs 8 0xa852a29182919281a92182a0a28091802180a940a28591849084906292819241)) = box17503_1_gram308_run16 := by decide +kernel

private def box17503_1_gram308_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram308_run16.bind (run row17503Orientation.signs 8 0xa852a29182919281a92182a0a2809180))).map Grid.toRows)
private def box17503_1_gram308_run24 : Option (Grid 11) := box17503_1_gram308_run24Rows.map Grid.ofRows
private theorem box17503_1_gram308_run24_eq : (box17503_1_gram308_run16.bind (run row17503Orientation.signs 8 0xa852a29182919281a92182a0a2809180)) = box17503_1_gram308_run24 := by decide +kernel

private theorem box17503_1_gram308_run : box17503_1_gram306_right.bind (run row17503Orientation.signs 32 0xa852a29182919281a92182a0a28091802180a940a28591849084906292819241823184a0a980428042103210918460524081904184a0218050a8a08140818031) = box17503_1_gram308_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa852a29182919281a92182a0a28091802180a940a28591849084906292819241823184a0a980428042103210918460524081904184a0218050a8a08140818031 box17503_1_gram308_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa852a29182919281a92182a0a28091802180a940a28591849084906292819241823184a0a98042804210321091846052 box17503_1_gram308_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa852a29182919281a92182a0a28091802180a940a28591849084906292819241 box17503_1_gram308_run16_eq (box17503_1_gram308_run24_eq)))

def box17503_1_gram308 : Tree 11 := .close 32 0xa852a29182919281a92182a0a28091802180a940a28591849084906292819241823184a0a980428042103210918460524081904184a0218050a8a08140818031
private theorem box17503_1_gram308_checked : box17503_1_gram308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram306_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram308_run (by decide +kernel)

def box17503_1_gram306 : Tree 11 := .split 4 0xa041408182a584a1 1 8 (69788094493682) box17503_1_gram307 box17503_1_gram308
private theorem box17503_1_gram306_checked : box17503_1_gram306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram305_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram306_run box17503_1_gram306_left_eq box17503_1_gram306_right_eq box17503_1_gram307_checked box17503_1_gram308_checked

private def box17503_1_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram305_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_1_gram309_run0 : Option (Grid 11) := box17503_1_gram309_run0Rows.map Grid.ofRows
private theorem box17503_1_gram309_run0_eq : (box17503_1_gram305_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_1_gram309_run0 := by decide +kernel

private theorem box17503_1_gram309_run : box17503_1_gram305_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_1_gram309_run0 :=
  box17503_1_gram309_run0_eq

private def box17503_1_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram309_run0 0 0 1 8 (69788094493682) false).map Grid.toRows)
private def box17503_1_gram309_left : Option (Grid 11) := box17503_1_gram309_leftRows.map Grid.ofRows
private theorem box17503_1_gram309_left_eq : splitChild? row17503Orientation.signs box17503_1_gram309_run0 0 0 1 8 (69788094493682) false = box17503_1_gram309_left := by decide +kernel

private def box17503_1_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram309_run0 0 0 1 8 (69788094493682) true).map Grid.toRows)
private def box17503_1_gram309_right : Option (Grid 11) := box17503_1_gram309_rightRows.map Grid.ofRows
private theorem box17503_1_gram309_right_eq : splitChild? row17503Orientation.signs box17503_1_gram309_run0 0 0 1 8 (69788094493682) true = box17503_1_gram309_right := by decide +kernel

private def box17503_1_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram309_left.bind (run row17503Orientation.signs 8 0x842142a0218081304298a285805284a082a0a25050a850a240a1a0818031))).map Grid.toRows)
private def box17503_1_gram310_run0 : Option (Grid 11) := box17503_1_gram310_run0Rows.map Grid.ofRows
private theorem box17503_1_gram310_run0_eq : (box17503_1_gram309_left.bind (run row17503Orientation.signs 8 0x842142a0218081304298a285805284a082a0a25050a850a240a1a0818031)) = box17503_1_gram310_run0 := by decide +kernel

private def box17503_1_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram310_run0.bind (run row17503Orientation.signs 7 0x842142a0218081304298a2858052))).map Grid.toRows)
private def box17503_1_gram310_run8 : Option (Grid 11) := box17503_1_gram310_run8Rows.map Grid.ofRows
private theorem box17503_1_gram310_run8_eq : (box17503_1_gram310_run0.bind (run row17503Orientation.signs 7 0x842142a0218081304298a2858052)) = box17503_1_gram310_run8 := by decide +kernel

private theorem box17503_1_gram310_run : box17503_1_gram309_left.bind (run row17503Orientation.signs 15 0x842142a0218081304298a285805284a082a0a25050a850a240a1a0818031) = box17503_1_gram310_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x842142a0218081304298a285805284a082a0a25050a850a240a1a0818031 box17503_1_gram310_run0_eq (box17503_1_gram310_run8_eq)

def box17503_1_gram310 : Tree 11 := .close 15 0x842142a0218081304298a285805284a082a0a25050a850a240a1a0818031
private theorem box17503_1_gram310_checked : box17503_1_gram310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram309_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram310_run (by decide +kernel)

private def box17503_1_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram309_right.bind (run row17503Orientation.signs 8 0x9184408184a0743043104081904184a070a840a1a0818031))).map Grid.toRows)
private def box17503_1_gram311_run0 : Option (Grid 11) := box17503_1_gram311_run0Rows.map Grid.ofRows
private theorem box17503_1_gram311_run0_eq : (box17503_1_gram309_right.bind (run row17503Orientation.signs 8 0x9184408184a0743043104081904184a070a840a1a0818031)) = box17503_1_gram311_run0 := by decide +kernel

private def box17503_1_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram311_run0.bind (run row17503Orientation.signs 4 0x9184408184a07430))).map Grid.toRows)
private def box17503_1_gram311_run8 : Option (Grid 11) := box17503_1_gram311_run8Rows.map Grid.ofRows
private theorem box17503_1_gram311_run8_eq : (box17503_1_gram311_run0.bind (run row17503Orientation.signs 4 0x9184408184a07430)) = box17503_1_gram311_run8 := by decide +kernel

private theorem box17503_1_gram311_run : box17503_1_gram309_right.bind (run row17503Orientation.signs 12 0x9184408184a0743043104081904184a070a840a1a0818031) = box17503_1_gram311_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9184408184a0743043104081904184a070a840a1a0818031 box17503_1_gram311_run0_eq (box17503_1_gram311_run8_eq)

private def box17503_1_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram311_run8 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram311_left : Option (Grid 11) := box17503_1_gram311_leftRows.map Grid.ofRows
private theorem box17503_1_gram311_left_eq : splitChild? row17503Orientation.signs box17503_1_gram311_run8 0 0 1 10 (130282393000512) false = box17503_1_gram311_left := by decide +kernel

private def box17503_1_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram311_run8 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram311_right : Option (Grid 11) := box17503_1_gram311_rightRows.map Grid.ofRows
private theorem box17503_1_gram311_right_eq : splitChild? row17503Orientation.signs box17503_1_gram311_run8 0 0 1 10 (130282393000512) true = box17503_1_gram311_right := by decide +kernel

private def box17503_1_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram311_left.bind (run row17503Orientation.signs 8 0x2180213082103210218772967183817397a187a192a19781873121a0a250723050a891a471a470a487a350a274a1a981a381a081))).map Grid.toRows)
private def box17503_1_gram312_run0 : Option (Grid 11) := box17503_1_gram312_run0Rows.map Grid.ofRows
private theorem box17503_1_gram312_run0_eq : (box17503_1_gram311_left.bind (run row17503Orientation.signs 8 0x2180213082103210218772967183817397a187a192a19781873121a0a250723050a891a471a470a487a350a274a1a981a381a081)) = box17503_1_gram312_run0 := by decide +kernel

private def box17503_1_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram312_run0.bind (run row17503Orientation.signs 8 0x2180213082103210218772967183817397a187a192a19781873121a0a250723050a891a4))).map Grid.toRows)
private def box17503_1_gram312_run8 : Option (Grid 11) := box17503_1_gram312_run8Rows.map Grid.ofRows
private theorem box17503_1_gram312_run8_eq : (box17503_1_gram312_run0.bind (run row17503Orientation.signs 8 0x2180213082103210218772967183817397a187a192a19781873121a0a250723050a891a4)) = box17503_1_gram312_run8 := by decide +kernel

private def box17503_1_gram312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram312_run8.bind (run row17503Orientation.signs 8 0x2180213082103210218772967183817397a187a1))).map Grid.toRows)
private def box17503_1_gram312_run16 : Option (Grid 11) := box17503_1_gram312_run16Rows.map Grid.ofRows
private theorem box17503_1_gram312_run16_eq : (box17503_1_gram312_run8.bind (run row17503Orientation.signs 8 0x2180213082103210218772967183817397a187a1)) = box17503_1_gram312_run16 := by decide +kernel

private def box17503_1_gram312_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram312_run16.bind (run row17503Orientation.signs 2 0x21802130))).map Grid.toRows)
private def box17503_1_gram312_run24 : Option (Grid 11) := box17503_1_gram312_run24Rows.map Grid.ofRows
private theorem box17503_1_gram312_run24_eq : (box17503_1_gram312_run16.bind (run row17503Orientation.signs 2 0x21802130)) = box17503_1_gram312_run24 := by decide +kernel

private theorem box17503_1_gram312_run : box17503_1_gram311_left.bind (run row17503Orientation.signs 26 0x2180213082103210218772967183817397a187a192a19781873121a0a250723050a891a471a470a487a350a274a1a981a381a081) = box17503_1_gram312_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x2180213082103210218772967183817397a187a192a19781873121a0a250723050a891a471a470a487a350a274a1a981a381a081 box17503_1_gram312_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x2180213082103210218772967183817397a187a192a19781873121a0a250723050a891a4 box17503_1_gram312_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x2180213082103210218772967183817397a187a1 box17503_1_gram312_run16_eq (box17503_1_gram312_run24_eq)))

def box17503_1_gram312 : Tree 11 := .close 26 0x2180213082103210218772967183817397a187a192a19781873121a0a250723050a891a471a470a487a350a274a1a981a381a081
private theorem box17503_1_gram312_checked : box17503_1_gram312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram311_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram312_run (by decide +kernel)

private def box17503_1_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram311_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a2857285978193818271a94075a871839062605287a1873150a887a3a981a381a041))).map Grid.toRows)
private def box17503_1_gram313_run0 : Option (Grid 11) := box17503_1_gram313_run0Rows.map Grid.ofRows
private theorem box17503_1_gram313_run0_eq : (box17503_1_gram311_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a2857285978193818271a94075a871839062605287a1873150a887a3a981a381a041)) = box17503_1_gram313_run0 := by decide +kernel

private def box17503_1_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram313_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a2857285978193818271a94075a871839062))).map Grid.toRows)
private def box17503_1_gram313_run8 : Option (Grid 11) := box17503_1_gram313_run8Rows.map Grid.ofRows
private theorem box17503_1_gram313_run8_eq : (box17503_1_gram313_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a2857285978193818271a94075a871839062)) = box17503_1_gram313_run8 := by decide +kernel

private def box17503_1_gram313_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram313_run8.bind (run row17503Orientation.signs 5 0x321032a921a99276a285))).map Grid.toRows)
private def box17503_1_gram313_run16 : Option (Grid 11) := box17503_1_gram313_run16Rows.map Grid.ofRows
private theorem box17503_1_gram313_run16_eq : (box17503_1_gram313_run8.bind (run row17503Orientation.signs 5 0x321032a921a99276a285)) = box17503_1_gram313_run16 := by decide +kernel

private theorem box17503_1_gram313_run : box17503_1_gram311_right.bind (run row17503Orientation.signs 21 0x321032a921a99276a2857285978193818271a94075a871839062605287a1873150a887a3a981a381a041) = box17503_1_gram313_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a921a99276a2857285978193818271a94075a871839062605287a1873150a887a3a981a381a041 box17503_1_gram313_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a99276a2857285978193818271a94075a871839062 box17503_1_gram313_run8_eq (box17503_1_gram313_run16_eq))

def box17503_1_gram313 : Tree 11 := .close 21 0x321032a921a99276a2857285978193818271a94075a871839062605287a1873150a887a3a981a381a041
private theorem box17503_1_gram313_checked : box17503_1_gram313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram311_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram313_run (by decide +kernel)

def box17503_1_gram311 : Tree 11 := .split 12 0x9184408184a0743043104081904184a070a840a1a0818031 1 10 (130282393000512) box17503_1_gram312 box17503_1_gram313
private theorem box17503_1_gram311_checked : box17503_1_gram311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram309_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram311_run box17503_1_gram311_left_eq box17503_1_gram311_right_eq box17503_1_gram312_checked box17503_1_gram313_checked

def box17503_1_gram309 : Tree 11 := .split 1 0xa041 1 8 (69788094493682) box17503_1_gram310 box17503_1_gram311
private theorem box17503_1_gram309_checked : box17503_1_gram309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram305_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram309_run box17503_1_gram309_left_eq box17503_1_gram309_right_eq box17503_1_gram310_checked box17503_1_gram311_checked

def box17503_1_gram305 : Tree 11 := .split 1 0x91a4 8 10 (-117323378788146) box17503_1_gram306 box17503_1_gram309
private theorem box17503_1_gram305_checked : box17503_1_gram305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram297_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram305_run box17503_1_gram305_left_eq box17503_1_gram305_right_eq box17503_1_gram306_checked box17503_1_gram309_checked

def box17503_1_gram297 : Tree 11 := .split 1 0x8031 1 10 (117323378788146) box17503_1_gram298 box17503_1_gram305
private theorem box17503_1_gram297_checked : box17503_1_gram297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram295_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram297_run box17503_1_gram297_left_eq box17503_1_gram297_right_eq box17503_1_gram298_checked box17503_1_gram305_checked

def box17503_1_gram295 : Tree 11 := .split 0 0x0 1 8 (44730220579950) box17503_1_gram296 box17503_1_gram297
private theorem box17503_1_gram295_checked : box17503_1_gram295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram271_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram295_run box17503_1_gram295_left_eq box17503_1_gram295_right_eq box17503_1_gram296_checked box17503_1_gram297_checked

def box17503_1_gram271 : Tree 11 := .split 0 0x0 8 10 (-143241407212878) box17503_1_gram272 box17503_1_gram295
theorem box17503_1_gram271_checked : box17503_1_gram271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram270_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram271_run box17503_1_gram271_left_eq box17503_1_gram271_right_eq box17503_1_gram272_checked box17503_1_gram295_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
